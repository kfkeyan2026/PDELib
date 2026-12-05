#!/usr/bin/env python3
"""Check R59 public source integrity and imports; this is not Lean verification."""
import csv
import hashlib
import json
import os
import re
import sys
from pathlib import Path
from urllib.parse import urlparse

ROOT = Path(__file__).resolve().parents[1]
ENTRY = "PDELibNextR59.Public"
EXTERNAL_ROOTS = {"Init", "Lean", "Std", "Lake", "Mathlib", "Batteries", "Aesop",
                  "Qq", "ProofWidgets", "ImportGraph", "LeanSearchClient", "Plausible", "Cli"}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def table(path, fields):
    with (ROOT / path).open(encoding="utf-8-sig", newline="") as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        require(reader.fieldnames == fields, "Unexpected TSV columns in " + path)
        rows = {}
        for row in reader:
            key = row[fields[0]]
            require(key and key not in rows and all(v is not None for v in row.values())
                    and None not in row, "Empty, duplicate or malformed row in " + path)
            rows[key] = row
        return rows

def imports(text):
    """Read every imported module, including names outside the PDELib prefix."""
    depth = 0
    for line in text.lstrip("\ufeff").splitlines():
        parts = []
        while line:
            marker = re.search(r"/-|-/" if depth else r"/-|--", line)
            if not depth:
                parts.append(line if marker is None else line[:marker.start()] + " ")
            if marker is None or marker[0] == "--":
                break
            depth += 1 if marker[0] == "/-" else -1
            line = line[marker.end():]
        command = "".join(parts).strip()
        if not command or command in {"prelude", "module"}:
            continue
        match = re.fullmatch(r"(?:(?:public|private|meta|all)\s+)*import\s+(.+)", command)
        if not match:
            break
        yield from match[1].split()

def main():
    sources = table("inventory/sources.tsv", ["path", "sha256", "credit", "upstream", "license"])
    modules = table("inventory/module-paths.tsv", ["module", "path"])
    references = table("inventory/upstream-references.tsv", ["module", "url"])
    release = json.loads((ROOT / "inventory/r59-public-check.json").read_text())
    actual = {}
    for base, dirs, files in os.walk(ROOT):
        if Path(base) == ROOT:
            dirs[:] = [d for d in dirs if d not in {".git", ".lake"}]
        for dirname in dirs:
            require(not (Path(base) / dirname).is_symlink(), "Unexpected directory link: " + dirname)
        for name in files:
            if name.endswith(".lean"):
                path = Path(base) / name
                require(not path.is_symlink(), "Unexpected Lean file link: " + name)
                actual[path.relative_to(ROOT).as_posix()] = path
    require(len(sources) == 1401 == release["published_lean_files"], "Unexpected public source count")
    require(actual.keys() == sources.keys(), "Source inventory/tree mismatch")
    require(len(modules) == len(actual) and {r["path"] for r in modules.values()} == actual.keys(),
            "Module-to-path inventory mismatch")
    graph, all_imports = {}, {}
    for module, row in modules.items():
        name = row["path"]
        data = actual[name].read_bytes()
        require(hashlib.sha256(data).hexdigest() == sources[name]["sha256"], "Hash mismatch: " + name)
        all_imports[module] = list(imports(data.decode("utf-8")))
        graph[module] = {n for n in all_imports[module] if n.split(".")[0] not in EXTERNAL_ROOTS}
    require(len(references) == 55, "Unexpected size of upstream reference list")
    for module, row in references.items():
        url = urlparse(row["url"])
        require(url.scheme == "https" and url.hostname == "github.com", "Invalid upstream URL: " + module)
        require(module not in graph, "Reference-only module found in source tree: " + module)
    source_map = table("audit/r59/source-map.tsv", ["order", "role", "module", "scratch_source",
                         "package_path", "source_root", "imports", "sha256"])
    require(len(source_map) == 48, "R59 archived source-map count changed")
    for row in source_map.values():
        module, path = row["module"], row["package_path"]
        require(modules[module]["path"] == path, "R59 module mapping differs: " + module)
        expected = Path(row["source_root"]) / Path(*module.split("."))
        require(expected.with_suffix(".lean").as_posix() == path, "Source root differs: " + module)
        require(sources[path]["sha256"] == row["sha256"], "R59 source differs from archived verification: " + module)
        require(all_imports[module] == row["imports"].split(), "R59 import graph changed: " + module)
    unavailable = {m for m, deps in graph.items() if deps - graph.keys()}
    while True:
        indirect = {m for m, deps in graph.items() if deps & unavailable}
        if indirect <= unavailable:
            break
        unavailable.update(indirect)
    optional = (ROOT / "inventory/optional-modules.txt").read_text().splitlines()
    require(len(optional) == len(unavailable) == release["optional_modules"]
            and set(optional) == unavailable, "Optional-module list differs from actual import graph")
    pending, seen = [ENTRY], set()
    while pending:
        module = pending.pop()
        if module not in seen:
            require(module in graph, "Missing source in default target: " + module)
            seen.add(module)
            pending.extend(graph[module] - seen)
    require(len(seen) == 503 == release["default_local_source_closure"], "Default closure count changed")
    require(release["default_entry"] == ENTRY, "Default entry metadata mismatch")
    print(f"Verified {len(actual)} Lean files, {len(source_map)} byte-identical archived R59 modules, "
          f"{len(references)} reference-only modules and {len(seen)} local modules in {ENTRY}. "
          f"{len(unavailable)} optional modules require omitted sources. Static integrity only.")

if __name__ == "__main__":
    try:
        main()
    except (OSError, UnicodeError, ValueError, KeyError, csv.Error) as error:
        sys.exit(f"Verification failed: {error}")
