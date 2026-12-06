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
    pilot = release["post_release_pilot"]
    added = set(pilot["added_modules"])
    require(added <= modules.keys() and len(added) == len(pilot["added_modules"]),
            "Missing or duplicated pilot module")
    require(len(sources) == 1401 + len(added) == release["published_lean_files"],
            "Unexpected public source count")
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
    archived = {row["module"] for row in source_map.values()}
    mathematical = {row["module"] for row in source_map.values() if row["role"] in {"production", "restored"}}
    require(added.isdisjoint(archived), "Pilot module recorded as an archived R59 module")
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
    require(len(archived & unavailable) == release["r59_missing_dependency_modules"],
            "Incorrect count of archived R59 modules requiring omitted sources")
    require(len(mathematical - unavailable) == release["r59_production_and_restored_with_local_source_closure"],
            "Incorrect count of archived mathematical modules with complete local source")
    require(pilot["entry_modules"] and set(pilot["entry_modules"]) <= graph.keys() - unavailable,
            "Missing local source in a pilot entry's import closure")
    statuses = table("inventory/r59-module-status.tsv",
                     ["module", "role", "path", "status", "public_entry", "missing_modules"])
    require(statuses.keys() == archived, "R59 status table and archive cover different modules")
    for module, row in statuses.items():
        expected_status = ("requires omitted sources" if module in unavailable
                           else "public source closure present")
        in_public_entry = "yes" if module in all_imports[ENTRY] else "no"
        require(row["path"] == modules[module]["path"] and row["status"] == expected_status
                and bool(row["missing_modules"]) == (module in unavailable)
                and row["public_entry"] == in_public_entry, "Incorrect R59 source status: " + module)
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
