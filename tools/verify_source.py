#!/usr/bin/env python3
"""Verify the published Lean sources, upstream reference list and R58 entry point."""
import csv
import hashlib
import os
import re
import sys
from pathlib import Path
from urllib.parse import urlparse

ROOT = Path(__file__).resolve().parents[1]
ENTRY = "PDELibNextR58"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def table(name, fields):
    with (ROOT / "inventory" / name).open(encoding="utf-8-sig", newline="") as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        require(reader.fieldnames == fields, "Unexpected TSV columns in " + name)
        rows = {}
        for row in reader:
            key = row[fields[0]]
            require(key and key not in rows and all(value is not None for value in row.values())
                    and None not in row, "Empty, duplicate or malformed row in " + name)
            rows[key] = row
        return rows


def imports(text):
    """Read the Lean header, preserving newlines and skipping nested comments."""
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
        yield from (name for name in match[1].split() if name.startswith("PDELib"))


def main():
    sources = table("sources.tsv", ["path", "sha256", "credit", "upstream", "license"])
    references = table("upstream-references.tsv", ["module", "url"])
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
    require(len(sources) == 1352, "Unexpected number of published production sources")
    require(all(name.split("/")[0].startswith("PDELib") for name in actual),
            "Source outside a production library")
    changed = sorted(actual.keys() ^ sources.keys())
    require(not changed, "Inventory/tree mismatch: " + ", ".join(changed[:5]))
    graph = {}
    for name, path in actual.items():
        data = path.read_bytes()
        require(hashlib.sha256(data).hexdigest() == sources[name]["sha256"], "Hash mismatch: " + name)
        module = name[:-5].replace("/", ".")
        require(module not in graph, "Duplicate module: " + module)
        graph[module] = set(imports(data.decode("utf-8")))

    require(len(references) == 55, "Unexpected size of the upstream reference list")
    for module, row in references.items():
        url = urlparse(row["url"])
        require(url.scheme == "https" and url.hostname == "github.com", "Invalid upstream URL: " + module)
        require(module not in graph, "Reference-only module found in source tree: " + module)

    unavailable = {m for m, imports in graph.items() if imports - graph.keys()}
    while True:
        indirect = {m for m, imports in graph.items() if imports & unavailable}
        if indirect <= unavailable:
            break
        unavailable.update(indirect)
    optional = (ROOT / "inventory" / "optional-modules.txt").read_text().splitlines()
    require(len(optional) == len(unavailable) and set(optional) == unavailable,
            "Optional module list differs from the import graph")

    pending, seen = [ENTRY], set()
    while pending:
        module = pending.pop()
        if module not in seen:
            require(module in graph, "Missing module in default target: " + module)
            seen.add(module)
            pending.extend(graph[module] - seen)
    require(len(seen) == 468, "Unexpected number of project modules in the default target")
    print(f"Verified {len(actual)} Lean files, {len(references)} reference-only modules "
          f"and {len(seen)} project modules in {ENTRY}.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, UnicodeError, ValueError, csv.Error) as error:
        sys.exit(f"Verification failed: {error}")
