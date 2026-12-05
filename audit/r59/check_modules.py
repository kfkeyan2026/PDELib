"""Independently inspect the kernel objects of specific, already compiled Lean modules.

Invoke from the private Lean project with the restored PATH/LEAN_PATH exported.
Pass the requested module names as arguments. The verifier never recompiles the baseline.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

PINNED = {
    "lean": "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
    "leanchecker": "2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798",
}
HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def digest(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1024 * 1024), b""):
            h.update(b)
    return h.hexdigest()

def run(log, args):
    with log.open("w") as f:
        result = subprocess.run(args, stdout=f, stderr=subprocess.STDOUT)
    return {"args": args, "exit": result.returncode, "log": log.name,
            "sha256": digest(log)}

def artifact_info(module):
    name = module.replace(".", "/") + ".olean"
    lean_path = os.environ.get("LEAN_PATH","").split(os.pathsep)
    for root in map(Path, lean_path):
        p = root/name
        if p.is_file():
            return {"path":name, "sha256": digest(p)}
    raise FileNotFoundError(name + " not on LEAN_PATH")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("modules", nargs="+")
    args = parser.parse_args()
    modules = args.modules
    if len(set(modules)) != len(modules) or not all(
        re.fullmatch(r"[A-Za-z][\w]*(?:\.[A-Za-z][\w]*)*", s) for s in modules
    ):
        parser.error("Modules must be unique qualified Lean identifiers.")
    paths = {key:shutil.which(key) for key in PINNED}
    for key, path in paths.items():
        if not path or digest(path) != PINNED[key]:
            sys.exit(f"Unexpected compiler/checker binary for {key}")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    artifacts = {module:artifact_info(module) for module in modules}
    checks = {}
    for module in modules:
        checks[module] = run(out/(module + ".kernel.log"),[paths["leanchecker"], "-v", module])
    body = (HERE/"DeclarationCensus.body").read_text()
    template = body.replace("__OWNER_NAMES__", "#[" + ", ".join("`" + n for n in modules) + "]")
    imports = "\n".join("import "+n for n in modules)
    src = out/"DeclarationCensus.lean"
    src.write_text("import Lean\n" + imports + "\n" + template)
    audit_run = run(out/"declarations.log",[paths["lean"],"-DautoImplicit=false","-DwarningAsError=true",str(src)])
    log=(out/"declarations.log").read_text()
    declarations=[json.loads(line.partition("DIRECT_AUDITED ")[2]) for line in log.splitlines()
                  if line.startswith("DIRECT_AUDITED ")]
    counts = re.findall(r"^PRODUCT_COUNT (\d+)$",log,re.M)
    by_owner={owner:sum(1 for x in declarations if x["owner"]==owner) for owner in modules}
    ok=(audit_run["exit"]==0 and all(x["exit"]==0 for x in checks.values())
        and counts==[str(len(declarations))] and all(by_owner.values())
        and len({x["name"] for x in declarations})==len(declarations)
        and all(set(x["axioms"]).issubset(ALLOWED) for x in declarations))
    receipt={"accepted":ok,"toolchain":"4.36.0-rc2","tool_sha256":PINNED,
        "modules":modules,"objects":artifacts,"direct_census_run":audit_run,
        "declaration_count":len(declarations),"counts_by_owner":by_owner,"kernel_checks":checks}
    (out/"results.json").write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+"\n")
    (out/"axioms-and-types.jsonl").write_text("".join(json.dumps(x,ensure_ascii=False)+"\n" for x in declarations))
    print(json.dumps(receipt,ensure_ascii=False))
    return 0 if ok else 1

if __name__=="__main__":
    sys.exit(main())
