#!/usr/bin/env python3
"""Audit the kernel declarations of the spatial-resolvent or cubic-dilation pilot."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from verify_source import EXTERNAL_ROOTS, imports, table


ROOT = Path(__file__).resolve().parents[1]
MODULES = (
    "PDELib.External.TauCeti.WeakLineDeriv",
    "PDELib.FunctionSpaces.WeakDerivative.TauCetiBridge",
    "PDELib.FunctionSpaces.WeakDerivative.Basic",
    "PDELibNextR59.Benchmark.SpatialResolvent",
    "Benchmark.SpatialResolventClient",
)
REQUIRED = {
    MODULES[0]: {"PDELib.External.TauCeti.HasWeakLineDerivOn.ae_eq"},
    MODULES[1]: {
        "PDELib.FunctionSpaces.WeakDerivative.tauCeti_weakLineDeriv_iff",
        "PDELib.FunctionSpaces.WeakDerivative.ae_eq_of_tauCeti_weakPartials",
    },
    MODULES[2]: {"PDELib.FunctionSpaces.WeakDerivative.HasWeakPartial.ae_eq"},
    MODULES[3]: {"PDELibNextR59.Benchmark.SpatialResolvent.weak_expansion"},
    MODULES[4]: {
        "PDELibNextR59.Checks.SpatialResolvent.disk_nonzero",
        "PDELibNextR59.Checks.SpatialResolvent.stepPotential_ae",
    },
}
CUBIC_MODULES = (
    "PDELibNextR59.Benchmark.CubicDilation",
    "PDELibNextR59.Benchmark.CubicEnergyTests",
    "PDELibNextR59.Benchmark.CubicZeroTraceDilation",
    "reviewR59.Benchmark.CubicDilation",
    "reviewR59.Benchmark.CubicZeroTraceDilation",
)
CUBIC_REQUIRED = {
    CUBIC_MODULES[0]: {
        "PDELibNextR59.CubicDilation.weak_rescale",
        "PDELibNextR59.CubicDilation.memLp_rescale",
        "PDELibNextR59.CubicDilation.integrals_rescale",
        "PDELibNextR59.CubicDilation.exists_dilated_solution",
    },
    CUBIC_MODULES[1]: {
        "PDELibNextR59.CubicEnergyTests.cube_memLp",
        "PDELibNextR59.CubicEnergyTests.all_tests",
    },
    CUBIC_MODULES[2]: {
        "PDELibNextR59.CubicZeroTraceDilation.exists_zeroTrace_rescale",
        "PDELibNextR59.CubicZeroTraceDilation.weak_congr_ae",
        "PDELibNextR59.CubicZeroTraceDilation.exists_dilated_zeroTrace_solution",
    },
    CUBIC_MODULES[3]: {"PDELibNextR59.Checks.CubicDilation.doubled_ball"},
    CUBIC_MODULES[4]: {"PDELibNextR59.Checks.CubicZeroTraceDilation.doubled_ball_all_energy_tests"},
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MARKER = "PDELIB_AXIOM_AUDIT "


def lean_probe(modules):
    """A non-module consumer can load legacy and modern oleans at Lean's private import level."""
    imports = "\n".join("import " + module for module in modules)
    names = ", ".join("`" + module for module in modules)
    return f"""import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms
import Lean.Data.Json
{imports}

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let modules : List Name := [{names}]
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing module {{mod}}"
    unless env.header.modules[idx]!.importAll do
      throwError "private environment unavailable for {{mod}}"
    let names := env.header.moduleData[idx]!.constNames
    let mut rows : Array Json := #[]
    for n in names do
      unless (env.checked.get.find? n).isSome do
        throwError "missing kernel constant {{n}} from {{mod}}"
      let axs ← collectAxioms n
      rows := rows.push <| Json.mkObj [("name", toJson n.toString),
        ("axioms", toJson (axs.map Name.toString))]
    let result := Json.mkObj [("module", toJson mod.toString),
      ("kernel_constant_count", toJson names.size), ("declarations", toJson rows)]
    liftIO <| IO.println ("{MARKER}" ++ result.compress)
"""


def inspect_output(output, modules=MODULES, required=REQUIRED):
    results = {}
    failures = []
    for line in output.splitlines():
        if not line.startswith(MARKER):
            continue
        result = json.loads(line[len(MARKER):])
        module = result["module"]
        if module not in modules or module in results:
            raise ValueError(f"Unexpected or repeated module report: {module}")
        declarations = sorted(result["declarations"], key=lambda item: item["name"])
        names = {item["name"] for item in declarations}
        if not names or len(names) != len(declarations) or len(names) != result["kernel_constant_count"]:
            raise ValueError(f"Incomplete declaration table: {module}")
        for name in sorted(required.get(module, set()) - names):
            failures.append(f"{module}: missing required declaration {name}")
        for row in declarations:
            for axiom in sorted(set(row["axioms"]) - ALLOWED):
                failures.append(f"{module}: {row['name']} depends on {axiom}")
        result["declarations"] = declarations
        results[module] = result
    if set(results) != set(modules):
        raise ValueError("Missing module reports: " + ", ".join(sorted(set(modules) - results.keys())))
    return [results[module] for module in modules], failures


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def local_closure(modules=MODULES):
    inventory = table("inventory/module-paths.tsv", ["module", "path"])
    paths = {}
    pending = list(modules[-2:])
    while pending:
        module = pending.pop()
        if module in paths:
            continue
        if module not in inventory:
            raise ValueError(f"Local import missing from inventory: {module}")
        path = ROOT / inventory[module]["path"]
        paths[module] = path
        for child in imports(path.read_text(encoding="utf-8-sig")):
            if child in inventory or child.split(".", 1)[0] not in EXTERNAL_ROOTS:
                pending.append(child)
    if not set(modules) <= paths.keys():
        raise ValueError("The compiled entry points do not import the entire requested audit suite")
    return paths


def verify_receipts(path, build_dir, modules=MODULES):
    sources = local_closure(modules)
    data = path.read_bytes()
    rows = json.loads(data)
    if not isinstance(rows, list):
        raise ValueError("Expected a list of successful local compilation receipts")
    verified = set()
    for row in rows:
        name = row["module"]
        if name in verified or name not in sources:
            raise ValueError(f"Duplicate or unexpected receipt: {name}")
        verified.add(name)
        if type(row["exit_code"]) is not int or row["exit_code"] != 0:
            raise ValueError(f"Unsuccessful compiler receipt: {name}")
        obj = build_dir.joinpath(*name.split(".")).with_suffix(".olean")
        if sha256(sources[name]) != row["source_sha256"] or sha256(obj) != row["olean_sha256"]:
            raise ValueError(f"Source or olean differs from compilation receipt: {name}")
        private = obj.with_suffix(".olean.private")
        if private.is_file() or "olean_private_sha256" in row:
            if not private.is_file() or sha256(private) != row.get("olean_private_sha256"):
                raise ValueError(f"Private olean differs from compilation receipt: {name}")
    missing = sources.keys() - verified
    if missing:
        raise ValueError("Missing receipts for local imports: " + ", ".join(sorted(missing)))
    return {"receipt_file_sha256": hashlib.sha256(data).hexdigest(),
            "verified_local_module_count": len(verified), "local_modules": sorted(verified)}


def git_head(directory):
    return subprocess.check_output(["git", "-C", str(directory), "rev-parse", "HEAD"],
                                   encoding="utf-8").strip()


def checkout_info(check_dependency_heads):
    manifest = ROOT / "lake-manifest.json"
    lock = json.loads(manifest.read_bytes())
    pins = {}
    for package in lock["packages"]:
        if package["type"] == "git":
            name = package["name"]
            checkout = ROOT / lock["packagesDir"] / name
            if check_dependency_heads and (not (checkout / ".git").exists()
                                           or git_head(checkout) != package["rev"]):
                raise ValueError(f"Dependency checkout differs from lake-manifest.json: {name}")
            pins[name] = package["rev"]
    return {"checkout_head_at_audit": git_head(ROOT) if (ROOT / ".git").exists() else None,
            "lake_manifest_sha256": sha256(manifest), "locked_dependency_revisions": pins,
            "dependency_heads_checked": check_dependency_heads}


def cubic_upstream_imports(roots):
    """Identify the pinned source checkout and build object for every direct upstream import."""
    local = local_closure(CUBIC_MODULES)
    upstream = sorted({dep for source in local.values()
                       for dep in imports(source.read_text(encoding="utf-8-sig")) if dep not in local})
    by_checkout = {}
    for dep in upstream:
        path = Path(*dep.split("."))
        providers = [root for root in roots if (root / ".lake/build/lib/lean" / path).with_suffix(".olean").is_file()]
        if len(providers) != 1 or providers[0] == ROOT:
            raise ValueError(f"Expected exactly one pinned package object for {dep}: {providers}")
        by_checkout.setdefault(providers[0], []).append(dep)
    for checkout, modules in by_checkout.items():
        paths = ["/".join(name.split(".")) + ".lean" for name in modules]
        subprocess.run(["git", "ls-files", "--error-unmatch", "--", *paths], cwd=checkout,
                       stdout=subprocess.DEVNULL, check=True)
        subprocess.run(["git", "diff", "--quiet", "HEAD", "--", *paths], cwd=checkout, check=True)
    return {checkout.name: modules for checkout, modules in by_checkout.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite", choices=["spatial", "cubic"], default="spatial",
                        help="audit the selected five pilot modules (default: spatial)")
    parser.add_argument("--output", type=Path, help="write JSON to this file (default: stdout)")
    parser.add_argument("--compiled-receipts", type=Path, metavar="PATH",
                        help="check previously compiled objects against SHA-256 receipts using the pinned "
                             "lean on PATH (cubic uses the locked package directories; spatial uses LEAN_PATH)")
    args = parser.parse_args()
    cubic = args.suite == "cubic"
    selected = CUBIC_MODULES if cubic else MODULES
    required = CUBIC_REQUIRED if cubic else REQUIRED
    env = os.environ.copy()
    if cubic:
        # Only these locked upstream checkouts and the project's own build directory may
        # supply oleans. Lean adds its SDK to the search path itself.
        lock = json.loads((ROOT / "lake-manifest.json").read_bytes())
        roots = [ROOT, *(ROOT / lock["packagesDir"] / p["name"] for p in lock["packages"])]
        env["LEAN_PATH"] = os.pathsep.join(str(root / ".lake/build/lib/lean") for root in roots)
    if args.compiled_receipts:
        build_dir = ROOT / ".lake/build/lib/lean"
        provenance = {"mode": "compiled_receipts", **verify_receipts(args.compiled_receipts, build_dir, selected)}
        # Resolve project modules from the exact directory whose objects were hashed.
        if not cubic:
            external_path = env.get("LEAN_PATH")
            env["LEAN_PATH"] = str(build_dir) + (os.pathsep + external_path if external_path else "")
        lean = ["lean"]
    else:
        subprocess.run(["lake", "build", *("+" + module + ":olean" for module in selected)], cwd=ROOT,
                       env=env, stdout=sys.stderr, check=True)
        provenance = {"mode": "lake_build"}
        lean = ["lake", "env", "lean"]
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    version = subprocess.check_output([*lean, "--version"], cwd=ROOT, env=env, encoding="utf-8").strip()
    detected = re.search(r"\bversion ([^, )]+)", version)
    if not detected or toolchain != "leanprover/lean4:v" + detected.group(1):
        raise ValueError(f"Lean version differs from {toolchain}: {version}")
    provenance.update(checkout_info(check_dependency_heads=cubic or args.compiled_receipts is not None))
    if cubic:
        provenance["direct_upstream_imports_by_checkout"] = cubic_upstream_imports(roots)
    run = subprocess.run([*lean, "--trust=0", "--stdin"], cwd=ROOT, env=env,
                         input=lean_probe(selected), encoding="utf-8", capture_output=True)
    if run.returncode:
        print(run.stdout + run.stderr, file=sys.stderr)
        return run.returncode
    modules, failures = inspect_output(run.stdout, selected, required)
    for module in modules:
        source = ROOT.joinpath(*module["module"].split(".")).with_suffix(".lean")
        module["source_sha256"] = sha256(source)
    report = {
        "passed": not failures,
        "lean_toolchain": toolchain,
        "lean_version": version,
        "provenance": provenance,
        "allowed_axioms": sorted(ALLOWED),
        "required_declarations": sorted(set().union(*required.values())),
        "declaration_count": sum(item["kernel_constant_count"] for item in modules),
        "modules": modules,
        "failures": failures,
    }
    if cubic:
        report["suite"] = "cubic"
    payload = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.write_bytes(payload.encode("utf-8"))
    else:
        sys.stdout.buffer.write(payload.encode("utf-8"))
    return 0 if not failures else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as err:
        sys.exit(str(err))
