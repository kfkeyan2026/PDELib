"""Check canonical zero-declaration files as actual Lean modules without inflating the theorem count."""
import json
from pathlib import Path
from check_modules import PINNED, artifact_info, digest, run
import shutil

modules = ["PDELibNextR59","reviewR59.Benchmark.WeightedAxioms","reviewR59.Bubble.RobinAxioms"]
here=Path(__file__).resolve().parent
out=here/"EmptyModulesFinal"
out.mkdir(exist_ok=False)
body="""
open Lean Elab Command in
run_cmd do
  let owners := #[`PDELibNextR59,`reviewR59.Benchmark.WeightedAxioms,`reviewR59.Bubble.RobinAxioms]
  let env := (← getEnv).setExporting false
  let mut checked := 0
  for owner in env.header.moduleNames, data in env.header.moduleData do
    if !owners.contains owner then continue
    for n in data.constNames do
      let some i := env.getModuleIdxFor? n | throwError "Missing owner {n}"
      if env.header.moduleNames[i.toNat]! == owner then throwError "Unexpected declaration {n} in {owner}"
    checked := checked + 1
    logInfo m!"EMPTY_MODULE {owner}"
  unless checked == owners.size do throwError "Missing imported entry point"
"""
for k,v in PINNED.items():
    assert digest(shutil.which(k))==v
objects = {m:artifact_info(m) for m in modules}
src=out/"ModuleOwners.lean"
src.write_text("import Lean\n"+"\n".join("import "+m for m in modules)+"\n"+body)
census=run(out/"owners.log",["lean","-DautoImplicit=false","-DwarningAsError=true",str(src)])
# The stock CLI's module argument is a prefix. Its own single-module routine
# checks exactly the final umbrella without accidentally replaying every child in parallel.
exact=out/"ExactUmbrellaKernel.lean"
exact.write_text("import LeanChecker\n#eval do\n  replayFromImports `PDELibNextR59\n  IO.println \"replayed exactly PDELibNextR59\"\n")
kernel={modules[0]:run(out/(modules[0]+".kernel.log"),["lean",str(exact)])}
kernel.update({m:run(out/(m+".kernel.log"),["leanchecker","-v",m]) for m in modules[1:]})
accepted=census["exit"]==0 and all(x["exit"]==0 for x in kernel.values())
summary=dict(accepted=accepted,counts_by_owner={m:0 for m in modules},objects=objects,
             kernel_checks=kernel,owner_log=census)
(out/"empty-modules.json").write_text(json.dumps(summary,indent=2)+"\n")
print(json.dumps(summary))
raise SystemExit(0 if accepted else 1)
