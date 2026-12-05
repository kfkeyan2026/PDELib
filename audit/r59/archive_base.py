"""Check every frozen R59 object with exactly the privately archived R58 object background."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from hashlib import sha256,file_digest
from zipfile import ZipFile
import csv,json,os,subprocess,time,shutil

audit=Path(__file__).resolve().parent
w=audit.parent
official=w/"release-work/from-final-archives"
out=audit/"ArchiveBase-acceptance"
out.mkdir(exist_ok=False)
new=w/"release-work/sealed-r59"
base=official/".lake/build/lib/lean"
official_zip=w/"deliverables/PDELibNext-R58-verified-build-cache.zip"
new_zip=w/"deliverables/PDELibNext-R59-increment-and-products.zip"
pinned=w/"tooling/lean/bin"
prefix=".lake/build/lib/lean/"
def sha(p):
    with p.open("rb") as f:
        return file_digest(f,"sha256").hexdigest()
def archive_check(zip_path,root):
    readings={}
    with ZipFile(zip_path) as z:
        for entry in z.infolist():
            if entry.is_dir() or not entry.filename.startswith(prefix):
                continue
            rel=entry.filename.removeprefix(prefix)
            h=sha256(z.read(entry)).hexdigest()
            assert sha(root/rel)==h, str(root/rel)
            readings[rel]=h
    return readings
archive_inputs={p.name:sha(p) for p in [official_zip,new_zip]}
historical=archive_check(official_zip,base)
increment=archive_check(new_zip,new)
assert len(historical)==4498 and len(increment)==68 and not (set(historical)&set(increment))
source_map=official/"audit/r59/source-map.tsv"
assert sha(source_map)==sha(w/"integration/source-map.tsv")
rows=list(csv.DictReader(source_map.open(),delimiter="\t"))
release_summary=json.loads((audit/"independent-summary.json").read_text())
assert sha(source_map)==release_summary["source_map_sha256"] and len(rows)==48
assert all(sha(official/r["package_path"])==r["sha256"] for r in rows)
env=dict(os.environ,PATH=str(pinned)+os.pathsep+os.environ["PATH"])
lake=subprocess.check_output([str(pinned/"lake"),"env","printenv","LEAN_PATH"],cwd=official,env=env,text=True).strip()
deps=[]
for component in lake.split(os.pathsep):
    folder=(official/component).resolve()
    if folder.is_relative_to((official/".lake/packages").resolve()):
        deps.append(str(folder))
assert len(deps)>=8, deps
env["LEAN_PATH"]=os.pathsep.join(map(str,[new,base,*deps]))
assert all("/lean-project/.lake/build/" not in s for s in env["LEAN_PATH"].split(os.pathsep))
tool_hashes={t:sha(pinned/t) for t in ("lean","leanchecker")}
assert tool_hashes==json.loads((audit/"WeightedInterval/results.json").read_text())["tool_sha256"]
assert all(r["module"].replace(".","/")+".olean" in increment for r in rows)
targets={r["module"]:r["role"] for r in rows}
exact=out/"ExactUmbrella.lean"
exact.write_text("import LeanChecker\n#eval do\n  replayFromImports `PDELibNextR59\n  IO.println \"replayed exactly PDELibNextR59\"\n")
def check(m):
    path=out/(m+".kernel.log")
    args=([str(pinned/"lean"),"-j1",str(exact)] if m=="PDELibNextR59" else [str(pinned/"leanchecker"),"-v",m])
    started=time.monotonic()
    with path.open("w") as f:
        rc=subprocess.run(args,cwd=official,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
    literal="replayed exactly PDELibNextR59" if m=="PDELibNextR59" else "replaying "+m
    ok=rc==0 and literal in path.read_text().splitlines()
    print(m,rc,ok,flush=True)
    obj=m.replace(".","/")+".olean"
    return m,dict(exit=rc,replay_confirmed=ok,role=targets[m],object_sha256=increment[obj],
                  elapsed_seconds=round(time.monotonic()-started,2),log=path.name,log_sha256=sha(path))
print("baseline verified",len(historical),"increment",len(increment),"modules",len(targets),flush=True)
# Each simple target name is a leaf. Only the umbrella uses the exact single-module API.
with ThreadPoolExecutor(max_workers=3) as pool:
    checks=dict(pool.map(check,[m for m in targets if m!="PDELibNextR59"]))
m,answer=check("PDELibNextR59")
checks[m]=answer
assert all(sha(base/r)==h for r,h in historical.items())
assert all(sha(new/r)==h for r,h in increment.items())
ok=len(checks)==48 and all(x["replay_confirmed"] for x in checks.values())
report=dict(accepted=ok,source_map_sha256=sha(source_map),check="per-module native kernel replay from imports",kernel_binary_sha256=tool_hashes,
            archive_sha256=archive_inputs,official_R58_files_authenticated_before_and_after=len(historical),R59_increment_files_authenticated_before_and_after=len(increment),
            source_modules=48,modules_passed=sum(x["replay_confirmed"] for x in checks.values()),working_directory=str(official),
            lean_search_paths=env["LEAN_PATH"].split(os.pathsep),external_dependencies="Pinned package caches only; development project's own object directory excluded.",
            archive_objects_overlap=0,modules=dict(sorted(checks.items())))
(audit/"ArchiveBase-acceptance.json").write_text(json.dumps(report,indent=2)+"\n")
print("archive check",ok,report["modules_passed"],flush=True)
raise SystemExit(0 if ok else 1)
