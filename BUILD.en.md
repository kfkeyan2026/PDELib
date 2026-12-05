# Building and checking PDELib production sources

English · [简体中文](BUILD.md) · [Project overview](README.en.md)

Run these commands from the repository root. The first requires Python 3. It checks the production Lean files against their public SHA-256 manifest and follows the local imports of the R58 entry point. The second requires Git and elan. It checks the Lean version and the checked-out Mathlib revision, then builds the default target. [Public source manifest](inventory/sources.tsv) · [Build script](scripts/verify-r58.sh)

```sh
python3 tools/verify_source.py
bash scripts/verify-r58.sh
```

The default target is built with `lake build +PDELibNextR58:olean`. The project pins Lean `4.36.0-rc2` and Mathlib commit `1d2d28f3e26701df896ceae6d5f96e5fb8be4519`. A first build needs access to these dependencies. Lake can reuse a matching local cache. [Toolchain](lean-toolchain) · [Dependency lockfile](lake-manifest.json)

## Inspect a PDE theorem

After the default target builds, enter the following in a temporary Lean file in VS Code. The first query shows the full statement for the selected disk branch. The second reports the axioms used by the theorem that this branch solves the original weak equation.

```lean
import PDELibNextR58

#check PDELibNextR58.DiskSelected.exists_same_family_disk_branch
#print axioms PDELibNextR58.DiskSelected.branchField_weak
```

All 468 local modules of the default entry point are present. The historical archive records compilation and kernel checks for its four new mathematical modules and entry point. Axiom checks on 88 implementation declarations and 19 independent client roots returned subsets of `propext`, `Classical.choice` and `Quot.sound`. This edition has undergone source, comment and import checks. A clean build of the public configuration remains unverified. A further 133 historical modules have direct or transitive imports of omitted files. [Affected historical modules](inventory/optional-modules.txt) · [Upstream references](inventory/upstream-references.tsv) · [English publication certificate](docs/PDELib-Publication-Certificate.en.pdf)
