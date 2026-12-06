# Building and checking PDELib R59

English · [简体中文](BUILD.md) · [Project overview](README.en.md)

Run these commands from the repository root. The first requires Python 3 and checks public Lean file hashes, source-root mappings and local imports. The second requires Git, elan and the pinned dependencies; it checks the actual Lean and Mathlib versions and builds the public default entry point.

```sh
python3 tools/verify_source.py
bash scripts/verify-r59.sh
```

The public entry module is `PDELibNextR59.Public`, and the default Lake library target is `PDELibR59Public`. It can also be built directly with `lake build +PDELibNextR59.Public:olean`. Lean is pinned to `4.36.0-rc2` and Mathlib to `1d2d28f3e26701df896ceae6d5f96e5fb8be4519`. A first installation must obtain the locked dependencies; `lake exe cache get` can fetch a matching Mathlib cache. [Toolchain](lean-toolchain) · [Dependency lock](lake-manifest.json) · [Build script](scripts/verify-r59.sh)

## Public and complete historical entry points

The public entry retains `PDELibNextR58` and imports 26 R59 mathematical modules (20 new implementations and six restored modules), whose local source closure contains 503 modules. It contains actual disk source masses, translated and rescaled disk solutions, synchronized coupled concentration, transverse estimates, the atomic-source and flux components for Proposition 2.8, and the weighted interval principal-eigenvalue family.

The complete historical umbrella `PDELibNextR59` also imports the cubic dilation and spatial-potential benchmarks. All 48 archived R59 modules now have complete local source dependencies. Eight of those previously depended on the omitted weak-derivative module. The records below cover the spatial-potential and cubic dilation benchmarks and their original clients. Across the repository 36 modules still require omitted sources. [Affected modules](inventory/optional-modules.txt) · [R59 module status](inventory/r59-module-status.tsv)

Lake registers `research/atomic` and `research/flux` as separate source roots, retaining the original module names such as `AtomicPowerSource` and `DiskEnergyFlux`. Clients and axiom checks have separate targets. Their imports need no manual rewriting. [R59 source map](audit/r59/source-map.tsv) · [Public source hashes](inventory/sources.tsv)

## Weak-derivative pilot

From the repository root, use Git, elan and Python 3. The script builds the five pilot modules with Lake and prints a JSON report. On a fresh checkout, the first command obtains the locked dependencies and their Mathlib cache.

```sh
lake exe cache get
python3 tools/audit_spatial_pilot.py
```

The coordinate bridge identifies Tau Ceti’s weak directional derivative on an open set with the coordinate integration-by-parts identity plus local integrability of the function and its derivative on that set. PDELib’s existing interface supplies those hypotheses through its stronger local-integrability requirement for the restricted measure, including at boundary points. The uniqueness proof uses the adapted upstream theorem. The existing client checks a nonzero solution on the disk for a discontinuous bounded potential. The axiom audit accepts only `propext`, `Classical.choice` and `Quot.sound`. [Coordinate bridge](PDELib/FunctionSpaces/WeakDerivative/TauCetiBridge.lean) · [Upstream source and attribution](THIRD_PARTY_NOTICES.md) · [Build and audit record](audit/spatial-pilot/verification.json)

## Three-dimensional cubic dilation

1. On a nonempty bounded open set Ω in ℝ³, the mountain-pass theorem supplies a nonzero, almost everywhere nonnegative solution of −Δu = u³ in H¹₀(Ω). For every r > 0 the rescaled solution uᵣ(x) = r⁻¹u(x/r) has weak gradient r⁻²∇u(x/r). Its Dirichlet energy and its fourth-power integral both equal r⁻¹ times their original values. The mountain-pass characterization is proved on the original domain. [CubicDilation](PDELibNextR59/Benchmark/CubicDilation.lean)
2. On any open set in ℝ³, suppose u ∈ H¹₀ and the cubic weak equation holds for smooth compactly supported tests. The critical embedding gives u ∈ L⁶ and hence u³ ∈ L². Density of the smooth tests in H¹₀ then gives the equation for every H¹₀ test. The approximation sequence comes from the definition of the zero-trace space. [CubicEnergyTests](PDELibNextR59/Benchmark/CubicEnergyTests.lean)
3. Dilating the smooth approximants also proves uᵣ ∈ H¹₀(rΩ). The two original clients specialize to the unit ball and r = 2. The first checks the compact-test equation and that the gradient energy equals half the original fourth-power integral. The second checks zero trace, the equation against every energy test, and that the positive fourth-power integral itself is halved. [CubicZeroTraceDilation](PDELibNextR59/Benchmark/CubicZeroTraceDilation.lean) · [Doubled-ball client](reviewR59/Benchmark/CubicDilation.lean) · [Zero-trace client](reviewR59/Benchmark/CubicZeroTraceDilation.lean)

The public build covered 50 local modules. It compiled 20 from source with the pinned R59 toolchain, including all five targets. For the other 30, the source and compiled-object SHA-256 hashes matched the earlier spatial-potential build. The audit checked 36, 2 and 11 kernel declarations in the three benchmark modules, respectively, and one in each client. All 51 declaration names and transitive axiom sets matched the archived record. The only axioms found were `propext`, `Classical.choice` and `Quot.sound`. [Verification record](audit/cubic-dilation/verification.json)

With the pinned dependencies installed, run the cubic benchmark suite from the repository root.

```sh
python3 tools/audit_spatial_pilot.py --suite cubic
```

## Inspect an actual PDE statement

After the public entry builds, use a temporary Lean file:

```lean
import PDELibNextR59.Public

#check PDELibNextR59.Coupled.DiskBranch.exists_concentrating_pair
#print axioms PDELibNextR59.Coupled.DiskBranch.exists_concentrating_pair
#check PDELibNextR59.TranslatedDisk.measure_limit
```

The pair in `exists_concentrating_pair` is synchronized and concentrates at the same centre in the exponential system. The concentration point in `measure_limit` is the geometric centre of the selected disk. The quantifiers and hypotheses in the declarations determine their applicability.

## Scope of the verification records

The private R59 archive has strict compilation recognition and kernel-replay records for 48 source modules, 45 of which own declarations. Its module-by-module census contains 725 compiler-owned constants and 724 distinct names, with axioms restricted to subsets of `propext`, `Classical.choice` and `Quot.sound`. These are counts of definitions, instances, generated declarations and clients as well as theorems. Independent review includes rejection tests for an invented axiom and a `sorry`, and named mathematical clients. [Independent review in Chinese](audit/r59/independent.zh-CN.md) · [Declaration results](audit/r59/all-declarations.jsonl) · [Kernel logs](audit/r59/kernel/) · [Verification summary](audit/r59/independent-summary.json)

The public entry and an ordinary client compiled successfully with Lean 4.36.0-rc2 and `--trust=0 -DautoImplicit=false -DwarningAsError=true`. The isolated check restored objects only for the 502 existing project modules in the 503-module public source closure and used the pinned upstream cache. Lake's source queries for the 48 archived modules and the new public entry matched the source map. The client's axiom query for `RobinReciprocity.actual_rows_tendsto` returned only the three standard axioms. [Compilation receipt](audit/public-r59/public-entry-smoke.json)

This check did not recompile historical proofs or perform an uncached rebuild of all public sources. Historical archive records also include dependencies omitted from the public distribution; they do not establish that every public target builds by default. Consult the [machine record](inventory/r59-public-check.json) for the checks actually performed. Mathematical work still required is listed in [GAPS.tsv](docsR59/GAPS.tsv).
