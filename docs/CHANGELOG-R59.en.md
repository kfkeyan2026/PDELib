# R59 changelog

5 December 2026 · [简体中文](CHANGELOG-R59.zh-CN.md) · [Overview](../README.en.md)

R59 retains all 1,352 public R58 Lean files without changing their bytes. It adds 48 independently verified source modules and a new public import entry. Bilingual documentation, publication certificates, provenance and dependency inventories are updated. The original 38 infrastructure goals and three benchmarks remain only partially accepted.

## Mathematical additions

| Area | Added result | Remaining scope |
| --- | --- | --- |
| Disk source masses | Exact mass on subdisks and a weak measure limit for the actual source; the PDE and concentration properties on disks of any centre and positive radius. | The bubble remains at the disk's geometric centre; it is not freely moved within a fixed general domain. |
| Physical reduced rows | Given an admissible selected family and Green reciprocity, the normalized physical rows tend to the Robin gradient. On the unit disk the actual regular part is identified and noncentral limits of zero-multiplier paths are excluded. | A uniform inverse on the full complement for general domains; the first nonzero scale coefficient and joint Jacobian/remainder control; construction of simultaneous zeros from the necessary condition. |
| Two-component systems | Synchronized concentration for a bidirectionally coupled exponential system on the unit disk; two distinct synchronized pairs for each load 0 < λ < 2; mass limits for the sources in both equations. | Distinct-centre nonsynchronized branches; the corresponding construction for sublinear or strongly indefinite models. |
| Transverse control | A difference bound derived directly from the two equations on bounded planar domains, for monotone reactions and the specified coupling conditions, independent of peak height; a square-root comparison example. | The estimate applies to existing classical solutions. It gives neither surjectivity of the full coupled linear operator nor a sublinear concentrating branch. |
| Proposition 2.8 | Repaired atomic power-source and disk-dilation flux modules with compilation and kernel replay; translation flux, Cartesian-to-polar trace implications, Robin diagonal derivatives and a finite-pole formula. | The common-subsequence, off-peak Green, energy and boundary-trace inputs must still be derived from the paper's actual solution sequence, with poles and masses identified. |
| Benchmark 1 | Dilation of a nonzero three-dimensional cubic Emden–Fowler weak solution, as a genuine H¹₀ element tested against every H¹₀ function; matching scaling laws for the two energy terms. | Dilation for general exponents and transport of the exact mountain-pass minimax value. The broader earlier existence results remain available. |
| Benchmark 2 | An all-order Dirichlet expansion for a bounded spatial linear potential, with geometric energy remainder and a nonzero PDE example. | All-order statements for arbitrary nonlinear reactions require suitable smoothness and remainder estimates. |
| Benchmark 3 | The physical divergence equation, least eigenvalue, simplicity and joint analytic dependence in a non-affine weighted interval family. | General multidimensional deformations and independent coefficient classes require a common space, an analytic operator family and persistence of the spectral gap. |

Use each result with its Lean hypotheses. Narrower assumptions in a new model do not replace broader results already established in the earlier library. [All 41 rows](../docsR59/SECTION4-R59.tsv) · [Remaining work](../docsR59/GAPS.tsv)

## Verification and provenance

Of the 48 archived modules, 45 own declarations; all 48 have successful kernel-check records. The census records 725 compiler-owned constants and 724 distinct names: 482 in new mathematical implementations, 125 in restored increments and prerequisites, 114 in applications, and four in the independently designed client. Generated declarations are included, so this is not a count of “725 theorems.” Axiom traversal accepts only subsets of the three standard axioms. Rejection controls for an invented axiom and a `sorry` are retained. [Independent review in Chinese](../audit/r59/independent.zh-CN.md) · [Declaration census](../audit/r59/all-declarations.jsonl)

R59 source files retain their author notices, import attribution and hashes. Project-owned code is published under the previously confirmed noncommercial research terms, with citation and acknowledgement required and redistribution subject to separate permission. Express file licences and upstream licences remain unchanged. Both originating papers and all earlier upstream acknowledgements are retained. No private HolomorphicAnosov or Navier–Stokes ports are published.

The public default entry is `PDELibNextR59.Public`, with all 503 local source dependencies included. The new entry and an ordinary client compiled at trust level zero with warnings treated as errors, reusing objects for 502 existing project modules and the pinned upstream cache rather than recompiling historical proofs. The complete historical entry still includes benchmarks affected by omitted dependencies. See the [build guide](../BUILD.en.md), [public-entry compilation record](../audit/public-r59/public-entry-smoke.json), and [affected-module list](../inventory/optional-modules.txt) for the scope of the public distribution and checks.
