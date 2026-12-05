# PDELib R59

English · [简体中文](README.md) · [R59 changelog](docs/CHANGELOG-R59.en.md) · [R56–R59 version history](docs/Version-lineage.md)

PDELib is a Lean 4 infrastructure library for perturbation methods and nonlinear elliptic PDEs. R59 retains the 1,352 production Lean files of the public R58 edition and adds 48 R59 source modules with compilation and independent kernel records, plus an entry point for the modules whose dependencies are publicly included: 1,401 Lean files in total. The 48 modules comprise 24 mathematical implementations, six restored and verified research modules, the original umbrella, and 17 application or checking modules. The existing R58 Lean files are byte-for-byte unchanged; the documentation, build configuration, provenance and evidence are updated.

**When reusing project-owned PDELib Lean code, cite both originating papers, acknowledge their authors and identify the version as PDELib R59.**

1. Qing Guo (2026). *Existence, relative Morse index and the number of positive multi-peak solutions to subcritical Hamiltonian systems*. [arXiv:2611.14899](https://arxiv.org/abs/2611.14899)
2. Qing Guo and Yixing Pu (2026). *Concentration of positive solutions to the planar Lane–Emden system with two large exponents*. [arXiv:2612.03324](https://arxiv.org/abs/2612.03324)

[BibTeX for both papers](references.bib) · [English publication certificate](docs/PDELib-Publication-Certificate.en.pdf) · [中文发布证书 PDF](docs/PDELib-Publication-Certificate.zh-CN.pdf)

## Mathematical additions

| Research chain | R59 result and source | Scope |
| --- | --- | --- |
| Single bubbles and the Robin condition | [Physical reduced rows](PDELibNextR59/Bubble/PhysicalRobinRows.lean), [reciprocity and Robin derivatives](PDELibNextR59/Bubble/RobinReciprocity.lean), and [disks of arbitrary centre and radius](PDELibNextR59/Bubble/TranslatedDisk.lean) | The concentration point is the geometric centre of the disk. General-domain results give necessary location conditions along an admissible selected family supplied as input; they do not construct a general moving-centre branch. |
| Two-component concentration | [Synchronized concentrating branch and two solution pairs](PDELibNextR59/Coupled/DiskBranch.lean), [source masses in both equations](PDELibNextR59/Measure/CoupledMass.lean), and [transverse comparison bound](PDELibNextR59/Coupled/TransverseBarrier.lean) | The coupled exponential system on the unit disk has actual synchronized concentrating solutions. Distinct-centre branches, sublinear reactions and strongly indefinite systems require their own proofs. |
| Components for Proposition 2.8 | [Atomic power sources](research/atomic/AtomicPowerSource.lean), [disk energy flux](research/flux/DiskEnergyFlux.lean), [mass relations](PDELibNextR59/Planar/PohozaevMass.lean), and [location balance](PDELibNextR59/Planar/RobinDerivative.lean) | The December 2 increments now have compilation and kernel records. A proof of the whole paper still has to derive the common-subsequence Green limits, energy and boundary-trace inputs from the original solutions and identify the same physical masses. |
| Extensions of the three benchmarks | [Zero-trace dilation of a three-dimensional cubic weak solution](PDELibNextR59/Benchmark/CubicZeroTraceDilation.lean), [all-order expansion for a spatial potential](PDELibNextR59/Benchmark/SpatialResolvent.lean), and [a non-affine weighted interval spectrum](PDELibNextR59/Benchmark/WeightedInterval.lean) | These specific models extend the earlier benchmarks without replacing the broader exponent or reaction ranges already present in R58. Public builds of the first two still require omitted historical dependencies. |

## Use and verification

```sh
python3 tools/verify_source.py
bash scripts/verify-r59.sh
```

The public default entry is `import PDELibNextR59.Public`. It imports R58 and 26 R59 mathematical modules with complete public source dependencies, reaching 503 local modules. The original [PDELibNextR59.lean](PDELibNextR59.lean) is preserved byte-for-byte; several of its benchmark imports still depend on omitted historical sources. In the complete public tree, 141 modules are affected directly or transitively by missing dependencies, including eight from the R59 increment. See the [source inventory](inventory/sources.tsv), [R59 module status](inventory/r59-module-status.tsv), [affected modules](inventory/optional-modules.txt), [public-package check record](inventory/r59-public-check.json), and [build guide](BUILD.en.md) for the distinction between public-entry checks and historical verification.

The archived independent verification covers 48 modules, of which 45 own declarations. Its declaration census records 725 compiler-owned constants across module environments and 724 distinct names. These counts include definitions, instances, generated declarations and clients; they are neither theorem counts nor completion percentages. Declaration-level axiom checks returned only subsets of `propext`, `Classical.choice` and `Quot.sound`. [Independent review in Chinese](audit/r59/independent.zh-CN.md) · [Machine summary](audit/r59/independent-summary.json) · [Declaration records](audit/r59/all-declarations.jsonl)

The new public entry and an ordinary client compiled successfully with Lean 4.36.0-rc2, `--trust=0`, automatic implicit parameters disabled, and warnings treated as errors. This check reused objects for 502 existing project modules in the public dependency closure and the pinned upstream cache. It did not recompile historical proofs or perform a fresh rebuild of every public source. [Public-entry compilation record](audit/public-r59/public-entry-smoke.json)

## Work remaining in the original plan

The 38 infrastructure goals and three benchmarks in Section 4 of the v1.4 plan have not all passed acceptance. Open steps include a full complementary inverse uniform in scale and centre on general smooth bounded domains; a simultaneous zero of the original reduced equations using the first nonzero scale term and joint remainder bounds; and distinct-centre two-component branches with the model-specific estimates needed for sublinear or strongly indefinite structures. The full ranges of the three benchmarks and the remaining links in the Proposition 2.8 argument are recorded explicitly. [All 41 rows](docsR59/SECTION4-R59.tsv) · [Remaining work](docsR59/GAPS.tsv)

## Provenance and licensing

Within its stated scope, the root LICENSE permits copying and modification for one's own noncommercial research. Redistribution and commercial use require separate permission. Express licences on files or identifiable portions remain in force, including Apache-2.0 grants by PDELib contributors; third-party material retains its upstream terms. The owner has authorized this publication of project-owned R59 sources. Historical “private research” wording in their headers records the development phase; the current distribution scope is stated in [PUBLICATION.en.md](PUBLICATION.en.md).

The 52 HolomorphicAnosov ports and three private Navier–Stokes ports remain reference-only. Nine other historical files still await confirmation of authorship or distribution rights. This update adds none of those sources. [Project license](LICENSE) · [Third-party notices](THIRD_PARTY_NOTICES.md) · [R59 file provenance](provenance/R59/file-sources.tsv) · [References for omitted ports](inventory/upstream-references.tsv)
