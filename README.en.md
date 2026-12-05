# PDELib

English · [简体中文](README.md) · [R56 → R58 version history](docs/Version-lineage.md)

PDELib is a Lean 4 library for perturbation methods and nonlinear elliptic PDEs. It brings together the earlier PDELib modules on function spaces, weak solutions, elliptic estimates and operators with the PDELibNext work on linearization, nonlinear corrections, finite-dimensional reduction and specific PDE models. This public source edition uses R58, the latest cumulative version with a compiler and independent review record. Its 1,352 production Lean files comprise implementations and library entry points, including project-owned modules and upstream adaptations cleared for redistribution.

**When reusing project-owned PDELib Lean code, please cite both papers below, acknowledge their authors and identify the version as PDELib R58.** These papers motivated the research problems and the design of the library.

1. Qing Guo (2026). *Existence, relative Morse index and the number of positive multi-peak solutions to subcritical Hamiltonian systems*. [arXiv:2611.14899](https://arxiv.org/abs/2611.14899)
2. Qing Guo and Yixing Pu (2026). *Concentration of positive solutions to the planar Lane–Emden system with two large exponents*. [arXiv:2612.03324](https://arxiv.org/abs/2612.03324)

[BibTeX for both papers](references.bib) · [Project-wide publication certificate (English PDF)](docs/PDELib-Publication-Certificate.en.pdf) · [全库公开证书（中文版 PDF）](docs/PDELib-Publication-Certificate.zh-CN.pdf)

## Mathematical entry point

The default entry point treats the scalar Gelfand problem on the two-dimensional unit disk, with the bubble center fixed at the origin. Along the selected parameter branch, all three reduced multipliers vanish. The positive solutions satisfy the original equation $-\Delta U=\ell\exp(U)$ with zero Dirichlet boundary data and blow up at the origin. [R58 entry point](PDELibNextR58.lean) · [Projected bubble](PDELibNextR58/Bubble/DiskProjection.lean) · [Solution of the original equation](PDELibNextR58/Bubble/DiskState.lean) · [Concentration estimates](PDELibNextR58/Bubble/DiskConcentration.lean) · [Selected branch](PDELibNextR58/Bubble/DiskSelected.lean)

From the repository root, use Python to check the public source files, then use the pinned Lean toolchain to build the default entry point.

```sh
python3 tools/verify_source.py
bash scripts/verify-r58.sh
```

All 468 local modules required by the default target are present, with the proofs and imports of the R58 archive. That archive has independent compilation, kernel and declaration-level axiom records. For this edition the source files and imports have been checked. A clean build of the public configuration remains unverified. Another 133 historical modules have direct or transitive imports of omitted files. [Build and verification](BUILD.en.md) · [Affected modules](inventory/optional-modules.txt)

## Original plan and subsequent work

Section 4 of the v1.4 plan lists 38 infrastructure goals and three end-to-end benchmarks. The benchmarks concern a subcritical Emden–Fowler weak solution, small-parameter solutions and expansions, and analytic dependence of the principal eigenvalue on the domain and coefficients. The full plan remains open. Outstanding results include a uniform inverse on the full complement for a moving center on a general smooth bounded domain, closure of the reduced equations derived from the original PDE, and concentrating branches for two-component systems. Two subsequent increments dated 2 December 2026 address atomic limits of power sources and disk flux for Proposition 2.8. They have source-level and mathematical reviews and remain separate research drafts pending Lean compilation and kernel checks.

## Provenance and licensing

Within its stated scope, the root LICENSE permits copying and modification for one’s own noncommercial research. Redistribution and commercial use require separate permission. Express licenses on individual files or identifiable portions remain in force, including Apache-2.0 grants by PDELib contributors. Third-party code and adaptations retain their upstream terms. This edition lists upstream references for 52 HolomorphicAnosov ports and three private Navier–Stokes ports. Nine other historical files await confirmation of authorship or distribution rights. [Project license](LICENSE) · [Third-party notices](THIRD_PARTY_NOTICES.md) · [Publication scope](PUBLICATION.en.md) · [File-level provenance](inventory/sources.tsv) · [References for omitted ports](inventory/upstream-references.tsv)
