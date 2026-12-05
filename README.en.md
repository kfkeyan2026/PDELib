# PDELib R58

English · [简体中文](README.md)

PDELib is a Lean 4 library for perturbation methods and nonlinear elliptic PDEs. The R58 benchmark constructs a positive solution branch for the scalar Gelfand equation on the two-dimensional unit disk. The center is fixed at the origin, the Dirichlet boundary value is zero, and all three multipliers in the reduced equations vanish.

### Source and verification

The [R58 entry point](PDELibNextR58.lean) imports four proof files covering the [projected bubble](PDELibNextR58/Bubble/DiskProjection.lean), the [solution of the original PDE](PDELibNextR58/Bubble/DiskState.lean), [concentration estimates](PDELibNextR58/Bubble/DiskConcentration.lean), and the [selected branch](PDELibNextR58/Bubble/DiskSelected.lean). The certificate records the checks performed on the archived R58 project. A standalone build of these files requires earlier PDELib modules and the matching Lake configuration. A moving-center branch on a general smooth bounded domain and concentrating branches for two-component systems remain unverified.

### Citation and acknowledgements

**If you reuse PDELib Lean code, please cite both papers, acknowledge their authors and identify the version as PDELib R58.** These papers motivated the mathematical problems and proof infrastructure of the library.

1. Qing Guo (2026). *Existence, relative Morse index and the number of positive multi-peak solutions to subcritical Hamiltonian systems*. [arXiv:2611.14899](https://arxiv.org/abs/2611.14899)
2. Qing Guo and Yixing Pu (2026). *Concentration of positive solutions to the planar Lane–Emden system with two large exponents*. [arXiv:2612.03324](https://arxiv.org/abs/2612.03324)

[English certificate (PDF)](docs/PDELib-R58-Certificate.en.pdf) · [Certificate and upstream credits](docs/PDELib-R58-Certificate.en.md) · [Publication scope](PUBLICATION.en.md) · [BibTeX for both papers](references.bib)
