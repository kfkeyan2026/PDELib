# PDELib Publication Certificate

[中文](PDELib-Publication-Certificate.zh-CN.md) · [English PDF](PDELib-Publication-Certificate.en.pdf) · [中文 PDF](PDELib-Publication-Certificate.zh-CN.pdf)

**R58 production source for GitHub · Research-use terms and acknowledgements**

Prepared on 5 December 2026.

## Project and permitted use

PDELib provides Lean infrastructure for perturbation methods and nonlinear elliptic analysis. The GitHub edition selects 1,352 production Lean files from PDELib, PDELibBubble, PDELibViscosity and PDELibNext through R58. Its source inventory identifies each file and records its SHA-256 digest. Historical review files and research drafts are outside this edition.

The repository’s root `LICENSE` permits use, copying and modification of covered project code for noncommercial research. Redistribution, including modified copies, and commercial use require separate permission. An express licence on a file or identifiable portion continues to govern that code, including PDELib-authored contributions with Apache-2.0 headers. Third-party material retains its own licences and notices.

## Citation and acknowledgement

**Anyone reusing code under PDELib’s research licence must cite both papers, acknowledge their authors, and identify PDELib and the version used in the resulting paper, documentation or repository.** We request the same scholarly credit for code under separate licences. The project’s mathematical questions and proof tools trace back to these papers.

1. Qing Guo (2026). *Existence, relative Morse index and the number of positive multi-peak solutions to subcritical Hamiltonian systems*. [arXiv:2611.14899](https://arxiv.org/abs/2611.14899).

2. Qing Guo and Yixing Pu (2026). *Concentration of positive solutions to the planar Lane–Emden system with two large exponents*. [arXiv:2612.03324](https://arxiv.org/abs/2612.03324).

## What the verification covers

The GitHub edition includes all 468 local modules required by the default R58 entry point. A static comparison with the historical archive found the same declarations and proofs. The archived Lean 4.36.0-rc2 checks at mathlib4 revision `1d2d28f3e267` cover four new mathematical modules and their entry point. Independent reviewers traced axioms for 88 declarations and 19 client roots. The result gives a positive, centred, zero-Dirichlet branch for the scalar Gelfand equation −ΔU = ℓ exp(U) on the unit disk. All three reduced multipliers vanish.

Readers can check the file hashes and local imports against the source inventory, then run the pinned Lean build. A fresh build of this GitHub selection remains unverified. Outside the default target, 133 historical modules depend directly or indirectly on omitted sources. The 38 planned infrastructure goals and three benchmarks still await full verification, including a moving-centre single bubble on general smooth bounded domains and concentrating branches for two-component systems.

## Upstream code and acknowledgements

**Lean, Lake and mathlib4.** We thank the Lean and Lake teams for the kernel and build tools and the [mathlib4](https://github.com/leanprover-community/mathlib4) contributors for analysis, measure and integration, topology and operator theory. The mathlib4 adaptations retain Apache-2.0.

**OpenAI/math and DeGiorgi.** We thank the [OpenAI/math](https://github.com/openai/math) contributors for material on weak elliptic solutions, zero-boundary Sobolev spaces, Green functions, and Poisson and Newton potentials. We thank Scott Armstrong, Julia Kempe and the [DeGiorgi](https://github.com/scottnarmstrong/DeGiorgi) contributors for Sobolev representatives and inequalities and for divergence-form regularity. The selected adaptations carry the upstream Apache-2.0 terms.

**DifferentialGeometry.** We thank [DifferentialGeometry](https://github.com/qinz1yang/differential-geometry) authors Yuan Liao, Ziyang Qin, Jui-Hui Chung, Ayush Khaitan, Zhengyang Zhang, Hongzhou Lin, Zijian Zhang, Ligeng Zhu, Peng Lu and Bennett Chow, and all contributors. Their work supports Sobolev compactness, regularity, viscosity solutions and Brouwer-related arguments.

**Sources credited by DifferentialGeometry.** We acknowledge Ayush Khaitan and the [Poincare](https://github.com/canonical-topology/Poincare) contributors, the authors of [HopfProblem](https://github.com/plby/HopfProblem), contributors to [classification-of-surfaces](https://github.com/mccorvie/classification-of-surfaces) including Steven Sivek and Kai Lam, Joseph Tooby-Smith and the [TauCeti](https://github.com/TauCetiProject/TauCeti) contributors, and Álvaro Begué for [schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean).

**Private adaptations, cited as sources.** The historical archive contains 52 direct adaptations of [HolomorphicAnosov](https://github.com/frenzymath/HolomorphicAnosov/tree/65f2b33a7309de661a8500e4642e5609a537a8ff), on Euclidean distributions and local regularity. We thank the SHEAF team and Jiesong Zhang, whose mathematical work the project credits. Three further files on interval representatives, weak solutions and zero gradients were adapted from [navier-stokes](https://github.com/tristanbuckmaster/navier-stokes). We thank Levent Alpöge, Tristan Buckmaster and their contributors. These 55 files are excluded from public distribution. A public citation to them grants no right to redistribute their source.

**Earlier work and engineering references.** We thank the PDELib, LE1010, Planar1011 and MultiPeak authors and maintainers. Earlier provenance records credit Taylor-remainder material from [fluid_lean](https://github.com/tristanbuckmaster/fluid_lean) subprojects ChainPlanar and Cm24, their authors, and Anthropic, PBC as named in the notices. We also acknowledge contributors to Carleson and NavierStokesAndEuler, and the [YM](https://github.com/yang-mills-group/YM) and [CFSG](https://github.com/AxiomMath/CFSG) projects for verification practices.

For third-party code, the applicable original LICENSE, copyright and attribution notices, relevant NOTICE files and records of modifications must be preserved as required by the upstream terms.
