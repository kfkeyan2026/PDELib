# PDELib Publication Certificate

[中文](PDELib-Publication-Certificate.zh-CN.md) · [English PDF](PDELib-Publication-Certificate.en.pdf) · [中文 PDF](PDELib-Publication-Certificate.zh-CN.pdf)

**Cumulative R59 source for GitHub · Research-use terms and acknowledgements**

Prepared on 5 December 2026.

## Project and permitted use

PDELib provides Lean infrastructure for perturbation methods and nonlinear elliptic analysis. This R59 public edition retains the 1,352 production Lean files from the previous public edition and adds 48 verified incremental sources plus one public import wrapper, for 1,401 Lean files in total. The original increment comprises 24 production modules, six restored research modules, one full umbrella, 14 clients, one independent client and two axiom-check entries. All 48 original sources are byte-identical to those checked in the private archive. The accompanying audit records and coverage tables state the mathematical boundaries.

The repository’s root `LICENSE` permits use, copying and modification of covered project code for noncommercial research. Redistribution, including modified copies, and commercial use require separate permission. An express licence on a file or identifiable portion continues to govern that code, including PDELib-authored contributions with Apache-2.0 headers. Third-party material retains its own licences and notices.

## Citation and acknowledgement

**Anyone reusing code under PDELib’s research licence must cite both papers, acknowledge their authors, and identify PDELib and the version used in the resulting paper, documentation or repository.** We request the same scholarly credit for code under separate licences. The project’s mathematical questions and proof tools trace back to these papers.

1. Qing Guo (2026). *Existence, relative Morse index and the number of positive multi-peak solutions to subcritical Hamiltonian systems*. [arXiv:2611.14899](https://arxiv.org/abs/2611.14899).

2. Qing Guo and Yixing Pu (2026). *Concentration of positive solutions to the planar Lane–Emden system with two large exponents*. [arXiv:2612.03324](https://arxiv.org/abs/2612.03324).

## What the verification covers

All 48 mapped modules in the original R59 increment have successful native kernel replay records; 45 contain new declarations. Declaration-level inspection records 725 compiler-owned constants with only subsets of propext, Classical.choice and Quot.sound. This count includes definitions, instances, generated constants and clients, and is not a theorem count. Restoration of the final private delivery passed with exit code zero, reusing 48 verified modules; 68 native objects match the independent replay. This was not a cache-free recompilation of all sources.

The pins remain Lean 4.36.0-rc2 and mathlib4 commit 1d2d28f3e26701df896ceae6d5f96e5fb8be4519. The public default entry is PDELibNextR59.Public, with a 503-module local import closure, including the entry itself, fully present as source. Its public-entry check is recorded separately. The full PDELibNextR59 entry is preserved unchanged, but the cubic-dilation and spatial-potential modules indirectly require the withheld WeakDerivative.Basic source. In total, 141 historical or incremental modules are affected by omitted dependencies. Historical verification is not a fresh-build certificate for every public module.

The increment proves mass and atomic limits for actual disk sources, centred concentration on disks of arbitrary centre and positive radius, necessary Robin conditions from actual reduced rows, synchronized concentric concentrating branches of a bidirectionally coupled exponential system, and conditional power-source and disk Pohozaev/translation-flux results. The three benchmark increments concern dilation and energy tests for a three-dimensional cubic weak solution, all-order expansions for a spatial linear potential, and joint analyticity of a one-dimensional non-affine weighted principal-eigenvalue family. The earlier R58 results remain available.

The 38 infrastructure goals and three end-to-end benchmarks of the original plan are not fully accepted. Still open are a complete uniform complement inverse for a moving bubble centre in a fixed general smooth bounded domain, the next nonzero scale-row term and simultaneous reduction, and nonsynchronized distinct-centre, sublinear or strongly indefinite concentrating branches. The restored Proposition 2.8 modules now have compilation and kernel records, but deriving their common Green limits and boundary control from the original PDE sequence remains unfinished.

## Upstream code and acknowledgements

**Lean, Lake and mathlib4.** We thank the Lean and Lake teams for the kernel and build tools and the [mathlib4](https://github.com/leanprover-community/mathlib4) contributors for analysis, measure and integration, topology and operator theory. The mathlib4 adaptations retain Apache-2.0.

**OpenAI/math and DeGiorgi.** We thank the [OpenAI/math](https://github.com/openai/math) contributors for material on weak elliptic solutions, zero-boundary Sobolev spaces, Green functions, and Poisson and Newton potentials. We thank Scott Armstrong, Julia Kempe and the [DeGiorgi](https://github.com/scottnarmstrong/DeGiorgi) contributors for Sobolev representatives and inequalities and for divergence-form regularity. The selected adaptations carry the upstream Apache-2.0 terms.

**DifferentialGeometry.** We thank [DifferentialGeometry](https://github.com/qinz1yang/differential-geometry) authors Yuan Liao, Ziyang Qin, Jui-Hui Chung, Ayush Khaitan, Zhengyang Zhang, Hongzhou Lin, Zijian Zhang, Ligeng Zhu, Peng Lu and Bennett Chow, and all contributors. Their work supports Sobolev compactness, regularity, viscosity solutions and Brouwer-related arguments.

**Sources credited by DifferentialGeometry.** We acknowledge Ayush Khaitan and the [Poincare](https://github.com/canonical-topology/Poincare) contributors, the authors of [HopfProblem](https://github.com/plby/HopfProblem), contributors to [classification-of-surfaces](https://github.com/mccorvie/classification-of-surfaces) including Steven Sivek and Kai Lam, Joseph Tooby-Smith and the [TauCeti](https://github.com/TauCetiProject/TauCeti) contributors, and Álvaro Begué for [schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean).

**Private adaptations, cited as sources.** The historical archive contains 52 direct adaptations of [HolomorphicAnosov](https://github.com/frenzymath/HolomorphicAnosov/tree/65f2b33a7309de661a8500e4642e5609a537a8ff), on Euclidean distributions and local regularity. We thank the SHEAF team and Jiesong Zhang, whose mathematical work the project credits. Three further files on interval representatives, weak solutions and zero gradients were adapted from [navier-stokes](https://github.com/tristanbuckmaster/navier-stokes). We thank Levent Alpöge, Tristan Buckmaster and their contributors. These 55 files are excluded from public distribution. A public citation to them grants no right to redistribute their source.

**Earlier work and engineering references.** We thank the PDELib, LE1010, Planar1011 and MultiPeak authors and maintainers. Earlier provenance records credit Taylor-remainder material from [fluid_lean](https://github.com/tristanbuckmaster/fluid_lean) subprojects ChainPlanar and Cm24, their authors, and Anthropic, PBC as named in the notices. We also acknowledge contributors to Carleson and NavierStokesAndEuler, and the [YM](https://github.com/yang-mills-group/YM) and [CFSG](https://github.com/AxiomMath/CFSG) projects for verification practices.

For third-party code, the applicable original LICENSE, copyright and attribution notices, relevant NOTICE files and records of modifications must be preserved as required by the upstream terms.

The R59 implementations and clients acknowledge the PDELib research team, OpenAI Codex and the Lean/mathlib community. File-level source hashes and dependencies are recorded in provenance/R59/file-sources.tsv. Historical private-use headers in project-owned files are preserved for hash continuity; the project owner has authorized this public edition. The root LICENSE and existing file-level licences retain their scope.
