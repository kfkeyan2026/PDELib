# PDELib R58 Release Certificate

[中文版](PDELib-R58-Certificate.zh-CN.md) · [中文 PDF](PDELib-R58-Certificate.pdf) · [English PDF](PDELib-R58-Certificate.en.pdf)

**Research origins, required citations and acknowledgements**

Prepared on 5 December 2026. The public release covers the project's own source code, this certificate and the citation guidance.

PDELib is a Lean infrastructure library for perturbation methods and nonlinear elliptic analysis. The project traces both its mathematical questions and the design of its proof tools to the following papers.

## Required citations

**Anyone reusing PDELib Lean code must cite both papers, acknowledge their authors and identify PDELib R58 in the resulting paper, software documentation or repository citation guidance.**

1. Qing Guo (2026). *Existence, relative Morse index and the number of positive multi-peak solutions to subcritical Hamiltonian systems*. [arXiv:2611.14899](https://arxiv.org/abs/2611.14899).

2. Qing Guo and Yixing Pu (2026). *Concentration of positive solutions to the planar Lane–Emden system with two large exponents*. [arXiv:2612.03324](https://arxiv.org/abs/2612.03324).

## Source distribution and verification

Upstream code distributed with the project must retain the original attributions, licences and applicable NOTICE files. The public edition cites the privately adapted HolomorphicAnosov and navier-stokes files and omits their source. The public source inventory identifies the affected modules and dependencies.

The historical private R58 build verified a scalar Gelfand branch on the two-dimensional unit disk, with the bubble centred at the origin and zero Dirichlet boundary data. The selected branch satisfies the original equation −ΔU = ℓ exp(U), and all three reduced multipliers vanish simultaneously. Verification of the moving-centre reduction on general smooth bounded domains and of a two-component concentrating branch remains open. The public edition's own build records determine its verification status.

The historical verification used Lean 4.36.0-rc2 and mathlib4 commit `1d2d28f3e267`. The SHA-256 below identifies the historical private source archive `PDELibNext-R58-source.zip`.

`8dd888404d642c02bc20b6bd9a30802f9f115201c3064871eccbd6052b8081e5`

## Third-party sources and acknowledgements

**Lean, Lake and mathlib4.** We thank the Lean and Lake teams for the kernel and build tools, and the [mathlib4](https://github.com/leanprover-community/mathlib4) contributors for analysis, measure and integration, topology and operator theory. The four supplementary mathlib4 modules inherited by R58 retain their Apache-2.0 licence.

**OpenAI/math.** We thank the [OpenAI/math](https://github.com/openai/math) authors and contributors. Earlier versions adapted proofs concerning weak elliptic solutions, Sobolev spaces with zero boundary values, Green functions, and estimates for Poisson and Newton potentials. The recorded revision is `4eaee875`, licensed under Apache-2.0.

**DifferentialGeometry.** We thank [DifferentialGeometry](https://github.com/qinz1yang/differential-geometry) authors Yuan Liao, Ziyang Qin, Jui-Hui Chung, Ayush Khaitan, Zhengyang Zhang, Hongzhou Lin, Zijian Zhang, Ligeng Zhu, Peng Lu and Bennett Chow, and the project's contributors. Adaptations cover Sobolev compactness, regularity, viscosity solutions and results concerning Brouwer's theorem. The Apache-2.0 licence and NOTICE are retained.

**Upstream sources of DifferentialGeometry.** Its provenance records credit Ayush Khaitan and the [Poincare](https://github.com/canonical-topology/Poincare) contributors, the authors of [HopfProblem](https://github.com/plby/HopfProblem), the [classification-of-surfaces](https://github.com/mccorvie/classification-of-surfaces) contributors including Steven Sivek and Kai Lam, and Joseph Tooby-Smith and the [TauCeti](https://github.com/TauCetiProject/TauCeti) contributors. The original NOTICE also credits Álvaro Begué for [schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean).

**DeGiorgi.** We thank Scott Armstrong, Julia Kempe and the [DeGiorgi](https://github.com/scottnarmstrong/DeGiorgi) contributors. The inherited material includes Sobolev representatives, Sobolev inequalities and regularity proofs for weak solutions of divergence-form equations. The upstream records specify Apache-2.0.

**HolomorphicAnosov.** We thank the [HolomorphicAnosov](https://github.com/frenzymath/HolomorphicAnosov/tree/65f2b33a7309de661a8500e4642e5609a537a8ff) and SHEAF teams, and Jiesong Zhang, whose mathematical work the project README credits. The private R58 archive contains adaptations for distributions on Euclidean space and local regularity. The pinned revision `65f2b33a` has no repository-wide licence.

**Navier–Stokes and fluid_lean.** We thank Levent Alpöge, Tristan Buckmaster and the [navier-stokes](https://github.com/tristanbuckmaster/navier-stokes) contributors. The private archive contains three direct adaptations covering interval representatives, weak-solution definitions and a zero-gradient result. The selected revision has no repository-wide licence. Earlier provenance records separately credit Taylor-remainder material from the ChainPlanar and Cm24 subprojects of [fluid_lean](https://github.com/tristanbuckmaster/fluid_lean). We acknowledge their authors and Anthropic, PBC, as credited in the subproject notices.

**Earlier projects and verification methods.** We thank the authors and maintainers of PDELib, LE1010, Planar1011 and MultiPeak, and the contributors to Carleson and NavierStokesAndEuler, dependencies of earlier paper projects. [YM](https://github.com/yang-mills-group/YM) and [CFSG](https://github.com/AxiomMath/CFSG) provided examples of independent verification and milestone tracking.

These credits follow R58's per-file provenance, original copyright statements, LICENSE and NOTICE files, and CITATION.cff records. The certificate acknowledges each project's contribution. Permission to redistribute source code remains subject to the applicable terms.
