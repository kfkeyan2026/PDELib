# PDELib source publication statement

English · [简体中文](PUBLICATION.md) · [Project overview](README.en.md)

The project owner has authorized publication of the project's own Lean sources on `kfkeyan2026/PDELib` and inclusion of third-party code whose redistribution terms have been checked file by file. Within its stated scope, the root LICENSE permits copying and modification of original material for one’s own noncommercial research. Redistribution and commercial use require separate permission. Express licenses on individual files or identifiable portions remain in force, including Apache-2.0 grants by PDELib contributors. Some original source headers record the project's earlier private research phase. The present distribution follows this statement and the project license. Third-party code and adaptations retain the applicable upstream licenses, copyright notices and NOTICE files. [Project license](LICENSE) · [Third-party terms and credits](THIRD_PARTY_NOTICES.md) · [File-level provenance, public source hashes and licenses](inventory/sources.tsv)

The R59 public distribution preserves all 1,352 production Lean files of the public R58 edition, adds the 48 verified R59 source modules, and provides a separate public entry point. The new modules include mathematical implementations, restored research components and their clients and checks. Their source bytes match the verified R59 archive. The new public umbrella records the dependency-based selection explicitly. For 14 files drawn from the earlier LE1010, Planar1011 and MultiPeak paper projects, the project owner confirmed ownership of the publication rights or authorization from all rights holders. This edition supplies upstream references for 52 direct HolomorphicAnosov ports and three private ports from the Alpöge–Buckmaster Navier–Stokes work. Nine further historical files await confirmation of authorship or distribution rights. [Earlier project sources](inventory/earlier-projects.tsv) · [Upstream references for the 55 omitted ports](inventory/upstream-references.tsv)

The post-release weak-derivative pilot adds a module containing eight declarations selected from Tau Ceti under Apache-2.0 and two project-authored integration modules. The historical source bytes are recorded separately from these additions. [File provenance](inventory/sources.tsv) · [Tau Ceti attribution](THIRD_PARTY_NOTICES.md)

## Research origins and citation

When reusing project-owned PDELib Lean code, please cite both papers below, acknowledge their authors and state the version you used. Their work motivated the research questions and the design of this library for perturbation methods and nonlinear elliptic analysis.

1. Qing Guo, *Existence, relative Morse index and the number of positive multi-peak solutions to subcritical Hamiltonian systems*, 2026. [arXiv:2611.14899](https://arxiv.org/abs/2611.14899)
2. Qing Guo and Yixing Pu, *Concentration of positive solutions to the planar Lane–Emden system with two large exponents*, 2026. [arXiv:2612.03324](https://arxiv.org/abs/2612.03324)

A suggested acknowledgement is “We used the Lean infrastructure of PDELib R59 and acknowledge the research of Qing Guo (arXiv:2611.14899) and of Qing Guo and Yixing Pu (arXiv:2612.03324).” Please also list both papers in your bibliography. [BibTeX](references.bib)

## Certificates and verification scope

[Project-wide publication certificate (English PDF)](docs/PDELib-Publication-Certificate.en.pdf) · [全库公开证书（中文版 PDF）](docs/PDELib-Publication-Certificate.zh-CN.pdf)

The certificates document the R59 public distribution, research origins and upstream contributions. The [build guide](BUILD.en.md) distinguishes the 48 archived R59 compiler/kernel records from checks of the public entry. The historical private archive is not redistributed as a whole. In particular, sources excluded in R58 remain excluded, even when new public proofs import them indirectly. [R59 changelog](docs/CHANGELOG-R59.en.md) · [Public dependency limitations](inventory/optional-modules.txt) · [English certificate text](docs/PDELib-Publication-Certificate.en.md) · [中文证书文本](docs/PDELib-Publication-Certificate.zh-CN.md)
