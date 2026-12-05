# Contributing to PDELib

An issue can identify a missing theorem, a mismatch between a paper statement and its Lean declaration, an omitted attribution, or a build failure. Include the PDELib version, the affected module or declaration and, where possible, a mathematical example or minimal Lean file. For build failures, include the command, the Lean version and the first relevant compiler message.

## Proof changes

In a pull request, state the proposed theorem, its hypotheses and its role in a PDE argument. Give the exact commands and results for the modules and mathematical examples you checked. For a new theorem, a `#print axioms` result helps a reviewer identify its logical dependencies. Label work that depends on modules outside the public checkout. A build result for one entry point establishes the scope of that entry point.

## Authorship and upstream code

Identify which parts you wrote and which you adapted. For third-party material, give the upstream repository, file, revision, licence and applicable attribution. Include the original licence and NOTICE when required. Retain file-level copyright statements and mark modifications to Apache-licensed files. For privately shared or unlicensed sources, supply a bibliographic reference or link and describe the needed interface. Include source text only when you hold the necessary redistribution rights. [Third-party notices](THIRD_PARTY_NOTICES.md)

State the terms on which you offer your own contribution. The project-owned research-use licence allows noncommercial research copying and modification, requires citation and acknowledgement of both originating papers, and reserves redistribution for separate permission. Existing express licences on files or portions retain their scope, including Apache-2.0 notices on code written by PDELib contributors. Third-party portions retain their upstream licences. The maintainers can review the source, permissions and mathematical scope together before publishing a contribution.

## Cite the research origins

When reusing PDELib's Lean code, cite both Qing Guo's *Existence, relative Morse index and the number of positive multi-peak solutions to subcritical Hamiltonian systems* and Qing Guo and Yixing Pu's *Concentration of positive solutions to the planar Lane–Emden system with two large exponents*. Acknowledge the authors and identify the library as PDELib R58. [arXiv:2611.14899](https://arxiv.org/abs/2611.14899) · [arXiv:2612.03324](https://arxiv.org/abs/2612.03324)
