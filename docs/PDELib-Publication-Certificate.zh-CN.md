# PDELib 项目发布证书

[English](PDELib-Publication-Certificate.en.md) · [中文 PDF](PDELib-Publication-Certificate.zh-CN.pdf) · [English PDF](PDELib-Publication-Certificate.en.pdf)

**GitHub 版 R58 生产源码 · 科研使用条款与来源致谢**

编制日期为 2026 年 12 月 5 日。

## 项目与科研使用权限

PDELib 为扰动方法与非线性椭圆分析提供 Lean 基础设施。GitHub 版收录截至 R58 的 1,352 个生产用 Lean 源文件，涵盖 PDELib、PDELibBubble、PDELibViscosity 与 PDELibNext。源码清单逐文件列明名称与 SHA-256 摘要。本版不包含历史审查工作文件与研究草稿。

仓库根目录的 `LICENSE` 允许为非商业科研目的使用、复制和修改其涵盖的项目代码。再分发这些代码或修改版本，以及商业使用，均须另行取得许可。某个文件或可识别的代码片段已有明确许可的，该许可继续适用，包括 PDELib 作者在文件头标明采用 Apache-2.0 的贡献。第三方材料保留其各自的许可证与声明。

## 引用与致谢要求

**复用 PDELib 科研许可证涵盖的代码时，须同时引用以下两篇论文，致谢两篇论文的作者，并在相应论文、软件文档或代码仓库中注明使用了 PDELib 及具体版本。** 对于另有许可的代码，我们也恳请使用者给予同样的学术致谢。本项目所研究的数学问题和证明工具的设计源于这两项工作。

1. Qing Guo (2026). *Existence, relative Morse index and the number of positive multi-peak solutions to subcritical Hamiltonian systems*. [arXiv:2611.14899](https://arxiv.org/abs/2611.14899).

2. Qing Guo and Yixing Pu (2026). *Concentration of positive solutions to the planar Lane–Emden system with two large exponents*. [arXiv:2612.03324](https://arxiv.org/abs/2612.03324).

## 核验范围

GitHub 版完整收录 R58 默认入口依赖的 468 个本地模块。与历史归档的静态比对显示，声明和证明一致。历史记录显示，使用 Lean 4.36.0-rc2 和 mathlib4 提交 `1d2d28f3e267` 核验了四个新增数学模块及其入口。独立复核追溯了 88 个声明和 19 个客户端根声明的公理依赖。数学结论为标量 Gelfand 方程 −ΔU = ℓ exp(U) 在单位圆盘上的正解分支，泡中心固定于原点，满足零 Dirichlet 边界条件，三个约化乘子均为零。

读者可按源码清单校验文件摘要和本地导入关系，并使用指定版本运行 Lean 构建。GitHub 版源码的全新构建仍待核验。默认构建目标之外，另有 133 个历史模块直接或间接依赖本版未收录的源码。原规划的 38 项基础设施和三个端到端基准仍待整体验收，其中包括一般光滑有界域上的移动中心单泡与双分量系统的集中态分支。

## 上游代码来源与致谢

**Lean、Lake 与 mathlib4。** 感谢 Lean 与 Lake 团队提供内核和构建工具，感谢 [mathlib4](https://github.com/leanprover-community/mathlib4) 贡献者提供分析、测度积分、拓扑和算子理论。移植的 mathlib4 代码保留 Apache-2.0 许可。

**OpenAI/math 与 DeGiorgi。** 感谢 [OpenAI/math](https://github.com/openai/math) 贡献者提供椭圆方程弱解、零边界 Sobolev 空间、Green 函数以及 Poisson 势与 Newton 势的材料。感谢 Scott Armstrong、Julia Kempe 及 [DeGiorgi](https://github.com/scottnarmstrong/DeGiorgi) 贡献者关于 Sobolev 代表、Sobolev 不等式和散度型方程正则性的工作。所选适配保留上游 Apache-2.0 条款。

**DifferentialGeometry。** 感谢 [DifferentialGeometry](https://github.com/qinz1yang/differential-geometry) 作者 Yuan Liao、Ziyang Qin、Jui-Hui Chung、Ayush Khaitan、Zhengyang Zhang、Hongzhou Lin、Zijian Zhang、Ligeng Zhu、Peng Lu、Bennett Chow 及全体贡献者。他们的成果为 Sobolev 紧性、正则性、粘性解以及与 Brouwer 定理有关的论证提供了基础。

**DifferentialGeometry 记载的上游来源。** 致谢 Ayush Khaitan 及 [Poincare](https://github.com/canonical-topology/Poincare) 贡献者、[HopfProblem](https://github.com/plby/HopfProblem) 作者、[classification-of-surfaces](https://github.com/mccorvie/classification-of-surfaces) 的 Steven Sivek、Kai Lam 及其他贡献者、Joseph Tooby-Smith 及 [TauCeti](https://github.com/TauCetiProject/TauCeti) 贡献者，以及 [schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean) 的 Álvaro Begué。

**仅列出处的私用适配。** 历史归档含 52 个直接移植自 [HolomorphicAnosov](https://github.com/frenzymath/HolomorphicAnosov/tree/65f2b33a7309de661a8500e4642e5609a537a8ff) 的文件，涉及欧氏空间上的分布与局部正则性。感谢 SHEAF 团队及其项目注明的数学工作作者 Jiesong Zhang。另有 3 个文件移植自 [navier-stokes](https://github.com/tristanbuckmaster/navier-stokes)，涉及区间代表、弱解和零梯度。致谢 Levent Alpöge、Tristan Buckmaster 及贡献者。这 55 个文件不随公开源码分发；公开列明出处不构成对其源码再分发的授权。

**早期工程与核验方法。** 感谢 PDELib、LE1010、Planar1011、MultiPeak 的作者和维护者。早期来源记录还记载了 [fluid_lean](https://github.com/tristanbuckmaster/fluid_lean) 子项目 ChainPlanar 和 Cm24 的 Taylor 余项材料，致谢其作者及声明所列的 Anthropic, PBC。另感谢 Carleson 和 NavierStokesAndEuler 的贡献者，以及提供核验方法参考的 [YM](https://github.com/yang-mills-group/YM) 与 [CFSG](https://github.com/AxiomMath/CFSG) 项目。

使用第三方代码时，须按上游条款保留相应原始 LICENSE、版权与署名声明、适用的 NOTICE 和修改记录。
