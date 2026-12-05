# PDELib R58 发布证书

简体中文 · [English](PDELib-R58-Certificate.en.md) · [English PDF](PDELib-R58-Certificate.en.pdf) · [中文 PDF](PDELib-R58-Certificate.pdf)

**研究来源、引用要求与第三方致谢**

编制日期：2026年12月5日。公开范围：项目自写源码、证书与引用说明。

PDELib 是面向扰动方法与非线性椭圆分析的 Lean 基础设施库。根据项目方的研究溯源，基础库所处理的数学问题和证明工具的设计源于下列两篇论文。

## 复用本库时的引用要求

复用 PDELib 的 Lean 代码时，请务必同时引用下列两篇论文，致谢两篇论文的作者，并在论文、软件文档或仓库的引用说明中注明使用了 PDELib R58。

1. Qing Guo (2026). *Existence, relative Morse index and the number of positive multi-peak solutions to subcritical Hamiltonian systems*. [arXiv:2611.14899](https://arxiv.org/abs/2611.14899).

2. Qing Guo and Yixing Pu (2026). *Concentration of positive solutions to the planar Lane–Emden system with two large exponents*. [arXiv:2612.03324](https://arxiv.org/abs/2612.03324).

## 源码公开范围与既有核验记录

公开范围包括 R58 项目自写源码、证书和引用说明。可分发的上游代码须保留原始署名、许可证与 NOTICE。HolomorphicAnosov 和 navier-stokes 的私用移植仅列出处，不随公开源码分发。受这些取舍影响的模块与依赖以公开源码清单为准。

原始私用 R58 的既有核验覆盖二维单位圆盘上、中心固定于原点的标量 Gelfand 方程 −ΔU = ℓ exp(U)，边界值为零。选定分支满足原方程，三个约化乘子同时为零。一般光滑有界域的移动中心闭合及双分量集中态分支仍待验证。公开源码的构建状态须另据其自身记录判定。

核验环境为 Lean 4.36.0-rc2 与 mathlib4 提交 1d2d28f3e267。以下 SHA-256 标识与此声明对应的历史私用源码包 PDELibNext-R58-source.zip。

`8dd888404d642c02bc20b6bd9a30802f9f115201c3064871eccbd6052b8081e5`

## 第三方代码来源与致谢

**Lean、Lake 与 mathlib4**　感谢 Lean 和 Lake 团队及 [mathlib4](https://github.com/leanprover-community/mathlib4) 贡献者提供内核、构建工具与分析、测度积分、拓扑及算子理论。R58 继承的四个 mathlib4 上游补充模块保留其 Apache-2.0 许可。

**OpenAI/math**　感谢 [OpenAI/math](https://github.com/openai/math) 作者及贡献者。历史版本直接适配椭圆弱解、Sobolev 零边界空间、Green 函数及 Poisson、Newton 势估计的证明。固定提交 4eaee875，Apache-2.0。

**DifferentialGeometry**　感谢 [DifferentialGeometry](https://github.com/qinz1yang/differential-geometry) 作者 Yuan Liao、Ziyang Qin、Jui-Hui Chung、Ayush Khaitan、Zhengyang Zhang、Hongzhou Lin、Zijian Zhang、Ligeng Zhu、Peng Lu、Bennett Chow 及贡献者。库中适配 Sobolev 紧性、正则性、粘性解及 Brouwer 相关证明，保留 Apache-2.0 和 NOTICE。

**DifferentialGeometry 的上游**　沿其来源记录，致谢 [Poincare](https://github.com/canonical-topology/Poincare) 的 Ayush Khaitan 及贡献者、[HopfProblem](https://github.com/plby/HopfProblem) 的作者、[classification-of-surfaces](https://github.com/mccorvie/classification-of-surfaces) 的贡献者（含 Steven Sivek、Kai Lam）、[TauCeti](https://github.com/TauCetiProject/TauCeti) 的 Joseph Tooby-Smith 及贡献者，以及原 NOTICE 所列 [schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean) 的 Álvaro Begué。

**DeGiorgi**　感谢 [DeGiorgi](https://github.com/scottnarmstrong/DeGiorgi) 的 Scott Armstrong、Julia Kempe 及贡献者。所继承的材料包括 Sobolev 代表、Sobolev 不等式及散度型弱解的正则性证明，按上游 Apache-2.0 记录。

**HolomorphicAnosov**　感谢 [HolomorphicAnosov](https://github.com/frenzymath/HolomorphicAnosov/tree/65f2b33a7309de661a8500e4642e5609a537a8ff) 与 SHEAF 团队，并致谢其 README 所列数学来源作者 Jiesong Zhang。历史私用归档含欧氏分布和局部正则性代码的适配。固定提交 65f2b33a 未附仓库级许可证。

**Navier–Stokes 与 fluid_lean**　感谢 [navier-stokes](https://github.com/tristanbuckmaster/navier-stokes) 的 Levent Alpöge、Tristan Buckmaster 及贡献者。私用归档含三个直接适配文件，涉及区间代表、弱解定义及零梯度，所选提交未附仓库级许可证。历史来源另记载 [fluid_lean](https://github.com/tristanbuckmaster/fluid_lean) 的 ChainPlanar 与 Cm24 的 Taylor 余项材料；致谢相关作者及子项目 NOTICE 所列的 Anthropic, PBC。

**早期工程与核验方法**　感谢 PDELib、LE1010、Planar1011、MultiPeak 的作者与维护者，及早期论文依赖 Carleson、NavierStokesAndEuler 的贡献者。[YM](https://github.com/yang-mills-group/YM) 与 [CFSG](https://github.com/AxiomMath/CFSG) 提供了独立核验和里程碑记录的工程参考。

各项署名依据 R58 保存的逐文件来源、原始版权声明、LICENSE、NOTICE 与 CITATION.cff。第三方项目按其实际贡献署名，本证书不授予源码再分发许可。
