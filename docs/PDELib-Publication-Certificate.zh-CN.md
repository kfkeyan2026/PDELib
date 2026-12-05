# PDELib 项目发布证书

[English](PDELib-Publication-Certificate.en.md) · [中文 PDF](PDELib-Publication-Certificate.zh-CN.pdf) · [English PDF](PDELib-Publication-Certificate.en.pdf)

**GitHub 版 R59 累积源码 · 科研使用条款与来源致谢**

编制日期为 2026 年 12 月 5 日。

## 项目与科研使用权限

PDELib 为扰动方法与非线性椭圆分析提供 Lean 基础设施。R59 公开版保留上一公开版的 1,352 个生产 Lean 文件，增加 48 个已核验增量源码和一个公开导入包装，共 1,401 个 Lean 文件。48 个原始增量包括 24 个生产模块、6 个恢复研究模块、1 个完整总入口、14 个客户端、1 个独立客户端和2个公理检查入口；它们与私用核验源码逐字节相同。另行提供的审计记录与覆盖表说明各项数学边界。

仓库根目录的 `LICENSE` 允许为非商业科研目的使用、复制和修改其涵盖的项目代码。再分发这些代码或修改版本，以及商业使用，均须另行取得许可。某个文件或可识别的代码片段已有明确许可的，该许可继续适用，包括 PDELib 作者在文件头标明采用 Apache-2.0 的贡献。第三方材料保留其各自的许可证与声明。

## 引用与致谢要求

**复用 PDELib 科研许可证涵盖的代码时，须同时引用以下两篇论文，致谢两篇论文的作者，并在相应论文、软件文档或代码仓库中注明使用了 PDELib 及具体版本。** 对于另有许可的代码，我们也恳请使用者给予同样的学术致谢。本项目所研究的数学问题和证明工具的设计源于这两项工作。

1. Qing Guo (2026). *Existence, relative Morse index and the number of positive multi-peak solutions to subcritical Hamiltonian systems*. [arXiv:2611.14899](https://arxiv.org/abs/2611.14899).

2. Qing Guo and Yixing Pu (2026). *Concentration of positive solutions to the planar Lane–Emden system with two large exponents*. [arXiv:2612.03324](https://arxiv.org/abs/2612.03324).

## 核验范围

原始 R59 的 48 个映射模块均有成功的内核重放记录，其中 45 个含新增声明。逐声明检查记录 725 个编译器归属常量，只出现 propext、Classical.choice、Quot.sound 的子集。此计数含定义、实例、生成常量和客户端，不是定理条数。最终私用交付包的恢复验证退出码为 0，复用了 48 个已验证模块，68 个原生对象与独立重放一致；这不是全部源码的无缓存重编译。

工具链仍为 Lean 4.36.0-rc2，mathlib4 固定提交为 1d2d28f3e26701df896ceae6d5f96e5fb8be4519。公开版默认入口为 PDELibNextR59.Public，包含公开入口在内的 503 个本地模块均有源码；公开入口检查单独记录。完整 PDELibNextR59 入口保留原样，但三次伸缩和空间势展开相关模块间接依赖暂缓公开的 WeakDerivative.Basic。共 141 个历史或增量模块受未分发依赖影响。历史核验证据不能替代公开版所有模块的全新构建核验。

R59 新增了实际圆盘源的质量及原子极限、任意圆心和正半径圆盘上的中心集中、实际约化行的 Robin 必要位置条件、双向耦合指数系统的同步同心集中分支，以及幂源和圆盘 Pohozaev/平移通量的条件结论。三个基准增量分别处理三维立方弱解的伸缩与能量测试、空间线性势的全阶展开、一维非仿射加权主特征值族的联合解析性；已有 R58 的覆盖范围继续保留。

原规划的 38 项基础设施和三个端到端基准仍未全部验收。一般光滑有界域内移动泡心的完整一致补空间右逆、尺度行下一非零阶和联立约化闭合、不同中心的非同步及次线性或强不定系统集中分支仍待证明。命题 2.8 的恢复模块已有编译与内核记录，但从原 PDE 解列导出所需共同 Green 极限和边界控制的全文链仍未闭合。

## 上游代码来源与致谢

**Lean、Lake 与 mathlib4。** 感谢 Lean 与 Lake 团队提供内核和构建工具，感谢 [mathlib4](https://github.com/leanprover-community/mathlib4) 贡献者提供分析、测度积分、拓扑和算子理论。移植的 mathlib4 代码保留 Apache-2.0 许可。

**OpenAI/math 与 DeGiorgi。** 感谢 [OpenAI/math](https://github.com/openai/math) 贡献者提供椭圆方程弱解、零边界 Sobolev 空间、Green 函数以及 Poisson 势与 Newton 势的材料。感谢 Scott Armstrong、Julia Kempe 及 [DeGiorgi](https://github.com/scottnarmstrong/DeGiorgi) 贡献者关于 Sobolev 代表、Sobolev 不等式和散度型方程正则性的工作。所选适配保留上游 Apache-2.0 条款。

**DifferentialGeometry。** 感谢 [DifferentialGeometry](https://github.com/qinz1yang/differential-geometry) 作者 Yuan Liao、Ziyang Qin、Jui-Hui Chung、Ayush Khaitan、Zhengyang Zhang、Hongzhou Lin、Zijian Zhang、Ligeng Zhu、Peng Lu、Bennett Chow 及全体贡献者。他们的成果为 Sobolev 紧性、正则性、粘性解以及与 Brouwer 定理有关的论证提供了基础。

**DifferentialGeometry 记载的上游来源。** 致谢 Ayush Khaitan 及 [Poincare](https://github.com/canonical-topology/Poincare) 贡献者、[HopfProblem](https://github.com/plby/HopfProblem) 作者、[classification-of-surfaces](https://github.com/mccorvie/classification-of-surfaces) 的 Steven Sivek、Kai Lam 及其他贡献者、Joseph Tooby-Smith 及 [TauCeti](https://github.com/TauCetiProject/TauCeti) 贡献者，以及 [schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean) 的 Álvaro Begué。

**仅列出处的私用适配。** 历史归档含 52 个直接移植自 [HolomorphicAnosov](https://github.com/frenzymath/HolomorphicAnosov/tree/65f2b33a7309de661a8500e4642e5609a537a8ff) 的文件，涉及欧氏空间上的分布与局部正则性。感谢 SHEAF 团队及其项目注明的数学工作作者 Jiesong Zhang。另有 3 个文件移植自 [navier-stokes](https://github.com/tristanbuckmaster/navier-stokes)，涉及区间代表、弱解和零梯度。致谢 Levent Alpöge、Tristan Buckmaster 及贡献者。这 55 个文件不随公开源码分发；公开列明出处不构成对其源码再分发的授权。

**早期工程与核验方法。** 感谢 PDELib、LE1010、Planar1011、MultiPeak 的作者和维护者。早期来源记录还记载了 [fluid_lean](https://github.com/tristanbuckmaster/fluid_lean) 子项目 ChainPlanar 和 Cm24 的 Taylor 余项材料，致谢其作者及声明所列的 Anthropic, PBC。另感谢 Carleson 和 NavierStokesAndEuler 的贡献者，以及提供核验方法参考的 [YM](https://github.com/yang-mills-group/YM) 与 [CFSG](https://github.com/AxiomMath/CFSG) 项目。

使用第三方代码时，须按上游条款保留相应原始 LICENSE、版权与署名声明、适用的 NOTICE 和修改记录。

R59 新增实现与客户端致谢 PDELib 研究团队、OpenAI Codex 及 Lean/mathlib 社区。来源、源码摘要和依赖按文件记录于 provenance/R59/file-sources.tsv。自有文件中保留的历史私用头注不改变本次经项目方授权的公开范围；根 LICENSE 及已有逐文件许可继续适用。
