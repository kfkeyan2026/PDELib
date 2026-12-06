# PDELib 第三方代码、许可与致谢

简体中文 · [English](THIRD_PARTY_NOTICES.md)

空间变势预解算子试点直接采用 Tau Ceti 贡献者在提交 `2fd255d997` 中给出的弱方向导数定义和几乎处处唯一性的证明。选用的声明位于 `PDELib.External.TauCeti` 命名空间。PDELib 的桥接定理证明，该定义使用的紧支光滑测试函数与坐标弱导数使用的测试函数给出等价的积分恒等式。仓库原有的 Tau Ceti 修改记录对应通过 DifferentialGeometry 引入的 Sard 定理，其 Tau Ceti 提交为 `3358033ba2`。[上游弱导数原文件](https://github.com/TauCetiProject/TauCeti/blob/2fd255d997f47c0b5d834ee416c7015d55444ce5/TauCeti/Analysis/Sobolev/WeakDeriv/Basic.lean) · [选用的声明](PDELib/External/TauCeti/WeakLineDeriv.lean) · [坐标弱导数桥接](PDELib/FunctionSpaces/WeakDerivative/TauCetiBridge.lean) · [Apache-2.0 许可](licenses/TauCeti-LICENSE)

PDELib 面向扰动方法与非线性椭圆分析。基础库的研究问题和设计源于 Qing Guo 关于次临界 Hamilton 系统的论文，以及 Qing Guo 与 Yixing Pu 关于平面 Lane–Emden 系统的论文。复用 PDELib 自有 Lean 代码时，请务必同时引用两篇论文，致谢作者，并注明使用了 PDELib R59。项目自有代码中属于根目录许可适用范围的部分遵循《PDELib 非商业研究许可》。文件或可辨认部分已有的明确授权继续有效，包括 PDELib 贡献者标明为 Apache-2.0 的代码。[项目许可](LICENSE) · [文件内的许可声明](inventory/file-license-notices.tsv) · [Guo，arXiv:2611.14899](https://arxiv.org/abs/2611.14899) · [Guo、Pu，arXiv:2612.03324](https://arxiv.org/abs/2612.03324)

## 数学、代码与工具

| 项目 | 贡献及作者 |
| --- | --- |
| Lean 4、Lake、Mathlib | 感谢 Lean 团队及贡献者提供定理证明器、内核与构建工具，感谢 Lean–Mathlib 社区提供分析、测度论、拓扑和算子理论库。三个生产模块的来源记录直接指向 Mathlib。项目还导入了锁定版本的 Mathlib。[Lean](https://github.com/leanprover/lean4) · [固定版本的 Mathlib](https://github.com/leanprover-community/mathlib4/tree/1d2d28f3e26701df896ceae6d5f96e5fb8be4519) |
| OpenAI/math | 感谢 OpenAI 及其贡献者提供椭圆方程弱解、零边界 Sobolev 空间、Green 函数、Poisson 势和 Newton 势的形式化材料。本地 Neumann 模块另有较早版本的来源记录。[主要来源版本](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae) · [较早版本](https://github.com/openai/math/tree/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a) |
| DifferentialGeometry | 本库使用了 Sobolev 紧性、正则性、粘性解和 Brouwer 型结果的证明。感谢上游引用文件所列的 Yuan Liao、Ziyang Qin、Jui-Hui Chung、Ayush Khaitan、Zhengyang Zhang、Hongzhou Lin、Zijian Zhang、Ligeng Zhu、Peng Lu、Bennett Chow 及其他贡献者。[引用信息](licenses/DifferentialGeometry-CITATION.cff) · [上游 NOTICE](licenses/DifferentialGeometry-NOTICE) |
| DeGiorgi | 感谢 Scott Armstrong 和 Julia Kempe 对 De Giorgi–Nash–Moser 椭圆方程理论的形式化。本项目通过 DifferentialGeometry 使用了 Sobolev 空间和椭圆正则性的相关材料。其首选引用为 *Formalization of De Giorgi–Nash–Moser Theory in Lean*。[引用信息](licenses/DeGiorgi-CITATION.cff) · [论文](https://arxiv.org/abs/2604.05984) |

在经由 DifferentialGeometry 继承的文件中，79 个来自 CanonicalTopology，1 个来自 ClassificationOfSurfaces，1 个来自 Tau Ceti。以下列出这些上游贡献。

- **CanonicalTopology／Poincare。** 感谢 Ayush Khaitan 和贡献者提供拓扑与同调证明。一处导数同伦计算采用了 `plby/HopfProblem` 的 `Solution.lean` 中的指定段落。[变更记录](licenses/CanonicalTopology-MODIFICATIONS.md) · [HopfProblem 源码段落](https://github.com/plby/HopfProblem/blob/9ac8a456b526527837d7082ff775213ca8bc9809/Solution.lean#L62156-L62228) · [HopfProblem 许可](licenses/HopfProblem-LICENSE)
- **ClassificationOfSurfaces。** 感谢该项目的贡献者，包括源文件列出的 Steven Sivek、Kai Lam。[来源版本](https://github.com/mccorvie/classification-of-surfaces/tree/e3c7230fe78d7b056a415d9ecae6f77887046b32) · [变更记录](licenses/ClassificationOfSurfaces-MODIFICATIONS.md)
- **TauCeti。** 感谢 Joseph Tooby-Smith 与 Tau Ceti 贡献者提供等维 Sard 定理的相关材料。源文件列出 Codex 的地方也保留其署名。[来源版本](https://github.com/TauCetiProject/TauCeti/tree/3358033ba2fd35f321356dceaf2372a0fd6c0bfd) · [变更记录](licenses/TauCeti-MODIFICATIONS.md)
- **schoenflies-lean。** DifferentialGeometry 的 NOTICE 将 Schoenflies 部件归功于 Álvaro Begué，本库保留此致谢。[上游项目](https://github.com/alonamaloh/schoenflies-lean) · [上游 NOTICE](licenses/DifferentialGeometry-NOTICE)

## 上游代码的许可

上游模块索引标明的相关代码适用 Apache License 2.0。该许可允许在遵守其条款的条件下再分发覆盖范围内的原作和派生材料，包括商业再分发。根据其第 4 节，分发者应附许可证副本，醒目标明修改过的文件，保留适用的版权、专利、商标及署名通知，并按其规定保留适用的 NOTICE 署名。授权范围、限制及免责声明继续有效。[Apache License 2.0，第 2–4 节](https://www.apache.org/licenses/LICENSE-2.0)

R59 初版保留了公开 R58 的 1,352 个生产 Lean 文件，并新增了项目自有实现、恢复的研究构件和客户端。历史上游模块索引将 R58 中的 479 个不同路径对应到公开的上游文件和版本。部分模块使用多个来源，故索引共有 517 条记录。按直接来源仓库计，258 个路径对应 OpenAI/math，218 个对应 DifferentialGeometry，3 个对应 Mathlib。发布后的弱导数试点又直接采用了上文列出的 Tau Ceti 源文件。[历史上游模块索引](upstream-module-sources.tsv) · [许可与通知索引](upstream-legal-sources.tsv) · [当前源码清单](inventory/sources.tsv)

## 其他来源与致谢

**HolomorphicAnosov。** 感谢 SHEAF 团队，以及该项目致谢的数学工作作者 Jiesong Zhang。公开版列出了 52 个未分发的分布和局部正则性移植模块的上游出处。选定版本未附授予公开再分发权的仓库级许可。[来源版本](https://github.com/frenzymath/HolomorphicAnosov/tree/65f2b33a7309de661a8500e4642e5609a537a8ff)

**Navier–Stokes。** 感谢 Levent Alpöge、Tristan Buckmaster 及其贡献者。三个私用移植分别涉及区间代表、弱解定义和零梯度论证，公开版列出上游出处。选定版本未附仓库级再分发许可。[来源版本](https://github.com/tristanbuckmaster/navier-stokes/tree/ad53419de079eb8f95f60313473374624a348546)

早期项目另致谢 `fluid_lean` 中 ChainPlanar 和 Cm24 的 Taylor 余项工作，以及组件通知所列的 Anthropic, PBC。Carleson 与 NavierStokesAndEuler 是早期论文工程的依赖。YM 与 CFSG 为独立核查与里程碑记录提供工程参考。LE1010、Planar1011、MultiPeak 是三个早期论文工程，其中 14 个项目文件的公开权限已另行确认。[fluid_lean](https://github.com/tristanbuckmaster/fluid_lean) · [YM](https://github.com/yang-mills-group/YM) · [CFSG](https://github.com/AxiomMath/CFSG)

## R59 新增贡献

R59 按源文件署名致谢 PDELib 研究团队和 OpenAI Codex。48 个已核验源模块保留原字节及直接导入来源，使用此前已署名的 PDELib 结果与 Lean/mathlib 库。12 月 2 日的圆盘通量代码保留了对 DifferentialGeometry 环域散度定理的致谢。新公开汇总入口仅选择导入模块，不增加数学定理。历史私用字样作为来源记录保留，本次发布按项目方授权的[公开范围](PUBLICATION.md)执行。52 个 HolomorphicAnosov 和 3 个 Navier–Stokes 移植继续不随库分发。[R59 文件来源](provenance/R59/file-sources.tsv) · [R59 源映射](audit/r59/source-map.tsv)
