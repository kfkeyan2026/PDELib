# PDELib R59

简体中文 · [English](README.en.md) · [L1–L6 设施与基准](#r59-分层设施与基准) · [R59 更新记录](docs/CHANGELOG-R59.zh-CN.md) · [R56 → R59 版本沿革](docs/Version-lineage.md)

PDELib 是面向扰动方法与非线性椭圆方程的 Lean 4 基础设施库。R59 在已公开 R58 的 1,352 个生产 Lean 文件之上，加入 48 个具有编译和独立内核记录的 R59 源模块，以及一个面向公开依赖的汇总入口，初次发布共 1,401 个 Lean 文件。弱导数试点新增 3 个模块，当前共 1,404 个。48 个模块包括 24 个数学实现、6 个恢复并核验的研究模块、1 个原汇总入口和 17 个应用或检查模块。R58 的公开 Lean 文件保持原字节；本版更新说明、构建配置、来源清单和核验证据。

**复用本项目自有 Lean 代码时，请务必同时引用下列两篇研究来源，致谢论文作者，并注明使用了 PDELib R59。**

1. Qing Guo (2026). *Existence, relative Morse index and the number of positive multi-peak solutions to subcritical Hamiltonian systems*. [arXiv:2611.14899](https://arxiv.org/abs/2611.14899)
2. Qing Guo and Yixing Pu (2026). *Concentration of positive solutions to the planar Lane–Emden system with two large exponents*. [arXiv:2612.03324](https://arxiv.org/abs/2612.03324)

[两篇论文的 BibTeX](references.bib) · [中文发布证书 PDF](docs/PDELib-Publication-Certificate.zh-CN.pdf) · [English publication certificate](docs/PDELib-Publication-Certificate.en.pdf)

## R59 新增的数学结果

| 研究链 | R59 的实际结果与入口 | 适用边界 |
| --- | --- | --- |
| 单泡与 Robin 条件 | [物理约化行](PDELibNextR59/Bubble/PhysicalRobinRows.lean)、[互易性与 Robin 导数](PDELibNextR59/Bubble/RobinReciprocity.lean)、[任意中心和半径的圆盘](PDELibNextR59/Bubble/TranslatedDisk.lean) | 圆盘泡心等于该盘几何中心。一般域结论沿给定的可容许选解族给出必要位置条件，尚未构造一般域移动泡心的分支。 |
| 双分量集中态 | [同步集中分支与双解对](PDELibNextR59/Coupled/DiskBranch.lean)、[两行源质量](PDELibNextR59/Measure/CoupledMass.lean)、[横向比较估计](PDELibNextR59/Coupled/TransverseBarrier.lean) | 单位圆盘的双向耦合指数系统已有实际同步集中解；不同中心的非同步分支、次线性和强不定结构仍须分别证明。 |
| 命题 2.8 的证明构件 | [原子幂源](research/atomic/AtomicPowerSource.lean)、[圆盘能量通量](research/flux/DiskEnergyFlux.lean)、[质量关系](PDELibNextR59/Planar/PohozaevMass.lean)、[位置平衡](PDELibNextR59/Planar/RobinDerivative.lean) | 12 月 2 日增量现已编译并通过内核核验。完整论文仍须从原解列证明共同子列的 Green 极限、能量与边界迹输入，并识别同一组真实质量。 |
| 三个端到端基准的扩展 | [三维三次弱解的零迹伸缩](PDELibNextR59/Benchmark/CubicZeroTraceDilation.lean)、[空间变势的全阶展开](PDELibNextR59/Benchmark/SpatialResolvent.lean)、[非仿射加权区间谱](PDELibNextR59/Benchmark/WeightedInterval.lean) | 新模型扩展旧基准，不替代 R58 已有的更广指数或反应范围。三次伸缩和空间变势展开均已连同各自的原有客户端完成公开核验。 |

**弱导数接入试点。** R59 的坐标弱偏导现通过 Tau Ceti 的方向弱导数证明几乎处处唯一性。在 R59 固定工具链上，空间变势的全阶展开、原有圆盘客户端及其依赖共 39 个本地模块全部从源码编译通过。对两个目标和三个接入模块的 61 个内核声明逐项追溯，仅检出 `propext`、`Classical.choice` 和 `Quot.sound`。[空间变势展开](PDELibNextR59/Benchmark/SpatialResolvent.lean) · [圆盘客户端](Benchmark/SpatialResolventClient.lean) · [验证记录](audit/spatial-pilot/verification.json) · [复现试点](BUILD.md#弱导数接入试点)

**三维三次方程的伸缩。** 在 ℝ³ 的每个非空有界开集 Ω 上，方程 −Δu = u³ 都有非零、几乎处处非负的零迹弱解。对每个 r > 0，由同一个解得到 rΩ 上的解 uᵣ(x) = u(x/r)/r，其 Dirichlet 能量与四次幂积分都变为原来的 1/r。本次核验从源码编译了 20 个本地模块，其中包括三个基准模块和两个客户端。另有 30 个模块与空间变势试点的哈希核对后复用。五个目标中的 51 个内核声明，其名称与传递公理集合均与归档记录一致。[验证记录](audit/cubic-dilation/verification.json) · [零迹解](PDELibNextR59/Benchmark/CubicZeroTraceDilation.lean) · [基准与客户端](BUILD.md#三维三次方程的伸缩)

## R59 分层设施与基准

L1–L5 列出第 4 节的 38 项设施，L6 列出用这些设施检验的 3 个端到端基准。链接固定到 R59 发布时的文件。† 表示当前检出的版本中，该文件仍依赖未公开的源码。[逐项验收范围](docsR59/SECTION4-R59.tsv) · [缺少依赖的模块](inventory/optional-modules.txt)

| 层级 | 设施或基准 | 示例结果 | R59 GitHub 链接 |
| --- | --- | --- | --- |
| L1 | 磨光核 | 用单位质量的光滑核逼近分布。 | [DistributionMollification](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/FunctionSpaces/DistributionMollification.lean#L97)† |
| L1 | 分布 | 通过测试函数刻画分布导数，并研究源项的原子极限。 | [Distributions](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/Analysis/Distributions.lean#L19) · [AtomicPowerSource](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/research/atomic/AtomicPowerSource.lean) |
| L1 | 弱导数 | 一维弱导数给出绝对连续代表和端点差公式。 | [WeakApplications](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNext/PrivateNS/WeakApplications.lean#L32)† · [CubicEnergyTests](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR59/Benchmark/CubicEnergyTests.lean) |
| L1 | 截断函数 | 在坐标球上构造支集和梯度受控的光滑截断函数。 | [BallCutoff](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/Elliptic/BallCutoff.lean#L29) |
| L1 | Hölder 空间 | 有界 Hölder 空间及其高阶版本的完备性。 | [CompleteSpace](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/FunctionSpaces/Holder/CompleteSpace.lean) |
| L2 | Sobolev 空间基础 | 由一阶 Sobolev 函数及其弱偏导的 Lᵖ 条件推出局部可积性。 | [Basic](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/FunctionSpaces/Sobolev/Basic.lean) · [CubicZeroTraceDilation](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR59/Benchmark/CubicZeroTraceDilation.lean) |
| L2 | Sobolev 嵌入 | 用函数及梯度的紧支光滑逼近得到整空间 Sobolev 不等式。 | [Embedding](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/FunctionSpaces/Sobolev/Embedding.lean) |
| L2 | Sobolev 插值 | 欧氏开集上零边值函数的一阶 Gagliardo–Nirenberg 插值。 | [GagliardoNirenberg](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/FunctionSpaces/Sobolev/GagliardoNirenberg.lean) |
| L2 | 分数阶 Sobolev 空间 | Dirichlet 尺度上的 Hˢ 空间及其与弱导数的联系。 | [FractionalDirichlet](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNext/Elliptic/FractionalDirichlet.lean#L145) |
| L3 | Lax–Milgram 定理 | 强制双线性型与对偶载荷确定唯一弱解，并给出范数估计。 | [DualEquation](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/Variational/DualEquation.lean) · [SpatialResolvent](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR59/Benchmark/SpatialResolvent.lean) |
| L3 | 弱 Laplace 算子 | 在维数至少为三的有界开集上构造弱 Poisson 反算子。 | [SemilinearBarriers](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/Elliptic/SemilinearBarriers.lean#L51) · [CubicEnergyTests](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR59/Benchmark/CubicEnergyTests.lean) |
| L3 | Caccioppoli 局部能量估计 | 用球上的截断函数估计含源项弱方程的局部能量。 | [BallCaccioppoli](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/Elliptic/BallCaccioppoli.lean) |
| L3 | 最大值原理 | 非线性椭圆方程的 ABP 估计，以及耦合方程的分量比较。 | [FullyNonlinearABP](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR2/Elliptic/FullyNonlinearABP.lean) · [TransverseBarrier](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR59/Coupled/TransverseBarrier.lean) |
| L3 | 经典 Dirichlet 问题 | 在具有边界势垒的平面域上求解连续边值的 Perron 问题。 | [PerronRegular](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR4/Elliptic/PerronRegular.lean#L76) |
| L3 | Green 函数 | 圆盘 Green 核的边界估计，以及由互易性导出的 Robin 位置条件。 | [DiskGreenBoundary](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR2/Elliptic/DiskGreenBoundary.lean#L71) · [RobinReciprocity](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR59/Bubble/RobinReciprocity.lean) |
| L3 | 内部正则性 | 由散度型方程的系数和源项正则性推出解的高阶局部弱导数。 | [LocalCoefficientRegularity](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR2/Elliptic/LocalCoefficientRegularity.lean) |
| L3 | Schauder 估计 | 在同心内球上估计变系数非散度型方程解的二阶 Hölder 范数。 | [VariableSchauder](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/Elliptic/VariableSchauder.lean#L28) |
| L3 | De Giorgi–Nash 理论 | 覆盖表记录 Armstrong–Kempe 在维数至少为三时的局部有界性、Hölder 与 Harnack 估计。 | [覆盖记录](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/docsR59/SECTION4-R59.tsv?plain=1#L19) · [上游出处](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/licenses/DeGiorgi-CITATION.cff) |
| L3 | 弱上下解与比较 | 从分布不等式推导弱比较原理。 | [DistributionalComparison](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR2/Elliptic/DistributionalComparison.lean#L47) |
| L3 | 椭圆算子的谱 | Dirichlet 特征模及其在加权区间模型中的变化。 | [DirichletSpectrum](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/Elliptic/DirichletSpectrum.lean) · [WeightedInterval](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR59/Benchmark/WeightedInterval.lean) |
| L3 | 黏性解（可选） | 在有序载荷和适当边界迹条件下比较 Poisson 黏性上下解。 | [Comparison](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibViscosity/Comparison.lean#L52) |
| L4 | 不动点定理 | 在实 Hilbert 空间闭凸集上，用紧像条件得到不动点。 | [ConvexFixedPoint](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/Variational/ConvexFixedPoint.lean) |
| L4 | 连续性方法 | 从局部延拓与共同的紧先验界得到连通参数集上的可解性。 | [ContinuityMethod](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/Variational/ContinuityMethod.lean) |
| L4 | 单调算子 | Browder–Minty 满射性，以及严格单调时的解唯一性。 | [ReflexiveMinty](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNext/Variational/ReflexiveMinty.lean) |
| L4 | 变分法 | 在自反空间中，由弱下半连续性和有界次水平集得到极小元。 | [ReflexiveDirectMethod](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNext/Variational/ReflexiveDirectMethod.lean) · [CubicDilation](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR59/Benchmark/CubicDilation.lean) |
| L4 | Ekeland 变分原理 | 从近似极小点得到具有距离和斜率控制的变分点。 | [Ekeland](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/Variational/Ekeland.lean) |
| L4 | 山路定理 | 从山路能垒构造 Palais–Smale 序列，在紧性条件下取得临界点。 | [MountainPassCritical](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR2/Variational/MountainPassCritical.lean#L36) |
| L4 | 集中紧性 | 在三维临界 Dirichlet 问题中，用 Sobolev 阈值控制质量损失。 | [CriticalDirichletPS](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR2/Variational/CriticalDirichletPS.lean#L33) · [SelectedMeasure](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR59/Measure/SelectedMeasure.lean) |
| L4 | 上下解方法 | 对单调 Lipschitz 反应，在有序上下解间构造最小弱解。 | [SemilinearBarriers](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/Elliptic/SemilinearBarriers.lean#L66) |
| L5 | 隐函数定理 | 解析分支模块调用隐函数定理构造局部解。定理定义所在的历史模块未公开。 | [调用示例](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/Perturbation/AnalyticBranch.lean#L25)† |
| L5 | Newton–Kantorovich 方法 | 由导数的 Lipschitz 界和球心处的逆证明 Newton 迭代二次收敛。 | [NewtonKantorovich](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/Perturbation/NewtonKantorovich.lean) |
| L5 | 解析映射 | 非奇异解析方程的局部解分支具有收敛幂级数。 | [AnalyticBranch](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/Perturbation/AnalyticBranch.lean)† · [WeightedInterval](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR59/Benchmark/WeightedInterval.lean) |
| L5 | 正则摄动展开 | 用残差检验候选多项式，并在空间变势模型中给出全阶展开。 | [RegularExpansion](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/Perturbation/RegularExpansion.lean) · [SpatialResolvent](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR59/Benchmark/SpatialResolvent.lean) |
| L5 | Poincaré–Lindstedt 方法 | Duffing 振子的最小正周期、首项频率修正及余项界。 | [DuffingFrequency](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/Examples/DuffingFrequency.lean) |
| L5 | Kato–Rellich 扰动理论 | 孤立单特征值及其秩一谱投影对有界自伴算子扰动的解析依赖。 | [SimpleSpectralProjection](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR3/Perturbation/SimpleSpectralProjection.lean)† · [WeightedInterval](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR59/Benchmark/WeightedInterval.lean) |
| L5 | Lyapunov–Schmidt 约化 | 把 Fredholm 方程的邻近零点化为有限维障碍方程。 | [FredholmClassification](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR2/Perturbation/FredholmClassification.lean)† · [PhysicalRobinRows](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR59/Bubble/PhysicalRobinRows.lean) |
| L5 | Crandall–Rabinowitz 分岔 | 在单核和横截条件下构造非平凡局部分支并分类邻近零点。 | [SimpleFredholmBranch](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR2/Perturbation/SimpleFredholmBranch.lean)† |
| L5 | 奇异摄动 | 给出常微分方程边界层的复合误差，以及圆盘上同步集中分支的实例。 | [SingularBoundaryLayer](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELib/Examples/SingularBoundaryLayer.lean) · [DiskBranch](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR59/Coupled/DiskBranch.lean) |
| L6 | 基准 1 · 亚临界 Emden–Fowler 弱解 | R59 给出三维三次零迹解伸缩后的梯度能量和四次质量。 | [CubicZeroTraceDilation](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR59/Benchmark/CubicZeroTraceDilation.lean) |
| L6 | 基准 2 · 小参数解与展开 | 有界开集上的空间变线性势具有全阶弱 Poisson 递推与能量余项。 | [SpatialResolvent](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR59/Benchmark/SpatialResolvent.lean) |
| L6 | 基准 3 · 主特征值随域和系数的解析变化 | 在非仿射变形的加权区间上，主特征值对长度和系数联合解析。 | [WeightedInterval](https://github.com/kfkeyan2026/PDELib/blob/214a698580094c824d3ae2578601f2be56f70e71/PDELibNextR59/Benchmark/WeightedInterval.lean) |

## 使用与验证

```sh
python3 tools/verify_source.py
bash scripts/verify-r59.sh
```

默认入口 `PDELibNextR59.Public` 导入 R58 和 26 个 R59 数学模块，共涉及 503 个本地模块。当前公开库有 36 个模块仍缺本地源码依赖，48 个 R59 归档模块的本地源码依赖现已齐全。[完整归档入口](PDELibNextR59.lean) · [源码清单](inventory/sources.tsv) · [R59 逐模块状态](inventory/r59-module-status.tsv) · [受影响模块](inventory/optional-modules.txt) · [公开包检查记录](inventory/r59-public-check.json) · [中文构建说明](BUILD.md)

R59 的历史独立核验覆盖 48 个模块，其中 45 个拥有声明；逐模块归属共记录 725 个编译器常量，去重后为 724 个名称。常量计数包含定义、实例、辅助声明和客户端，不能当作定理数或设施完成率。逐声明公理检查只出现 `propext`、`Classical.choice`、`Quot.sound` 的子集。[独立复核](audit/r59/independent.zh-CN.md) · [机器摘要](audit/r59/independent-summary.json) · [逐声明记录](audit/r59/all-declarations.jsonl)

本次公开入口及普通客户端已在 Lean 4.36.0-rc2 下，以 `--trust=0`、禁用自动隐式参数和警告视作错误的设置编译通过。该检查复用公开依赖闭包内 502 个既有项目模块的对象及锁定上游缓存，没有重复编译历史证明，也不等同于从零重建全部公开源码。[公开入口实编记录](audit/public-r59/public-entry-smoke.json)

## 原规划仍待完成的工作

v1.4 第 4 节的 38 项设施与三个端到端基准尚未全部验收。主要缺口仍是一般光滑有界域上、对尺度与中心一致的完整补空间右逆；由原方程尺度行的首个非零项及联立余项控制构造共同零点；不同中心的双分量集中态及次线性或强不定系统的模型特定线性和非线性理论。三个基准的完整范围和命题 2.8 的整篇论文衔接也保留明确待证项。[41 项覆盖表](docsR59/SECTION4-R59.tsv) · [未完成项](docsR59/GAPS.tsv)

## 来源与许可

在根目录 LICENSE 所覆盖的范围内，使用者可为自己的非商业研究复制、修改代码，重新分发或商业使用须取得另行许可。文件或可识别部分已有的明确许可继续有效，包括 PDELib 贡献者在文件中授予的 Apache-2.0；第三方代码保留其上游条款。本次项目方授权公开 R59 自有源码，源码内历史“private research”字样记录开发阶段，不改变本版[公开说明](PUBLICATION.md)的适用范围。

52 个 HolomorphicAnosov 移植和 3 个 Navier–Stokes 私用移植继续只列出处，另有 9 个作者或分发依据待核实的历史文件未收录。本次未加入这些源码。[项目许可](LICENSE) · [第三方声明与致谢](THIRD_PARTY_NOTICES.zh-CN.md) · [R59 逐文件来源](provenance/R59/file-sources.tsv) · [未分发移植的上游出处](inventory/upstream-references.tsv)
