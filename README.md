# PDELib R59

简体中文 · [English](README.en.md) · [R59 更新记录](docs/CHANGELOG-R59.zh-CN.md) · [R56 → R59 版本沿革](docs/Version-lineage.md)

PDELib 是面向扰动方法与非线性椭圆方程的 Lean 4 基础设施库。R59 在已公开 R58 的 1,352 个生产 Lean 文件之上，加入 48 个具有编译和独立内核记录的 R59 源模块，以及一个面向公开依赖的汇总入口，共 1,401 个 Lean 文件。48 个模块包括 24 个数学实现、6 个恢复并核验的研究模块、1 个原汇总入口和 17 个应用或检查模块。R58 的公开 Lean 文件保持原字节；本版更新说明、构建配置、来源清单和核验证据。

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
| 三个端到端基准的扩展 | [三维三次弱解的零迹伸缩](PDELibNextR59/Benchmark/CubicZeroTraceDilation.lean)、[空间变势的全阶展开](PDELibNextR59/Benchmark/SpatialResolvent.lean)、[非仿射加权区间谱](PDELibNextR59/Benchmark/WeightedInterval.lean) | 新模型扩展旧基准，不替代 R58 已有的更广指数或反应范围。前两项的公开构建仍受缺失历史依赖影响。 |

## 使用与验证

```sh
python3 tools/verify_source.py
bash scripts/verify-r59.sh
```

公开默认入口为 `import PDELibNextR59.Public`，导入 R58 及公开源码依赖齐全的 26 个 R59 数学模块，共涉及 503 个本地模块。原完整入口 [PDELibNextR59.lean](PDELibNextR59.lean) 按归档原字节保留；其中部分基准仍依赖未分发的历史源码。全部公开文件中有 141 个模块受缺失依赖直接或间接影响，其中 8 个来自本次 R59 增量。[源码清单](inventory/sources.tsv) · [R59 逐模块状态](inventory/r59-module-status.tsv) · [受影响模块](inventory/optional-modules.txt) · [公开包检查记录](inventory/r59-public-check.json)。具体构建条件、公开入口检查和历史核验证据的区别见[中文构建说明](BUILD.md)。

R59 的历史独立核验覆盖 48 个模块，其中 45 个拥有声明；逐模块归属共记录 725 个编译器常量，去重后为 724 个名称。常量计数包含定义、实例、辅助声明和客户端，不能当作定理数或设施完成率。逐声明公理检查只出现 `propext`、`Classical.choice`、`Quot.sound` 的子集。[独立复核](audit/r59/independent.zh-CN.md) · [机器摘要](audit/r59/independent-summary.json) · [逐声明记录](audit/r59/all-declarations.jsonl)

本次公开入口及普通客户端已在 Lean 4.36.0-rc2 下，以 `--trust=0`、禁用自动隐式参数和警告视作错误的设置编译通过。该检查复用公开依赖闭包内 502 个既有项目模块的对象及锁定上游缓存，没有重复编译历史证明，也不等同于从零重建全部公开源码。[公开入口实编记录](audit/public-r59/public-entry-smoke.json)

## 原规划仍待完成的工作

v1.4 第 4 节的 38 项设施与三个端到端基准尚未全部验收。主要缺口仍是一般光滑有界域上、对尺度与中心一致的完整补空间右逆；由原方程尺度行的首个非零项及联立余项控制构造共同零点；不同中心的双分量集中态及次线性或强不定系统的模型特定线性和非线性理论。三个基准的完整范围和命题 2.8 的整篇论文衔接也保留明确待证项。[41 项覆盖表](docsR59/SECTION4-R59.tsv) · [未完成项](docsR59/GAPS.tsv)

## 来源与许可

在根目录 LICENSE 所覆盖的范围内，使用者可为自己的非商业研究复制、修改代码，重新分发或商业使用须取得另行许可。文件或可识别部分已有的明确许可继续有效，包括 PDELib 贡献者在文件中授予的 Apache-2.0；第三方代码保留其上游条款。本次项目方授权公开 R59 自有源码，源码内历史“private research”字样记录开发阶段，不改变本版[公开说明](PUBLICATION.md)的适用范围。

52 个 HolomorphicAnosov 移植和 3 个 Navier–Stokes 私用移植继续只列出处，另有 9 个作者或分发依据待核实的历史文件未收录。本次未加入这些源码。[项目许可](LICENSE) · [第三方声明与致谢](THIRD_PARTY_NOTICES.zh-CN.md) · [R59 逐文件来源](provenance/R59/file-sources.tsv) · [未分发移植的上游出处](inventory/upstream-references.tsv)
