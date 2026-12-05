# PDELib

简体中文 · [English](README.en.md) · [R56 → R58 版本沿革](docs/Version-lineage.md)

PDELib 是面向扰动方法与非线性椭圆方程的 Lean 4 基础设施库。它汇集早期 PDELib 的函数空间、弱解、椭圆估计和算子理论，以及 PDELibNext 历次积累的线性化、非线性修正、有限维约化和具体 PDE 实例。当前公开源码以最近有编译与独立复核记录的累积版本 R58 为基线，共收录 1,352 个生产 Lean 模块及库入口，包含项目自写代码和许可允许分发的上游适配。

**复用本项目自有 Lean 代码时，请务必同时引用下列两篇研究来源，致谢论文作者，并注明使用了 PDELib R58。**

1. Qing Guo (2026). *Existence, relative Morse index and the number of positive multi-peak solutions to subcritical Hamiltonian systems*. [arXiv:2611.14899](https://arxiv.org/abs/2611.14899)
2. Qing Guo and Yixing Pu (2026). *Concentration of positive solutions to the planar Lane–Emden system with two large exponents*. [arXiv:2612.03324](https://arxiv.org/abs/2612.03324)

[两篇论文的 BibTeX](references.bib) · [全库公开证书（中文版 PDF）](docs/PDELib-Publication-Certificate.zh-CN.pdf) · [Project-wide publication certificate (English PDF)](docs/PDELib-Publication-Certificate.en.pdf)

## 可运行的数学入口

默认入口对应二维单位圆盘上的标量 Gelfand 问题。泡的中心固定于原点。沿选定参数分支，三个约化乘子同时为零，所得正解满足原方程 $-\Delta U=\ell\exp(U)$ 和零 Dirichlet 边界条件，并在原点发散。[R58 入口](PDELibNextR58.lean) · [实际投影](PDELibNextR58/Bubble/DiskProjection.lean) · [原方程状态](PDELibNextR58/Bubble/DiskState.lean) · [集中估计](PDELibNextR58/Bubble/DiskConcentration.lean) · [选定分支](PDELibNextR58/Bubble/DiskSelected.lean)

在项目根目录可先用 Python 核对公开源码，再用固定版本的 Lean 构建默认入口。

```sh
python3 tools/verify_source.py
bash scripts/verify-r58.sh
```

默认入口所需的 468 个本地模块全部收录，保留了 R58 的证明和导入关系。历史归档已有独立编译、内核与逐声明公理核验。本次打包核对了公开文件和导入关系。公开配置仍待全新环境实编。另有 133 个保留的历史模块直接或间接依赖未分发源码。[构建与复核说明](BUILD.md) · [受影响的模块](inventory/optional-modules.txt)

## 原规划及后续进展

v1.4 第 4 节列出 38 项基础设施目标和三个端到端基准，分别涉及亚临界 Emden–Fowler 弱解、小参数解与展开、主特征值对区域及系数的解析依赖。验收仍未全部完成。一般光滑有界域上移动中心的完整一致右逆、从原方程推出约化方程闭合、双分量集中态分支仍待证明。2026 年 12 月 2 日关于命题 2.8 的原子幂源与圆盘通量增量已有源码和数学审阅，缺少成功的 Lean 编译及内核记录，仍属独立研究草稿。

## 来源与许可

在根目录 LICENSE 所覆盖的范围内，使用者可为自己的非商业研究复制、修改代码，重新分发或商业使用须取得另行许可。文件或可识别部分如已明确标注原许可，继续适用原许可，包括 PDELib 贡献者在文件中授予的 Apache-2.0。第三方代码及适配保留其上游许可。52 个 HolomorphicAnosov 移植和 3 个 Navier–Stokes 私用移植只列出处，另有 9 个作者或分发依据待核实的历史文件暂缓收录。[项目许可](LICENSE) · [第三方声明与致谢](THIRD_PARTY_NOTICES.zh-CN.md) · [源码公开说明](PUBLICATION.md) · [逐文件来源](inventory/sources.tsv) · [未分发的上游移植出处](inventory/upstream-references.tsv)
