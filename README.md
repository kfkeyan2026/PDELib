# PDELib R58

简体中文 · [English](README.en.md)

PDELib 是面向扰动方法与非线性椭圆方程的 Lean 4 基础设施库。R58 基准在二维单位圆盘上构造了标量 Gelfand 方程的一支正解。集中中心固定于原点，Dirichlet 边值为零，约化方程的三个乘子均为零。

### 源码与验证范围

[R58 入口](PDELibNextR58.lean) 导入四份证明，依次给出[投影泡](PDELibNextR58/Bubble/DiskProjection.lean)、[原方程的解](PDELibNextR58/Bubble/DiskState.lean)、[集中估计](PDELibNextR58/Bubble/DiskConcentration.lean)和[所选分支](PDELibNextR58/Bubble/DiskSelected.lean)。证书记载的是 R58 原归档的核验结果。独立构建这些文件还需要历代 PDELib 模块和相应的 Lake 配置。一般光滑有界域上的移动中心分支、双分量系统的集中态分支仍待验证。

### 引用与致谢

**复用 PDELib 的 Lean 代码时，请务必同时引用下面两篇论文，致谢其作者，并注明使用了 PDELib R58。** 本库研究的问题和证明工具的设计源于这两项工作。

1. Qing Guo (2026). *Existence, relative Morse index and the number of positive multi-peak solutions to subcritical Hamiltonian systems*. [arXiv:2611.14899](https://arxiv.org/abs/2611.14899)
2. Qing Guo and Yixing Pu (2026). *Concentration of positive solutions to the planar Lane–Emden system with two large exponents*. [arXiv:2612.03324](https://arxiv.org/abs/2612.03324)

[中文证书 PDF](docs/PDELib-R58-Certificate.pdf) · [证书正文与第三方致谢](docs/PDELib-R58-Certificate.zh-CN.md) · [源码公开说明](PUBLICATION.md) · [两篇论文的 BibTeX](references.bib)
