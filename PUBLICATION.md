# PDELib 源码公开说明

简体中文 · [English](PUBLICATION.en.md) · [项目首页](README.md)

项目方授权在 `kfkeyan2026/PDELib` 发布其自有 Lean 源码以及经逐文件核实允许分发的第三方代码。根目录 LICENSE 允许使用者为自己的非商业研究复制、修改其覆盖的项目原创部分。重新分发原版或修改版、商业使用均须另行取得许可。已经有明确许可的文件和可识别部分继续适用已有条款，包括 PDELib 贡献者在文件中授予的 Apache-2.0。部分自写文件保留了开发阶段的私用标注，本次公开的适用范围见本说明及项目许可。第三方文件及适配保留各自的上游许可、版权声明和适用的 NOTICE。[项目许可](LICENSE) · [第三方许可与致谢](THIRD_PARTY_NOTICES.zh-CN.md) · [逐文件来源、公开文件摘要及许可](inventory/sources.tsv)

R59 公开版保留原公开 R58 的全部 1,352 个生产 Lean 文件，加入 48 个已核验的 R59 源模块，并提供单独的公开汇总入口。新增模块包括数学实现、恢复的研究构件及其客户端和检查文件，其源码字节与已核验的 R59 归档一致。新汇总入口明确列出依据公开依赖所作的选择。来自 LE1010、Planar1011 和 MultiPeak 三个早期论文工程的 14 个文件，项目方已确认拥有公开权或已获全体权利人授权。HolomorphicAnosov 的 52 个直接移植及 Alpöge–Buckmaster Navier–Stokes 的 3 个私用移植仅列出处。另有 9 个历史文件仍待核实作者或分发依据。[早期工程来源](inventory/earlier-projects.tsv) · [55 项上游出处](inventory/upstream-references.tsv)

发布后的弱导数试点新增三个模块，其中一个收录了按 Apache-2.0 许可从 Tau Ceti 选用的八个声明，另两个是项目原创的接入模块。历史源码与试点增量分别记录出处。[逐文件来源](inventory/sources.tsv) · [Tau Ceti 致谢](THIRD_PARTY_NOTICES.zh-CN.md)

## 研究来源与引用

复用 PDELib 自有 Lean 代码时，请务必同时引用并致谢以下两篇论文及其作者，并注明所用版本。两篇论文为本库面向扰动方法和非线性椭圆分析的研究问题及设计提供了基础。

1. Qing Guo, *Existence, relative Morse index and the number of positive multi-peak solutions to subcritical Hamiltonian systems*, 2026. [arXiv:2611.14899](https://arxiv.org/abs/2611.14899)
2. Qing Guo and Yixing Pu, *Concentration of positive solutions to the planar Lane–Emden system with two large exponents*, 2026. [arXiv:2612.03324](https://arxiv.org/abs/2612.03324)

可在致谢中写道，“本文使用了 PDELib R59 的 Lean 基础设施。我们感谢 Qing Guo（arXiv:2611.14899）以及 Qing Guo 和 Yixing Pu（arXiv:2612.03324）的研究工作。”请同时将两篇论文列入参考文献。[BibTeX](references.bib)

## 发布证书与核验范围

[全库公开证书（中文版 PDF）](docs/PDELib-Publication-Certificate.zh-CN.pdf) · [Project-wide publication certificate (English PDF)](docs/PDELib-Publication-Certificate.en.pdf)

证书列出 R59 的公开范围、研究来源及上游作者的贡献。[构建说明](BUILD.md)区分 48 个 R59 归档模块的编译与内核记录，以及公开入口的检查。本次不再分发完整私用归档；R58 已排除的源码继续排除，即使新公开证明间接导入这些文件。[R59 更新记录](docs/CHANGELOG-R59.zh-CN.md) · [公开依赖限制](inventory/optional-modules.txt) · [中文证书文本](docs/PDELib-Publication-Certificate.zh-CN.md) · [English certificate text](docs/PDELib-Publication-Certificate.en.md)
