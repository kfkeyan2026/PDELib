# R56 to R59 · R56 至 R59 的版本关系

The complete historical R58 archive retained every file of the historical R56 source archive at the same path and with the same contents. The R58 public edition selected 1,352 production Lean files from that cumulative library. Its default import reached 468 local modules.

完整历史 R58 归档保留了历史 R56 源码包的全部路径和原始文件内容。R58 公开版从累积库筛选出 1,352 个生产 Lean 文件，默认导入涉及 468 个本地模块。

R59 preserves all 1,352 public R58 Lean files byte-for-byte. It adds 48 source modules from the verified R59 archive, also without changing their bytes, and a new `PDELibNextR59.Public` import-only entry. The 48 comprise 24 production modules, six restored December research modules, one full umbrella, 14 clients, two axiom-check entries and one independent-client module. Build and publication documents are revised for the new public selection.

R59 按原字节保留公开 R58 的全部 1,352 个 Lean 文件，按原字节加入已核验 R59 归档中的 48 个源模块，并新增仅包含导入的 `PDELibNextR59.Public`。48 个模块具体为 24 个数学实现、6 个恢复的 12 月研究模块、1 个完整汇总入口、14 个客户端、2 个公理检查入口和 1 个独立客户端。构建和公开说明按新的公开选择更新。

| Revision / 版本 | Added files / 增量 | Entry / 入口 |
| --- | ---: | --- |
| R56 paths retained in public R58 / 公开 R58 延续的 R56 路径 | 1,343 | [PDELibNextR56](../PDELibNextR56.lean) |
| R57 response / 响应分析 | 4 | [PDELibNextR57](../PDELibNextR57.lean) |
| R58 disk branch (four modules and their entry) / 圆盘分支（四个模块及其入口） | 5 | [PDELibNextR58](../PDELibNextR58.lean) |
| R59 verified mathematics and checks / 已核验数学与检查 | 48 | [Complete historical entry / 完整历史入口](../PDELibNextR59.lean) |
| R59 public import selection / 公开导入选择 | 1 | [Public entry / 公开入口](../PDELibNextR59/Public.lean) |

On 5 December 2026, the public edition lacked the weak-derivative module imported transitively by the full R59 entry. The subsequent spatial-potential pilot supplies that module. The [current inventory](../inventory/r59-module-status.tsv) lists local source availability for each archived R59 module. The [build guide](../BUILD.en.md) gives the commands for the default entry and the pilot client.

2026 年 12 月 5 日的公开版缺少完整 R59 入口间接导入的弱导数模块。随后的空间变势试点补齐了这一模块。[当前清单](../inventory/r59-module-status.tsv)逐项列出归档 R59 模块的本地源码依赖状态。[构建说明](../BUILD.md)列出默认入口和试点客户端的构建命令。

[R58 fixed commit / R58 固定提交](https://github.com/kfkeyan2026/PDELib/tree/3999c2ef209e0d1b65b341c83e4caca95f7f17e1) · [R59 version branch / R59 版本分支](https://github.com/kfkeyan2026/PDELib/tree/r59-2026.12.05) · [Source hashes / 源码校验值](../inventory/sources.tsv) · [Affected modules / 受影响模块](../inventory/optional-modules.txt)

[English changelog](CHANGELOG-R59.en.md) · [中文更新记录](CHANGELOG-R59.zh-CN.md) · [English build guide](../BUILD.en.md) · [中文构建说明](../BUILD.md)
