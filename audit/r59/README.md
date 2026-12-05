# R59 verification records / R59 核验证据

These are retained records from the independently checked private R59 build. They authenticate the 48 original R59 sources and the associated declarations and objects. The public edition preserves those 48 source files byte for byte. The records do **not** certify a fresh build of every module in the public edition: some historical dependencies are intentionally not distributed. See [public build instructions](../../BUILD.en.md) and [public inventory](../../inventory/sources.tsv).

The new `PDELibNextR59.Public` entry point is a public-edition wrapper, outside the original 48-module census. Its check is recorded separately. The original `PDELibNextR59` entry remains available as source, together with the modules that need omitted dependencies. Neither the 725 compiler-owned constant records nor the 48 replayed modules count completed infrastructure goals or 725 theorems.

`private-package-verification.json` records the final delivered archive hashes. Earlier replay receipts may name an earlier archive container; their object and source hashes identify the bytes replayed. The final package check confirms the 68 native objects against that replay. Intermediate diagnostic logs are retained for traceability; acceptance is determined by `independent-summary.json`, `ArchiveBase-acceptance.json` and the final package record, not by arbitrary individual trial logs. Paths and shell commands in historical logs describe the original verification environment. Temporary Lean census harnesses are not installed as public library modules.

此目录保留私用 R59 构建的独立核验原始记录。公开版的 48 个原始增量源码与核验源码逐字节相同。这些记录不能作为公开版全部模块已在全新环境成功构建的证据，因为部分历史依赖不随公开版分发。公开入口 `PDELibNextR59.Public` 是另加的导入包装，检查单独记录，不计入原来的 48 模块与 725 编译器归属常量统计。

最终归档哈希见 `private-package-verification.json`；较早的内核回执可能记录重新打包前的容器哈希，应以各自源码和对象哈希识别已重放的内容。最终包核对了相同的 68 个原生对象。历史试验日志保留供追溯，验收以独立汇总、ArchiveBase 回执和最终包记录为准。725 条记录包含定义、实例和编译器生成常量，不能称为 725 个定理。一般域右逆、约化闭合以及非同步、次线性或强不定集中分支等仍见 [未完成表](../../docsR59/GAPS.tsv)。
