# 构建与核验 PDELib R59

简体中文 · [English](BUILD.en.md) · [项目首页](README.md)

在仓库根目录运行以下命令。第一条需要 Python 3，核对公开 Lean 文件的 SHA-256、源目录映射和本地导入关系。第二条需要 Git、elan 及锁定的依赖，检查 Lean 和 Mathlib 的实际版本后构建公开默认入口。

```sh
python3 tools/verify_source.py
bash scripts/verify-r59.sh
```

公开入口模块为 `PDELibNextR59.Public`，Lake 默认库目标为 `PDELibR59Public`，也可直接运行 `lake build +PDELibNextR59.Public:olean`。工具链固定为 Lean `4.36.0-rc2`，Mathlib 固定为 `1d2d28f3e26701df896ceae6d5f96e5fb8be4519`。首次安装须取得锁文件中的依赖，并可用 `lake exe cache get` 获取相符的 Mathlib 缓存。[工具链](lean-toolchain) · [依赖锁文件](lake-manifest.json) · [构建脚本](scripts/verify-r59.sh)

## 公开入口与完整历史入口

公开入口在保留 `PDELibNextR58` 的基础上，汇集 26 个 R59 数学模块（20 个新实现及 6 个恢复模块），其本地源码依赖闭包包含 503 个模块。它包含实际圆盘源质量、平移缩放后的圆盘解、同步耦合集中态、横向估计、命题 2.8 的原子源与通量构件，以及加权区间主特征值族。

完整历史入口 `PDELibNextR59` 也随库保留，但它还导入受缺失历史依赖 `PDELib.FunctionSpaces.WeakDerivative.Basic` 影响的三次弱解伸缩和空间变势展开。相关证明源码公开不等于其全部依赖已分发。受影响模块共 141 个（历史 133 个，本次 8 个）；完整范围见[影响清单](inventory/optional-modules.txt)与[R59 模块状态](inventory/r59-module-status.tsv)。请按清单选择具体目标。原 R58 入口及 `scripts/verify-r58.sh` 仍可使用。

`research/atomic` 和 `research/flux` 由 Lake 注册为独立源根，保留 `AtomicPowerSource`、`DiskEnergyFlux` 等原模块名。客户端和公理检查也有各自的目标；无需手工改写 import。[R59 源映射](audit/r59/source-map.tsv) · [公开源码校验清单](inventory/sources.tsv)

## 检查一个实际 PDE 声明

公开入口编译成功后，可在临时 Lean 文件中查询：

```lean
import PDELibNextR59.Public

#check PDELibNextR59.Coupled.DiskBranch.exists_concentrating_pair
#print axioms PDELibNextR59.Coupled.DiskBranch.exists_concentrating_pair
#check PDELibNextR59.TranslatedDisk.measure_limit
```

`exists_concentrating_pair` 的两个分量是同步同心的指数系统解。`measure_limit` 的集中点是选定圆盘的几何中心。声明中的量词和假设限定其用途。

## 核验记录的范围

R59 私用归档已有 48 个源模块的严格编译识别与内核重放记录，其中 45 个拥有声明。逐模块归属记录了 725 个编译器常量，去重后为 724 个名称，公理仅为 `propext`、`Classical.choice`、`Quot.sound` 的子集。计数包含定义、实例、生成的辅助声明和客户端。独立复核还用自造公理和 `sorry` 做了拒绝对照，并检查了具名数学实例。[独立复核](audit/r59/independent.zh-CN.md) · [逐声明结果](audit/r59/all-declarations.jsonl) · [内核日志](audit/r59/kernel/) · [核验摘要](audit/r59/independent-summary.json)

本次公开入口和普通客户端已用 Lean 4.36.0-rc2、`--trust=0 -DautoImplicit=false -DwarningAsError=true` 编译通过。隔离检查只恢复了 503 项公开源码闭包中 502 个既有项目模块的对象，并使用锁定的上游缓存。Lake 对 48 个归档模块和新公开入口的源路径查询均与清单一致。普通客户端查询 `RobinReciprocity.actual_rows_tendsto` 的公理时只得到三个标准公理。[编译记录](audit/public-r59/public-entry-smoke.json)

上述检查没有重复编译已核验的历史证明，也不是对全部公开源码作无缓存的从零重建。历史归档记录还包括公开版未分发的依赖，不能据此声称所有公开目标都能缺省构建。公开分发的检查结果及适用范围见[机器记录](inventory/r59-public-check.json)，数学上的未完成项见[研究边界](docsR59/GAPS.tsv)。
