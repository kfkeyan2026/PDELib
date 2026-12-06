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

完整历史入口 `PDELibNextR59` 还导入三次弱解伸缩与空间变势基准。原先缺少弱导数依赖的 8 个 R59 归档模块现已补齐，因此全部 48 个归档模块的本地源码依赖均已齐全，下列记录涵盖空间变势、三次伸缩基准及其原有客户端。全库仍有 36 个模块缺少源码依赖。[影响清单](inventory/optional-modules.txt) · [R59 模块状态](inventory/r59-module-status.tsv)

`research/atomic` 和 `research/flux` 由 Lake 注册为独立源根，保留 `AtomicPowerSource`、`DiskEnergyFlux` 等原模块名。客户端和公理检查也有各自的目标；无需手工改写 import。[R59 源映射](audit/r59/source-map.tsv) · [公开源码校验清单](inventory/sources.tsv)

## 弱导数接入试点

在仓库根目录使用 Git、elan 和 Python 3。脚本通过 Lake 构建五个试点模块，然后输出 JSON 报告。首次检出时，第一条命令获取锁定的依赖及其 Mathlib 缓存。

```sh
lake exe cache get
python3 tools/audit_spatial_pilot.py
```

桥接定理证明，在开集上，Tau Ceti 的坐标方向弱导数等价于坐标分部积分恒等式加上函数及其导数在该开集上的局部可积性。PDELib 的原接口要求二者相对于限制测度在环境空间中局部可积，包括边界点附近，由此可推出桥接定理所需条件。弱偏导的唯一性调用移植的上游定理。原有客户端检验了圆盘上带不连续有界势的非零弱解。公理检查仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。[坐标接口](PDELib/FunctionSpaces/WeakDerivative/TauCetiBridge.lean) · [上游来源与致谢](THIRD_PARTY_NOTICES.zh-CN.md) · [编译和公理记录](audit/spatial-pilot/verification.json)

## 三维三次方程的伸缩

1. 在 ℝ³ 的非空有界开集 Ω 上，山路定理给出 −Δu = u³ 的一个非零、几乎处处非负的 H¹₀(Ω) 弱解。对每个 r > 0，伸缩解 uᵣ(x) = r⁻¹u(x/r) 的弱梯度为 r⁻²∇u(x/r)，其 Dirichlet 能量和四次幂积分各为原值的 1/r。山路值的刻画在原域上成立。[CubicDilation](PDELibNextR59/Benchmark/CubicDilation.lean)
2. 在 ℝ³ 的任意开集上，设 u ∈ H¹₀，且三次弱方程对所有紧支光滑测试函数成立。临界嵌入给出 u ∈ L⁶，从而 u³ ∈ L²。利用紧支光滑测试函数在 H¹₀ 中的稠密性，可将方程推广到每个 H¹₀ 测试函数。所需逼近序列由零迹空间的定义给出。[CubicEnergyTests](PDELibNextR59/Benchmark/CubicEnergyTests.lean)
3. 对光滑逼近序列作同一伸缩，得到 uᵣ ∈ H¹₀(rΩ)。两个原有客户端均取单位球和 r = 2。第一个检验紧支测试下的方程，以及伸缩后的梯度能量等于原四次幂积分的一半。第二个检验零迹、全部能量测试下的方程，以及伸缩后的四次幂积分为正且恰为原值的一半。[CubicZeroTraceDilation](PDELibNextR59/Benchmark/CubicZeroTraceDilation.lean) · [两倍球客户端](reviewR59/Benchmark/CubicDilation.lean) · [零迹客户端](reviewR59/Benchmark/CubicZeroTraceDilation.lean)

公开构建覆盖 50 个本地模块。在 R59 固定工具链上，从源码编译了 20 个模块，其中包括全部五个目标。其余 30 个模块的源码和编译产物 SHA-256 均与此前的空间变势试点记录一致，因而复用。按上文顺序，三个基准模块分别核查了 36、2 和 11 个内核声明，两个客户端各核查了 1 个。全部 51 个声明的名称和传递公理集合均与归档记录一致，只检出 `propext`、`Classical.choice` 和 `Quot.sound`。[验证记录](audit/cubic-dilation/verification.json)

准备好固定版本的依赖后，在仓库根目录运行三次伸缩基准的检查命令。

```sh
python3 tools/audit_spatial_pilot.py --suite cubic
```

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
