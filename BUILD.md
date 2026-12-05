# 构建与核验 PDELib 生产源码

简体中文 · [English](BUILD.en.md) · [项目首页](README.md)

在源码根目录运行以下命令。第一条只需 Python 3，核对生产 Lean 源码与公开 SHA-256 清单，并检查 R58 默认入口的本地导入关系。第二条需要 Git 和 elan，会检查 Lean 版本及 Mathlib 的实际检出提交，再构建默认入口。[公开源码清单](inventory/sources.tsv) · [构建脚本](scripts/verify-r58.sh)

```sh
python3 tools/verify_source.py
bash scripts/verify-r58.sh
```

默认目标构建命令为 `lake build +PDELibNextR58:olean`。工具链固定为 Lean `4.36.0-rc2`，Mathlib 固定为 `1d2d28f3e26701df896ceae6d5f96e5fb8be4519`。首次构建需取得这些依赖，Lake 可复用匹配的本地缓存。[工具链](lean-toolchain) · [依赖锁文件](lake-manifest.json)

## 检查一个具体的 PDE 定理

默认入口编译成功后，可在 VS Code 中新建打开一个临时 Lean 文件，输入下列内容。第一条查询显示选定圆盘分支的完整声明；第二条追踪“该分支满足原弱方程”这一结果使用的公理。

```lean
import PDELibNextR58

#check PDELibNextR58.DiskSelected.exists_same_family_disk_branch
#print axioms PDELibNextR58.DiskSelected.branchField_weak
```

默认入口的 468 个本地模块全部收录。历史归档中，四个新数学模块和入口已有编译及内核核验记录，88 个实现声明及 19 个独立客户端根的公理遍历均只出现 `propext`、`Classical.choice`、`Quot.sound` 的子集。本次打包核对了生产源码、经整理的注释及导入关系，公开配置的全新编译仍待实测。另有 133 个保留的历史模块会直接或间接导入未分发文件。[受影响的历史模块](inventory/optional-modules.txt) · [上游出处](inventory/upstream-references.tsv) · [中文发布证书](docs/PDELib-Publication-Certificate.zh-CN.pdf)
