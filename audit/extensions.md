# 直径 6 续证复核记录

**总命题待证。** 基线为 [ff1a0e8](https://github.com/Jin-cpu/graceful-diameter-6-trees-lean4/tree/ff1a0e8ffcf65d441c9aae307274577e113f1bbf)。本次保留了原生成器、验证器、七家族构造器和所有原 Lean 模块。工作分支新增独立的构造器、证书、审计入口与四个证明模块。数学论证见 [extensions.md](../proofs/extensions.md)。

> 本文记录提交 `c8b6707` 的历史结果。后续[定理 G](../proofs/lobster.md)覆盖了当时剩下的全部 6 个双长分支输入。此后[定理 H](../proofs/odd_span.md)及其逐点判据又覆盖 6 个输入。最新[运行记录](span_runs.txt)和[未覆盖输入](span_residuals.jsonl)对应统一构造器。

## 1. 严格审计

本次运行使用 Python 3.12.16。`baseline` 统计原仓库覆盖数。`direct` 已包含这部分，另计新增直接公式。`symbolic` 是使用离线推导的符号证书额外完成的树数，二者之和为通过数。每个已覆盖输入均执行四次独立检查，分别对原图及重编号、打乱边顺序和方向的图，检查顶点标号映射与输出标号边集。后者额外要求显式树同构。两种模式均指定直径为 6。所有已返回的标号均有效，未覆盖输入单列。

| 输入组 | 总数 | baseline | direct | symbolic | 通过 | 未覆盖 |
|---|---:|---:|---:|---:|---:|---:|
| 6 至 17 边全部非同构树 | 21,667 | 9,287 | 15,490 | 6,177 | 21,667 | 0 |
| 18 边全部非同构树 | 18,677 | 6,373 | 11,494 | 7,183 | 18,677 | 0 |
| 19 边全部非同构树 | 33,409 | 10,237 | 19,457 | 13,952 | 33,409 | 0 |
| 6 至 19 边合计 | 73,753 | 25,897 | 46,441 | 27,312 | 73,753 | 0 |
| 原对抗集，最大 1,053 边 | 1,179 | 544 | 877 | 153 | 1,030 | 149 |

对抗集通过率为 87.36%。[未覆盖清单](extension_residuals.jsonl) 每行保留输入编号、所属族、边数、中心叶数和分支子女的叶数。全零分支是浅星，长分支中的零是同层叶子。149 个未覆盖输入中，9 个为完整树，6 个只有两个长分支。例如，`adv_prop1_non_alpha_1119` 是四支分别为 $[1,1],[1,3],[3,5],[5,7,9,11]$ 的 60 边完整树。`adv_random_seeded_1050` 有两个长分支 $(1;1,3,4),(2;1,2,3)$，浅星大小 $1,1,3,4$，另有三个中心叶。当前方法还不能统一处理这些树。未覆盖树没有被判定为反例。

定理 F 新覆盖了 `adv_all_even_branches_0369`（五支均为 $[1,2]$）与 `adv_all_even_branches_0393`（五支均为 $[2,3]$）。两种局部树分别有 5 条和 7 条边，均无法用第 5 节的等宽复制处理。对全部 15 行四分支公式逐项检查后，又对 $D=3,5,\ldots,35$ 的全部分支类型计数组合作了 8,772 次实例化。双星分支根取零的除数判据与 $4\le N\le16$ 的 49 组无序星大小对的穷举结果完全一致。

## 2. 八个交接实例

| 长分支或参数 | 边数 | 在本次运行中的分支 |
|---|---:|---|
| $[1,1]$ 三支 | 15 | `center_repeat` |
| $[1,3],[5,7],[9,11]$ | 45 | `pairs_odd` |
| $[2,4],[2,6],[2,8],[2,10]$ | 48 | `center_gap` |
| $[2,4,6],[2,4,8],[2,6,8],[4,6,8]$ | 76 | `lift_three` |
| $m_i=(3,3,4,4,4,4)$，星大小全为 2 | 72 | `center_six` |
| $[2,4,6],[2,4,6,8,10]$ | 52 | `center_shift` |
| $[1,3],[2,4,6]$ | 23 | `spine_offsetLift` |
| $(2;1,3),(2;2,4)$ | 20 | `center_bilateral` |

每个实例都由直接公式完成。前两个实例也用 Lean 直接构造了 `Diam6Tree`，同时核验直径和标号存在性。第一例有三个中心边、六个第二层边和六个第三层边，故边数为 15。

## 3. 如何复现

在仓库根目录执行。原对抗集仍有缺口时，`audit_extensions.py` 会完整打印统计并以 **退出码 1** 报告全局门槛未通过。无效标号、同构失败、缺少证书等错误会立即抛出异常。额外的 18、19 边验证按 `--extra 19` 单独列出。原审计器及其预期范围未作修改。

```bash
python audit/check_pendant.py
python audit/stress_extensions.py
python audit/audit_extensions.py --extra 19 --residuals audit/extension_residuals.jsonl
python audit/check_extension_lean.py
```

Python 接口与原仓库相同。`classify_theorem_case` 的结果描述执行路线，不能据此推断该路线已经由 Lean 形式化。没有适用的构造时，前者返回 `None`，构造函数抛出 `ValueError`。

```python
from proofs.extended_labeling import classify_theorem_case, construct_graceful_labeling
from audit.verify_graceful import verify_graceful_labeling

edges = [(0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (5, 6)]
assert classify_theorem_case(edges) is not None
labels = construct_graceful_labeling(edges)
assert verify_graceful_labeling(edges, labels, expected_diameter=6).valid
```

`audit/check_pendant.py` 重放 75,109 条基本规则和 479 条补充规则。程序直接核查代数恒等式，不依赖发现规则的过程。`audit/stress_extensions.py` 对基本规则作 150,218 次数值实例化，另对 $M\le8$ 的 1,119 类完整树作 2,238 次实例化。还包括 6,120 例全偶、500 例奇数分支全奇、5,050 例双分支全奇，以及移位、空位、混合列、根零除数判据等单独构造测试。这些测试存在重叠，未计入上表的非同构树数。

**关于搜索。** 运行时构造器不使用求解器、回溯或候选标号试错。`pendant.py` 明确读取外部规则。规则是带自由变量的骨架排列和访问字，发现时用过离线枚举与回溯。三个运行时 Python 模块均通过原 AST 检查，AST 通过本身无法证明无外部表依赖。部分短转移字也借助离线枚举得到，已在证明中明确列出，可以用位移公式逐项验算。若排除外部证书表，可单独考察直接公式的覆盖数。两张表可用下面的命令单独重新生成并逐字节比对，需要支持 C++17 的 g++。本次重建完全一致。

```bash
python certificates/discovery/reproduce.py
```

## 4. Lean 检查边界

使用 Lean 4.36.0。四个新增文件合计 619 行，直接依赖原 `Basic.lean`。在原始工程内按模块构建通过，`check_extension_lean.py` 核验 21 条公开定理，公理全部落在 `propext`、`Classical.choice`、`Quot.sound` 内。原仓库的禁用词扫描覆盖 17 个 Lean 源文件，结果为零。三个具体实例见 [extension_witnesses.lean](extension_witnesses.lean)。

| Lean 声明，省略 `GracefulDiam6.` 前缀 | 实际证明的内容 |
|---|---|
| `IntervalCover.graceful` | 顶点标号及父边差值同时满射足以推出原优雅标号定义 |
| `EndpointLift.attach_star_at_endpoint` | 指定分支根位于端点时可增加一个星和任意多个同层叶子 |
| `ThreePairs.Params.three_pairs_graceful` | 七个自由参数的三个双星分支族 |
| `OpenCut.graceful_of_open_cut` | 骨架秩和剩余区间均已实现时，开区间构造充分 |

**整库复核限制。** 在原工程运行完整 `lake build` 时，原有的大模块 `Stage2.lean` 编译进程被终止，退出码 137。单线程复试同样未能完成。为核查与旧结论的兼容性，在单独副本里按段拆开 `Stage2`、`Theorems1`、`Theorems1B`，将跨段私有声明改为带唯一前缀的可见声明。该副本完成 62 个构建任务，旧非空实例及新增实例均通过。在该副本中按未拆分的源码名提取的 281 条公开定理逐项检查了公理，均通过。拆分副本与原文件布局有差异。新增四模块的验证不依赖拆分。可用下面的命令准备同一副本，目标目录须尚不存在。

```bash
python audit/staged_lean.py staged-lean
cd staged-lean
lake build
lake env lean ../audit/_lean_nonvacuity_test.lean
lake env lean ../audit/extension_witnesses.lean
cd ..
python audit/check_extension_lean.py --staged staged-lean
```

详细输出见 [运行记录](extension_runs.txt)。全部直径 6 树的 Lean 定理尚未建立。
