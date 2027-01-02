# Superdock 6.2 的剩余命题

目标为 `∀ T : Diam6Tree, SD62.Hyp T → SD62.Result T`。直径六优雅树猜想仍是更大的目标。这里还要求中心标号为零。[原定义](../lean/GracefulDiam6/Superdock62Grid.lean)中，`Hyp` 指中心度为奇数且恰有四个邻点的子女数为偶数。`Result` 同时要求直径六和中心零优雅标号。[统一入口](../lean/GracefulDiam6/Superdock62Unified.lean)证明 `Covered T → Hyp T ∧ Result T`。证明各区的 `Result` 也可以直接完成目标。

## 不交分区与证据

把中心的一条枝记作一行，依次写出各二层点的子女数。`[]` 是中心叶，`[0,0]` 是浅枝，`[1,0]` 是含二层叶的深枝。后两者均占一条非空偶长行。`Diam6Tree` 至少有两条深枝。下称“全正”指每条**非空**行的每一项都正，等价于没有浅枝且没有二层叶。令 $r$ 为中心叶数，$D$ 为非空行数，$K$ 为 $D$ 加所有正项个数。按行长分组得到 $E$ 条偶长非空行和 $O$ 条奇长行。

[Partition.part_iff 与 target_iff](../lean/GracefulDiam6/Superdock62Partition.lean) 已由 Lean 验证。对固定 $r$，$E+r=4$ 且 $O$ 为奇数，等价于原假设加中心叶数恰为 $r$。正向由原计数减去空行，逆向由 $\deg(c)=4+O$。因此 $0\le r\le4$ 且 $D\equiv1-r\pmod2$。总目标等价于五个 `Goal r` 的合取。

表中“未证”均在本行分区前提下理解。精确待证式可统一写成 `∀ T, Part T r → ¬ Covered T → Result T`，与 `Goal r` 等价。为区分纸面结论和形式化，若仅问数学上的剩余范围还可加 $K>11$。各结构定理有交集，表中不相加其命中数。

| $r$ | 必要且充分的行数条件（附固定 $r$） | 已有一般结果，均有 Lean 定理 | 仍需推出 `Result` 的范围 | 最小压力例，见下方口径 |
| --- | --- | --- | --- | --- |
| 0 | $E=4$，$O=1,3,\ldots$ | `complete` 覆盖全正，另有 `nonempty`、`oddOdd`、`mixedSquare` 及 `gapLift`（`arch_zeros` 含偶浅枝 `starsB=[2s]` 与二层叶）等 | 有零项且现有条件未覆盖的四条偶长行及任意多奇长行 | 17 边，$K=8$，`[0],[0,0]×2,[0,1],[1,1]` |
| 1 | $E=3$，$O=1,3,\ldots$ | `onePositive` 覆盖全部全正行，另有 `mixedSquare`、`gapLift`（`arch_zeros`）等构造 | 只剩含零项且现有条件未覆盖的情形 | 15 边，$K=7$，`[],[0],[0,1]×3` |
| 2 | $E=2$，$O=1,3,\ldots$ | `twoPositive` 覆盖全部全正行，`quadCutR2` 另处理特定含零族 | 只剩含零项且现有条件未覆盖的情形 | 13 边，$K=6$，`[]×2,[0,0],[1],[1,1]` |
| 3 | $E=1$，$O=1,3,\ldots$ | `threePositive` 覆盖全部全正行，另有 `shifted` 及 `gapLift`（`duoEO_zeros`、`relayEO_zeros_r3` 无界度 $D=2q+7$ 跨 $q+3$ 枝吸零）等 | 只剩含零项且现有条件未覆盖的情形 | 12 边，$K=4$，`[]×3,[0,0,1],[0,1]` |
| 4 | $E=0$，$O=3,5,\ldots$ | `fourComplete`、`four_uniform`、`four_even_pivots`、`quadCutR4`、`doubleGapExtAll`、`stage1D`（及端帽库 `Superdock62TerminalCaps`）等 | 含零项，正项奇偶混合，$q$ 奇且不满足现有充分条件 | 30 边，$K=12$，`[]×4,[2]×2,[1,0,0]×2,[1,1,2]` |

这里 $q$ 数正奇星个数为偶数且有正偶星的行。详见[各项定理与假设](superdock62_lean.md)。$r=4$ 时 $O=1$ 被两条深枝的要求排除。

* $K\le11$ 的 [27,844 种归约](superdock62_return.md) 是计算机辅助的一般证明，星的叶数和可提升的零项数无上界，尚未整合成同范围的 Lean 定理。
* 前四行在中心度五、至多 18 边的全部无序输入中，按边数和排序后的行取原两列 `build` 首个未命中者。运行 `python -B audit/check_sd62_boundaries.py` 可重现。两列依次命中 23/32、155/215、552/692、420/620。独立切割 `small_core_edges` 给出全部 1,559 个标号，逐例从边表重建树并验证差集。
* 第五行用 `python -B audit/check_superdock62_three.py --frontier`。五条非空行的正奇星数、正偶星数分别在 0 到 2，零项数在 0 到 3，共 26,248 组。`four_leaf_edges` 未命中 344 组，其中 315 组 $K>11$。在后者中取最小者，`_insert` 已独立给出并验证标号。
* 上述压力例只定位既有构造器的边界。它们都有解。限制构造器未命中、整个指定模型无解和原猜想反例需要分别证明。

## 归约路线

[reduce_pairs](../lean/GracefulDiam6/OddDegreeFull.lean) 已证明可以固定任意其余行 $F$，只在全正奇长行组 $P$ 中剥成对的行。若任意 $n\ge3$ 条同类行与 $F$ 在每个允许的入口、任意平移下都能构造两列结尾，则 $|P|=n+2m$ 的情形也成立。固定组允许空行和零项。允许入口的精确条件是 `Allowed i F P`。普通入口没有限制，偏移入口且固定组所有项都奇时，要求 $|P|\ge3$ 且 $P$ 含偶项。含零行不能按全奇处理。

1. 若 $P$ 有偶项，保留一条含偶项的行。其余至少四条按 `pivot` 二分，取同类两条。每次 $m$ 减一，秩平移增加一。
2. `tip` 和 `paired` 把两条行做成可支付的前缀。若剩余全奇，保留条件保证剥除前也全奇，`Piece.dry` 保证入口不变。这排除了从普通入口误入不允许的偏移入口。
3. 当 $m=0$，必须证明末段对所有允许入口及任意平移都成立。`Solved.prepend` 复原前缀，`Solved.reorder` 复原行的多重集，`Solved.zero` 在原图上得到中心零。若只保留部分中心叶，可用 `add_leaves` 恢复其余叶。
4. $r=1,3$ 的全正情形共有 $O$ 奇。当 $O\ge3$ 时取 $n=3$。[Last.apply](../lean/GracefulDiam6/Superdock62Reduce.lean) 已形式化归约与回升。$r=1$ 的固定组为一个空行加三条正偶长行，末段已证明。$r=3$ 可以保留一个或三个空行加一条正偶长行。下文用指定前缀、取回一对和四种切割完成该区。$O=1$ 单独处理。

### 可指定的前缀与固定两列的边界

[Prefix.lift](../lean/GracefulDiam6/SD62Prefix.lean) 允许事先指定要删掉的 $2m$ 条全正奇长行。记 $s$ 为这部分的正偶星总数。它们可按相同枢轴配对当且仅当 $s$ 为偶数。每对都消耗偶数颗偶星，反过来两类枢轴的行数都是偶数，故能各自配完。普通、偏移入口分别记为 0 和 2。剥完后，平移增加 $m$，入口加 $s$ 再模四。后者由 `Pairs` 的两个构造直接归纳，奇星对不改入口，偶星对翻转入口。后面的固定行和要保留的中心叶数可以在计算入口之后再选。若剥离时保护一条含偶星行，而留下的奇长行已全是奇星，则所剥部分也全是奇星，普通入口保持不变，即使固定偶长行中有偶星也成立。

不能把 `Last z 1 3` 当作原命题的必要条件。取三片中心叶、行 $[a,a]$ 和三条 $[3-a]$，其中 $a=1,2$。在保留 $z=1,3$ 片中心叶、根秩依次为 $n,1,n-1,2,\ldots$、二层各取两端连续槽位且支付入口为标准角点的模型中，空余边差下端必为 3。若保留三片，根边已用掉边差 3。若保留一片，二层五条边必须恰好给出 $n-3,\dots,n-7$。枚举两个起始方向和全部 $5^5$ 个归属字，满足重数和差集的只有高端先读的 `10143`、`10323`。两例的叶数序列依次为 `12122,22121` 和 `21211,11212`。即使允许任意排列剩余叶子，四个序列都没有解。运行 `python -B audit/check_sd62_columns.py`，按最小未用标号枚举其所有尚有余额的父点，同时独立验证自由切割的两个实际标号。这里排除的只有指定布局。

### 一个中心叶，至少六条全正行

[sd62_one_leaf](../lean/GracefulDiam6/Superdock62One.lean) 由 `Partition.one_of_last` 与 `one_last` 推出。保留一个真实空行时，这条行既没有任何星，也没有插入点。三个正偶长行的代表 $(o,e)$ 取 $(0,2),(0,4),(1,1),(1,3),(2,0)$，三个正奇长行取 $(0,1),(0,3),(1,0),(1,2)$。每个坐标分别可增加任意非负偶数和四的倍数。偶长行中例如 $(2,4)$ 和 $(0,4)$ 都可从后者的适用代表扩张，选取时若 $e\equiv0\pmod4$ 且 $o>0$ 则可用 $(2,0)$。

[SDOneEntry](../lean/GracefulDiam6/SDOneEntry.lean) 将任意真实多重集归约为两组各取三次的可重复组合。普通入口有 $35\cdot20=700$ 类。偏移入口中，三条 $(2,0)$ 配三条 $(1,0)$ 的代表可能把所有实际偶星藏在增量中。由 `Allowed` 知确有偶星，故可从一条实际行取四颗，把一个 $(2,0)$ 升至 $(2,4)$ 或一个 $(1,0)$ 升至 $(1,4)$。其余 699 类无需调整，故偏移入口有 701 类。九个细分各把一个坐标对分成无增量、奇星增加至少两颗、仅偶星增加至少四颗。得到 1,419 条末段规则。

每条规则由 `Handles` 约束任意实际行和任意平移。第一步以 `Outline` 覆盖两端的精确差集，第二步在同一有序清单上支付每颗星。新证明用 16 段额外几何引理和既有的 23 种支付路径。[证书](../certificates/sd62_one.txt) 只记录有限代表和符号路径，不能单独推出无界结论。运行 `python -B audit/export_sd62_one.py` 逐字比对生成的 Lean 文件，`python -B audit/check_sd62_one.py` 独立核对覆盖、符号与 4,257 + 14,112 + 12 个实例。[Python 实现](superdock62_one.py) 以 `construct(rows)` 返回边表。`three_even_rows` 放宽中心叶数为任意正数，此时原假设不一定成立，仍能得到中心零。

从同一批边界例反查更自由的切割。若剥离留下了没有偶项的偏移入口，或某个末段只能在零平移下完成，即可否定相应的归约版本。单个支付字表未命中时，先检验切口和秩排列的必要条件，再决定是否推广。所有复核均为同一模型独立执行，未引入外部审稿人。

### 两个中心叶，任意多全正行

[two_leaves](../lean/GracefulDiam6/Superdock62Two.lean) 只需原假设、恰两片中心叶、无浅枝和二层叶。此时 $D$ 为奇数且至少三。$D\ge5$ 用 [even_rows](../lean/GracefulDiam6/OddDegreeEven.lean)。$D=3$ 时，若某条偶长行同时有奇星、偶星且长度至少四，直接用 `two_even`。其余偶长行的代表为 `201,022,042,110`，奇长行为 `103,013,123,033`。记号的前两位是奇星和偶星数，末位的低两位分别允许再增加任意对奇星和任意四元组偶星。

40 组中，38 组可用零个或两个空行作两列结尾。`022+201+103` 若奇长行含偶星，改为 `143`。`022+201+013` 若奇长行含奇星则改为 `213`，否则有至少五颗偶星时用 `052`，再否则若偶长全偶行至少有六颗星则把 `022` 改为 `062`。这给出 [42 条规则](../certificates/sd62_two.txt)。下述两个剩余族不需要继续按星数制表。

* [Twin.free](../lean/GracefulDiam6/SD62Twin.lean) 处理 $2a+2$ 颗奇星、$2b+1$ 颗奇星、$4h+2$ 颗偶星各一行。令 $m=2a+2b+4h+10$，$j=b+2h+3$，$t=j+a+1$。三条非空枝根为 $1,m,m-1$，中心叶占 $j,m-1-j$。切点为 $(t,t-1)$，余叶用 `(RU)^(b+1) (RUDRURLU)^h RRUU (RU)^a R`。
* [Pin.free](../lean/GracefulDiam6/SD62Pin.lean) 处理 $2s$ 颗奇星、两颗偶星、一颗偶星各一行，$s\ge1$。取 $m=2s+7$，切点为 $(s+2,s+1)$。同样的三个根下依次放 $4,\ldots,m-4$、$2,3$ 和 $m-3$。先固定边 $(2,m-2)$，使第一颗偶星剩下正奇数片叶，用 `RRULU (RU)^s`。此构造本身不需要中心叶。

这里 $m$ 是已放边数。把切点右侧标号平移尚待放置的叶数，相应地大边差恰好同量平移。[Built.close](../lean/GracefulDiam6/SD62Layout.lean) 在真实顶点上核对固定标号、边差和每个待放点的父标号，最后由支付路径填满两个空档。[Forest](../lean/GracefulDiam6/SD62Forest.lean) 和 [Free](../lean/GracefulDiam6/SD62Strip.lean) 负责重复行、星和叶的重数、原树行序和额外中心叶。故三枝结论不需要枝长或叶数上界。

运行 `python -B audit/export_sd62_two.py` 与 `python -B audit/check_sd62_two.py` 核对生成文件及 [Python 构造](superdock62_two.py)。独立复核了 126 次指定末段、5,400 棵三枝树、1,728 棵更多枝树和 164 次专门切割，最大 63,212 边。以上 7,418 次核验是回归测试。无界结论来自 Lean 证明。

### 一个中心叶，恰四条全正行

[one_leaf](../lean/GracefulDiam6/Superdock62Four.lean) 合并上述六枝以上结论与 `one_short`。在三条正偶长行和一条正奇长行的 $35\cdot4=140$ 类中，136 类直接调用两列。使用与三枝相同的三位记法，剩下四类按 [SDFourRoutes](../lean/GracefulDiam6/SDFourRoutes.lean) 细分。

1. `023+203+203+013` 中，若某个 `203` 有偶星就取 `243`，若 `023` 有奇星则取 `223`。末行若有奇星则取 `213`，若有至少五颗偶星则取 `053`。否则使用 Arch。
2. `023+043+203+103` 中，第三行按偶星非空、奇星超过两颗、其余三种情形分别取 `243,403,200`。末位零表示精确取值。
3. `023+023+203+103` 与 `043+043+203+103` 中，前两行有奇星就取出两颗。第三行若有偶星或超过两颗奇星，分别改为 `243` 或 `403`。第四行若超过一颗奇星或有偶星，分别改为 `303` 或 `143`。否则使用 Merge。

[Arch.free](../lean/GracefulDiam6/SD62Arch.lean) 的四行依次有 $2a+2$ 颗奇星、$2b+2$ 颗奇星、$4h+2$ 颗偶星和一颗偶星。令 $t=6+a+b+2h,m=2t$。四根依次占 $1,m,m-1,4$，中心叶占 $m-2$。切点 $(t,t-2)$，余叶路径 `UURURRU (RU)^(a+b) R (URLURUDR)^h UU`。

[Merge.free](../lean/GracefulDiam6/SD62Merge.lean) 的前两行有 $2a+2,2b+2$ 颗正偶星，行长模四同余，后两行分别有两颗奇星和一颗奇星。取 $t=4+a+b,m=2t+3$，四根为 $1,m-2,m,m-1$。切点 $(t,t-1)$。路径 `LURRURUDRU (RUDRURLU)^((a+b)/2) RR` 的第二步支付实际中心叶。两个内段在同一切口相接，因此 $a+b$ 为偶数就够了。

在这两个构造中，$m$ 为骨架边数。若 $k$ 为切点第二坐标，初始支付坐标必须是 $(t-k,m-t-k-1)$。省去末尾的减一会使 $m+1=x+y+2(k+1)$ 不成立。例如早期尝试的 $m=8,t=3,k=2$ 的起点 $(1,3)$ 就有这个问题，应当是 $(1,2)$。固定边差由 [Ranges](../lean/GracefulDiam6/SD62Ranges.lean) 分四种方向按区间计算。

[153 条两列末段](../certificates/sd62_four.txt) 复用 17 种支付。运行 `python -B audit/export_sd62_four.py`、`python -B audit/check_sd62_four.py` 核对生成文件和 [Python 构造](superdock62_four.py)。459 次指定末段、4,160 次公开接口及 300 次专门切割通过，最大 23,276 边。`three_even_positive` 保留任意正数中心叶。此时中心度不必为奇数。

### 三个中心叶，恰两条全正行

[three_short](../lean/GracefulDiam6/Superdock62Duo.lean) 处理正偶长行 $A$ 与正奇长行 $B$。20 个代表中，14 个直接两列。`023+013`、`113+123` 将第一行分成无增量、有额外奇星对、有额外偶星四元组。`203+013`、`203+033` 在第一行含偶星或第二行含奇星时提升相应坐标。`023+103`、`043+103` 在第一行含奇星或第二行含偶星时同理。这给出 [28 条规则](../certificates/sd62_duo.txt)，其中 26 条保留一片中心叶，2 条保留三片。其余恰为以下两类。

* [Duo.eo](../lean/GracefulDiam6/SD62DuoEO.lean) 令 $A$ 有 $4a+2+2d$ 颗正偶星，$B$ 有 $2b+1$ 颗奇星，$d\in\{0,1\}$。令 $j=2+2a,t=j+1+b+2d,m=2t$，两根为 $m-1,m$。中心叶占 $j$，若 $d=1$ 另占 $j+2+b,m-j-1-b$。切点为 $(t,t-1)$，路径 `UU (RUDRURLU)^a RR (UR)^b (UURR)^d U`。$d=0$ 时再恢复余下两片中心叶。
* [Duo.oe](../lean/GracefulDiam6/SD62DuoOE.lean) 令 $A$ 有 $2b+2$ 颗奇星。若 $B$ 为单颗正偶星，调用 [Duo.o1](../lean/GracefulDiam6/SD62DuoPin.lean) 的任意原树版 TwoDeep。否则 $B$ 有 $4a+3+2d$ 颗正偶星。令 $k=4+2a,t=k+b+d,m=2t+2$。两根为 $m,m-1$。两片中心叶占 $k,m-k-1-b$。边 $(m-3,1)$ 预付一片三层叶。切点 $(t,t)$，第一步支付第三片中心叶，路径 `URRURU (RUDRURLU)^a RR (UR)^b (UURR)^d`。

[原树构造](superdock62_duo.py) 同时支持更多中心叶，对应 `two_rows`。运行 `python -B audit/export_sd62_duo.py` 和 `python -B audit/check_sd62_duo.py`。84 次指定末段、15,444 个小参数组合和 252 个专门样例均通过，最大 64,035 边。侧聊候选在实验目录 `side_duo.py` 中另作了 9,968 次实际边表复核。上面的证明只使用本地已验证的规则与切割。

### 三个中心叶，任意多全正行

[three_leaves](../lean/GracefulDiam6/Superdock62Three.lean) 合并两枝和下述一般结尾。推广的 `one_even_positive` 只需至少三片中心叶、非空行数为偶数且其中恰有一条偶长行，全正条件不变。下述奇星、偶星指叶数为正奇数、正偶数的二层点。

**先选保留行。** 令唯一偶长行为 $A$，其余 $2n+3$ 行必为奇长。[keep](../lean/GracefulDiam6/SD62Keep.lean) 先取两行。有奇星就先取一条含奇星的行，再尽量选一条不只含单颗奇星的行。若全为偶星，则尽量选两条非单星行。余下奇数条行中，总偶星数与某条行的偶星数同奇偶，取该行为第三条。于是余下 $2n$ 条行可按枢轴配对。若三条都是单奇星，所有奇长行都如此。若三条全为偶星且至多一条非单星，余下都是单偶星行。

**只在需要时取回一对。** [Recall](../lean/GracefulDiam6/SD62Recall.lean) 中，普通和偏移入口分别记为 $0,2$。若前缀中的正偶星总数为 $2\bmod4$，至少一对的偶星数之和为 $2\bmod4$。取回这一对，前缀的平移随之少一，前缀中的正偶星总数变为 $0\bmod4$。取回两行的偶星数分别模四，只可能是 $(1,1),(3,3),(0,2)$。这一步保留两行的实际星数和大小。三种五行结尾只需验证普通入口。所有入口结论都量化任意平移，故可按新平移复用。

**覆盖。** 五个偶长代表与奇长代表的 20 个可重复三元组合共 100 类。[决策表](../certificates/sd62_recall.plan) 中有 217 个可达节点。39 次一般细分、两次区分偶星数是否为零、两次区分奇星数是否为零。156 个节点直接处理两种入口，13 个节点用上段取回法。另有 2 个 EO、1 个 OE 和 2 个特殊结尾。后两者都是 $A$ 全奇星，两条单偶星行和一条有三颗或至少五颗偶星的全偶星行。若有可剥的行，取两条单偶星行留在结尾，验证两种入口。若无，三颗用下表最后的切割，至少五颗用普通入口。两列结尾可选一片或三片中心叶，剩余的最后恢复。

**四条切割。** $m$ 是固定边数，$t$ 是切口，$k$ 是小边差个数。切开后支付起点为 $(t-k,m-t-k-1)$。写 $W=$ `RUDRURLU`。下表中的每个单星行只有一颗星，星的叶数可独立增加任意偶数。各布局与下方程序中的同名函数对应。

| 定理 | $A$ 与其余行 | $(m,t,k)$ | 基本路径 |
| --- | --- | --- | --- |
| [eo](../lean/GracefulDiam6/SD62RelayEO.lean) | $2a+2$ 颗偶星，另 $2q+3$ 条单奇星行 | $(9+4q+2a,4+2q+a,2+q+a)$ | `UURDRUU` $W^{\lfloor a/2\rfloor}$，若 $a$ 奇接 `RUDR`，然后 $q$ 次 `UR`（$a$ 偶用 `RU`） |
| [crossed](../lean/GracefulDiam6/SD62RelayCross.lean) | $2a+2$ 颗奇星，另 $4h+3$ 条单偶星行，$q=2h$ | $(11+4q+2a,4+2q+a,3+q+a)$ | `RRUU` $W^h$ `(RU)^(a+1) RR` |
| [pinned](../lean/GracefulDiam6/SD62RelayPin.lean) | $2a+2$ 颗奇星，另 $4h+5$ 条单偶星行，$q=2h+1$ | $(10+4q+2a,4+2q+a,2+q+a)$ | $W^h$ `RRULUURDRUU (RU)^a` |
| [triple](../lean/GracefulDiam6/SD62RelayTriple.lean) | $2a+2$ 颗奇星，另两条单偶星行、一条三颗偶星行 | $(11+2a,5+a,3+a)$ | `RLUU (RU)^a RURUDRUU` |

[Fan](../lean/GracefulDiam6/SD62Fan.lean) 把任意多条单星行放到连续槽，根边差与子边差分别计算。第二条切割用两片中心叶和 [FanCross](../lean/GracefulDiam6/SD62FanCross.lean) 的交错根序，使两列子边差恰好相接。第三条把 $(m-2q-3,q+1)$ 留作实际星叶边，使该星剩余正奇数片叶。其余两条无需中心叶或预付。几何与支付的合并仍由 `Built.close` 完成。

[Lean 结尾证明](../lean/GracefulDiam6/SDRecallComplete.lean) 通过 [369 条规则](../certificates/sd62_recall.txt) 和 21 种支付完成可扩张类。运行 `python -B audit/export_sd62_recall.py` 和 `python -B audit/check_sd62_recall.py`，逐字比对生成模块，重建决策树并独立复核 [构造器](superdock62_recall.py)。1,107 次指定末段、11,310 棵不同参数和行序的实际树、100 次专门切割均通过，最大 38,292 边。入口检查另含两枝和非法输入。

### 统一结论、共享叶转移与边界

[SD62.positive 和 target_iff_zero](../lean/GracefulDiam6/Superdock62Unified.lean) 现已证明全部全正情形；`SD62.positive_extra_leaves` 把三处重复的 `TwoLane.restore` 证明统一推广至任意 $0\le r\le 4$ 及任意额外中心叶 `r ≤ D.centerLeaves`。`HasZero T` 在非空行中寻找一个零项。若没有，`Partition.positive_iff` 给出浅枝表为空且每条深枝的二层叶数为零。所以还需证明且只需证明

~~~lean
∀ T : Diam6Tree, SD62.Hyp T → SD62.HasZero T → SD62.Result T
~~~

在含零前沿上，[SD62Gap](../lean/GracefulDiam6/SD62Gap.lean) 形式化了无表的共享叶区间转移 `Gap.share` 与 `Gap.mirror`，而 [SD62GapLift](../lean/GracefulDiam6/SD62GapLift.lean) 将其实例化为三族无界且无查表的 `HasZero` 定理（并接入 `Covered.gapLift`，具体实例见 [superdock62_mixed_witnesses.lean](../audit/superdock62_mixed_witnesses.lean)）：`arch_zeros`（同时涵盖 $r=0$ 含偶浅枝 `starsB=[2s]` 与 $r=1$ 含两枝二层叶）、`duoEO_zeros`（$r=3$ 双深枝吸零）以及 `relayEO_zeros_r3`（无界中心度 $D=2q+7$，同时在 $q+3$ 条枝上吸收任意偶数个二层叶）。在 `v8.3.0` 中，针对 $r=4$ 的 `HasZero` 情形新增三个 Lean 4.36.0 模块：[Superdock62TerminalCaps](../lean/GracefulDiam6/Superdock62TerminalCaps.lean)（48 条导出定理，覆盖全部 13 类端帽族及 `solveSymOdd_bijective` / `solveTK1Hole_complete_bijective` 到 `SD62.Filled` 的桥接）、[Superdock62DoubleGapExt](../lean/GracefulDiam6/Superdock62DoubleGapExt.lean)（统一 `rem = 1` `UDUR` 与 `rem = 3` `UDUL` 的 `PlanAll` / `four_double_gap_ext_all`，接入 `Covered.doubleGapExt`、`Covered.doubleGapExtRem3`、`Covered.doubleGapExtAll`）以及 [Superdock62Stage1D](../lean/GracefulDiam6/Superdock62Stage1D.lean)（无界奇数 $D = 2h + 1 \ge 5$ 双相 `E*` 族 `Stage1D.Plan` / `four_stage1d`，要求偶终端叶数 $\ge 2$ 且 $h \ge 4$ 时指定退回行 `pref[2*k+2]` 至少含 4 片终端叶，接入 `Covered.stage1D`）。全库（含 194 模块、129,474 行、6,362 条导出定理）经 `python -X utf8 -B audit/audit_lean.py` 复核 `PASS`（0 `sorry`，仅标准公理），新增模块均通过 `leanchecker`。v8.2.0 论文稿见 [superdock62_positive_and_gap.tex](../docs/papers/superdock62_positive_and_gap.tex)，v8.3.0 增量说明见 [RELEASE_v8.3.0_ADDENDUM.md](../docs/RELEASE_v8.3.0_ADDENDUM.md)。

[统一构造](superdock62_center.py) 的 `positive(rows)` 对原假设下任意全正树给出中心零边表。`build(rows)` 还会尝试已有含零构造。`outside` 表示输入不在原命题范围，`miss` 表示已有构造未返回标号。运行 `python -B audit/check_sd62_center.py` 复核五个分区共 10,076 个全正组合、5 个不平衡大例、中心度五且至多 18 边的全部 1,559 棵树以及改名前后的分派。有限回归只检验实现。一般结论由 Lean 内核检查，同一模型的自审仍需外部复核。

