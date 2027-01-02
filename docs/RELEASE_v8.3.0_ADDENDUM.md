# Release v8.3.0 Technical Addendum (`graceful-diameter-6-trees-lean4`)

- **Version**: `v8.3.0` (`2027-01-02`)
- **Concept DOI**: `10.5281/zenodo.24780101`
- **Author**: Jing Wang, North China Electric Power University (`220261020419@ncepu.edu.cn`)
- **License**: MIT
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[Classical.choice, Quot.sound, propext]` only)
- **Manuscript Note**: `docs/papers/superdock62_positive_and_gap.pdf` (and `.tex`) remains the `v8.2.0` 35-page manuscript unchanged. This addendum documents all `v8.3.0` Lean 4 additions and exact verification metrics so there is zero discrepancy between the PDF text and the `v8.3.0` codebase.

---

## 1. Delta Summary (`v8.2.0` -> `v8.3.0`)

| Metric | `v8.2.0` | `v8.3.0` | Delta |
| --- | ---: | ---: | ---: |
| Lean 4 modules | 191 | 194 | +3 new modules |
| Total Lean lines | 126,273 | 129,474 | +3,201 lines |
| Exported theorems | 6,301 | 6,362 | +61 theorems |
| Pre-existing 191 modules modified | — | 0 (except 2 entry files wired) | `Superdock62Unified.lean`, `GracefulDiam6.lean` updated |
| Distinct axioms observed | 3 | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| Banned escape hatches | 0 | 0 | CLEAN across 194/194 modules |

- **3 New Modules**:
  1. `lean/GracefulDiam6/Superdock62TerminalCaps.lean` (1,305 lines, 48 exported theorems)
  2. `lean/GracefulDiam6/Superdock62DoubleGapExt.lean` (789 lines, 7 exported theorems)
  3. `lean/GracefulDiam6/Superdock62Stage1D.lean` (1,089 lines, 6 exported theorems)
- **2 Updated Entry Modules**:
  1. `lean/GracefulDiam6/Superdock62Unified.lean` (336 lines, 19 exported theorems; wires `Covered.doubleGapExt`, `Covered.doubleGapExtRem3`, `Covered.doubleGapExtAll`, `Covered.stage1D` into `superdock62`)
  2. `lean/GracefulDiam6.lean` (63 lines; imports `Superdock62TerminalCaps`, `Superdock62DoubleGapExt`, `Superdock62Stage1D`)

---

## 2. Mathematical Statements & Exact Lean 4 Declaration Mapping

All declarations below reside in `namespace GracefulDiam6.SD62`.

### 2.1 `Superdock62TerminalCaps` (48 Exported Theorems)

Provides kernel-checked bijections, box-filling lemmas, and direct bridges to `SD62.Filled` for shifted-$\mathbb{Z}_2$ solvers and all 13 terminal cap families. Each cap bridge requires per-edge `IntervalCover.At` witnesses in the specified parameter domain and concludes `GracefulDiam6.SD62.Filled`.

| Category | Exact Lean 4 Declarations (`GracefulDiam6.SD62.*`) | Count |
| --- | --- | ---: |
| Shifted-$\mathbb{Z}_2$ solvers | `solveEqBlock_bijective`, `solvePQBlock_bijective`, `solveLBlock_bijective`, `solveSymOdd_bijective`, `solveTK1Hole_bijective`, `solveTK1Hole_complete_bijective` | 6 |
| Generic box bijection & bridges | `cap_box_bijection`, `box_filled_to_sd62_filled`, `cap_box_sd62_filled` | 3 |
| 13 Cap families (`*_bijective`) | `cap_e2_std_e1_bijective`, `cap_even_hp_e0_bijective`, `cap_even_hp_e1_bijective`, `cap_odd_hp_e0_bijective`, `cap_odd_hp_e1_bijective`, `cap_e2_std_e0_bijective`, `cap_udu_uu_s1_bijective`, `cap_udu_e0_s1_bijective`, `cap_udu_uu_s0_diag_bijective`, `cap_udu_e0_s0_bijective`, `cap_udu_uu_s0_bijective`, `cap_udu_gap2_top_bijective`, `cap_udu_gap2_a1_bijective` | 13 |
| 13 Cap families (`*_filled`) | `cap_e2_std_e1_filled`, `cap_even_hp_e0_filled`, `cap_even_hp_e1_filled`, `cap_odd_hp_e0_filled`, `cap_odd_hp_e1_filled`, `cap_e2_std_e0_filled`, `cap_udu_uu_s1_filled`, `cap_udu_e0_s1_filled`, `cap_udu_uu_s0_diag_filled`, `cap_udu_e0_s0_filled`, `cap_udu_uu_s0_filled`, `cap_udu_gap2_top_filled`, `cap_udu_gap2_a1_filled` | 13 |
| 13 Cap families (`*_sd62_filled`) | `cap_e2_std_e1_sd62_filled`, `cap_even_hp_e0_sd62_filled`, `cap_even_hp_e1_sd62_filled`, `cap_odd_hp_e0_sd62_filled`, `cap_odd_hp_e1_sd62_filled`, `cap_e2_std_e0_sd62_filled`, `cap_udu_uu_s1_sd62_filled`, `cap_udu_e0_s1_sd62_filled`, `cap_udu_uu_s0_diag_sd62_filled`, `cap_udu_e0_s0_sd62_filled`, `cap_udu_uu_s0_sd62_filled`, `cap_udu_gap2_top_sd62_filled`, `cap_udu_gap2_a1_sd62_filled` | 13 |
| **Total** | **33 core theorems + 15 bridges to `SD62.Filled`** | **48** |

### 2.2 `Superdock62DoubleGapExt` (7 Exported Theorems)

Extends the $r = 4$ `HasZero` double-gap construction to an odd number of all-even positive rows with total active star count $4g + 1$ (`rem = 1`, `UDUR`) or $4g + 3$ (`rem = 3`, `UDUL`), paired with two sparse single-odd rows `wa, wb` each having an even number of terminal leaves $\ge 2$.

| Lean 4 Declaration | Statement Summary |
| --- | --- |
| `DoubleGapExt.zero` | `rem = 1` (`UDUR`) zero-centered labeling on `RootedH3Tree` under `DoubleGapExt.Plan` |
| `DoubleGapExt.zero_rem3` | `rem = 3` (`UDUL`) zero-centered labeling on `RootedH3Tree` under `DoubleGapExt.PlanRem3` |
| `DoubleGapExt.zero_all` | Unified `rem = 1` or `rem = 3` zero-centered labeling under `DoubleGapExt.PlanAll` |
| `four_double_gap_ext` | `Diam6Tree` $r = 4$ `Result D` under `Hyp D` and `DoubleGapExt.Plan` (`Covered.doubleGapExt`) |
| `four_double_gap_ext_rem3` | `Diam6Tree` $r = 4$ `Result D` under `Hyp D` and `DoubleGapExt.PlanRem3` (`Covered.doubleGapExtRem3`) |
| `four_double_gap_ext_all` | `Diam6Tree` $r = 4$ `Result D` under `Hyp D` and `DoubleGapExt.PlanAll` (`Covered.doubleGapExtAll`) |
| `doubleGapExtRem3Example_result` | Concrete non-vacuity `Result` witness for `rem = 3` (`UDUL`) |

### 2.3 `Superdock62Stage1D` (6 Exported Theorems)

Establishes an unbounded-degree $r = 4$ `HasZero` family for arbitrary odd $D = 2h + 1 \ge 5$ ($h \ge 2$):
- `2*(h - 2)` prefix sparse single-odd rows, each with even terminal leaf count $\ge 2$, and when $h \ge 4$ the designated retreat row `pref[2*k + 2]` requires $\ge 4$ terminal leaves;
- one all-even positive row `eRow` of arbitrary odd length, covering both Phase 0 (`rem = 1`) and Phase 1 (`rem = 3`) (`E*`);
- four sparse single-odd rows `w3, w2, w1, w0` with even terminal leaf counts $\ge 2$.

| Lean 4 Declaration | Statement Summary |
| --- | --- |
| `Stage1D.zero` | Zero-centered labeling on `RootedH3Tree` under `Stage1D.Plan` |
| `four_stage1d` | `Diam6Tree` $r = 4$ `Result D` under `Hyp D` and `Stage1D.Plan` (`Covered.stage1D`) |
| `stage1dD5Phase0_result` | Non-vacuity `Result` witness: $D = 5$ ($h = 2$), Phase 0 (`[2]`) + four `[0,0,1]` rows, $r = 4$ |
| `stage1dD5Phase1_result` | Non-vacuity `Result` witness: $D = 5$ ($h = 2$), Phase 1 (`[2,2,2]`) + four `[0,0,1]` rows, $r = 4$ |
| `stage1dD7Phase0_result` | Non-vacuity `Result` witness: $D = 7$ ($h = 3$), Phase 0 (`[2]`) + `[0,0,0,0,1]` + five `[0,0,1]` rows, $r = 4$ |
| `stage1dD7Phase1_result` | Non-vacuity `Result` witness: $D = 7$ ($h = 3$), Phase 1 (`[2,2,2]`) + `[0,0,0,0,1]` + five `[0,0,1]` rows, $r = 4$ |

---

## 3. Concrete Non-Vacuity Examples Verified in Lean 4.36.0

- `doubleGapExtRem3Example_result`: `[]×4, [2,2,2], [0,0,1], [0,0,1]` (`rem = 3`, `UDUL`, $r = 4$)
- `stage1dD5Phase0_result`: $D = 5$ ($h = 2$), Phase 0 (`[2]`) + four `[0,0,1]` rows, $r = 4$
- `stage1dD5Phase1_result`: $D = 5$ ($h = 2$), Phase 1 (`[2,2,2]`) + four `[0,0,1]` rows, $r = 4$
- `stage1dD7Phase0_result`: $D = 7$ ($h = 3$), Phase 0 (`[2]`) + `[0,0,0,0,1]` + five `[0,0,1]` rows, $r = 4$
- `stage1dD7Phase1_result`: $D = 7$ ($h = 3$), Phase 1 (`[2,2,2]`) + `[0,0,0,0,1]` + five `[0,0,1]` rows, $r = 4$

---

## 4. Reproducibility Commands

Run from the repository root (`graceful-diameter-6/`):

```sh
# 1. One-command v8.3.0 release verification (audit_lean.py + leanchecker + -DwarningAsError=true)
python -X utf8 -B audit/verify_release_v8_3_0.py

# 2. Full 194-module Lean 4.36.0 audit (build, lexical scan, 3 witness suites, 6,362 #print axioms)
python -X utf8 -B audit/audit_lean.py --max-mb 4096 --timeout 180
```

Independent kernel verification via `leanchecker` (run inside `lean/`):

```sh
lake env leanchecker GracefulDiam6.Superdock62TerminalCaps
lake env leanchecker GracefulDiam6.Superdock62DoubleGapExt
lake env leanchecker GracefulDiam6.Superdock62Stage1D
lake env leanchecker GracefulDiam6.Superdock62Unified
```

---

## 5. Scope Boundaries & Provenance Note

- **What Remains Open**: Both the general `HasZero` case of Superdock's Conjecture 6.2 and the unrestricted diameter-6 Graceful Tree Conjecture remain open. The `v8.3.0` modules establish specific infinite $r = 4$ `HasZero` families under the exact structural preconditions listed in Section 2.
- **AI-Assistance Provenance**: AI coding assistants were used during proof engineering and Lean 4 formalization. Every theorem in this release is independently verified by the Lean 4.36.0 kernel (and `leanchecker` for the new/updated Superdock62 modules) with zero `sorry`, zero `admit`, zero `native_decide`, and only the standard Lean axioms `[Classical.choice, Quot.sound, propext]`.

---

## 中文简要说明

`v8.3.0`（2027-01-02）在保持 `v8.2.0` 35 页论文 PDF/TeX 及原有 191 个 Lean 模块逻辑不变的前提下，新增 3 个针对 $r = 4$ `HasZero` 情形的 Lean 4.36.0 模块（共 +3,201 行、+61 条导出定理），全库增至 **194 模块、129,474 行、6,362 条导出定理**：
- `Superdock62TerminalCaps`（48 条定理）：13 类端帽族及 `solveSymOdd_bijective` / `solveTK1Hole_complete_bijective` 到 `SD62.Filled` 的桥接；
- `Superdock62DoubleGapExt`（7 条定理）：统一 `rem = 1`（`UDUR`）与 `rem = 3`（`UDUL`）的 `PlanAll` / `four_double_gap_ext_all`；
- `Superdock62Stage1D`（6 条定理）：无界奇数 $D = 2h + 1 \ge 5$ 双相 `E*` 族（要求偶终端叶数 $\ge 2$，且 $h \ge 4$ 时退回行 `pref[2*k+2]` 至少含 4 片终端叶）。

一般 `HasZero` 情形的 Superdock 猜想 6.2 与一般直径 6 优雅树猜想仍未解决。所有新增定理均通过 Lean 4.36.0 内核与 `leanchecker` 独立复核（0 `sorry`、0 `native_decide`、仅标准公理）。