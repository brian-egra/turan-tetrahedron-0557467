# Verification Summary

This document records the complete verification architecture and exact live verification outputs for the upper bound

$$\pi(K_4^{(3)}) \le \frac{624362834107994791}{1120000000000000000} \approx 0.5574668161678525 < 0.557467,$$

the sharpest upper bound on Turán's tetrahedron problem with a publicly available exact-rational certificate known to us as of December 1, 2026 (closing $> 14.424\%$ of the gap to $5/9$ relative to Jeong–Park–Im–Lee–Yang `arXiv:2609.27495v2`, Oct. 2, 2026, and $> 2.806\%$ / $\approx 2.81\%$ relative to Lidický–Volec `arXiv:2610.33850` Table 2's interval-arithmetic bound $0.557522$; Table 2 / Ref. 30 of Lidický–Volec also cites an unpublished 2025 private communication by Fujisawa, Kiem, Pokutta, and Spiegel reporting $0.55733$, for which no public certificate is available as of December 1, 2026).

## 1. Clear Division of Verification Scope

1. **Real-Limit Flag-Algebra Proofs (`paper/paper.tex`, Sections 3–4):**
   - Establishes universal first-order degree stationarity (`DS4` of exact rank `5` with explicit $5 \times 5$ minor $\det = -6{,}048$; and `F^1_5`) and all four second-order blowup variational PSD cones (`Var2_t4`) via cubic symmetrization, valid for every extremal limit without uniqueness assumptions.

2. **Standalone Core Lean 4.35.0 Formalization (`lean/TuranTetrahedron2026.lean` — 32 Public Theorems):**
   - Compiled from scratch with Lean 4.35.0 (`Lean version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release`, `lean -j 2`), zero Mathlib, zero external libraries, `exit = 0`, `0` warnings, `0` `sorry`/`admit`/`native_decide`, and **zero `Classical.choice`** (`13/32` zero-axiom; all `32/32` strictly within `{propext, Quot.sound}`).
   - Formally certifies $T_3$ and $B_6$ (`T1`–`T12`), universal cloning/induced-subgraph/Fon-der-Flaass preservation (`T13`–`T15`), exact bilinear Gram SOS (`T16`), algebraic soundness lemmas (`T17a`–`T22`), and exact rational chain/gap/combinatorial identities (`T23`–`T30`).
   - **Explicit boundary:** `T17a`–`T17b` assume degree stationarity as an explicit hypothesis; `T18` proves cubic symmetrization unconditionally and takes the scalar variational inequality as a hypothesis for monotonicity; `T19` takes the weighted expectation signs as hypotheses; and `T29` chains supplied step implications for a scaled integer variable. Neither the real-limit flag-algebra continuum arguments nor the $964$ / $1{,}295{,}600$-model finite evaluations are executed inside Lean.

3. **Zero-Float Exact Rational Finite-Model Verifiers & Pure-$S_7$ Hostile Auditor (`verifier/`):**
   - All runtime checks in the C++ and Python verification executables and wrappers (`build_n7_catalog.cpp`, `audit_n7_litmus.cpp`, `certify_k4_n7_exact.cpp`, `hostile_audit_n7.cpp`, `certify_n6_step0.py`, `verify_all.sh`, `lean/verify_lean.sh`) use unconditional guards that cannot be disabled by `-DNDEBUG` or `PYTHONOPTIMIZE=1`.
   - **Step 0 (`src/certify_n6_step0.py --verify certs/step0_exact.bin.xz`):** Deterministic arbitrary-precision pure Python standard-library `int` verification of the bundled Gram factors over all `964` $K_4^{(3)}$-free 6-vertex models using the C++-generated table `k4_n6_lab.bin` (`lab_n6.cpp`, $Q_b^{\mathrm{int}} = L_b L_b^T \succeq 0$, $S = 10^6$), reproducing $\frac{4212493463587}{7500000000000} < \frac{5617}{10000}$ bit-for-bit with zero third-party Python dependencies and never skipped by `verify_all.sh`.
   - **Steps 1–3 (`src/certify_k4_n7_exact.cpp`):** Exact `__int128` zero-float verification of the certified maximum over all `1,295,600` $K_4^{(3)}$-free 7-vertex models (`~1.1s` per step), constructing every PSD block directly as $Q_b^{\mathrm{int}} = F_b^T F_b \succeq 0$ and checking $z_{\mathrm{lo}}, z_{\mathrm{hi}} \ge 0$ (also prints a separate auxiliary floating-point $5/9$-litmus check with $10^{-11}$ tolerance; the exact zero-float 256-bit litmus decision lives in `hostile_audit_n7.cpp`). Across the per-model `__int128` evaluation arithmetic of both C++ evaluators, the uniform worst-case absolute bound is $4{,}307{,}531{,}141{,}718{,}824{,}935{,}740{,}300 < 2^{81.84} < 2^{82}$ (Step 2 pure-$S_7$ denominator $D_{\mathrm{bf}} = 907{,}200{,}000$), guaranteeing $> 45.16$ bits of signed 128-bit overflow headroom. (The separate multi-word exact litmus comparisons multiply by $W^7$, forming up to $113$-bit integers such as $5 \cdot 30^7 D_{\mathrm{bf}} M^2 \approx 9.92 \times 10^{33}$ for `Brown6_a0.1` in Step 2, handled by dedicated exact signed 256-bit arithmetic `S256`.)
   - **Independent Pure-$S_7$ Hostile Auditor (`src/hostile_audit_n7.cpp`, Steps 1–3):**
     - Re-enumerates $n = 4$ (`4`), $n = 5$ (`23`), and $n = 6$ (`964`) from scratch;
     - Verifies all `1,295,600` 7-vertex bitmasks are strictly sorted and 100% $K_4^{(3)}$-free;
     - Brute-forces all $964 \times 2^{15} = 31{,}588{,}352$ 1-vertex extensions with race-free per-thread bitsets (`0` missing, `0` unhit; `500/500` full $S_7$-orbit uniqueness passed);
     - Reads *only* raw 35-bit masks and the exact binary certificate (zero precomputed index tables), averages directly over all $7! = 5040$ permutations in exact `__int128`, **enforces bit-for-bit `__int128` equality against the fast evaluator on all `329` sampled models per step (`987/987` checks across Steps 1–3, `0` mismatches)**, and checks all 6 density-$5/9$ constructions from exact integer multinomial counts ($W^7 \in \{3^7, 6^7, 12^7, 30^7, 9^7, 18^7\}$) in exact signed 256-bit integer arithmetic (**zero floats, zero tolerances**, `18/18` passed across Steps 1–3).

---

## 2. Exact Certified 4-Step Chain Results

| Step | Input Interval | Model Count | Scale $M$ | Factors $\sum k_b$ | Active `DS4` / `F^1_5` ($z_{\mathrm{lo}}, z_{\mathrm{hi}}$) / `Var2_t4` | Certified Exact Rational | Decimal | Argmax $h$ | Min $5/9$ Litmus |
|---|---|---:|---:|---:|---|---|---|---:|---:|
| Step 0 | Unconditional ($n=6$) | 964 | $10^6$ | 228 | plain $n=6$ SOS only | $\frac{4212493463587}{7500000000000}$ | `0.561665795145` | `23` | $\ge 5/9$ |
| Step 1 | $[5/9,\; 5617/10000]$ | 1,295,600 | $10^7$ | 540 | `5/7` / `19, 18` / `2` | $\frac{55843612995987}{100000000000000}$ | `0.558436129960` | `0` | `0.5584360587` |
| Step 2 | $[5/9,\; 11169/20000]$ | 1,295,600 | $10^7$ | 3,276 | `6/7` / `63, 63` / `101` | $\frac{668991487934407471}{1200000000000000000}$ | `0.557492906612` | `0` | `0.5574928611` |
| **Step 3** | **$[557/1000,\; 1115/2000]$** | **1,295,600** | **$2 \times 10^7$** | **4,300** | **`6/7` / `63, 63` / `108`** | **$\frac{624362834107994791}{1120000000000000000}$** | **`0.557466816168`** | **`1295599`** | **`0.5574668023`** |

### Bundled Binary Certificate Integrity (`verifier/certs/`)

| Compressed Archive | Compressed Size | Uncompressed Size | Uncompressed SHA-256 |
|---|---:|---:|---|
| `certs/step0_exact.bin.xz` | 17 KB | 95,116 B | `116981851513b8cc09dc19d6ebe433ee82f1f25b6b1d136ca0f9cd06dc8012b8` |
| `certs/step1_exact.bin.xz` | 271 KB | 2,158,856 B | `99655b7ba102c72792659441e604a1386d07aa4afb8e0899f7b64ea7c1f9f929` |
| `certs/step2_exact.bin.xz` | 3.1 MB | 15,272,712 B | `09f11b6f63a5f2e571abace73841713831e012283b46da3683e4ddce27f09de5` |
| `certs/step3_exact.bin.xz` | 5.0 MB | 20,240,872 B | `dd1b3dd0bc55b7d39fe664fec84464a0834b85b6c6814bab8a48079b512c247d` |

---

## 3. Pure-$S_7$ Brute-Force Hostile Audit Verification (Steps 1–3)

Live output of `./verify_all.sh` (`OMP_NUM_THREADS=32`, all 4 steps, race-free completeness, per-step cross-evaluator checks, and exact 256-bit integer litmus):

- Step 1 cross-check: `[CROSS-CHECK PASSED] Bit-for-bit exact __int128 equality asserted on ALL 329/329 sampled models (0 mismatches)!`
- Step 2 cross-check: `[CROSS-CHECK PASSED] Bit-for-bit exact __int128 equality asserted on ALL 329/329 sampled models (0 mismatches)!`
- Step 3 cross-check: `[CROSS-CHECK PASSED] Bit-for-bit exact __int128 equality asserted on ALL 329/329 sampled models (0 mismatches)!`
- *(Combined across Steps 1–3: `987/987` exact bit-for-bit cross-evaluator checks, `0` mismatches.)*
- Step 3 completeness: `AUDIT A2 PASSED: 31,588,352 extensions -> 0 missing, 0 unhit; 500/500 full S_7 orbit uniqueness PASSED!`
- Step 3 exact 256-bit integer density-$5/9$ litmus (`6/6`; `18/18` across Steps 1–3):
  - `[BF-S7 EXACT-INT LITMUS 5/9] Turan_T3 (W^7=2187) -> E[LHS@5/9] = 0.55746680228889 >= 5/9 EXACTLY!`
  - `[BF-S7 EXACT-INT LITMUS 5/9] Brown6_a0.5 (W^7=279936) -> E[LHS@5/9] = 0.55747040750607 >= 5/9 EXACTLY!`
  - `[BF-S7 EXACT-INT LITMUS 5/9] Brown6_a0.25 (W^7=35831808) -> E[LHS@5/9] = 0.55746929416708 >= 5/9 EXACTLY!`
  - `[BF-S7 EXACT-INT LITMUS 5/9] Brown6_a0.1 (W^7=21870000000) -> E[LHS@5/9] = 0.55746744055395 >= 5/9 EXACTLY!`
  - `[BF-S7 EXACT-INT LITMUS 5/9] Kostochka9_lt2_unif (W^7=4782969) -> E[LHS@5/9] = 0.55747166654418 >= 5/9 EXACTLY!`
  - `[BF-S7 EXACT-INT LITMUS 5/9] Kostochka9_lt2_w123 (W^7=612220032) -> E[LHS@5/9] = 0.55747090686341 >= 5/9 EXACTLY!`
- Step 3 pure-$S_7$ exact fractions:
  - `[BF-S7 MODEL h=1295599] 624362834107994791 / 1120000000000000000 = 0.5574668161678525`
  - `[BF-S7 MODEL h=0] 17838936261111201 / 32000000000000000 = 0.557466758159725`

Exact argmax bit-for-bit matches for Steps 0, 1, and 2:
- Step 0 (`h = 23`, pure Python stdlib `int`): `4212493463587 / 7500000000000`
- Step 1 (`h = 0`): `55843612995987 / 100000000000000`
- Step 2 (`h = 0`): `668991487934407471 / 1200000000000000000`

---

## 4. Complete 32-Theorem Lean 4.35.0 Axiom Audit

Compiled with `./lean/verify_lean.sh` (`exit = 0`, `0` warnings, `3s` wall time):

- `T1_T3_symmetric`: `[]`
- `T2_T3_is_K4_free`: `[]`
- `T3_T3_density_five_ninths`: `[propext]`
- `T4_T3_degree_regular`: `[propext]`
- `T5_T3_var2_psd`: `[propext, Quot.sound]`
- `T6_B6_symmetric`: `[]`
- `T7_B6_is_K4_free`: `[propext]`
- `T8_B6_density_five_ninths`: `[propext]`
- `T9_B6_degree_regular`: `[propext]`
- `T10_non_uniqueness_T3_vs_B6`: `[propext]`
- `T11_B6_codeg_circulant`: `[propext]`
- `T12_B6_var2_psd`: `[propext, Quot.sound]`
- `T13_universal_cloning_preserves_K4_free`: `[]`
- `T14_universal_indsub_preserves_K4_free`: `[]`
- `T15_universal_fonderflaass_K4_free`: `[propext]`
- `T16_exact_gram_sos_nonneg`: `[propext]`
- `T17a_ds4_free_equality_sound`: `[propext]`
- `T17b_f15_interval_degstat_sound`: `[propext, Quot.sound]`
- `T18_var2_monotonicity_sound`: `[propext, Quot.sound]`
- `T19_certificate_sound`: `[propext]`
- `T20_picard_chain_sound`: `[]`
- `T21_interval_contradiction_sound`: `[propext, Quot.sound]`
- `T21b_interval_dichotomy_sound`: `[propext, Quot.sound]`
- `T22_full_4step_chain_sound`: `[propext, Quot.sound]`
- `T23_step0_strict_upper`: `[]`
- `T24_step1_strict_upper`: `[]`
- `T25_step2_beats_jeong_2026`: `[]`
- `T26_step3_dichotomy_order`: `[]`
- `T27_step3_beats_lidicky_and_jeong_2026`: `[]`
- `T28_gap_reduction_exceeds_14_424_percent`: `[]`
- `T29_concrete_4step_master_theorem`: `[propext, Quot.sound]`
- `T30_scaling_and_combinatorial_identities`: `[]`

Summary: `32/32` theorems verified, `13/32` zero-axiom (`[]`), `0` uses of `Classical.choice`, `0` uses of `sorryAx`, `0` uses of `native_decide`.
