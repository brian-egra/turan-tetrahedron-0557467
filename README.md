# Second-Order Blowup Cones, Higher-Order Degree Stationarity, and Deterministic Interval Dichotomy for Turán's Tetrahedron Problem: $\pi(K_4^{(3)}) < 0.557467$

**Author:** Brian Daley (Egra, `brian@egra.ai`)  
**Date:** December 2026  
**MSC 2020:** Primary `05C65`, `05C35`; Secondary `90C22`, `68V20`

## Headline Result

This repository accompanies the preprint [`paper/paper.pdf`](paper/paper.pdf) and establishes the sharpest upper bound on the Turán density of the tetrahedron $K_4^{(3)}$ (Erdős Problem #500) with a publicly available exact-rational certificate known to us as of December 1, 2026:

$$\pi(K_4^{(3)}) \;\le\; \frac{624362834107994791}{1120000000000000000} \;\approx\; 0.5574668161678525 \;<\; 0.557467.$$

- Relative to **Jeong, Park, Im, Lee, and Yang** (`arXiv:2609.27495v2`, Oct. 2, 2026: $\frac{14993367693127837}{26880000000000000} \approx 0.557789$), this improves the upper bound by more than $322/10^6$ and closes **strictly more than $14.424\%$** ($\approx 14.42453\%$, a factor $> 1.1685\times$) of the remaining gap to Turán's conjectured value $5/9$.
- Relative to **Lidický and Volec** (`arXiv:2610.33850`, Oct. 2026, Table 2: $0.557522$, verified with interval arithmetic), this closes **strictly more than $2.806\%$** ($\approx 2.81\%$) of the remaining gap to $5/9$.
- *(Literature completeness note: Table 2 and Ref. 30 of Lidický–Volec also cite an unpublished 2025 private communication of Fujisawa, Kiem, Pokutta, and Spiegel reporting $0.55733$, for which no publicly verifiable certificate is available as of December 1, 2026.)*

| Milestone | Source / Interval | Exact Rational | Decimal | Gap to $5/9$ | Closed vs. Jeong et al. |
|---|---|---|---|---:|---:|
| Turán Conjecture (lower bound) | Turán (1941); Brown, Kostochka, Fon-der-Flaass | $5/9$ | `0.555555556` | `0` | — |
| `n = 6` Flag Algebras (numerical) | Razborov (2010) | — | `0.561666000` | `0.00611044` | — |
| `n = 6` Flag Algebras | Baber (2012) | — | `0.561500000` | `0.00594444` | — |
| Flag Algebras | `bitterlemma/erdos-500` (2026) | — | `0.561465000` | `0.00590944` | — |
| `n = 7` Flag Algebras + $S=0$ | Jeong, Park, Im, Lee, Yang (`arXiv:2609.27495v2`, Lean) | $\frac{14993367693127837}{26880000000000000}$ | `0.557788977` | `0.00223342` | baseline |
| `n = 7` Flag Algebras | Lidický & Volec (`arXiv:2610.33850`, Table 2, interval) | — | `0.557522000` | `0.00196644` | `11.954%` |
| Private communication (unpub.) | Fujisawa, Kiem, Pokutta, Spiegel (2025, no public cert) | — | `0.55733` | `0.00177` | (private) |
| **Step 0** (unconditional `n = 6`) | Plain $n=6$ SOS (`964` models, bundled factors) | $\frac{4212493463587}{7500000000000}$ | `0.561665795` | `0.00611024` | bootstrap (`< 5617/10000`) |
| **Step 1** (`n = 7` Picard) | $[5/9,\; 5617/10000]$ (`1,295,600` models) | $\frac{55843612995987}{100000000000000}$ | `0.558436130` | `0.00288057` | `< 11169/20000` |
| **Step 2** (`n = 7` Hybrid) | $[5/9,\; 11169/20000]$ (`1,295,600` models) | $\frac{668991487934407471}{1200000000000000000}$ | `0.557492907` | `0.00193735` | `13.256%` |
| **Step 3 (Final Bound)** | Dichotomy $[557/1000,\; 1115/2000]$ | **$\frac{624362834107994791}{1120000000000000000}$** | **`0.557466816`** | **`0.00191126`** | **`14.425%`** |

## Explicit Verification Scope

To maintain full mathematical transparency, verification is strictly divided across three complementary components:

1. **Real-Limit Flag-Algebra Arguments (`paper/paper.tex`, Sections 3–4):**
   - Proves from first principles that first-order degree stationarity (`DS4` of exact rank `5`, and `F^1_5` with `126` interval inequalities) and all four second-order blowup variational PSD cones (`Var2_t4`, established via cubic symmetrization) hold for *every* extremal $K_4^{(3)}$-free limit without uniqueness or finite-blowup assumptions.

2. **Standalone Core Lean 4.35.0 Formalization (`lean/TuranTetrahedron2026.lean` — 32 Public Theorems):**
   - Zero Mathlib, zero external packages, zero `sorry`, zero `admit`, zero `native_decide`, and **zero `Classical.choice`** (`13/32` zero-axiom; all `32/32` strictly within `{propext, Quot.sound}`).
   - Formally certifies: $T_3$ and Brown–Kostochka $B_6$ symmetry, $K_4^{(3)}$-freeness, exact $5/9$ density, degree regularity, strict non-uniqueness ($p_4(E_1) = 0$ vs. $1/36$), exact $6 \times 6$ circulant codegrees, and 9-term SOS `Var2` kernel (`T1`–`T12`); universal vertex-cloning preservation, induced-subgraph preservation, and the universal Fon-der-Flaass $\vec{C}_4$-free theorem (`T13`–`T15`); exact bilinear Gram-matrix SOS positivity (`T16`), algebraic soundness lemmas for `DS4`/`F^1_5`/`Var2`/finite-simplex inequalities/Picard bootstrapping/deterministic interval dichotomy (`T17a`–`T22`); and all exact rational chain, margin, gap-reduction (vs. both Jeong et al. and Lidický–Volec), scaling, and $S_7 = 5040$ combinatorial denominator identities (`T23`–`T30`).
   - **Explicit boundary of Lean:** `T17a`–`T17b` take degree stationarity as a hypothesis; `T18` proves cubic symmetrization unconditionally and takes the scalar variational inequality as a hypothesis for monotonicity; `T19` takes the weighted expectation signs as hypotheses; and `T29` chains supplied step implications for a scaled integer variable. Neither the real-limit flag-algebra continuum arguments nor the $964$ / $1{,}295{,}600$-model finite evaluations are performed inside Lean.

3. **Zero-Float Exact Rational Finite-Model Verifiers & Independent Pure-$S_7$ Hostile Auditor (`verifier/`):**
   - Bundles **all four** exact integer certificates (`verifier/certs/step0_exact.bin.xz` through `step3_exact.bin.xz`, `8.4 MB` total) together with exact JSON summaries and all C++/Python verification and solver sources. All checks in the C++ and Python verification executables and wrapper scripts use unconditional (`-DNDEBUG`- and `PYTHONOPTIMIZE=1`-immune) runtime guards.
   - **Step 0 (`verifier/src/certify_n6_step0.py --verify certs/step0_exact.bin.xz`):** Deterministic arbitrary-precision pure Python standard-library `int` verification of the bundled Gram factors over all `964` 6-vertex models using the C++-generated table from `lab_n6.cpp` (zero third-party Python dependencies, zero SDP re-solving required; never skipped in `verify_all.sh`).
   - **Steps 1–3 (`verifier/src/certify_k4_n7_exact.cpp`):** Exact `__int128` zero-float verification of the certified maximum over all `1,295,600` 7-vertex models (`~1.1s` per step; also prints a separate auxiliary floating-point $5/9$-litmus check with $10^{-11}$ tolerance). Across the per-model `__int128` evaluation arithmetic of both C++ evaluators, the uniform absolute ceiling is $4{,}307{,}531{,}141{,}718{,}824{,}935{,}740{,}300 < 2^{82}$, giving $> 45.16$ bits of headroom below $2^{127} - 1$. (The separate multi-word exact litmus comparisons below multiply by $W^7$, forming up to $113$-bit integers such as $5 \cdot 30^7 D_{\mathrm{bf}} M^2 \approx 9.92 \times 10^{33}$ in Step 2, and are handled in dedicated exact signed 256-bit arithmetic.)
   - **Independent Pure-$S_7$ Hostile Auditor (`verifier/src/hostile_audit_n7.cpp`, Steps 1–3):** Re-enumerates $n=4,5,6$ from scratch, checks all `964 * 2^15 = 31,588,352` 1-vertex extensions with race-free per-thread bitsets (`0` missing, `0` unhit; `500/500` full $S_7$-orbit uniqueness), directly averages over all $7! = 5040$ permutations from raw 35-bit masks (zero index tables) in exact `__int128`, **enforces bit-for-bit equality against the fast evaluator on all `329` sampled models per step (`987/987` checks across Steps 1–3)**, and verifies all 6 density-$5/9$ constructions directly from exact integer part weights in signed 256-bit integer arithmetic (**zero floats, zero tolerances**, `18/18` passed across Steps 1–3).

## Repository Structure

```text
.
├── LICENSE
├── README.md
├── paper/
│   ├── paper.tex                       # Full amsart LaTeX source
│   ├── paper.bib                       # Bibliography
│   ├── paper.bbl                       # Compiled bibliography
│   └── paper.pdf                       # Compiled preprint
├── lean/
│   ├── TuranTetrahedron2026.lean       # 32 standalone Lean 4.35.0 theorems
│   └── verify_lean.sh                  # Zero-warning compile + 32-theorem axiom audit
└── verifier/
    ├── Makefile                        # Builds all C++ verifiers, catalog builders, and solver tools
    ├── verify_all.sh                   # End-to-end 4-step exact + pure-S_7 audit script
    ├── VERIFICATION_SUMMARY.md         # Live verification record & 32-theorem axiom table
    ├── SHA256SUMS.txt                  # SHA-256 integrity manifest
    ├── litmus_59.json                  # 14-construction exact-5/9 litmus suite
    ├── step0_n6_exact_cert.json        # Step 0 exact rational summary (n = 6)
    ├── step1_exact_cert.json           # Step 1 exact rational summary (n = 7)
    ├── step2_exact_cert.json           # Step 2 exact rational summary (n = 7)
    ├── step3_exact_cert.json           # Step 3 exact rational summary (n = 7, final bound)
    ├── certs/
    │   ├── step0_exact.bin.xz          # Step 0 exact integer Gram factors (17 KB -> 95 KB)
    │   ├── step1_exact.bin.xz          # Step 1 exact integer certificate (271 KB -> 2.1 MB)
    │   ├── step2_exact.bin.xz          # Step 2 exact integer certificate (3.1 MB -> 15.3 MB)
    │   └── step3_exact.bin.xz          # Step 3 exact integer certificate (5.0 MB -> 20.2 MB)
    └── src/
        ├── lab_n6.cpp                  # n = 6 exact catalog & block builder
        ├── certify_n6_step0.py         # Step 0 pure-Python stdlib int verifier (+ optional --solve)
        ├── build_n7_catalog.cpp        # n = 7 exact catalog (1,295,600 models) & table builder
        ├── audit_n7_litmus.cpp         # 6-construction 5/9 n = 7 litmus projector & auditor
        ├── certify_k4_n7_exact.cpp     # Zero-float __int128 exact certifier (all 1,295,600 models)
        ├── hostile_audit_n7.cpp        # Zero-index-table pure-S_7 auditor + 987 cross-assertions + exact-int litmus
        ├── libk4n7.cpp                 # OpenMP flag-algebra evaluation library
        ├── op_o_turbo.c                # OpenMP-tiled BLAS3 Schur-complement drop-in for CSDP 6.2.0
        ├── write_subspace_sdp.cpp      # Hybrid subspace-PSD + rank-1 SDPA writer
        ├── run_subspace_sdp_cg.py      # Hybrid subspace-PSD + full-spectrum rank-1 CG solver
        ├── round_and_certify.py        # SVD factor compression & integer Gram rounder
        ├── solve_n7.py                 # Library loader & cutting-plane driver
        └── probe_primal_weapons.cpp    # Primal variational diagnostic probe
```

## Quickstart Verification

### 1. Verify All 32 Standalone Lean 4 Theorems

No Mathlib or external Lean packages are required. With Lean 4 (tested on v4.35.0) on your `PATH` (or passed as an argument):

```bash
./lean/verify_lean.sh
```

### 2. Verify All 4 Exact Rational Certificates Across All 964 ($n=6$) and 1,295,600 ($n=7$) Models

Requires a C++20 compiler with OpenMP (`g++`), `xz`, and Python 3 (stdlib only — no `numpy`, `scipy`, or SDP solver needed for verification!). Note that `build_n7_catalog` generates the deterministic `1.1 GB` lookup table `k4_n7_tables.bin` inside `TURAN_DATA_DIR` (default `verifier/data/`):

```bash
cd verifier
./verify_all.sh
```

Pass `--skip-completeness` to skip the exhaustive `31,588,352`-extension catalog completeness re-check while still running Step 0 (all 964 $n=6$ models), Steps 1–3 (all 1,295,600 $n=7$ models), all `987/987` bit-for-bit cross-evaluator assertions, and all `18/18` zero-float exact 256-bit integer $5/9$-litmus checks.

### 3. Verify SHA-256 Checksums

```bash
shasum -a 256 -c verifier/SHA256SUMS.txt
```

### 4. Rebuild the Preprint PDF

```bash
cd paper
pdflatex paper.tex && bibtex paper && pdflatex paper.tex && pdflatex paper.tex
```

## License

MIT License (see [`LICENSE`](LICENSE)).
