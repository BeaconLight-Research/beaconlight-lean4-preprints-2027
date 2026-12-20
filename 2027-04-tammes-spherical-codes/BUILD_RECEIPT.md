# Tammes Spherical Codes Build and Verification Receipt

## Release artifacts

Package only the release files below (plus this receipt and `README.md`) for public distribution; do not archive working notes or auxiliary files.

| File | SHA-256 | Role |
| --- | --- | --- |
| `main.tex` | `c8c7d3865a3a52777431c830b38ff20337073eaf6d79ab8170ed3fee6120fe51` | Pure-ASCII LaTeX manuscript source (v2.1) |
| `main.pdf` | `15da04d06e2ce3eae865555d133a2d4728f30da87da8069d26a58ed844e7f406` | Compiled US Letter PDF |
| `TammesExactCerts.lean` | `cb1121354a607312f5086037b8eff2415f279cfb479e9b89ea9f671a5ff6d821` | Lean 4.33.1 Delsarte LP arithmetic + sextic root-isolation certificates (13 public theorems, 0 public lemmas; 109 lines) |
| `TammesOrthoplexFamily.lean` | `2338ea6696ba7319ecd745d065b0f9b7667a1a905a2d95f1dc70ccd56d56cc02` | Lean 4.33.1 arithmetic collapse, exact roots, isolations, and contact-formula evaluations (12 public theorems, 0 public lemmas; 100 lines) |
| `TammesRound10Records.lean` | `d4b9056858494fc99378e90cdbc2396f002d7b18e29ac5aa890f7da8bd8549d6` | Lean 4.33.1 vector-level complex $k$-triangle antiprism feasibility, $\mathbb{Z}[\omega]$ orthogonality, rational-threshold feasibility ($1/9, 1/13$), 9 standing base benchmark inequalities (Dec 1, 2026 baseline), and $S^4$ cubic isolation/margin (27 public theorems, 22 public lemmas; 807 lines) |
| `TammesRound11Records.lean` | `d02edacfb0474d4e453df252242d095489c73eb21d2d966739cfe6aa92f1953b` | Lean 4.33.1 scalar $m$-simplex identities, $X\oplus O_r$ lift feasibility, $m=3$ tetrahedron antiprism & $80$-point $S^{30}$ feasibility at $1/19$, $GW(10,9;\mathbb{Z}_4)$ and $CW(15,12)$ orthogonality, and 21 Dec 1, 2026 pre-Borisov benchmark inequalities (imports shared `ZOmega`/`omegaC`/`bh12Matrix`/`paley14Matrix` from `TammesRound10Records.lean`; 29 public theorems, 3 public lemmas; 1,283 lines) |
| `verify_tammes_records.py` | `1156568c83f2301f096a3d896536feaef18015b66b313f2493ac661648d51473` | Standalone Python/SymPy verifier (symbolic algebra, Hadamard-core $Q^2=I_7$, exact contact attainment $s(X)=t^*$ & regularity, $E_8\to 600$-cell projector, $(8,28)$ raw coordinates, and archived Dec 1, 2026 30-row baseline snapshot) |
| `lakefile.toml` | `a92cccafb4480d06f420bef1f29ddcbe37987c3b3b2993fbe380e31fefb14235` | Lake v4.33.1 package manifest (`tammes_spherical_codes`) |
| `lake-manifest.json` | `1430e8d0021f8380cf1ce2a2cdbb09f10f51843eda2940e9c4a9b3e532960a22` | Pinned Mathlib `v4.33.1` dependency lockfile (`0df444a360eaa60ab8c11dca51a86af692955474`) |
| `lean-toolchain` | `3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71` | Pinned Lean toolchain (`leanprover/lean4:v4.33.1`) |

## Manuscript build

- **Version / Date:** v2.1 (December 2026)
- **Command:** `tectonic main.tex`
- **Result:** exit status `0`, `0` errors, `0` undefined references (`0 [?]`), `0` overfull hboxes, `17` US Letter pages (`612 x 792 pts`).
- **Hygiene:** `main.tex` is pure 7-bit ASCII (`0` non-ASCII bytes). Both `main.tex` and extracted `main.pdf` text contain an explicit `Drew Garman / BeaconLight Research, Phoenix, AZ / dru@drewgarman.dev` author block, `December 2026` date, canonical `BeaconLight-Research` repository URL, and no local workstation paths or internal host labels.

## Lean 4 formal verification

- **Primary toolchain (`lean-toolchain`):** `leanprover/lean4:v4.33.1` (`Lean version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release`)
- **Mathlib (`lake-manifest.json`):** `https://github.com/leanprover-community/mathlib4`, `inputRev: v4.33.1`, commit `0df444a360eaa60ab8c11dca51a86af692955474`
- **Secondary verification:** `TammesRound10Records.lean` and `TammesRound11Records.lean` were additionally checked against `leanprover/lean4:v4.35.0` (Mathlib `v4.35.0`). Note: the 2026-12-02 and 2026-12-04 revisions of `TammesRound10Records.lean` and `TammesRound11Records.lean` modified comments and docstrings only (zero executable/proof token diff verified programmatically).
- **Replay commands (inside a Mathlib Lake workspace):**
  - `lake env lean TammesExactCerts.lean`
  - `lake env lean TammesOrthoplexFamily.lean`
  - `lake env lean TammesRound10Records.lean`
  - `lake env lean TammesRound11Records.lean`
- **Trust boundary:** All four modules contain `0 sorry`, `0 admit`, `0 native_decide`, and `0` custom `axiom` declarations, using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The Lean modules verify scalar identities, concrete matrix orthogonality checks (via `decide`), vector-level spherical-code feasibility (unit norms and pairwise inner products $\le t^*$), orthogonal direct-sum lift feasibility, real-root isolations, and all 30 strict benchmark inequalities against the December 1, 2026 pre-Borisov snapshot of the Table of Spherical Codes (16 standing world records as of December 4, 2026 + 14 pre-Borisov historical improvements superseded by Borisov 2026). Entrywise Gram rationality, exact contact attainment (including surviving-base-neighbor attainment for Table 1 deletions), contact regularity, Gram spectra, PSD/rank via the frame operator, spherical harmonic positivity, and symbolic resultant elimination are established by the geometric and algebraic proofs in `main.tex`.

## Complete 106-declaration unique public inventory (81 theorems + 25 lemmas)

### 1. `TammesExactCerts.lean` (13 public theorems, 0 public lemmas)

- `TammesExactCerts.D5.normalized` (`[propext, Classical.choice, Quot.sound]`)
- `TammesExactCerts.D5.expansion` (`[propext, Classical.choice, Quot.sound]`)
- `TammesExactCerts.D5.positive` (`[propext, Classical.choice, Quot.sound]`)
- `TammesExactCerts.D5.nonpos` (`[propext, Classical.choice, Quot.sound]`)
- `TammesExactCerts.D5.ratio` (`[propext, Classical.choice, Quot.sound]`)
- `TammesExactCerts.D6.normalized` (`[propext, Classical.choice, Quot.sound]`)
- `TammesExactCerts.D6.expansion` (`[propext, Classical.choice, Quot.sound]`)
- `TammesExactCerts.D6.positive` (`[propext, Classical.choice, Quot.sound]`)
- `TammesExactCerts.D6.nonpos` (`[propext, Classical.choice, Quot.sound]`)
- `TammesExactCerts.D6.ratio` (`[propext, Classical.choice, Quot.sound]`)
- `TammesExactCerts.endpoint_signs` (`[propext, Classical.choice, Quot.sound]`)
- `TammesExactCerts.strictMono_right` (`[propext, Classical.choice, Quot.sound]`)
- `TammesExactCerts.isolated_root` (`[propext, Classical.choice, Quot.sound]`)

### 2. `TammesOrthoplexFamily.lean` (12 public theorems, 0 public lemmas)

- `TammesOrthoplexFamily.tight_frame_collapse_only_cube_or_demicube` (`[propext, Quot.sound]`)
- `TammesOrthoplexFamily.quadratic_strictMonoOn` (`[propext, Classical.choice, Quot.sound]`)
- `TammesOrthoplexFamily.s4_positive_root` (`[propext, Classical.choice, Quot.sound]`)
- `TammesOrthoplexFamily.s10_positive_root` (`[propext, Classical.choice, Quot.sound]`)
- `TammesOrthoplexFamily.s6_isolated_root` (`[propext, Classical.choice, Quot.sound]`)
- `TammesOrthoplexFamily.s8_isolated_root` (`[propext, Classical.choice, Quot.sound]`)
- `TammesOrthoplexFamily.s4_contacts` (`[propext]`)
- `TammesOrthoplexFamily.s6_contacts` (`[propext]`)
- `TammesOrthoplexFamily.s8_contacts` (`[propext]`)
- `TammesOrthoplexFamily.s10_contacts` (`[propext]`)
- `TammesOrthoplexFamily.s12_contacts` (`[propext]`)
- `TammesOrthoplexFamily.s14_contacts` (`[propext]`)

### 3. `TammesRound10Records.lean` (27 public theorems, 22 public lemmas; 49 total)

**Public lemmas (22):**
`omegaC_re`, `omegaC_im`, `omegaC_sq`, `star_omegaC`, `omegaC_mul_star`, `omegaC_cube`, `omegaC_pow_mul_star`, `omegaC_pow_re_eq`, `neg_omegaC_triple_re_le`, `ZOmega.toComplex_zero`, `ZOmega.toComplex_one`, `ZOmega.toComplex_ofNat`, `ZOmega.toComplex_add`, `ZOmega.toComplex_mul`, `ZOmega.toComplex_conj`, `ZOmega.toComplex_ofExp`, `toComplex_sumFin`, `tStar_eq_inv`, `tStar_pos`, `tStar_lt_one`, `tStar_balance`, `realDot_symm`.

**Public theorems (27):**
`tStar_quadratic`, `card_antiprismIdx`, `antiprismVec_unit_norm`, `antiprismVec_inner_le`, `antiprism_subcode`, `butson3_tight_frame_collapse_unique`, `bh12_isButson3Weighing`, `tStar_12_eq`, `tStar_12_quadratic`, `tStar_12_bounds`, `record_d25_beats_benchmarks`, `record_s24_codes`, `paley14_isButson3Weighing`, `tStar_13_eq`, `tStar_13_quadratic`, `tStar_13_bounds`, `record_d29_beats_benchmarks`, `record_s28_codes`, `paley5_isButson3Weighing`, `tStar_4_eq`, `rational_code_s10_n30`, `bh9_isButson3Weighing`, `tStar_9_eq`, `rational_code_s18_n54`, `s4Cubic_strictMonoOn`, `s4Cubic_isolated_root`, `s4_ac_margin`.

### 4. `TammesRound11Records.lean` (29 public theorems, 3 public lemmas; 32 total; imports shared definitions from `TammesRound10Records.lean`)

**Public lemmas (3):**
`eucDot_symm`, `card_liftIdx`, `card_tetraAntiprismIdx`.

**Public theorems (29):**
`tStarSimplex_eq_inv`, `tStarSimplex_pos`, `tStarSimplex_lt_one`, `tStarSimplex_quadratic`, `tStarSimplex_balance`, `tStarSimplex_rational_sq`, `tStarSimplex_3_9`, `tStarSimplex_2_12`, `tStarSimplex_2_13`, `sphericalCode_orthoplex_lift`, `sphericalCode_subcode`, `gwBlock_orth`, `tetraAntiprismVec_unit_norm`, `tetraAntiprismVec_inner_le`, `tetraAntiprism_code`, `paleyGW10_isGWZ4`, `paleyGW10_s30_code`, `triAntiprism_code`, `cw15_isButson3Weighing`, `cw15_s30_code`, `bh12_s24_code`, `paley14_s28_code`, `tStar_2_12_bounds`, `tStar_2_13_bounds`, `records_paleyGW10_six`, `records_cw15_three`, `records_bh12_lifts_five`, `records_paley14_lifts_seven`, `all_21_round11_records`.

## Exact algebraic and external-table checks

- **Order-12 Gram witness (`Theorem 1`):** Verified $\det B = 108$, unit diagonal, $G^2 = 3G$, rank $4$, and unordered pair counts $(12, 12, 6, 36)$ in exact rational arithmetic.
- **Degree-6 cyclic orbit polynomial (`Theorem 2`):** Verified the thirteenth cyclotomic resultant factorization $2^{-24}p(t)^2$ and the finite-field irreducibility certificate modulo $3$: monic reduction $f(x)=x^6+x^4-x^3+1 \in \mathbb{F}_3[x]$ satisfies $\gcd(f, x^{3^k}-x)=1$ for $k=1,2,3$ and $x^{3^6}\equiv x \pmod f$.
- **Four high-dimensional witnesses (`Theorems 4 and 5`):** Verified exact orthogonality, PSD frame-operator ranks ($25, 29, 31, 31$), contact degrees ($57, 65, 63, 66$), and all 30 strict improvements over the December 1, 2026 pre-Borisov snapshot of Cohn's Table of Spherical Codes (`hdl.handle.net/1721.1/153543`): $9$ standing base records ($BH(12,3)$ and $CW(14,13)$) $+$ $7$ standing $\oplus O_1$ lifted records ($BH(12,3)\oplus O_1$ and $CW(14,13)\oplus O_1$) $= 16$ standing world records on `spherical-codes.org` (live audit December 4, 2026), plus $14$ pre-Borisov historical improvements ($2$ from $BH(12,3)\oplus O_2$, $3$ from $CW(14,13)\oplus O_2, O_3$, $6$ from $GW(10,9;\mathbb{Z}_4)$, and $3$ from $CW(15,12)$) subsequently superseded by Vadim Borisov (2026).
- **600-cell projector (`Section 6`):** Verified $PP^T = I_4$ in $\mathbb{Q}(\sqrt{5})$ and finite enumeration of all $240$ $E_8$ roots into two concentric copies of the $600$-cell ($120$ points at norm $1$ and $120$ at norm $\phi$).
- **External table comparison (`Section 7`):** Checked the published $(8,28)$ coordinate file from `spherical-codes.org` in exact rational arithmetic: among $378$ unordered pairs, $246$ have positive dot product and every positive pair satisfies $(u\cdot v)^2 < (453/2500)^2(u\cdot u)(v\cdot v)$, while the remaining $132$ nonpositive pairs pass the one-sided bound automatically.
