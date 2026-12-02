# BeaconLight Research — 2027 Preprints and Lean 4.33.1 Formalization Archive

This repository collects eight arXiv-ready LaTeX preprints (`main.tex` and compiled `main.pdf`) and fifteen standalone Lean 4.33.1 modules (342 public proven declarations: 222 theorems and 120 helper lemmas; zero `sorry`, zero `native_decide`, zero custom axioms) from BeaconLight Research spanning general relativity, extremal combinatorics, algebraic geometry, spectral graph theory, and discrete geometry. Every result separates its unconditional theorem statements from any conditional hypotheses or computational certificate layers so that mathematicians and referees can audit each claim directly.

## Master Index of Preprints and Lean 4.33.1 Modules

| Directory | Open Problem / Conjecture | New Bound / Exact Result | Prior Benchmark | Lean 4.33.1 Module (`0 sorry`, `0` custom axioms) | Scope | Files |
|---|---|---|---|---|---|---|
| [`2027-01-qnm-scc/`](2027-01-qnm-scc/) | Quasinormal modes (QNMs) and Strong Cosmic Censorship (SCC) in RNdS, KNdS, and KdS black holes | Certified $2^{-120}$ dyadic spectral enclosures across 36 RNdS modes, 16 KdS spin-$s$ modes, and unique transverse KNdS $\beta_1 = 1/2$ crossing $14880698 < 2^{26} a_*(b,d) < 14880699$ | Cardoso–Costa–Destounis–Hintz–Jansen (2018); Dias–Reall–Santos (2018) floating-point QNM studies | 5 companion modules (55 theorems, 550 LOC) in [`general-relativity-black-hole-theorems`](https://github.com/BeaconLight-Research/general-relativity-black-hole-theorems) | Unconditional on stated closed parameter boxes (two-layer trust boundary: dyadic certificate + Lean 4 algebraic lemmas) | [PDF](2027-01-qnm-scc/main.pdf) · [TeX](2027-01-qnm-scc/main.tex) |
| [`2027-01-kerr-bstar/`](2027-01-kerr-bstar/) | Uniform subextremal infimum $b_*$ of the spin-2 Kerr Teukolsky–Starobinsky constant | Strict rational enclosure $1505725059/10^7 < b_* < 1505725061/10^7$ (width $2 \times 10^{-7}$); unique extremal sector $(\ell,m) = (2,2)$ | Casals–Teixeira da Costa (2021) qualitative positivity $b_* > 0$ | Companion Lean 4.33.1 formalization in [`general-relativity-black-hole-theorems`](https://github.com/BeaconLight-Research/general-relativity-black-hole-theorems) | Unconditional over the full subextremal parameter and mode domain | [PDF](2027-01-kerr-bstar/main.pdf) · [TeX](2027-01-kerr-bstar/main.tex) |
| [`2027-02-erdos-128/`](2027-02-erdos-128/) | Erdős Problem #128 (sparse halves in triangle-free graphs; conjectured $\beta(G) \le 1/50$) | Universal zero-float bound $\beta(G) \le 489/20000 = 0.024450$ (`65/65` dense leaves, `4,368` general leaves = `4,264` elem + `104/104` SDP leaves, `156/156` exact rational Cholesky certs, `0` gaps); standalone elementary cover $2449/100000$; entire dense branch $\le 76/3125 = 0.024320$; exact $1/50$ for weighted $A_3$ blow-ups and two-pentagon mixtures | Razborov (2022) $\beta(G) \le 27/1024 \approx 0.026367$; Balogh–Clemen–Lidický (2021, Thm. 2) max-cut budgets $2/47, 1/25$ | [`Erdos128Witness.lean`](2027-02-erdos-128/Erdos128Witness.lean) (6 theorems) | Unconditional universal bound ($489/20000$) and dense-branch bound ($76/3125$); general $1/50$ conjecture remains open | [PDF](2027-02-erdos-128/main.pdf) · [TeX](2027-02-erdos-128/main.tex) |
| [`2027-02-klein-e220/`](2027-02-klein-e220/) | Hodge conjecture for Klein eightfolds at denominator $d = 220$ (Pastrana–Villaflor table) | Integral coefficient identity reducing all four exceptional degree classes $m \equiv 30, 130, 150, 190 \pmod{220}$ to a single degree-110 Fermat fourfold character | Pastrana–Villaflor (2026) character table leaving denominators 220 and 2046 open | [`Challenge/Basic.lean`](2027-02-klein-e220/Challenge/Basic.lean) (17 theorems) | Unconditional reduction identity; geometric algebraicity conditional on algebraicity of $b=(19,29,39,55,79,109)$ on $X_{110}^4$ | [PDF](2027-02-klein-e220/main.pdf) · [TeX](2027-02-klein-e220/main.tex) |
| [`2027-03-alan-lew-conjecture-1-5/`](2027-03-alan-lew-conjecture-1-5/) | Alan Lew's Conjecture 1.5 (partial sums of upper Laplacian eigenvalues of simplicial complexes) | Integer face cutoff $m \le k + \lfloor k\sqrt{k-1}/2 \rfloor$ in every dimension; abstract signed-matrix sharpness at index $k = 5, m = 10$ and $m \ge 11$ violation; Johnson-graph proof of simplicial non-realizability for complete ridge-adjacency families | Lew (2025) Conjecture 1.5 & Props. 7.3–7.4 (`arXiv:2508.04209`); Abebe–Pfeffer (2012); Abebe (2019); Kothari–Tudose (2026) | [`AlanLewConj15.lean`](2027-03-alan-lew-conjecture-1-5/AlanLewConj15.lean) (12 theorems, `Std`-only) | Unconditional in `main.tex` for $m \le N(k)$, abstract sharpness, and simplicial non-realizability; Lean checks scalar arithmetic and conditional $12/7$ ledger ratio | [PDF](2027-03-alan-lew-conjecture-1-5/main.pdf) · [TeX](2027-03-alan-lew-conjecture-1-5/main.tex) |
| [`2027-03-cospectral-srg/`](2027-03-cospectral-srg/) | Zhou relaxation $Z(G)$ and $\mathrm{CAT}(0)$ curvature on cospectral strongly regular graphs | Six-point upper certificate $Z(S) = 576/17 > 32 = Z(R) = E(R)$ separating Shrikhande $S$ from $4 \times 4$ rook graph $R$; weighted-star proof of Clebsch $E(C) = Z(C) = 32$; fifteen-vertex curvature separation $E(T(6)) = Z(T(6)) = 75/2$ vs. $E(KG(6,2)) < Z(KG(6,2)) = 135/4$ | Zhou (2026) `arXiv:2610.34273v3` (Lemma 5.1); Anand (2026) `arXiv:2611.36285v1` (Theorem 2.3); Foertsch–Lytchak–Schroeder (2007) | [`CospectralSRG.lean`](2027-03-cospectral-srg/CospectralSRG.lean) (6 theorems, core Lean) | Unconditional for $Z(S) = 576/17$, $Z(R) = 32$, $E(C) = Z(C) = 32$, $E(T(6)) = 75/2$, and $E(KG(6,2)) < 135/4$; whether $E(S) = 32$ remains open | [PDF](2027-03-cospectral-srg/main.pdf) · [TeX](2027-03-cospectral-srg/main.tex) |
| [`2027-04-tammes-spherical-codes/`](2027-04-tammes-spherical-codes/) | Tammes problem and optimal spherical codes across spheres $S^2$–$S^{31}$ (ambient $3 \le d \le 32$) | Universal $m$-simplex generalized-weighing antiprism family ($(4m^2s-1)t^2+2t-1=0$) and $X \oplus O_r$ orthogonal direct-sum lifts yielding **30 strict new world records** over Cohn's table across $d \in [25, 32]$: flagship rational $t^* = 1/19$ 63-regular code on $S^{30}$ ($N=80$) via Paley $GW(10,9;\mathbb{Z}_4)$ and $\oplus O_1$ (6 records), $CW(15,12) = F_3 \otimes CW(5,4)$ on $S^{30}$ ($N=90$) and $\oplus O_1$ (3 records), $BH(12,3)$ and $\oplus O_{1,2}$ (9 records), and Paley-3 $CW(14,13)$ and $\oplus O_{1..3}$ (12 records); plus Delsarte LP sharpness for $A(5, 1/5) = 16$ and $A(6, 1/4) = 27$, degree-6 root isolation on $S^3$ ($N=26$), and orthoplex tight-frame collapse classification | Cohn Table of Spherical Codes (`hdl.handle.net/1721.1/153543`); Delsarte–Goethals–Seidel (1977); Butson (1962); Ballinger et al. (2009); de Laat–Leijenhorst–de Muinck Keizer (2024); Leijenhorst (2025) | [`TammesRound11Records.lean`](2027-04-tammes-spherical-codes/TammesRound11Records.lean) (31 theorems, 3 lemmas), [`TammesRound10Records.lean`](2027-04-tammes-spherical-codes/TammesRound10Records.lean) (27 theorems, 22 lemmas), [`TammesExactCerts.lean`](2027-04-tammes-spherical-codes/TammesExactCerts.lean) (13 theorems), [`TammesOrthoplexFamily.lean`](2027-04-tammes-spherical-codes/TammesOrthoplexFamily.lean) (12 theorems) | Unconditional vector-level Lean 4 proofs for all 30 new records, $m$-simplex antiprisms, and $X \oplus O_r$ lifts; Delsarte LP arithmetic, root isolations, and geometric orthoplex classification | [PDF](2027-04-tammes-spherical-codes/main.pdf) · [TeX](2027-04-tammes-spherical-codes/main.tex) |
| [`2027-05-borsuk-distlap-polytopes/`](2027-05-borsuk-distlap-polytopes/) | Borsuk's partition conjecture ($d = 4, 5, 6$) near Jung's bound and Distance-Laplacian Brouwer conjecture on polytope graphs | Rational $(d+1)$-ball covers for $R^2 \ge 123/320$ ($d=4$), $51/125$ ($d=5$), $17/40$ ($d=6$); explicit ball covers for $5$-demicube and $2_{21}$; Distance-Laplacian Brouwer verification across six polytopes completing the $E_6 \to E_7 \to E_8$ Gosset sequence (24-cell, $5$-demicube, $2_{21}$, $3_{21}$, $4_{21}$, and 600-cell) | Jung (1901); Chalmers (2003); Aalipour et al. (2016); Huang (2026) Distance-Laplacian conjecture | [`BorsukDistLap.lean`](2027-05-borsuk-distlap-polytopes/BorsukDistLap.lean) (5 theorems), [`BorsukPolytopesRound6.lean`](2027-05-borsuk-distlap-polytopes/BorsukPolytopesRound6.lean) (28 theorems/lemmas), [`BorsukGossetE7E8.lean`](2027-05-borsuk-distlap-polytopes/BorsukGossetE7E8.lean) (29 theorems, 9 lemmas) | Conditional on $R^2 \ge r_0(d)$ for general diameter-1 sets; unconditional for the six finite polytope vertex sets and distance-Laplacian spectra | [PDF](2027-05-borsuk-distlap-polytopes/main.pdf) · [TeX](2027-05-borsuk-distlap-polytopes/main.tex) |
| [`2027-05-klein-e2046-lean4/`](2027-05-klein-e2046-lean4/) | Hodge conjecture for Klein eightfolds at denominator $d = 2046$ (Pastrana–Villaflor table) | Core-Lean verification of exact integer linear relation $(Ax)_r = b_r$ (633 nonzero integer entries across 1,023 rows indexed by nonzero representatives; 10 nonzero coordinates in $b$) with multiplier $1$ for all four exceptional degree residues | Pastrana–Villaflor (2026) character table (remaining denominator 2046) | [`KleinE2046Skeleton.lean`](2027-05-klein-e2046-lean4/KleinE2046Skeleton.lean) (13 theorems, core Lean only, `v4.33.1` & `v4.35.0`) | Unconditional exact integer identity `multiplier_one_exact`; geometric descent from Fermat varieties of dims $2, 2, 10, 30$ to the Klein eightfold summand is conditional/separate | [Lean](2027-05-klein-e2046-lean4/KleinE2046Skeleton.lean) |
| [`2027-05-erdos-1085-lenz/`](2027-05-erdos-1085-lenz/) | Erdős Problem #1085 (maximum unit-distance pairs $f_d(n)$ in $\mathbb{R}^d$, $d = 2$ and $d \ge 4$) | Planar Erdős (1946) lower bound $\exists c > 0,\, \forall^\infty n,\, n^{1 + c/\log\log n} < f_2(n)$ (`erdos_1085.variants.lower_d2`) via self-contained Gaussian-integer lattice, Gauss circle, Mertens, and Chebyshev estimates; explicit Turán-sharp Lenz bound $f_d(n) \ge \frac{p-1}{2p} n^2 - \frac{p}{8}$ ($p = \lfloor d/2 \rfloor$) matching `FormalConjectures/ErdosProblems/1085.lean`; exact $8 \mid n$ inscribed-square bound $f_4(n) \ge n^2/4 + n$; exact 16-cell count $24$ at $n = 8$ | Erdős (1946); Lenz (1955); Erdős (1960); `google-deepmind/formal-conjectures` (`1085.lean`) | [`Erdos1085Lenz.lean`](2027-05-erdos-1085-lenz/Erdos1085Lenz.lean) (8 public declarations: 7 theorems, 1 lemma), [`Erdos1085LowerD2.lean`](2027-05-erdos-1085-lenz/Erdos1085LowerD2.lean) (48 public declarations: 8 theorems, 40 lemmas; 70 total with private helpers) | Unconditional for planar $d = 2$ lower bound, all $d \ge 4$ Lenz lower bounds, $8 \mid n$ inscribed-square family, and $n = 8$ 16-cell realization | [Lean ($d\ge 4$)](2027-05-erdos-1085-lenz/Erdos1085Lenz.lean) · [Lean ($d=2$)](2027-05-erdos-1085-lenz/Erdos1085LowerD2.lean) |
| [`2027-05-erdos-503-isosceles/`](2027-05-erdos-503-isosceles/) | Erdős Problem #503 (maximum cardinality $\operatorname{iso}(n)$ of isosceles sets in $\mathbb{R}^n$) | Uniform finiteness bound (`isosceles_bddAbove`); general lower bounds $\binom{n+1}{2}$ (`FormalConjectures/ErdosProblems/503.lean`) and $\binom{n+1}{2} + 1$; exact sharp lower bounds $\operatorname{iso}(6) \ge 28$ (Schläfli $2_{21}$ + center) and $\operatorname{iso}(8) \ge 45$ (Lisoněk purely rational set) | Blokhuis (1984) upper bound $\binom{n+2}{2}$; Lisoněk (1997); `google-deepmind/formal-conjectures` (`503.lean`) | [`Erdos503Isosceles.lean`](2027-05-erdos-503-isosceles/Erdos503Isosceles.lean) (58 declarations: 15 theorems, 43 lemmas) | Unconditional for uniform boundedness, general $\binom{n+1}{2}$ and $\binom{n+1}{2}+1$ bounds, and exact $\mathbb{R}^6$ ($28$) and $\mathbb{R}^8$ ($45$) lower bounds | [Lean](2027-05-erdos-503-isosceles/Erdos503Isosceles.lean) |

## 30-Second Independent Verification Guide

All Lean modules in this repository were verified with **Lean 4.33.1** (`0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms).

### Allowed Axioms

Every theorem depends solely on a subset of the three standard Lean 4 kernel axioms:
- `propext`
- `Classical.choice`
- `Quot.sound`

No `Lean.ofReduceBool` (`native_decide`), no `sorryAx`, and no user-declared `axiom` statements appear anywhere in the repository.

### 1. Core-Lean / `Std`-Only Modules (Zero Mathlib Required)

`2027-02-klein-e220/Challenge/Basic.lean`, `2027-03-alan-lew-conjecture-1-5/AlanLewConj15.lean` (`Std`-only), `2027-03-cospectral-srg/CospectralSRG.lean`, and `2027-05-klein-e2046-lean4/KleinE2046Skeleton.lean` require only the Lean 4.33.1 toolchain (no Mathlib):

```bash
lean 2027-02-klein-e220/Challenge/Basic.lean
lean 2027-03-alan-lew-conjecture-1-5/AlanLewConj15.lean
lean 2027-03-cospectral-srg/CospectralSRG.lean
lean 2027-05-klein-e2046-lean4/KleinE2046Skeleton.lean
```

### 2. Mathlib Modules

From any Lean 4.33.1 project directory with `Mathlib` configured in `lakefile.toml` / `lakefile.lean`:

```bash
lake env lean /path/to/beaconlight-lean4-preprints-2027/2027-02-erdos-128/Erdos128Witness.lean
lake env lean /path/to/beaconlight-lean4-preprints-2027/2027-04-tammes-spherical-codes/TammesExactCerts.lean
lake env lean /path/to/beaconlight-lean4-preprints-2027/2027-04-tammes-spherical-codes/TammesOrthoplexFamily.lean
lake env lean /path/to/beaconlight-lean4-preprints-2027/2027-04-tammes-spherical-codes/TammesRound10Records.lean
lake env lean /path/to/beaconlight-lean4-preprints-2027/2027-04-tammes-spherical-codes/TammesRound11Records.lean
lake env lean /path/to/beaconlight-lean4-preprints-2027/2027-05-borsuk-distlap-polytopes/BorsukDistLap.lean
lake env lean /path/to/beaconlight-lean4-preprints-2027/2027-05-borsuk-distlap-polytopes/BorsukPolytopesRound6.lean
lake env lean /path/to/beaconlight-lean4-preprints-2027/2027-05-borsuk-distlap-polytopes/BorsukGossetE7E8.lean
lake env lean /path/to/beaconlight-lean4-preprints-2027/2027-05-erdos-1085-lenz/Erdos1085Lenz.lean
lake env lean /path/to/beaconlight-lean4-preprints-2027/2027-05-erdos-1085-lenz/Erdos1085LowerD2.lean
lake env lean /path/to/beaconlight-lean4-preprints-2027/2027-05-erdos-503-isosceles/Erdos503Isosceles.lean
```

### 3. Axiom and Hygiene Audit

To confirm the absence of `sorry`, `admit`, `native_decide`, and custom `axiom` declarations across all `.lean` files:

```bash
grep -rnE '\b(sorry|admit|native_decide)\b|^axiom\b' --include='*.lean' .
```

Expected output: empty (exit status 1). To inspect the exact axiom footprint of any theorem, append `#print axioms <Namespace.theorem_name>` to a temporary copy and run `lake env lean`.

## Frequently Asked Questions (FAQ)

### What universal bound does `2027-02-erdos-128` prove for Erdős Problem #128?
Theorem 1 in [`2027-02-erdos-128/main.pdf`](2027-02-erdos-128/main.pdf) proves unconditionally that every finite simple triangle-free graph $G$ of order $n$ contains $\lfloor n/2 \rfloor$ vertices spanning at most $\frac{489}{20000} n^2 = 0.024450\, n^2$ edges, improving on our standalone elementary cover ($2449/100000 = 0.024490$) and Razborov's published bound ($27/1024 \approx 0.026367$), using the Balogh–Clemen–Lidický (2021, Theorem 2) max-cut density budgets ($q+j \le 2/47$ in general and $q+j \le 1/25$ for $m \ge 3197/20000$) as external inputs. On the entire dense branch ($m \ge 3197/20000$, $q+j \le 1/25$), the deletion lemma further yields $\beta(G) \le 76/3125 = 0.024320$. The conjectured sharp constant $1/50 = 0.02$ remains open in general and is proved here for all weighted blow-ups of the Andrásfai graph $A_3$ and all mixtures of two uniform pentagons with triangle-free crossing edges.

### Are all Lean 4 proofs in this repository `sorry`-free and `native_decide`-free?
Yes. All fifteen `.lean` files (342 public proven declarations: 222 theorems and 120 helper lemmas) compile cleanly under Lean 4.33.1 (with `TammesRound10Records.lean` and `TammesRound11Records.lean` also verified on Lean 4.35.0) with `0 sorry`, `0 admit`, `0 native_decide`, and `0` custom axioms. Finite arithmetic checks use kernel-checked `decide` or `decide +kernel`, depending only on standard Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Which results are unconditional and which are conditional?
- **Unconditional:** The universal Erdős #128 bound $\beta(G) \le 489/20000 = 0.024450$ (and dense-branch bound $76/3125 = 0.024320$); the spin-2 Kerr Teukolsky–Starobinsky enclosure $150.5725059 < b_* < 150.5725061$; the RNdS/KNdS/KdS QNM enclosures on their stated closed parameter boxes; the Alan Lew Conjecture 1.5 cutoff $m \le k + \lfloor k\sqrt{k-1}/2 \rfloor$ and abstract signed-graph sharpness at $k = 5, m = 10$; the Zhou relaxation separation $Z(R) = 32 < 576/17 = Z(S)$ and Clebsch equality $E(C) = Z(C) = 32$; all Tammes spherical-code constructions, Delsarte LP sharpness checks, and rotated orthoplex antiprism tight-frame classifications; the finite polytope ball covers and Distance-Laplacian Brouwer verifications for the 24-cell, 5-demicube, $2_{21}$ ($E_6$), $3_{21}$ ($E_7$), $4_{21}$ ($E_8$), and 600-cell; the finite integer linear identities for Klein eightfolds at denominators $d = 220$ and $d = 2046$; the Erdős #1085 planar $d = 2$ lower bound $f_2(n) > n^{1 + c/\log\log n}$, Lenz lower bounds for $d \ge 4$, $8 \mid n$ inscribed-square lower bound in $\mathbb{R}^4$, and exact 16-cell count $24$; and the Erdős #503 uniform boundedness theorem, general $\binom{n+1}{2}$ and $\binom{n+1}{2}+1$ lower bounds, and exact $\mathbb{R}^6$ ($28$) and $\mathbb{R}^8$ ($45$) lower bounds.
- **Conditional / Partial:** The general Borsuk $(d+1)$-ball covers in $d \in \{4, 5, 6\}$ are conditional on the circumradius lower bounds $R^2 \ge 123/320$, $51/125$, and $17/40$ respectively (general sets below those thresholds remain open). For Klein eightfolds at $d = 220$, geometric algebraicity is conditional on the algebraicity of the degree-110 Fermat fourfold character $b = (19, 29, 39, 55, 79, 109)$; at $d = 2046$, `KleinE2046Skeleton.lean` certifies the exact integer linear identity $(Ax)_r = b_r$ (`multiplier_one_exact`, multiplier 1) across all 1,023 rows indexed by nonzero representatives, while geometric descent from the standard column generators on Fermat varieties of dimensions $2, 2, 10, 30$ to the rational Klein eightfold summand (via linear-factor-only deletion, Fermat-cover correspondence, and rational-orbit descent) is conditional/separate. For cospectral SRGs, whether the curvature-constrained optimum $E(S) = 32$ remains open.

### How can a mathematician independently verify, critique, or endorse these preprints?
Every manuscript is distributed as self-contained LaTeX (`main.tex`) alongside its compiled PDF (`main.pdf`) and Lean 4.33.1 verification modules. Independent verification requires only a standard TeX distribution (e.g., Tectonic or TeX Live) and Lean 4.33.1. See the section below for direct contact and issue reporting.

## For Mathematicians and Referees (Validation, Critique, and arXiv Endorsement)

- **Author:** Drew Garman — BeaconLight Research (`dru@drewgarman.dev`)
- **Refutation, Counterexamples, and Referee Reports:** Please open a GitHub Issue on this repository or email `dru@drewgarman.dev` with the directory name, theorem/lemma number, and line reference. Confirmed errors or tighter bounds are documented transparently in the repository history.
- **arXiv Endorsement:** Mathematicians with endorsement privileges in `math.CO`, `math.MG`, `math.AG`, `gr-qc`, or `math-ph` who have audited any preprint above and are willing to endorse arXiv submission may contact `dru@drewgarman.dev`.

## Sibling Repositories (`BeaconLight-Research`)

Additional full certificate archives, auxiliary Python exact-arithmetic scripts, and earlier 2026 formalizations are maintained in the sibling repositories:

1. [`idirectships/solved-conjectures`](https://github.com/idirectships/solved-conjectures) — Master index of machine-verified mathematics, Lean 4 proofs, and exact-arithmetic certificates.
2. [`BeaconLight-Research/general-relativity-black-hole-theorems`](https://github.com/BeaconLight-Research/general-relativity-black-hole-theorems) — Certified General Relativity results across six black-hole pillars (including companion Lean 4 modules for `2027-01-qnm-scc` and `2027-01-kerr-bstar`).
3. [`BeaconLight-Research/erdos-170-19-610-certified-proofs`](https://github.com/BeaconLight-Research/erdos-170-19-610-certified-proofs) — Machine-checked certificates and Lean 4 formalizations for open Erdős problems (#170, #19, #610).
4. [`BeaconLight-Research/alan-lew-conjecture-1-5`](https://github.com/BeaconLight-Research/alan-lew-conjecture-1-5) — Companion archive for Alan Lew's Conjecture 1.5 combining Lean 4.33.1 formal reductions ($k = 1, 2$), finite computational sweeps, and external/pending spectral coverage audits.
5. [`BeaconLight-Research/spectral-graph-and-simplicial-theorems`](https://github.com/BeaconLight-Research/spectral-graph-and-simplicial-theorems) — Certified bounds and counterexamples in spectral graph theory, simplicial complexes, and Steklov eigenvalues.
6. [`BeaconLight-Research/quantum-mub10-ame84-and-borsuk4`](https://github.com/BeaconLight-Research/quantum-mub10-ame84-and-borsuk4) — Exact-arithmetic obstructions in quantum information ($\mathrm{AME}(8,4)$, $\mathbb{C}^{10}$ MUBs) and discrete geometry (Borsuk $d = 4$).

## License

- **Lean 4.33.1 source code (`*.lean`):** MIT License (see [`LICENSE`](LICENSE)).
- **Manuscripts and documentation (`*.tex`, `*.pdf`, `*.md`):** Creative Commons Attribution 4.0 International (CC-BY-4.0).
