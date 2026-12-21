# Twenty-Six Exact Algebraic Improvements to Sloane's Table of Real Grassmannian Line Packings

- **Author:** Drew Garman (BeaconLight Research, Phoenix, AZ — `dru@drewgarman.dev`)
- **Date:** December 2026
- **arXiv Categories:** `math.MG` (primary), `math.CO` (cross-list)
- **MSC 2020:** `52C17`, `05B20` (primary); `05E30`, `15A18`, `42C15` (secondary)
- **Canonical Repository Path:** `https://github.com/BeaconLight-Research/beaconlight-lean4-preprints-2027` (`2027-05-grassmannian-26-beats/`)
- **Baseline Reference:** Exact bounds certified against the printed baseline table values from Sloane's frozen 1997 `grassTab.html` (`https://neilsloane.com/grass/grassTab.html`, snapshot verified December 4, 2026), with Group A calibrated against Henry Cohn's active table (`https://cohn.mit.edu/grassmannian/`, December 2026); the external historical eight-family sweep ledger is not bundled in `certify_grassmannian.py`.
- **Verification:** Zero-float symbolic (SymPy 1.14.0) + exact integer verifier (`certify_grassmannian.py`)

## Main Results

1. **Group A — 15 exact algebraic improvements in $d \in \{15, 16\}$ ($N \in [28, 40]$):**
   - `PaleyETF(15, 30)` ($q = 29$, $\mu = 1/\sqrt{29}$, $D = 28/29$): strictly improves `(15, 28)` and `(15, 29)`.
   - `DirectSum(Ortho(1,1) + PaleyETF(15, 30))` ($\mu = 1/\sqrt{29}$, $D = 28/29$): strictly improves `(16, 31)`.
   - `L3(6)_ETF(15, 36)` (cyclic $6 \times 6$ Latin square graph $\mathrm{srg}(36, 15, 6, 6)$, $\mu = 1/5$, $D = 24/25$): strictly improves `(15, 31)` through `(15, 36)`; `(15, 36)` saturates the Welch bound and is provably globally optimal.
   - `GQ(3,3)_Eq(16, 40)` (exact rational $J$-equalization of the symplectic generalized quadrangle $W(3) = \mathrm{GQ}(3,3) = \mathrm{srg}(40, 12, 2, 4)$, $\mu = 1/5$, $D = 24/25$): strictly improves `(16, 35)` through `(16, 40)`.

2. **Group B — 11 exact improvements over the even-parity hemicube in even $d \in [12, 32]$ ($N = 2^{d-2}$):**
   - Graham–Sloane constant-weight signed packings of weight $w < d/2$ achieve $\mu = (w-2)/w$ and $D = 4(w-1)/w^2$, strictly beating every `[CHS96] Hemicube` entry $D_{\mathrm{hemi}}(d) = 8(d-2)/d^2$ across $d \in \{12, 14, \dots, 32\}$ by $+0.052296$ to $+0.111111$ in $D$, with $d = 12$ ($w = 5$) as the sharp minimal even dimension.

## Reproduction

```bash
python3 certify_grassmannian.py
tectonic main.tex
```

## Files

- `main.tex` / `main.pdf`: Publication-grade US Letter preprint.
- `certify_grassmannian.py` (SHA-256 `e38ca784bd28c560b3eef142dcc6fb88673def9131add81a10ba940a42377e15`): Zero-float SymPy and exact-integer verification suite for all 26 improvements and the sharp $d = 12$ hemicube threshold.
- `certified_beats.json` (SHA-256 `203befe6e3a0ad37121905262c08b8a27fd7206873e92c04e79cb561eff24859`): Machine-readable output of `certify_grassmannian.py`.
