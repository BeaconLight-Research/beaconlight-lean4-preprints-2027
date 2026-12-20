# Exact Chromatic Indices of Binary Line Refinements of PG(2,3) and AG(2,3) in Lean 4

- **Author:** Drew Garman (BeaconLight Research, Phoenix, AZ — `dru@drewgarman.dev`)
- **Date:** December 2026
- **arXiv Categories:** `math.CO` (primary), `math.LO` (cross-list)
- **MSC 2020:** `05C15`, `05C65` (primary); `51E15`, `68V20` (secondary)
- **Canonical Repository Path:** `https://github.com/BeaconLight-Research/beaconlight-lean4-preprints-2027` (`2027-05-erdos-19-refinements/`)
- **Lean 4.36.0 Packages (zero external dependencies, pinned `lean-toolchain` + `lake-manifest.json`, `-DwarningAsError=true`):**
  - `lean-pg23/` (`Erdos19`, 12 modules / 26 Lake jobs, `17/17` public theorems `#print axioms`-audited, `0 sorry`, `0 admit`, `0 native_decide`, standard axioms only)
  - `lean-ag23/` (`Erdos19AG23`, 12 modules / 26 Lake jobs, `17/17` public theorems `#print axioms`-audited, `0 sorry`, `0 admit`, `0 native_decide`, standard axioms only; independently checked by Nanoda 0.4.19 — 3,255 declarations, zero errors)

## Main Results

1. **Projective plane $\mathrm{PG}(2,3)$ (`Erdos19.exact_chromatic_index`):** For all $2^{13} = 8{,}192$ labeled intact/all-pairs line refinements $H_m$ ($30$ orbits of $\mathrm{PGL}(3,3)$, order $5{,}616$), with $t$ split lines and maximum point degree $\Delta = 4 + 2\max_x r_m(x)$,
   $$\chi'(m) = \max\!\left\{13 - t,\ \Delta,\ \left\lceil\frac{13 + 2t}{3}\right\rceil\right\}.$$
   Labeled counts for $\chi' \in \{9, 10, 11, 12, 13\}$: $(234,\ 3{,}991,\ 91,\ 3{,}861,\ 15)$.

2. **Affine plane $\mathrm{AG}(2,3)$ (`Erdos19AG23.exact_chromatic_index`):** For all $2^{12} = 4{,}096$ labeled intact/all-pairs line refinements $H_m$ ($51$ orbits of $\mathrm{AGL}(2,3)$, order $432$), with $s$ split lines and $r_p$ split lines through point $p$,
   $$\chi'(m) = \max\!\left\{4 + \max_p r_p,\ \left\lceil\frac{12 + 2s}{4}\right\rceil\right\} + \varepsilon(m),$$
   where $\varepsilon(m) = 1$ on exactly four affine orbits ($204$ labeled masks: least masks `1`, `3`, `78`, `750`, certified by integer edge-weight bounds $16/3$, $16/3$, $19/3$, $36/5$) and $\varepsilon(m) = 0$ on the remaining $47$ orbits. Labeled counts for $\chi' \in \{4, 5, 6, 7, 8, 9\}$: $(1,\ 4,\ 390,\ 2{,}079,\ 1{,}609,\ 13)$.

## Independent Reproduction

```bash
# 1. Lean 4.36.0 full builds + 34/34 #print axioms audit
(cd lean-pg23 && lake clean && lake build)
(cd lean-ag23 && lake clean && lake build)

# 2. Unified standalone Spec.lean match + optional Nanoda export check (both PG(2,3) & AG(2,3))
bash verify_nanoda.sh

# 2. Independent Python 3.10+ & C++17 algorithmic verifiers
python3 verify_plane_indices.py
python3 verify_ag23.py
clang++ -std=c++17 -O2 -Wall -Wextra plane_refinements.cpp -o plane_refinements && ./plane_refinements

# 3. Compile manuscript
tectonic main.tex
```

## Bundled Files

- `main.tex` / `main.pdf`: Publication-grade preprint unifying both classifications.
- `Spec.lean`: Unified standalone Lean 4 specification inhabited by both `Erdos19.exact_chromatic_index` and `Erdos19AG23.exact_chromatic_index`.
- `verify_nanoda.sh`: Verification driver checking `Spec.lean` type-matching and (when `lean4export` + `nanoda_bin` are installed) Nanoda external-kernel export checks for both $\mathrm{PG}(2,3)$ and $\mathrm{AG}(2,3)$.
- `lean-pg23/`: Complete zero-dependency Lean 4.36.0 package `Erdos19` (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `Erdos19.lean`, `Erdos19/*.lean`).
- `lean-ag23/`: Complete zero-dependency Lean 4.36.0 package `Erdos19AG23` (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `Erdos19AG23.lean`, `Erdos19AG23/*.lean`).
- `verify_plane_indices.py`, `plane_split_indices.txt`, `plane-templates.txt`, `plane_refinements.cpp`, `color13.hpp`: Independent Python & C++17 verifiers for $\mathrm{PG}(2,3)$.
- `verify_ag23.py`: Independent Python verifier for $\mathrm{AG}(2,3)$.
