# A 96-Digit Clifford-Inequivalent Weyl–Heisenberg SIC-POVM Fiducial in Dimension $d = 126$ (v2.1)

Standalone high-precision verification bundle for the $d = 126$ Weyl–Heisenberg SIC-POVM fiducial $\psi_{\mathrm{fresh}} \in \mathbb{C}^{126}$ (maximum squared-overlap residual $7.91552 \times 10^{-96}$ across all $15{,}875$ nontrivial shifts) and its extended Clifford $\mathrm{EC}(126)$ orbit separation from the accompanying 75-digit reference fiducial $\psi_{\mathrm{ref}}$.

- **Companion Page:** https://beaconlightresearch.org/blog/d126-clifford-inequivalent-sic-povm-96-digits
- **Manuscript:** `main.tex` / `main.pdf`
- **Witness JSON:** `d126_fiducial_witness_96digit.json`
- **Verifier Script:** `verify_d126_sic.py` (requires only Python 3 and `mpmath`)

## Reproduction

```bash
python3 verify_d126_sic.py d126_fiducial_witness_96digit.json
```

Verifies every number in Table 1 of `main.tex`:
1. Unit normalization and all $126^2 - 1 = 15{,}875$ nontrivial Weyl–Heisenberg squared overlaps vs. $1/127$.
2. 30-digit real parts and exact $\max_{m\in\{3,7,9\}} |\mathrm{Im}\,J_m(\psi)|$ of the odd-torsion $\mathrm{EC}(126)$ invariants $J_3, J_7, J_9$.
3. Descriptive near-integer order-2 torsion sum $I_2(\psi) \approx -3$ ($\psi_{\mathrm{fresh}}$) vs. $\approx +3$ ($\psi_{\mathrm{ref}}$), with rigorous $\mathrm{EC}(126)$ orbit separation resting on $J_3, J_7, J_9$.
4. Invariance of $J_3, J_7, J_9$ across all six $\mathrm{EC}(126)$ generators ($X, Z, F, P, S_5$, and anti-unitary complex conjugation $J$) for both $\psi_{\mathrm{fresh}}$ (115 dps) and $\psi_{\mathrm{ref}}$ (85 dps). (Zauner-symmetry eigenstate residuals and overlap-Jacobian spectra are not bundled in `verify_d126_sic.py`.)

## SHA-256 Checksums

- `d126_fiducial_witness_96digit.json`: `52ecd126ae7a957db069edc8e13210db702f2e5d1d747f5283087ca917e178f7`
- `verify_d126_sic.py`: `e08d9b5081e0404aace66fb3012b19da6c688f5151fb002722ac7bc4cba38851`
