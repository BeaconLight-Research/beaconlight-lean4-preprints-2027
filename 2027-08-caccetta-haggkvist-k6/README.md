# An Unconditional Flag-Algebra Bound of 4909/25000 for the Caccetta–Häggkvist Conjecture at k = 6

- **Author:** Drew Garman (BeaconLight Research, Phoenix, AZ — `dru@drewgarman.dev`)
- **Date:** December 2026
- **arXiv Category:** `math.CO` (primary)
- **MSC 2020:** `05C20`, `05C35` (primary); `05C38`, `90C22` (secondary)
- **Canonical Repository Path:** `https://github.com/BeaconLight-Research/beaconlight-lean4-preprints-2027` (`2027-08-caccetta-haggkvist-k6/`, commit `3e3f6991e271e7ab4b7f31c541875cd1c5478bd8`)

## Main Result

Every finite simple directed graph $G$ on $n \ge 1$ vertices with minimum out-degree
$$\delta^+(G) \ge \frac{4909}{25000}\,n = 0.19636\,n$$
contains a directed cycle of length at most $6$ (unconditional for all $n \ge 1$, zero asymptotic $o(1)$ error terms).

- Closes **42.73%** of the remaining gap from Ismailescu–Lee–Yang (2020, `0.21851`) toward the 1978 conjectured threshold $1/6 \approx 0.16667$, and strictly beats $1/5 = 0.20000$ (the $k = 5$ conjectured threshold).
- Intermediate order-$6$ certificate (`cert_k6_n6_1_5.json`, `5,984` hosts, `1.34 MB`) already establishes $\delta^+(G) \ge \frac{1}{5}\,n = 0.20000\,n$.

## Exact Verification Receipts (`cert_k6_n6_4909_25000.json`)

- **Hosts verified:** `5,984 / 5,984` (`41` PSD moment blocks, `1,372` out-regularity equations)
- **Minimum integer scaled slack $\min \tilde{S}(H)$:** `321577872790218675806258 > 0`
- **Maximum integer scaled slack $\max \tilde{S}(H)$:** `13345410125082937590325209040`
- **Exact reduced lower bound on margin $\min S(H)$:** `160788936395109337903129 / 112500000000000000000000000000000` ($\approx 1.429235 \times 10^{-9}$)
- **All-hosts FNV1a-64 digest:** `0x1819038adbaa98f0` (`0` disagreements between Python and C++17/GMP)
- **Mandatory `--mutate` negative test:** `5,978 / 5,984` positive (`6` failing hosts), `min_int = -8666821902848944062021568560`, FNV1a-64 `0x60fe210f5cfc8ea7`, exit code `1`.

## Independent Zero-Float Reproduction

```bash
# 1. Verify SHA-256 checksums of certificates and verifiers
shasum -a 256 -c SHA256SUMS.txt

# 2. Isolated pure-Python zero-float verifier (AST-audited, stdlib only)
python3 -I -S verify_zero_float_k6.py cert_k6_n6_4909_25000.json
python3 -I -S verify_zero_float_k6.py cert_k6_n6_4909_25000.json --mutate   # exits 1
python3 -I -S verify_zero_float_k6.py cert_k6_n6_1_5.json

# 3. Standalone C++17/GMP dual verifier (brute-force 6! canonicalization, ASan + UBSan)
# On macOS with Homebrew GMP, add: -isystem /opt/homebrew/include -L/opt/homebrew/lib
clang++ -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined \
  -fno-omit-frame-pointer verify_dual_cpp_k6.cpp -lgmpxx -lgmp -o verify_dual_cpp_k6
./verify_dual_cpp_k6 cert_k6_n6_4909_25000.json
./verify_dual_cpp_k6 cert_k6_n6_4909_25000.json --mutate                    # exits 1
./verify_dual_cpp_k6 cert_k6_n6_1_5.json

# 4. Compile manuscript
tectonic main.tex
```

## Artifact Inventory & SHA-256 Checksums

| File | Description | SHA-256 |
|---|---|---|
| `verify_zero_float_k6.py` | AST-audited pure-Python zero-float verifier | `52d1facc90ace26654d4ea0f3a1753e8272cf0bf566efdc368f1dc807ecf1bb8` |
| `verify_dual_cpp_k6.cpp` | Standalone C++17/GMP ASan+UBSan brute-force dual verifier | `f7b690a20664f4dfdc05c39444b289af92d371d5f5fe6246e2b361b596c5d88f` |
| `cert_k6_n6_4909_25000.json` | Flagship $N=6, k=6$ exact-integer certificate ($\alpha = 4909/25000$) | `20113dfd840d70e03a7fb4edde3447f6a36005ae79a395b2d91f93fe6985a48a` |
| `cert_k6_n6_1_5.json` | Intermediate $N=6, k=6$ certificate ($\alpha = 1/5$) | `4910ea6e9d31d6c07e7ebb6d2fa7097c0f8b952a263845a292af0f80262d29ac` |
| `enumerate_hosts.py` | Inductive oriented-graph host enumerator | `158fb33b20af1e36592bd1e901a92a1b046ec79fa8bbaefd98727b186dbcf4c4` |
| `flag_algebra_ch.py` | Flag-algebra SDP matrix builder | `2b54eacc1e61fb732578c759e87a46e85daebc5f2444d180e028f90edda2a477` |
| `verify_formulation_k6.py` | Exact girth-$7$ blowup-limit formulation validator | `ffdcb676ed73c226690807f440a4cc252f5ccafe842bac97e9128c53719b4a7e` |
