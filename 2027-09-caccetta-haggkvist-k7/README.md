# An Unconditional Flag-Algebra Bound of 19609/100000 for the Caccetta–Häggkvist Conjecture at k = 7

- **Author:** Drew Garman (BeaconLight Research, Phoenix, AZ — `dru@drewgarman.dev`)
- **Date:** December 2026
- **arXiv Category:** `math.CO` (primary)
- **MSC 2020:** `05C20`, `05C35` (primary); `05C38`, `90C22` (secondary)
- **Canonical Repository Path:** `https://github.com/BeaconLight-Research/beaconlight-lean4-preprints-2027` (`2027-09-caccetta-haggkvist-k7/`, commit `f2c4579ca23f26819b0a40da23ddbe83c0e952ff`)

## Main Result

Every finite simple directed graph $G$ on $n \ge 1$ vertices with minimum out-degree
$$\delta^+(G) \ge \frac{19609}{100000}\,n = 0.19609\,n$$
contains a directed cycle of length at most $7$ (unconditional for all $n \ge 1$, zero asymptotic $o(1)$ error terms).

- Closes **4.43%** of the remaining gap from Ismailescu–Lee–Yang (2020, `arXiv:2008.09171`, `0.19856`) toward the 1978 conjectured threshold $1/7 \approx 0.14286$ ($\Delta = -0.00247$).

## Exact Verification Receipts (`cert_k7_n6_19609_100000.json`)

- **Hosts verified:** `5,984 / 5,984` (`41` PSD moment blocks, `1,372` out-regularity equations)
- **Minimum integer scaled slack $\min \tilde{S}(H)$:** `169413930196359189037776 > 0`
- **Maximum integer scaled slack $\max \tilde{S}(H)$:** `36532504816955787219186591088`
- **Exact reduced lower bound on margin $\min S(H)$:** `1176485626363605479429 / 6250000000000000000000000000000` ($\approx 1.882377 \times 10^{-10}$)
- **All-hosts FNV1a-64 digest:** `0x27fc4666ce5000b4` (`0` disagreements between Python and C++17/GMP)
- **Mandatory `--mutate` negative test:** `5,978 / 5,984` positive (`6` failing hosts), `min_int = -26727863328659704467796240320`, FNV1a-64 `0x62fa8b8b792bcd1b`, exit code `1`.

## Independent Zero-Float Reproduction

```bash
# 1. Verify SHA-256 checksums of certificate and verifiers
shasum -a 256 -c SHA256SUMS.txt

# 2. Isolated pure-Python zero-float verifier (AST-audited, stdlib only)
python3 -I -S verify_zero_float_k7.py cert_k7_n6_19609_100000.json
python3 -I -S verify_zero_float_k7.py cert_k7_n6_19609_100000.json --mutate   # exits 1

# 3. Standalone C++17/GMP dual verifier (brute-force 6! canonicalization, ASan + UBSan)
# On macOS with Homebrew GMP, add: -isystem /opt/homebrew/include -L/opt/homebrew/lib
clang++ -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined \
  -fno-omit-frame-pointer verify_dual_cpp_k7.cpp -lgmpxx -lgmp -o verify_dual_cpp_k7
./verify_dual_cpp_k7 cert_k7_n6_19609_100000.json
./verify_dual_cpp_k7 cert_k7_n6_19609_100000.json --mutate                    # exits 1

# 4. Compile manuscript
tectonic main.tex
```

## Artifact Inventory & SHA-256 Checksums

| File | Description | SHA-256 |
|---|---|---|
| `cert_k7_n6_19609_100000.json` | Flagship $N=6, k=7$ exact-integer certificate ($\alpha = 19609/100000$) | `70430f7d9401cda1b886b3b73178e0a06dcce93be9a68c772f5f4d3361faa20b` |
| `verify_zero_float_k7.py` | AST-audited pure-Python zero-float verifier | `52d1facc90ace26654d4ea0f3a1753e8272cf0bf566efdc368f1dc807ecf1bb8` |
| `verify_dual_cpp_k7.cpp` | Standalone C++17/GMP ASan+UBSan brute-force dual verifier | `f7b690a20664f4dfdc05c39444b289af92d371d5f5fe6246e2b361b596c5d88f` |
| `enumerate_hosts.py` | Inductive oriented-graph host enumerator | `158fb33b20af1e36592bd1e901a92a1b046ec79fa8bbaefd98727b186dbcf4c4` |
| `flag_algebra_ch.py` | Flag-algebra SDP matrix builder | `1db630b897c729627f1fe18554da576c8885c767e15513b51f0461500a22d9fe` |
| `certify_k7.py` | Exact-integer Gram rounding and certification script | `19b8850c5ffad49ba074d9aca86b8bd7013f376983cf8447ab56bcb8d7324142` |
| `run_n6_csdp_k7.py` | CSDP $N=6, k=7$ threshold search driver | `c8e86a8c0c3799ad30f05a76da8bf7732b0a11d68fc4d20c3557605c18cfb1a5` |
