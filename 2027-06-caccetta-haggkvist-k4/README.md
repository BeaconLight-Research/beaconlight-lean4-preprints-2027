# An Unconditional Flag-Algebra Bound of 1047/4000 for the Caccetta–Häggkvist Conjecture at k = 4

- **Author:** Drew Garman (BeaconLight Research, Phoenix, AZ — `dru@drewgarman.dev`)
- **Date:** December 2026
- **arXiv Category:** `math.CO` (primary)
- **MSC 2020:** `05C20`, `05C35` (primary); `05C38`, `90C22` (secondary)
- **Canonical Repository Path:** `https://github.com/BeaconLight-Research/beaconlight-lean4-preprints-2027` (`2027-06-caccetta-haggkvist-k4/`)

## Main Result

Every finite simple directed graph $G$ on $n \ge 1$ vertices with minimum out-degree
$$\delta^+(G) \ge \frac{1047}{4000}\,n = 0.26175\,n$$
contains a directed cycle of length at most $4$ (unconditional for all $n \ge 1$, zero asymptotic $o(1)$ error terms).

This improves upon Liang–Xu (2012, `0.28866`), Liang–Xu (2013, `0.28724`), and Ismailescu–Lee–Yang (2020, `0.28688`), closing **69.6%**, **68.4%**, and **68.1%**, respectively, of the remaining gap toward the conjectured threshold $n/4 = 0.25\,n$. At flag order $N = 5$ ($303$ hosts), an intermediate $34\,\mathrm{KB}$ certificate already establishes $\delta^+(G) \ge \frac{27391}{100000}\,n = 0.27391\,n$.

## Exact Verification Receipts (`cert_k4_n6_1047_4000.json`)

- **Hosts verified:** `6,003 / 6,003` (`41` PSD moment blocks, `1,373` out-regularity equations)
- **Minimum integer scaled slack $\min \tilde{S}(H)$:** `17749939595400255298240 > 0`
- **Maximum integer scaled slack $\max \tilde{S}(H)$:** `1404970258554554815396101304`
- **Exact reduced lower bound on margin $\min S(H)$:** `55468561235625797807 / 112500000000000000000000000000` ($\approx 4.930539 \times 10^{-10}$)
- **All-hosts FNV1a-64 digest:** `0xadd4fbbdba33943f` (`0` disagreements between Python and C++17/GMP)
- **Mandatory `--mutate` negative test:** `5,993 / 6,003` positive (`10` failing hosts), `min_int = -1505417689946303341100657280`, FNV1a-64 `0x8866c33cd8ba1674`, exit code `1`.

## Independent Zero-Float Reproduction

```bash
# 0. Verify SHA-256 checksums of certificates, verifiers, and helper scripts
shasum -a 256 -c SHA256SUMS.txt

# 1. Isolated pure-Python zero-float verifier (AST-audited, stdlib only)
python3 -I -S verify_zero_float.py cert_k4_n6_1047_4000.json
python3 -I -S verify_zero_float.py cert_k4_n6_1047_4000.json --mutate   # exits 1
python3 -I -S verify_zero_float.py cert_k4_n5_27391_100000.json

# 2. Standalone C++17/GMP dual verifier (brute-force 6! canonicalization, ASan + UBSan)
# On macOS with Homebrew GMP, add: -isystem /opt/homebrew/include -L/opt/homebrew/lib
clang++ -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined \
  -fno-omit-frame-pointer verify_dual_cpp.cpp -lgmpxx -lgmp -o verify_dual_cpp
./verify_dual_cpp cert_k4_n6_1047_4000.json
./verify_dual_cpp cert_k4_n6_1047_4000.json --mutate                    # exits 1
./verify_dual_cpp cert_k4_n5_27391_100000.json

# 3. Compile manuscript
tectonic main.tex
```

## Artifact Inventory & SHA-256 Checksums

| File | Description | SHA-256 |
|---|---|---|
| `verify_zero_float.py` | AST-audited pure-Python zero-float verifier | `6f46bf79843477b5e15ab9b2fc0520a692b885742a8a0b9f4e6638ae6d4609ff` |
| `verify_dual_cpp.cpp` | Standalone C++17/GMP ASan+UBSan brute-force dual verifier | `4649d920df019c8f28764767f3bbe1dcb9e37fe4a5ccf9c769492a2cb38434d7` |
| `cert_k4_n6_1047_4000.json` | Flagship $N=6, k=4$ exact-integer certificate ($\alpha = 1047/4000$) | `bb9ce978374cd0ac1072da3bce7c663abd465d4ceb526ace52f80d30ed5d86bf` |
| `cert_k4_n6_527_2000.json` | Intermediate $N=6, k=4$ certificate ($\alpha = 527/2000$) | `f70a47f9c5cc6295638861253da4bfbcc98c80603bb1a36fa9a7b99376ac3fd4` |
| `cert_k4_n6_53_200.json` | Intermediate $N=6, k=4$ certificate ($\alpha = 53/200$) | `8e258822a81db6274d8bcaa5a750a0733e59e0b35124d38dac5035c83438b49c` |
| `cert_k4_n5_27391_100000.json` | Order-$5$ $k=4$ certificate ($\alpha = 27391/100000$) | `746b723f715206dee9264928b70cb1df2248c2a13c08b757e5d91d059dd2f906` |
| `enumerate_hosts.py` | Inductive oriented-graph host enumerator | `158fb33b20af1e36592bd1e901a92a1b046ec79fa8bbaefd98727b186dbcf4c4` |
| `flag_algebra_ch.py` | Flag-algebra SDP matrix builder | `1db630b897c729627f1fe18554da576c8885c767e15513b51f0461500a22d9fe` |
| `verify_formulation.py` | Exact blowup-limit formulation validator | `9a85ba4e9616f255eb91edd375aa4c68eeebf237b6c3ae8155226f402ef3dfac` |
