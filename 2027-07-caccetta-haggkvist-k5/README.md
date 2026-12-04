# An Unconditional Flag-Algebra Bound of 22107/100000 for the Caccetta–Häggkvist Conjecture at k = 5

- **Author:** Drew Garman (BeaconLight Research, Phoenix, AZ — `dru@drewgarman.dev`)
- **Date:** December 2026
- **arXiv Category:** `math.CO` (primary)
- **MSC 2020:** `05C20`, `05C35` (primary); `05C38`, `90C22` (secondary)
- **Canonical Repository Path:** `https://github.com/BeaconLight-Research/beaconlight-lean4-preprints-2027` (`2027-07-caccetta-haggkvist-k5/`, commit `83fc8af8d93df772aee0929e43ec7c97ebaadecf`)

## Main Result

Every finite simple directed graph $G$ on $n \ge 1$ vertices with minimum out-degree
$$\delta^+(G) \ge \frac{22107}{100000}\,n = 0.22107\,n$$
contains a directed cycle of length at most $5$ (unconditional for all $n \ge 1$, zero asymptotic $o(1)$ error terms).

- Closes **56.26%** of the remaining gap from Liang–Xu (2012, `0.24817`) and **54.66%** of the gap from Ismailescu–Lee–Yang (2020, `0.24647`) toward the 1978 conjectured threshold $1/5 = 0.20000$.
- Intermediate order-$5$ certificate (`302` hosts, `35 KB`) already establishes $\delta^+(G) \ge \frac{4627}{20000}\,n = 0.23135\,n$.

## Exact Verification Receipts (`cert_k5_n6_22107_100000.json`)

- **Hosts verified:** `5,985 / 5,985` (`41` PSD moment blocks, `1,372` out-regularity equations)
- **Minimum integer scaled slack $\min \tilde{S}(H)$:** `1095983622460919390855784 > 0`
- **Maximum integer scaled slack $\max \tilde{S}(H)$:** `47425321345922255355606113624`
- **Exact reduced lower bound on margin $\min S(H)$:** `45665984269204974618991 / 37500000000000000000000000000000` ($\approx 1.217760 \times 10^{-9}$)
- **All-hosts FNV1a-64 digest:** `0x817cc7da8cd51c4f` (`0` disagreements between Python and C++17/GMP)
- **Mandatory `--mutate` negative test:** `5,975 / 5,985` positive (`10` failing hosts), `min_int = -55184008370042454649390232640`, FNV1a-64 `0x8c449e4d74d8bbea`, exit code `1`.

## Independent Zero-Float Reproduction

```bash
# 1. Verify SHA-256 checksums of certificates and verifiers
shasum -a 256 -c SHA256SUMS.txt

# 2. Isolated pure-Python zero-float verifier (AST-audited, stdlib only)
python3 -I -S verify_zero_float_k5.py cert_k5_n6_22107_100000.json
python3 -I -S verify_zero_float_k5.py cert_k5_n6_22107_100000.json --mutate   # exits 1
python3 -I -S verify_zero_float_k5.py cert_k5_n5_4627_20000.json

# 3. Standalone C++17/GMP dual verifier (brute-force 6! canonicalization, ASan + UBSan)
# On macOS with Homebrew GMP, add: -isystem /opt/homebrew/include -L/opt/homebrew/lib
clang++ -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined \
  -fno-omit-frame-pointer verify_dual_cpp_k5.cpp -lgmpxx -lgmp -o verify_dual_cpp_k5
./verify_dual_cpp_k5 cert_k5_n6_22107_100000.json
./verify_dual_cpp_k5 cert_k5_n6_22107_100000.json --mutate                    # exits 1
./verify_dual_cpp_k5 cert_k5_n5_4627_20000.json

# 4. Compile manuscript
tectonic main.tex
```

## Artifact Inventory & SHA-256 Checksums

| File | Description | SHA-256 |
|---|---|---|
| `verify_zero_float_k5.py` | AST-audited pure-Python zero-float verifier | `52d1facc90ace26654d4ea0f3a1753e8272cf0bf566efdc368f1dc807ecf1bb8` |
| `verify_dual_cpp_k5.cpp` | Standalone C++17/GMP ASan+UBSan brute-force dual verifier | `f7b690a20664f4dfdc05c39444b289af92d371d5f5fe6246e2b361b596c5d88f` |
| `cert_k5_n6_22107_100000.json` | Flagship $N=6, k=5$ exact-integer certificate ($\alpha = 22107/100000$) | `878e90964924182ab55ee3f7ec3f6d559029dc715a81383e6cf9f99f443bb765` |
| `cert_k5_n6_9_40.json` | Intermediate $N=6, k=5$ certificate ($\alpha = 9/40$) | `a3634ae7986235aec38ae4cf2982bc1908a884800d81b1643b4b37e5a109ebf9` |
| `cert_k5_n5_4627_20000.json` | Order-$5$ $k=5$ certificate ($\alpha = 4627/20000$) | `2b7e8d498aebafeab2c34ee775dbfd37fdd0456cc528b4eaddfd832ae4a35d35` |
| `enumerate_hosts.py` | Inductive oriented-graph host enumerator | `158fb33b20af1e36592bd1e901a92a1b046ec79fa8bbaefd98727b186dbcf4c4` |
| `flag_algebra_ch.py` | Flag-algebra SDP matrix builder | `2b54eacc1e61fb732578c759e87a46e85daebc5f2444d180e028f90edda2a477` |
| `verify_formulation_k5.py` | Exact girth-$6$ blowup-limit formulation validator | `8b25a12919a5cc1029234d4d5ee3be5edff902cc6ad209dc5c15ff1a1fd8a8e8` |
