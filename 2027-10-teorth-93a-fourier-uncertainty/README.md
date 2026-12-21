# 1D Positive Sign Uncertainty Constant (Teorth `93a` / $C_{93}$)

- **Baseline Certified Artifact (`control-2e-08.json`):** `U = 2370997977345021857 / 7812500000000000000 = 0.303487741100162797696` (rounded up at 18 decimals: `0.303487741100162800`; SHA-256 `e671c6cd2502f50d8ae0a591f6b6f00066219dc23067cf4f16118ddf26c96aca`).
- **Standalone Offline Verification (`-O`-safe, zero external dependencies):**

```bash
python3 -B -O replay_candidate.py control-2e-08.json
python3 -B -O replay_candidate.py control-2e-08.json --mutate   # exits 1
```

Verifies the exact SHA-256 digest, all 64 dyadic perturbation modes (`den in [2^54, 2^60]`), and the rigorous rational cutoff enclosure `t1/(2*pi) < U < tc/(2*pi)`. Full interval-arithmetic replay of the continuous sign inequality on `[0, 440]` requires the external pinned degree-16384 base witness (`BCK-degree-16384.json`, SHA-256 `ae71adf610b66f2742021b8abcb7fb0156d79936db44b727eee18fe4891213a8`) and upstream Arb auditor.
