#!/usr/bin/env python3
"""
Round a saved CSDP solution for k=5 (N=5 or N=6) into an exact-integer Gram
sum-of-squares certificate (Q_b = W_b^T W_b, manifestly PSD in Z) and immediately
verify it with exact Python integer/Fraction arithmetic.
"""
import json
import math
import pickle
import sys
import time
from fractions import Fraction
import numpy as np

from run_n6_csdp_k7 import parse_csdp_sol, CACHE_N6


def certify_from_csdp_sol(sys_data, sol_path, alpha_frac, K=10**13, out_json=None):
    t0 = time.time()
    y, Q_list, c_tilde, _ = parse_csdp_sol(sol_path, sys_data)
    print(f"Loaded CSDP sol {sol_path} in {time.time()-t0:.2f}s", flush=True)

    K2 = K * K
    y_int = [int(round(val * K2)) for val in y]

    t1 = time.time()
    W_list = []
    Q_int_list = []
    total_rank = 0
    for blk, Q in zip(sys_data["blocks"], Q_list):
        Qsym = 0.5 * (Q + Q.T)
        eigvals, eigvecs = np.linalg.eigh(Qsym)
        keep = eigvals > 1e-16
        d = blk["dim"]
        if not np.any(keep):
            W = []
            Q_int = [[0] * d for _ in range(d)]
        else:
            ev = eigvals[keep]
            V = eigvecs[:, keep]
            L = (np.sqrt(ev)[None, :] * V).T  # shape (r, d)
            W = [[int(round(x * K)) for x in L[r]] for r in range(L.shape[0])]
            total_rank += len(W)
            Q_int = [[0] * d for _ in range(d)]
            for row in W:
                nz = [(idx, val) for idx, val in enumerate(row) if val != 0]
                for i, vi in nz:
                    Qi = Q_int[i]
                    for j, vj in nz:
                        if j >= i:
                            Qi[j] += vi * vj
        W_list.append(W)
        Q_int_list.append(Q_int)
    print(f"Rounded {len(W_list)} PSD blocks (total rank={total_rank}) in {time.time()-t1:.2f}s", flush=True)

    t2 = time.time()
    num_hosts = sys_data["num_hosts"]
    denom_eq = sys_data["denom_eq"]
    a_num = alpha_frac.numerator
    a_den = alpha_frac.denominator

    L_den = denom_eq * a_den
    for blk in sys_data["blocks"]:
        L_den = math.lcm(L_den, blk["denom"])

    host_vals = [0] * num_hosts
    scale_eq = L_den // (denom_eq * a_den)
    for (f_idx, h_idx), cnt in sys_data["A_entries"].items():
        yf = y_int[f_idx]
        if yf:
            host_vals[h_idx] += yf * (a_den * cnt) * scale_eq
    for (f_idx, h_idx), cnt in sys_data["B_entries"].items():
        yf = y_int[f_idx]
        if yf:
            host_vals[h_idx] -= yf * (a_num * cnt) * scale_eq

    for blk, Q_int in zip(sys_data["blocks"], Q_int_list):
        scale_b = L_den // blk["denom"]
        for (h_idx, i, j), cnt in blk["counts"].items():
            qij = Q_int[i][j]
            if qij:
                mult = 1 if i == j else 2
                host_vals[h_idx] -= scale_b * mult * cnt * qij

    min_int = min(host_vals)
    min_frac = Fraction(min_int, K2 * L_den)
    n_neg = sum(1 for v in host_vals if v <= 0)
    print(f"EXACT INTEGER CHECK ({time.time()-t2:.2f}s): min_slack={float(min_frac):.4e}, non-positive hosts={n_neg}/{num_hosts}", flush=True)

    if min_int > 0:
        print(f"*** CERTIFIED N={sys_data['N']}, k={sys_data['k']} AT EXACT alpha = {alpha_frac} ({float(alpha_frac):.8f})! ***", flush=True)
        if out_json:
            cert = {
                "N": sys_data["N"],
                "k": sys_data["k"],
                "alpha_num": a_num,
                "alpha_den": a_den,
                "K": K,
                "num_hosts": num_hosts,
                "min_exact_slack_num": min_int,
                "min_exact_slack_den": K2 * L_den,
                "y_int": y_int,
                "blocks": [
                    {
                        "t": blk["t"],
                        "m": blk["m"],
                        "type_code": blk["type_code"],
                        "dim": blk["dim"],
                        "denom": blk["denom"],
                        "W_int": W,
                    }
                    for blk, W in zip(sys_data["blocks"], W_list)
                ],
            }
            with open(out_json, "w") as f:
                json.dump(cert, f)
            print(f"Saved certificate to {out_json}", flush=True)
        return True, min_frac
    return False, min_frac


if __name__ == "__main__":
    with open(CACHE_N6, "rb") as f:
        sys6 = pickle.load(f)
    sol_path = sys.argv[1]
    a_num = int(sys.argv[2])
    a_den = int(sys.argv[3])
    out_json = sys.argv[4] if len(sys.argv) > 4 else None
    K = int(sys.argv[5]) if len(sys.argv) > 5 else 10**13
    certify_from_csdp_sol(sys6, sol_path, Fraction(a_num, a_den), K=K, out_json=out_json)
