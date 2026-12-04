#!/usr/bin/env python3
"""
High-speed CSDP 6.2.0 solver interface for Flag Algebra Caccetta-Haggkvist k=6 (N=6).
Uses the already-compiled CSDP 6.2.0 binary (OpenMP + Apple Accelerate) in ch-k4-flag-algebra
(read-only) with dedicated scratch dir /tmp/csdp_work_k7.
"""
import os
import pickle
import subprocess
import time
import numpy as np

from flag_algebra_ch import build_flag_system

CSDP_BIN = "/home/drewg/work/ch-k7-flag-algebra/csdp_src/solver/csdp"
CACHE_N6 = "/home/drewg/work/ch-k7-flag-algebra/cache_k7_n6.pkl"
WORK_DIR = "/tmp/csdp_work_k7"


def get_sys6_k7():
    if os.path.exists(CACHE_N6):
        t0 = time.time()
        with open(CACHE_N6, "rb") as f:
            sys6 = pickle.load(f)
        print(f"Loaded cached N=6, k=7 flag system ({sys6['num_hosts']} hosts, {len(sys6['blocks'])} blocks) in {time.time()-t0:.2f}s", flush=True)
        return sys6
    sys6 = build_flag_system(6, 7)
    with open(CACHE_N6, "wb") as f:
        pickle.dump(sys6, f)
    print(f"Saved cache to {CACHE_N6}", flush=True)
    return sys6


def write_sdpa_file(sys_data, alpha, path, shift=1.0):
    num_hosts = sys_data["num_hosts"]
    num_eq = sys_data["num_eq"]
    blocks = sys_data["blocks"]
    B = len(blocks)
    diag_blk = B + 1
    diag_size = 2 * num_eq + num_hosts + 2
    m_cons = num_hosts + 1

    E = (sys_data["A_mat"] - alpha * sys_data["B_mat"]).tocsc()

    lines = []
    lines.append(f"{m_cons}\n")
    lines.append(f"{B + 1}\n")
    blk_sizes = [str(blk["dim"]) for blk in blocks] + [str(-diag_size)]
    lines.append(" ".join(blk_sizes) + "\n")

    rhs = [f"{-shift:.16g}"] * num_hosts + ["1"]
    lines.append(" ".join(rhs) + "\n")

    idx_ctilde = 2 * num_eq + num_hosts + 2
    lines.append(f"0 {diag_blk} {idx_ctilde} {idx_ctilde} 1.0\n")

    with open(path, "w", buffering=1 << 20) as f:
        f.writelines(lines)

        buf = []
        indptr = E.indptr
        indices = E.indices
        data = E.data
        for h in range(num_hosts):
            mat_id = h + 1
            start, end = indptr[h], indptr[h + 1]
            for k in range(start, end):
                fi = indices[k]
                val = data[k]
                if val != 0.0:
                    yp = fi + 1
                    ym = num_eq + fi + 1
                    buf.append(f"{mat_id} {diag_blk} {yp} {yp} {val:.17g}\n")
                    buf.append(f"{mat_id} {diag_blk} {ym} {ym} {-val:.17g}\n")
            sh_idx = 2 * num_eq + h + 1
            buf.append(f"{mat_id} {diag_blk} {sh_idx} {sh_idx} -1.0\n")
            buf.append(f"{mat_id} {diag_blk} {idx_ctilde} {idx_ctilde} -1.0\n")
            if len(buf) > 50000:
                f.writelines(buf)
                buf.clear()

        for b_idx, blk in enumerate(blocks):
            blk_id = b_idx + 1
            inv_denom = -1.0 / float(blk["denom"])
            for (h_idx, i, j), cnt in blk["counts"].items():
                val = cnt * inv_denom
                buf.append(f"{h_idx + 1} {blk_id} {i + 1} {j + 1} {val:.17g}\n")
                if len(buf) > 50000:
                    f.writelines(buf)
                    buf.clear()

        norm_id = num_hosts + 1
        for fi in range(num_eq):
            yp = fi + 1
            ym = num_eq + fi + 1
            buf.append(f"{norm_id} {diag_blk} {yp} {yp} 1.0\n")
            buf.append(f"{norm_id} {diag_blk} {ym} {ym} 1.0\n")
        snorm_idx = 2 * num_eq + num_hosts + 1
        buf.append(f"{norm_id} {diag_blk} {snorm_idx} {snorm_idx} 1.0\n")
        for b_idx, blk in enumerate(blocks):
            blk_id = b_idx + 1
            for i in range(1, blk["dim"] + 1):
                buf.append(f"{norm_id} {blk_id} {i} {i} 1.0\n")

        if buf:
            f.writelines(buf)


def parse_csdp_sol(sol_path, sys_data):
    num_hosts = sys_data["num_hosts"]
    num_eq = sys_data["num_eq"]
    blocks = sys_data["blocks"]
    B = len(blocks)
    diag_blk = B + 1
    diag_size = 2 * num_eq + num_hosts + 2

    Q_list = [np.zeros((blk["dim"], blk["dim"]), dtype=np.float64) for blk in blocks]
    diag_x = np.zeros(diag_size, dtype=np.float64)

    with open(sol_path, "r") as f:
        y_line = f.readline().strip()
        dual_y = np.fromstring(y_line, sep=" ")
        for line in f:
            parts = line.split()
            if not parts:
                continue
            mtype = int(parts[0])
            if mtype != 2:
                continue
            blk_id = int(parts[1])
            i = int(parts[2]) - 1
            j = int(parts[3]) - 1
            val = float(parts[4])
            if blk_id == diag_blk:
                diag_x[i] = val
            else:
                Q = Q_list[blk_id - 1]
                Q[i, j] = val
                Q[j, i] = val

    y_pos = diag_x[:num_eq]
    y_neg = diag_x[num_eq : 2 * num_eq]
    y = y_pos - y_neg
    c_tilde = diag_x[2 * num_eq + num_hosts + 1]
    return y, Q_list, c_tilde, dual_y


def solve_csdp(sys_data, alpha, work_dir=WORK_DIR, verbose=False, shift=0.01, threads=12):
    os.makedirs(work_dir, exist_ok=True)
    prob_path = os.path.join(work_dir, f"prob_{sys_data['N']}_{sys_data['k']}_{alpha:.7f}.dat-s")
    sol_path = os.path.join(work_dir, f"sol_{sys_data['N']}_{sys_data['k']}_{alpha:.7f}.sol")
    param_path = os.path.join(work_dir, "param.csdp")
    with open(param_path, "w") as f:
        f.write("axtol=1.0e-9\n")
        f.write("atytol=1.0e-9\n")
        f.write("objtol=1.0e-9\n")
        f.write("pinftol=1.0e8\n")
        f.write("dinftol=1.0e8\n")
        f.write("maxiter=120\n")
        f.write("minstepfrac=0.90\n")
        f.write("maxstepfrac=0.97\n")
        f.write("minstepp=1.0e-8\n")
        f.write("minstepd=1.0e-8\n")
        f.write("usexzgap=1\n")
        f.write("tweakgap=0\n")
        f.write("affine=0\n")
        f.write(f"printlevel={1 if verbose else 0}\n")
        f.write("perturbobj=0\n")
        f.write("fastmode=0\n")

    t0 = time.time()
    write_sdpa_file(sys_data, alpha, prob_path, shift=shift)
    t_write = time.time() - t0

    env = os.environ.copy()
    env["OMP_NUM_THREADS"] = str(threads)
    t1 = time.time()
    proc = subprocess.run(
        [CSDP_BIN, prob_path, sol_path],
        cwd=work_dir,
        env=env,
        capture_output=not verbose,
        text=True,
    )
    t_solve = time.time() - t1

    y, Q_list, c_tilde, dual_y = parse_csdp_sol(sol_path, sys_data)
    c_val = c_tilde - shift

    lhs = (sys_data["A_mat"] - alpha * sys_data["B_mat"]).T @ y
    min_eig = float("inf")
    for blk, Q in zip(sys_data["blocks"], Q_list):
        ev = float(np.min(np.linalg.eigvalsh(Q)))
        if ev < min_eig:
            min_eig = ev
        denom = float(blk["denom"])
        for (h_idx, i, j), cnt in blk["counts"].items():
            if i == j:
                lhs[h_idx] -= (cnt / denom) * Q[i, j]
            else:
                lhs[h_idx] -= 2.0 * (cnt / denom) * Q[i, j]
    min_slack = float(np.min(lhs))

    try:
        os.remove(prob_path)
    except OSError:
        pass

    return {
        "rc": proc.returncode,
        "c_val": float(c_val),
        "min_slack": min_slack,
        "min_eig": min_eig,
        "write_time": t_write,
        "solve_time": t_solve,
        "sol_path": sol_path,
        "y": y,
        "Q_list": Q_list,
    }


if __name__ == "__main__":
    from verify_formulation_k6 import directed_cycle, circulant_digraph, check_graph_limit

    sys6 = get_sys6_k7()
    tot_dim = sum(b["dim"] for b in sys6["blocks"])
    tot_tri = sum(b["dim"] * (b["dim"] + 1) // 2 for b in sys6["blocks"])
    print(f"N=6, k=7 dims: hosts={sys6['num_hosts']}, eqs={sys6['num_eq']}, blocks={len(sys6['blocks'])}, sum_dim={tot_dim}, sum_tri={tot_tri}", flush=True)

    print("\n=== Exact Blowup-Limit Cross-Checks on N=6, k=7 ===", flush=True)
    c7, n7 = directed_cycle(7)
    check_graph_limit("C7 (1/7 = 0.142857)", c7, n7, sys6)
    circ13, n13 = circulant_digraph(13, [1, 2])
    check_graph_limit("Circ(Z_13; {1,2}) (2/13)", circ13, n13, sys6)

    print("\n=== Initial N=6, k=7 CSDP Sweep (Target: Beat 0.21851!) ===", flush=True)
    for a in [0.21851, 0.22107]:
        print(f"\n--- Solving N=6, k=7 at alpha = {a:.5f} ---", flush=True)
        r = solve_csdp(sys6, a, verbose=False, shift=0.01)
        is_infeas = (r["min_slack"] > 1e-10 and r["min_eig"] > -1e-11)
        tag = "INFEAS" if is_infeas else "FEAS"
        print(f"==> N=6 k=7 alpha={a:.5f}: {tag:6s} | rc={r['rc']} | c={r['c_val']:+.3e} | min_slack={r['min_slack']:+.3e} | min_eig={r['min_eig']:+.3e} | write={r['write_time']:.1f}s | solve={r['solve_time']:.1f}s", flush=True)
