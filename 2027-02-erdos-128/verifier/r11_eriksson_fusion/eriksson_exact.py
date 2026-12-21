'''
Exact-rational (int/120 + fractions.Fraction) Eriksson N=5 fusion module for Erdos #128.
Preserves full attribution to Lluis Eriksson (MIT License,
https://github.com/lluiseriksson/erdos128-matching-intersection, ARR-2026-29E9M584AC9CT82C).
'''
import itertools
import time
from fractions import Fraction as F
import numpy as np

# Exact rational parameter grids (zero float!)
DK_GRID_Q = (
    (F(0), F(0)),
    (F(0), F(1, 2)),
    (F(1, 2), F(0)),
    (F(-1, 2), F(0)),
    (F(1, 4), F(1, 4)),
    (F(-1, 4), F(1, 4)),
)
LAMS_Q = (F(1, 50), F(1, 20), F(1, 10), F(1, 5), F(7, 20), F(3, 5))


def build_eriksson_exact_basis(graphs):
    '''
    Build exact integer-numerator (denominator = 120 = 5!) basis arrays for the 4 active
    Eriksson N=5 families:
      - up2_E2:  E2 (u!~v) U = N(u) U N(v), 6 color pairs (BIPARTITE -> Theorem 4!)
      - up2_SW2: SW2 B2 = N_X(v) U (Y minus N_Y(u)), 6 modes (GENERAL -> Theorem 3!)
      - up2_SW1: SW1 B1 = N_X(v) U N_Y(u), 6 modes (BIPARTITE -> Theorem 4!)
      - vise2:   2-seed Bipartite Simple Vise (rho - rU - 8c >= 0) x 1-vertex extensions (Corollary 1)
      - mc2:     2-seed Max-Cut optimality (rU + rD - 2(q+j) >= 0) x 1-vertex extensions
    Every integer array entry divided by 120 is the exact Fraction!
    '''
    t0 = time.time()
    num_H = len(graphs)
    perms5 = list(itertools.permutations(range(5)))
    if not (len(perms5) == 120): raise AssertionError('Assertion failed')

    col_pairs = [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]
    up2_specs = []
    for a, b in col_pairs:
        up2_specs.append((f'E2_c{a}{b}', 'up2_E2', True))
    for md in range(6):
        up2_specs.append((f'SW2_m{md}', 'up2_SW2', False))
    for md in range(6):
        up2_specs.append((f'SW1_m{md}', 'up2_SW1', True))
    spec_idx = {nm: i for i, (nm, _, _) in enumerate(up2_specs)}

    # Exact int64 numerator arrays (denominator = 120)
    # slots: 0:W, 1:s, 2:s2, 3:rU, 4:rD, 5:srU, 6:srD, 7:srho
    B2_int = np.zeros((len(up2_specs), 8, num_H), dtype=np.int64)
    vise2_W_int = {}
    vise2_R_int = {}
    mc2_V_int = {}

    for h_idx, (HA, Hc) in enumerate(graphs):
        sides = [0 if c == 0 else 1 for c in Hc]
        for p0, p1, p2, p3, p4 in perms5:
            c0, c1, c2, c3, c4 = Hc[p0], Hc[p1], Hc[p2], Hc[p3], Hc[p4]
            e01 = HA[p0][p1]
            e34 = HA[p3][p4]
            is_qj34 = 1 if (e34 and (sides[p3] == sides[p4])) else 0

            # E2 union (non-edge) + K2/E2 vise2 & mc2
            u2 = 1 if (HA[p0][p2] or HA[p1][p2]) else 0
            u3 = 1 if (HA[p0][p3] or HA[p1][p3]) else 0
            u4 = 1 if (HA[p0][p4] or HA[p1][p4]) else 0
            ru_ke = 1 if (e34 and u3 and u4) else 0
            rd_ke = 1 if (e34 and (not u3) and (not u4)) else 0

            if not e01:
                cpair = (c0, c1) if c0 <= c1 else (c1, c0)
                ix = spec_idx[f'E2_c{cpair[0]}{cpair[1]}']
                s2v = 1 - 2 * u2
                s3v = 1 - 2 * u3
                B2_int[ix, 0, h_idx] += 1
                B2_int[ix, 1, h_idx] += s2v
                B2_int[ix, 2, h_idx] += s2v * s3v
                B2_int[ix, 3, h_idx] += ru_ke
                B2_int[ix, 4, h_idx] += rd_ke
                B2_int[ix, 5, h_idx] += s2v * ru_ke
                B2_int[ix, 6, h_idx] += s2v * rd_ke
                if e34:
                    B2_int[ix, 7, h_idx] += s2v

            # vise2 & mc2 for K2 and E2
            spair = (sides[p0], sides[p1]) if sides[p0] <= sides[p1] else (sides[p1], sides[p0])
            e02, e12 = HA[p0][p2], HA[p1][p2]
            if sides[p0] == sides[p1]:
                e_ext = (min(e02, e12), max(e02, e12))
            elif sides[p0] < sides[p1]:
                e_ext = (e02, e12)
            else:
                e_ext = (e12, e02)
            vkey = ('K2' if e01 else 'E2', spair, c2, e_ext)
            if vkey not in vise2_W_int:
                vise2_W_int[vkey] = np.zeros(num_H, dtype=np.int64)
                vise2_R_int[vkey] = np.zeros(num_H, dtype=np.int64)
                mc2_V_int[vkey] = np.zeros(num_H, dtype=np.int64)
            vise2_W_int[vkey][h_idx] += 1
            if e34:
                vise2_R_int[vkey][h_idx] += (1 - ru_ke)
                mc2_V_int[vkey][h_idx] += (ru_ke + rd_ke - is_qj34)

            # SW1 & SW2
            if c0 == 0 and c1 in (1, 2):
                modes = [0, 2] if (e01 and c1 == 1) else ([0, 3] if e01 else ([1, 4] if c1 == 1 else [1, 5]))
                w1_2 = HA[p1][p2] if c2 == 0 else HA[p0][p2]
                w1_3 = HA[p1][p3] if c3 == 0 else HA[p0][p3]
                w1_4 = HA[p1][p4] if c4 == 0 else HA[p0][p4]
                w2_2 = HA[p1][p2] if c2 == 0 else (1 - HA[p0][p2])
                w2_3 = HA[p1][p3] if c3 == 0 else (1 - HA[p0][p3])
                w2_4 = HA[p1][p4] if c4 == 0 else (1 - HA[p0][p4])

                for prefix, (a2, a3, a4) in (('SW1', (w1_2, w1_3, w1_4)), ('SW2', (w2_2, w2_3, w2_4))):
                    sv2 = 1 - 2 * a2
                    sv3 = 1 - 2 * a3
                    ru = 1 if (e34 and a3 and a4) else 0
                    rd = 1 if (e34 and (not a3) and (not a4)) else 0
                    for md in modes:
                        ix = spec_idx[f'{prefix}_m{md}']
                        B2_int[ix, 0, h_idx] += 1
                        B2_int[ix, 1, h_idx] += sv2
                        B2_int[ix, 2, h_idx] += sv2 * sv3
                        B2_int[ix, 3, h_idx] += ru
                        B2_int[ix, 4, h_idx] += rd
                        B2_int[ix, 5, h_idx] += sv2 * ru
                        B2_int[ix, 6, h_idx] += sv2 * rd
                        if e34:
                            B2_int[ix, 7, h_idx] += sv2

                skey = ('SW1', e01, c1, c2, HA[p0][p2], HA[p1][p2])
                if skey not in vise2_W_int:
                    vise2_W_int[skey] = np.zeros(num_H, dtype=np.int64)
                    vise2_R_int[skey] = np.zeros(num_H, dtype=np.int64)
                    mc2_V_int[skey] = np.zeros(num_H, dtype=np.int64)
                ru1 = 1 if (e34 and w1_3 and w1_4) else 0
                rd1 = 1 if (e34 and (not w1_3) and (not w1_4)) else 0
                vise2_W_int[skey][h_idx] += 1
                if e34:
                    vise2_R_int[skey][h_idx] += (1 - ru1)
                    mc2_V_int[skey][h_idx] += (ru1 + rd1 - is_qj34)

                s2key = ('SW2', e01, c1, c2, HA[p0][p2], HA[p1][p2])
                if s2key not in mc2_V_int:
                    mc2_V_int[s2key] = np.zeros(num_H, dtype=np.int64)
                ru2 = 1 if (e34 and w2_3 and w2_4) else 0
                rd2 = 1 if (e34 and (not w2_3) and (not w2_4)) else 0
                if e34:
                    mc2_V_int[s2key][h_idx] += (ru2 + rd2 - is_qj34)

    vise2_keys = sorted(vise2_W_int.keys())
    mc2_keys = sorted(mc2_V_int.keys())
    return {
        'up2_specs': up2_specs,
        'B2_int': B2_int,
        'B2_flt': B2_int.astype(np.float64) / 120.0,
        'vise2_keys': vise2_keys,
        'vise2_W_int': vise2_W_int,
        'vise2_R_int': vise2_R_int,
        'vise2_W_flt': np.vstack([vise2_W_int[k].astype(np.float64) / 120.0 for k in vise2_keys]),
        'vise2_R_flt': np.vstack([vise2_R_int[k].astype(np.float64) / 120.0 for k in vise2_keys]),
        'mc2_keys': mc2_keys,
        'mc2_V_int': mc2_V_int,
        'mc2_V_flt': np.vstack([mc2_V_int[k].astype(np.float64) / 120.0 for k in mc2_keys]),
        'build_s': time.time() - t0,
    }


def eriksson_row_specs_and_matrix(eb, c_frac, m_lo_frac, m_hi_frac,
                                  include=('up2_E2', 'up2_SW2', 'vise2', 'mc2'),
                                  dk_grid=DK_GRID_Q, lams=LAMS_Q,
                                  use_bip_theta=True, use_box_Mmax=True):
    '''
    Build float matrix (for Clarabel) AND exact Fraction coefficient metadata (for zero-float verify!).
    Returns (mat_flt, meta_list).
    '''
    HALF = F(1, 2)
    M_max_Q = (2 * m_hi_frac - 8 * c_frac) if use_box_Mmax else (HALF - 8 * c_frac)
    if M_max_Q <= 0:
        raise ArithmeticError(f'M_max_Q <= 0: {M_max_Q}')

    rows_flt = []
    meta = []
    B2_flt = eb['B2_flt']

    for i, (name, tag, is_bip) in enumerate(eb['up2_specs']):
        if tag not in include:
            continue
        if np.max(np.abs(eb['B2_int'][i, 0])) == 0:
            continue
        W, s, s2, rU, rD, srU, srD, srho = [B2_flt[i, k] for k in range(8)]
        for delta, kap in dk_grid:
            alpha = HALF + delta
            w0 = HALF - delta
            for lam in lams:
                theta = (M_max_Q / (M_max_Q + 2 * w0 * c_frac * lam)) if (is_bip and use_bip_theta) else F(1)
                c_pen = (m_hi_frac - 4 * c_frac) * theta / (2 * lam)
                # Exact Fraction coeffs for [W, s, s2, rU, rD, srU, srD, srho]:
                coeffs_Q = (
                    c_pen * lam * lam - 2 * c_frac,               # W
                    -4 * c_frac - c_pen * 2 * lam,                # s
                    c_pen - 2 * kap * m_lo_frac - 2 * c_frac,     # s2
                    1 - alpha,                                    # rU
                    alpha,                                        # rD
                    -kap,                                         # srU
                    kap,                                          # srD
                    HALF - delta,                                 # srho
                )
                cf = [float(x) for x in coeffs_Q]
                vec = (cf[0]*W + cf[1]*s + cf[2]*s2 + cf[3]*rU + cf[4]*rD
                       + cf[5]*srU + cf[6]*srD + cf[7]*srho)
                rows_flt.append(vec)
                meta.append(('up2', i, coeffs_Q))

    if 'vise2' in include:
        c8 = float(8 * c_frac)
        mat_v = eb['vise2_R_flt'] - c8 * eb['vise2_W_flt']
        for idx_k, k in enumerate(eb['vise2_keys']):
            rows_flt.append(mat_v[idx_k])
            meta.append(('vise2', k, -8 * c_frac))

    if 'mc2' in include:
        for idx_k, k in enumerate(eb['mc2_keys']):
            rows_flt.append(eb['mc2_V_flt'][idx_k])
            meta.append(('mc2', k, None))

    return np.vstack(rows_flt), meta


def accumulate_eriksson_exact_Q(eb, lhs, mu_slice, meta):
    '''Zero-float exact Fraction accumulation into lhs[0..num_H-1] for all active Eriksson rows.'''
    B2_int = eb['B2_int']
    num_H = len(lhs)
    for w, entry in zip(mu_slice, meta):
        if w == 0:
            continue
        kind = entry[0]
        w_over_120 = w / 120
        if kind == 'up2':
            _, i, coeffs_Q = entry
            bi = B2_int[i]
            for h in range(num_H):
                acc = F(0)
                for k in range(8):
                    v = int(bi[k, h])
                    if v != 0:
                        acc += coeffs_Q[k] * v
                if acc != 0:
                    lhs[h] += w_over_120 * acc
        elif kind == 'vise2':
            _, k, neg8c = entry
            r_arr = eb['vise2_R_int'][k]
            w_arr = eb['vise2_W_int'][k]
            for h in range(num_H):
                rv = int(r_arr[h])
                wv = int(w_arr[h])
                if rv != 0 or wv != 0:
                    lhs[h] += w_over_120 * (rv + neg8c * wv)
        elif kind == 'mc2':
            _, k, _ = entry
            v_arr = eb['mc2_V_int'][k]
            for h in range(num_H):
                vv = int(v_arr[h])
                if vv != 0:
                    lhs[h] += w_over_120 * vv
