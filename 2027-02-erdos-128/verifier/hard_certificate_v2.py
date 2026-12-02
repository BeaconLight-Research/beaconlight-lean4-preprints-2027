"""Exact sparse-half certificates for all triangle-free graphs and weighted A3."""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificate import HALF, I, M, excluded_y, sqrt_up

T = F(2449, 100000)
D = F(3673, 10000)
BEND = F(3, 8)


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


@lru_cache(maxsize=8192)
def lower_q(left):
    if left < F(1, 3):
        return F(0)
    return max(F(0), T - (left * (HALF-left) + 4*max(0, BEND-left)**2) / 2)


def classify(l, r, j, J, z, Z, dense, use_cube, offset=None, budget_cap=I, internal_floor=F(0), degree_cap=None):
    """Lower/upper endpoints [l,r] for x, [j,J] for internal Y mass, [z,Z] for crossing density."""
    if degree_cap is None:
        degree_cap = D
    y, Y = 1-r, 1-l
    k, K = HALF-r, HALF-l
    a, A = k/y, K/Y
    area_lo, area_hi = l*(1-l), r*(1-r)
    budget = F(1, 25) if dense else budget_cap
    q, Q = max(lower_q(l),internal_floor-J), budget-j
    if not dense:
        Q = min(Q, M-j-area_lo*z)
    if Q < q or excluded_y(l, r, J, T):
        return 'profile'
    p, P = max(8*T, 2*j/Y**2), 2*J/y**2
    if offset is not None:
        low, high = offset
        p = max(p, 2*(T+low)/area_hi)
        P = min(P, 2*(T+high)/area_lo)
    if p > P:
        return "density"
    if Q + A*area_hi*Z + A*A*J <= T:
        return 'uniform'
    if not (a > 0 and l > 0 and 0 <= z <= Z < 1):
        return None

    # Overnight inequalities (1)-(2), retaining the actual j box.
    dcap = degree_cap/y
    variance = min(dcap**2/4, P*(dcap-p))
    amp = (P/2-4*T)/a + 4*T*A
    excess = P*(HALF-a) - 4*T*(1-A)**2
    if offset is not None:
        excess = min(excess, high/(y*y if high >= 0 else Y*Y))
    base = max(0, excess)*P/a + min(0, excess)*p/A + amp*max(0, A-p)
    variance = min(variance, 2*base + amp**2/4)
    if p > A:
        ratio = amp/(4*(p-A))
        if ratio < 1:
            if excess <= 0:
                return 'regular'
            variance = min(variance, P*excess/(a*(1-ratio)))
    if variance < 0:
        return 'moment'
    sd = sqrt_up(variance)

    # Every independent pool of Y has mass <= pool_cap, in Y units.
    w = (P/2-4*T*(1-A)**2)/a
    require(w > 0, 'outside-deletion denominator')
    pool_cap = min(degree_cap/y, 1-p/(2*w), HALF+sd/(2*p))
    pool_cap = min(pool_cap, HALF+max(0,excess)/(2*a*p))
    if pool_cap < z:
        return 'pool-size'
    if not (0 < pool_cap < 1 and z+a < 1):
        return None
    kj = A*A*J/(1-pool_cap)
    ze0 = max(0, 1 - (w/p)*(1-z+A) + a*4*T*(1-A)**2/(P*(1-z-a)))

    # Complete X from the neighborhood of a Y vertex, with uniform padding if needed.
    threshold = max(0, (T-Q)/(K*r))
    if offset is not None:
        # Bernstein ratio on [l,r] for H along a fixed profile excess.
        dens = (l*l*K,(l*l*k+2*l*r*K)/3,(r*r*K+2*l*r*k)/3,r*r*k)
        points = (l,(2*l+r)/3,(l+2*r)/3,r)
        numer = [T+low-(budget+low)*v for v in points]
        threshold = max(threshold,min(n/d for n,d in zip(numer,dens)))
        if not dense:
            cross_coeff = (l*l*Y,(l*l*y+2*l*r*Y)/3,(r*r*Y+2*l*r*y)/3,r*r*y)
            numer = [T+low-(M+low)*v+z*c for v,c in zip(points,cross_coeff)]
            threshold = max(threshold,min(n/d for n,d in zip(numer,dens)))
    tail = max(0, A-p) + sd/2
    if p > A:
        tail = min(tail, variance/(4*(p-A)))
    error = (max(0, Z-threshold) + Y/l*(P/2-4*T*(1-A)**2))/(1-A)
    ze0 = max(ze0, threshold-error*tail/p)
    if ze0 > HALF:
        return 'edge-cover'

    # Overnight (3), with the improved uniform cap on the root's independent pool.
    cap = Q + K*r*Z
    if not dense:
        cap = min(cap, budget-j+A*(M-budget))
    slack = cap-T
    if threshold > 0:
        diff = Z-threshold
        slack = min(slack,(K*r if diff >= 0 else k*l)*diff)
    weighted = (1-(z if slack >= 0 else Z))*slack
    linear = kj*sd/p
    discriminant = linear**2 + k*l*(weighted+kj*(1-2*z))
    if discriminant < 0:
        return 'root'
    ss = min(HALF, (linear+sqrt_up(discriminant))/(k*l))
    variance_cap = (weighted+kj*(1-2*ze0))/(k*l)
    if variance_cap <= 0 or ss <= 0:
        return 'root'
    ss = min(ss, sqrt_up(variance_cap))
    ze = max(ze0, z-ss*sd/p)
    if ze > min(HALF, Z+ss*sd/p):
        return 'covariance'
    q = max(q, T-K*r*Z-A*A*J, T-K*r*Z-kj*(1-2*ze)/(1-Z))
    if q > Q:
        return 'internal-budget'
    if max(y*z+2*q/r,l*z+2*j/Y) > degree_cap:
        return 'degree'
    # Weight the total Y-degree inequality by S and by d, respectively.
    smax = (Z*degree_cap-y*p*ze)/l-z*z
    dmax = P*(degree_cap-l*ze)/y-p*p
    if min(smax,dmax) < 0:
        return 'degree-moment'
    ss, sd = min(ss,sqrt_up(smax)), min(sd,sqrt_up(dmax))
    ze = max(ze,z-ss*sd/p)
    if ze > HALF:
        return 'degree-covariance'
    # First absolute moments of the row and column crossing densities around 1/2.
    er = HALF-z + 2*max(0, pool_cap-HALF)*Z/pool_cap
    es = sqrt_up(max((HALF-z)**2, (HALF-Z)**2) + ss**2)
    if p > 9*A/8 and threshold <= 1:
        height = max(0, min(1, degree_cap/l) - (1-threshold))
        if height > 0 and error > 0:
            d0 = error*A/(height+error)
            high_tail = height*variance/(p-d0)**2
            # {S > 1/2} is itself independent in Y.
            es = min(es, HALF-z+2*(max(0, HALF-threshold)*pool_cap+high_tail))

    # Complete X outside the independent upper tail of the column degrees.
    # Its size is latent. Cover that one coordinate by rational intervals.
    if p > 9*A/8 and 0 < threshold <= HALF and height > 0 and error > 0:
        top = F(0)
        for nbin in range(8):
            lo = pool_cap*nbin/8
            hi = pool_cap*(nbin+1)/8
            resid = min(P/2, P/2-p*lo+sd/2)
            outside = Z-threshold-lo*(HALF-threshold)+A*Y/l*resid/(1-hi)
            for weight in (HALF, F(3,4), F(1)):
                avail = 1-hi-weight*pool_cap
                if avail >= A:
                    edge_cost = (1-weight)*resid + weight*P*(1-2*ze)/2
                    outside = min(outside, Z-threshold-lo*(HALF-threshold)
                                  + A*Y/l*edge_cost/(avail*(1-weight*threshold)))
            if 1-hi >= 2*A:
                # Uniform marginals, from two pools cut by an independent row.
                # Pay for a short pool only on edges meeting that pool.
                short_cost = (P*A*A/4+sd*A*sqrt_up(A)*F(2,5))/(1-hi-A)
                repair = Y/l*(P*(1-2*ze)/2+short_cost)
                outside = min(outside,Z-threshold-lo*(HALF-threshold)+repair)
            top = max(top,min((HALF-threshold)*hi+high_tail,outside))
        es = min(es,HALF-z+2*top)
    cube = 4*p*ze*max(0, 4*ze-1)**2 if use_cube else 0
    # Condition the neighborhood switch on a crossing edge.
    # Two-step signed correlation on nonedges, projected on the Y codegree.
    path = max(0, (p*ze)**2/(1-z) -
               (Z*(P**2+variance)+(P+dcap)*ss*sd)/2)
    path_norm = P**3+(2*P+dcap)*variance
    loss = area_hi*max(0, Z**2/2+ss**2/4-p*ze**2/2-2*path**2/path_norm)
    loss = min(loss, area_hi*max(0, Z/2-F(1,8)+er*es-cube/8))
    # R times the conditional Y-degree sum of a row.
    gain_y = y**2*max(0, p*z*ze-variance/(16*p))
    gain_x0 = max(0, 2*pool_cap*q-r*degree_cap*(pool_cap-z)/2)
    gain_x = max(0, z*gain_x0-Q*ss/2)
    # On edge roots, |y(R-1/2)-x(S-1/2)| is integrated against B.
    # R(1/2-R) plus its correction above 1/2, retaining the variance term.
    row_abs = Z/2-z**2+2*Z*max(0,pool_cap-HALF)
    col_abs = sqrt_up(max((HALF-z)**2,(HALF-Z)**2)+ss**2)*sqrt_up(Z**2+ss**2)
    mass = min(M,budget+area_hi*Z) if not dense else budget+area_hi*Z
    pen = max(0,2*mass-8*T)
    # Keep the row variance in both gains and in the imbalance estimate.
    # E[B h] <= y E[R |R-1/2|]+x E[S |S-1/2|].
    # A single square absorbs the two terms proportional to sigma_R.
    px = min(HALF,2*Q/l**2)
    tsd = sqrt_up(min(F(1,16),px/2))
    row_linear = Y**2*sd/2+Z*r**2*tsd
    row_square = y**2*p+pen*y
    mixed_gain = (2*q*z**2+y**2*p*z*ze-Q*ss/2
                  -row_linear**2/(4*row_square))
    imb = Y*max(0,row_abs)+r*col_abs
    gain = max(gain_y+gain_x,mixed_gain)
    # Keep the side with independent X part, including its signed size.
    # root-weighted averages always have weight B_iv (total Z).
    plus_r = Z*max(0,pool_cap-HALF)
    minus_s = min(F(1,16), max(0,(es+HALF-z)/4))
    short = Y*plus_r+r*minus_s
    vtop = max(0,Z*(pool_cap-z))
    lin = Y**2*sd/2
    coef = y*(y*p-4*T) if y*p>=4*T else Y*(y*p-4*T)
    rv = (min(lin*sqrt_up(vtop),lin**2/(4*coef)) if coef>0 else
          lin*sqrt_up(vtop)-coef*vtop)
    shift = (k*z if Z <= HALF else K*Z)*(1-2*Z)
    if not dense and (J-T)*(Z if J >= T else z) + loss/2-y**2*p*z*ze-4*T*shift + rv + (F(1,4)-4*T)*short < 0:
        return 'larger-side'
    if (budget-2*T)*z+loss-gain+pen*imb < 0:
        return 'edge-root'
    if dense:
        return None
    crossing_loss = area_hi*max(0, Z/2+(4*er*es-cube)/4)
    x_residue = (1-2*pool_cap)*(Q if 2*pool_cap < 1 else q) + r*degree_cap*(pool_cap-z)/2
    internal = crossing_loss + min(Q, x_residue) + J*(1-2*ze)
    penalty = max(0,2*mass-8*T)
    imbalance = min(Y*er+r*es, penalty/(16*T))
    if internal+penalty*imbalance-8*T*imbalance**2 < 2*T:
        return 'signed-cut'

    # Couple the row variance to the residue of X, the Y gain and the PSD.
    cap_v = max(0, Z*(pool_cap-z))
    for part in range(8):
        vl, vu = cap_v*part/8, cap_v*(part+1)/8
        root_r = sqrt_up(vu)
        first = min(er,sqrt_up(max((HALF-z)**2,(HALF-Z)**2)+vu))
        vgain = max(gain_x0,
                    2*q*z-r*r*tsd*root_r,
                    2*pool_cap*q-area_hi*(Z*(pool_cap-z)-vl),
                    2*pool_cap*q-r*((degree_cap-y*z)*(pool_cap-z)+Y*vu))
        residue = min(Q, (1-2*pool_cap)*(Q if 2*pool_cap<1 else q)
                      +r*degree_cap*(pool_cap-z)/2, Q-vgain)
        # Correlate q and its own gain in the residue.
        residue = min(residue,(1-2*z)*(Q if 2*z<1 else q)+r*r*tsd*root_r)
        gain2 = y**2*max(0,p*z*ze+p*vl-sd*root_r/2)
        # A shifted square times 1-C, combined with the cubic Gram certificate.
        bias = max(0,1-2*Z)**2+4*vl
        shift_psd = F(1,12)
        corr = max(cube,(4*p*ze*max(0,4*ze-1+shift_psd)**2+
                        (2*shift_psd+shift_psd**2)*bias-shift_psd**2)/(1+2*shift_psd))
        if not use_cube:
            corr = 0
        cost = area_hi*max(0,Z/2+first*es-corr/4)+residue+J*(1-2*ze)
        h = min(Y*first+r*es,pen/(16*T))
        if cost+pen*h-8*T*h*h < 2*T:
            continue
        col = min(col_abs, (es+HALF-z)/4+
                  min(1,degree_cap/l)*(es+Z-HALF)/2)
        hr = Y*max(0,row_abs-vl)+r*max(0,col)
        loss2 = min(loss,area_hi*max(0,Z/2-F(1,8)+first*es-corr/8))
        if ((budget-2*T)*z+loss2-gain2-max(0,z*vgain-Q*ss/2)+pen*hr < 0):
            continue
        return None
    return 'row-variance'


def check_box(l,r,j,J,z,Z,dense,use_cube,low,high,degree_cap=None):
    eff_cap = D if degree_cap is None else degree_cap
    rule = classify(l,r,j,J,z,Z,dense,use_cube,(low,high),degree_cap=eff_cap)
    if rule:
        return rule
    Y = 1-l
    if not dense and z > F(9,20) and r-l < F(1,500):
        # Densify by one new independent class, then restrict its cut back to G.
        edges = [F(0), F(21,500), F(423,10000), F(53,1250), I]
        for floor, top in zip(edges, edges[1:]):
            cap = eff_cap
            for added in (F(1,50),F(1,40),F(7,250),F(3,100)):
                if floor > (1+added)**2/25:
                    cap = min(cap,(M*(1+added)**2-floor-l*Y*z)/added)
            if cap <= 0:
                continue
            if not classify(l,r,j,J,z,Z,False,use_cube,(low,high),top,floor,cap):
                break
        else:
            return 'densification'
    return None


def shifted_cover(job):
    """Use b=x*j/(1-x)-T near the tight Y-degree constraint."""
    left, right, dense, use_cube = job
    budget = F(1,25) if dense else I
    counts = Counter()

    def visit(l,r,low,high,z,Z,depth):
        y,Y = 1-r,1-l
        j = max(4*T*y*y,(T+low)*y/r)
        J = min(budget-lower_q(l),(T+high)*Y/l)
        if j > J:
            counts['budget'] += 1
            return
        low = max(low,l*j/Y-T)
        high = min(high,r*J/y-T)
        Z = min(Z,D/y)
        if not dense:
            Z = min(Z,(M-j-lower_q(l))/(l*Y))
        A = (HALF-l)/Y
        num = T-budget+j-A*A*J
        if num > 0 and l < HALF:
            z = max(z,num/((HALF-l)*r))
        if z > Z or low > high:
            counts['cross-budget'] += 1
            return
        rule = check_box(l,r,j,J,z,Z,dense,use_cube,low,high)
        if rule:
            counts[rule] += 1
            return
        if depth >= 58:
            raise ArithmeticError(f'uncovered x,b,Z box {l,r,low,high,z,Z}')
        widths = (6*(r-l),70*(high-low),Z-z)
        axis = 0 if r == HALF else widths.index(max(widths))
        box = [l,r,low,high,z,Z]
        i = 2*axis
        mid = (box[i]+box[i+1])/2
        for end in (1,0):
            child = box.copy()
            child[i+end] = mid
            visit(*child,depth+1)

    visit(left,right,-T,right*budget/(1-right)-T,F(0),F(1),0)
    return counts


def local_identities():
    # With wj a crossing edge, it is lost exactly when the three other bits have even parity.
    for root, column, row in product((0, 1), repeat=3):
        switch_x = column if root else 1-column
        lost = int(switch_x != row)
        signs = (1-2*root)*(1-2*column)*(1-2*row)
        require(2*lost == 1+signs, 'crossing parity')
    require(F(1, 3) < D < BEND and D*(HALF-D)/2+2*(BEND-D)**2 < T, 'independent set cap')
    require(2*M == F(3197, 10000) and 2*M > 8*T, 'density inputs')


def pentagon_pairs():
    """Check the mixed half cost for any two pentagons, even with common vertices."""
    rows = [mask for mask in range(32)
            if all(not ((mask >> j) & (mask >> ((j+1)%5)) & 1) for j in range(5))]
    halves = [h for h in product((0,1,2), repeat=5) if sum(h)==5
              and sum(h[j]*h[(j+1)%5] for j in range(5))==2]
    exposures = [[sum(h[j] for j in range(5) if mask & (1<<j)) for mask in range(32)]
                 for h in halves]
    checked = 0
    for relation in product(rows,repeat=5):
        if any(relation[j] & relation[(j+1)%5] for j in range(5)):
            continue
        for exposure in exposures:
            costs = [exposure[mask] for mask in relation]
            if any(sum(c*f for c,f in zip(costs,h)) <= 4 for h in halves):
                break
        else:
            raise ArithmeticError(f'uncovered pair of pentagons {relation}')
        checked += 1
    require(checked == 25531, 'pentagon relations')
    print('two-pentagon mixtures', F(1,50), 'relations', checked, flush=True)


def andrasfai_three():
    """A rational simplex cover for every weighting of the 8-vertex Andrasfai graph."""
    # Cyclic differences 3,4,5 are edges. Units at a simplex vertex are tenths.
    base = (0,2,0,2,2,0,2,2)
    vertices = [tuple(base[(i-j)%8] for i in range(8)) for j in range(8)]
    for j,w in enumerate(vertices):
        require(sum(w)==10 and all(sum(w[(i+k)%8] for k in range(3)) ==
                4-2*int(i==j) for i in range(8)), 'triple-mass simplex')
    # Check the affine reconstruction on the eight ordinary unit vectors.
    for unit in range(8):
        coeff = [2-5*int((unit-i)%8<3) for i in range(8)]
        require(all(sum(c*w[j] for c,w in zip(coeff,vertices)) ==
                    10*int(j==unit) for j in range(8)), 'simplex inverse')

    def dot(a,b):
        return sum(x*y for x,y in zip(a,b))

    @lru_cache(maxsize=256)
    def options(mask):
        size = mask.bit_count()
        weights = [sum(w[v] for j,w in enumerate(vertices) if mask & (1<<j))
                   for v in range(8)]
        found = set()
        for full in range(256):
            half = [w if full & (1<<j) else 0 for j,w in enumerate(weights)]
            remaining = 5*size-sum(half)
            if remaining < 0:
                continue
            for j,weight in enumerate(weights):
                if full & (1<<j) or remaining > weight:
                    continue
                half[j] = remaining
                exposure = tuple(half[(i+3)%8]+half[(i+4)%8]+half[(i+5)%8]
                                 for i in range(8))
                doubled = dot(half,exposure)
                if doubled <= 4*size*size:
                    found.add((doubled,tuple(half),exposure,size))
                half[j] = 0
        return sorted(found)

    def compatible(chain,chosen):
        if not chain:
            return True
        for option in options(chain[0]):
            _,half,_,size = option
            if all(dot(half,previous[2]) <= 4*size*previous[3] for previous in chosen):
                if compatible(chain[1:],chosen+[option]):
                    return True
        return False

    require(options(1)[0][0] == 4, 'sharp pentagon face')
    chains = 0
    for order in permutations(range(1,8)):
        chain = [1]
        for j in order:
            chain.append(chain[-1] | (1<<j))
        require(compatible(chain,[]), f'uncovered Andrasfai simplex {order}')
        chains += 1
    require(chains == 5040, 'maximal chains modulo rotation')
    print('weighted Andrasfai A3',F(1,50),'chains',chains,flush=True)


def graph_checks():
    """Small exact witnesses and the arithmetic in the structural reduction."""
    def inspect_cut(n, edges, X):
        vertices = set(range(n))
        adj = [set() for _ in vertices]
        for u,v in edges:
            adj[u].add(v)
            adj[v].add(u)
        require(all(not (adj[u] & adj[v]) for u,v in edges), 'triangle')
        cut = sum((u in X) != (v in X) for u,v in edges)
        require(all(sum(((mask >> u) ^ (mask >> v)) & 1 for u,v in edges) <= cut
                    for mask in range(1 << n)), 'cut is not maximum')
        Y = sorted(vertices-X)
        S = {v:F(len(adj[v] & X),len(X)) for v in Y}
        deg = {v:F(len(adj[v]-X),len(Y)) for v in Y}
        walk = {v:sum((S[w] for w in adj[v]-X),F(0))/len(Y) for v in Y}
        return Y,S,deg,walk

    cycle = [(v,(v+1)%5) for v in range(5)]
    Y,S,d,_ = inspect_cut(5,cycle,{0,2})
    oriented = [(v,w) for v in Y for w in Y if (v-w)%5 in (1,4)]
    cubic = sum((1-2*(S[v]+S[w]))**3 for v,w in oriented)/len(Y)**2
    Z = sum(S.values())/len(Y)
    ze = sum(d[v]*S[v] for v in Y)/sum(d.values())
    require(cubic == -F(2,9) and ze == HALF and Z == F(2,3), 'edge cubic witness')
    require((2-0)%5 in (2,3) and (3-0)%5 in (2,3) and (2,3) in cycle,
            'distance-two sides of a pentagon')

    edges = [(0,4),(1,4),(1,5),(2,3),(2,5),(3,4)]
    Y,S,d,walk = inspect_cut(6,edges,{0,1,2})
    def var(values):
        return sum(v*v for v in values)/len(values)-(sum(values)/len(values))**2
    check = var([walk[v] for v in Y if d[v] == F(1,3)])
    require(check == F(1,324) and var(list(S.values()))/9 == F(2,729)
            and check > F(2,729), 'conditional variance witness')

    # Fix one image by rotation, then enumerate the +/-1 images along the 8-cycle.
    mobius = [(v,(v+1)%8) for v in range(8)] + [(v,v+4) for v in range(4)]
    require(all(sum(v in edge for edge in mobius) == 3 for v in range(8))
            and F(3,8)>F(10,29), 'eight-vertex degree')
    for u,v in mobius:
        nu = {j for j in range(8) if (j-u)%8 in (1,4,7)}
        nv = {j for j in range(8) if (j-v)%8 in (1,4,7)}
        require(not nu & nv,'eight-vertex triangle')
    for steps in product((-1,1),repeat=7):
        colors = [0]
        for step in steps:
            colors.append((colors[-1]+step)%5)
        require(any((colors[u]-colors[v])%5 not in (1,4) for u,v in mobius),
                'unexpected pentagon coloring')
    for deleted,target in [(F(0),F(1,50)),(F(1,16),F(3,128)),(F(1,20),F(57,2500))]:
        independent = F(2,5)*(1-deleted)
        require(independent>=BEND and independent*(HALF-independent)/2 == target,
                'pentagon core bound')


def main():
    from concurrent.futures import ProcessPoolExecutor
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutate', action='store_true', help='remove the cubic Gram saving')
    args = parser.parse_args()
    local_identities()
    graph_checks()
    x,j,z = F(408,1000),F(358,10000),F(482,1000)
    offset = x*j/(1-x)-T
    require(check_box(x,x,j,j,z,z,False,not args.mutate,offset,offset),
            f'uncovered singleton x={x}, j={j}, Z={z}')
    andrasfai_three()
    pentagon_pairs()
    # The fixed endpoints include the inherited profile bend.
    ends = [F(1,3)+F(i,384) for i in range(65)]
    with ProcessPoolExecutor(max_workers=6) as workers:
        for dense in (True,False):
            require(4*T*F(2,3)**2 > I, "constant Y half for x <= 1/3")
            counts = Counter({"budget":1})
            jobs = [(l,r,dense,not args.mutate) for l,r in zip(ends,ends[1:])]
            for part in workers.map(shifted_cover,jobs):
                counts.update(part)
            print('dense' if dense else 'general',sum(counts.values()),dict(sorted(counts.items())),flush=True)
    print('completed interval cover at', T)


if __name__ == '__main__':
    try:
        main()
    except ArithmeticError as exc:
        raise SystemExit(str(exc))
