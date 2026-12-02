"""Exact continuum certificate for a triangle-free sparse half."""
from fractions import Fraction as Q
from math import isqrt
from sys import argv, stderr

import audit

D = Q(3, 8)
M = Q(3197, 20000)
I = Q(2, 47)
T = Q(311, 12500)
HALF = Q(1, 2)
USE_PATH = True


def quadratic(A, B, C, lo, hi):
    v = max(lo, min(hi, -B / (2*A)))
    return (A*v+B)*v+C


def excluded_y(l, r, j, T=T):
    # l,r bound x. The upper endpoint bounds c and p.
    cl, cr = HALF/(1-l), HALF/(1-r)
    p0, upper = 8*T, 8*cr*cr*j
    if upper <= p0:
        return True
    if cr == 1:
        return False
    diff = (upper-p0)/2
    const = p0*p0 - (upper-p0)**2
    a = 1-cr
    return (quadratic(1+4*T, 2*(diff-p0), const-diff, 0, 1-cl) >= 0
            and quadratic(1, 4*T*a-diff*(1/a-2)-2*p0, const, a, 1) >= 0)


def sqrt_up(x):
    unit = 10**10
    return Q(isqrt(x.numerator*unit**2//x.denominator)+1, unit)


def switched(l, r, jl, ju, ql, vd, *, T=T, D=D, finish=None):
    """An X,Y edge and an oriented Y,Y edge prescribe a competing cut."""
    yl, yr = 1-r, 1-l
    a = (HALF-l)/yr
    kmin = HALF-r
    area_min, area_max = l*yr, r*yl
    p, ph = 2*jl/yr**2, D/yl
    pmax = 2*ju/yl**2
    al = kmin/yl
    if p > a:
        lam = ((pmax/2-4*T)/al+4*T*a)/(4*(p-a))
        if lam < 1:
            excess = pmax*(HALF-al)-4*T*(1-a)**2
            if excess <= 0:
                return True
            vd = min(vd, pmax*excess/(al*(1-lam)))
    sd = sqrt_up(vd)
    K = (HALF-l)**2/(yl*(yl-D))
    qu = I-jl
    bl = max(0, (T-qu-a*a*ju)/a)
    bu = M-ql-jl
    deficit = Q(1)
    for _ in range(10):
        zl, zu = bl/area_max, bu/area_min
        if zl >= 1 or zl > zu or ql > qu:
            return True
        # q+a*b <= I-j + a*(M-I), even when the budget is not attained.
        slack = I-jl+a*(M-I)-T
        vs = ((1-(zl if slack >= 0 else zu))*slack+K*ju*deficit)/(kmin*l)
        if vs <= 0:
            return True
        ss = sqrt_up(vs)
        err = ss*sd/p
        ze = max(0,zl-err)
        if ze > HALF:
            return True
        deficit = min(deficit, 1-2*ze)
        if zu >= 1:
            return False
        penalty = K*ju*deficit/(1-zu)
        ql = max(ql, (T-a*(M-jl)-penalty)/(1-a))
        bl = max(bl, (T-qu-penalty)/a)
        bu = min(bu, M-jl-ql)

    if finish is not None:
        return finish(l=l, r=r, jl=jl, ql=ql, qu=qu, p=p, pmax=pmax,
                      ph=ph, vd=vd, sd=sd, vs=vs, ss=ss, zl=zl, zu=zu, ze=ze)

    # Upper bound cross edges left uncut per rooted Y edge, divided by xy.
    full = (2*zu*min(HALF,zu+err)+(1+ph/p)*vs)/4
    L = max(0,5*zl/2-1)
    # Tangents to the two squares use the actual Z and (5Z/2-1)_+.
    corr = -pmax*err-ph*ss*sd/p
    upper_L = max(0,5*zu/2-1)
    if not USE_PATH:
        L = upper_L = 0
    save = p*(zl*zl/2+2*L*L)+(zu+10*upper_L)*corr
    gamma = min(1, D/yl+sd/(2*p))
    # Weighted Mantel on X, with weights D/y-R(u).
    capl, capu = D/yr, D/yl
    recovered = max(0, ql*capl-r*r*(capu-zl)**2/(4*capl))
    xgain = max(0, zl*recovered-qu*((ss+zu*sd/p)/2+ss*sd/p))
    lhs = jl*ze-ju*gamma*deficit+xgain
    return lhs > area_max*(full-save)


def classify(l, r, budget, mixed, *, T=T, D=D, switch=switched):
    # Compulsory independent-set bound after removing the edges of X.
    jmax = budget
    if l >= Q(1,3):
        jmax -= max(0, T-(l*(HALF-l)+max(0,Q(3,8)-l)**2)/2)
    if excluded_y(l, r, jmax, T):
        return 'profile'
    if not mixed or l == 0 or r == HALF:
        return ''
    # Obtain a lower bound on j by exclusion, using bisection only for speed.
    lo, hi = Q(0), jmax
    for _ in range(14):
        mid = (lo+hi)/2
        if excluded_y(l, r, mid, T):
            lo = mid
        else:
            hi = mid
    yl, yr = 1-r, 1-l
    kl, kr = HALF-r, HALF-l
    al, ar = kl/yl, kr/yr
    pmin, pmax = max(8*T, 2*lo/yr**2), 2*jmax/yl**2
    # Bound the normalized variance via the excess of the two-profile constraint.
    var = D*D/4
    # E[(a-d)_+] <= (a-p)_+ + sqrt(Var(d))/2.
    amp = (pmax/2-4*T)/al+4*T*ar
    excess = pmax*(HALF-al)-4*T*(1-ar)**2
    base = max(0,excess)*pmax/al + min(0,excess)*pmin/ar + amp*max(0,ar-pmin)
    # amp*sqrt(v)/2 <= v/2 + amp^2/8 by completing a square.
    vmax = 2*base+amp**2/4
    if vmax <= 0:
        return 'moment'
    var = min(var, yr**2*vmax)
    if pmin > ar:
        lam = ((pmax/2-4*T)/al+4*T*ar)/(4*(pmin-ar))
        if lam < 1:
            excess = pmax*(HALF-al)-4*T*(1-ar)**2
            if excess <= 0:
                return 'regular'
            var = min(var, yr**2*pmax*excess/(al*(1-lam)))
            # T < j*(1-2a) now follows even before using the variance.
            lo = max(lo, T/(1-2*al))
    if lo >= jmax:
        return 'regular'
    b = M-budget
    # Concave tangent in the crossing mass, centered at b.
    zlo, zhi = b/(r*(1-r)), b/(l*(1-l))
    if zhi >= 1:
        return ''
    Klo, Khi = kl**2/(yr*(yr-D)), kr**2/(yl*(yl-D))
    C = yr*kr/(4*l*(yl-D))
    if C*var > lo or al < Khi*jmax/(l*yl*(1-zhi)**2):
        return ''
    # Bound q + a*b + K*(j*(1-2z)+C*V)/(1-z).
    # Retain the coupling q <= budget-j. Negative coefficients need lower endpoints.
    ratio = (1-2*zlo)/(1-zlo)
    coeff = (Khi if ratio >= 0 else Klo)*ratio-1
    if coeff > 0:
        return ''
    bound = budget+coeff*lo+ar*b+Khi*C*var/(1-zhi)
    if bound <= T:
        return 'mixed'
    qlo = budget-jmax
    def split(jl, ju, depth):
        if switch(l,r,jl,ju,qlo,var/yl**2,T=T,D=D):
            return 1
        if depth == 8:
            return 0
        mid = (jl+ju)/2
        left = split(jl,mid,depth+1)
        if not left:
            return 0
        right = split(mid,ju,depth+1)
        return left+right if right else 0

    leaves = split(lo,jmax,0)
    if leaves:
        return 'switch'+str(leaves)
    return ''


def run():
    # Check the numerical signs used in both branches of the completion lemma.
    if not (Q(1,8) <= Q(1,3)/2 and Q(1,4)+Q(1,8)/2 <= Q(1,3)
            and D*(HALF-D)/2 < T and 2*M == Q(3197,10000)):
        raise ArithmeticError('completion or density threshold')
    print('completion-at-3/8', D*(HALF-D)/2, 'dense-threshold', 2*M)
    anchor = classify(Q(2,5), Q(2,5), I, True)
    if not anchor.startswith('switch'):
        raise ArithmeticError('missing five-position anchor')
    print('general-at-2/5', anchor)
    for name, budget in [('dense', Q(1, 25)), ('general', I)]:
        def cover(l, r, depth):
            rule = classify(l, r, budget, name=='general')
            if rule:
                print(name, l, r, rule)
                return
            if depth == 26:
                raise ArithmeticError(f'uncovered {name} [{l},{r}]')
            mid = (l+r)/2
            cover(l, mid, depth+1)
            cover(mid, r, depth+1)
        cover(Q(0), Q(1,3), 0)
        cover(Q(1,3), D, 0)
        cover(D, HALF, 0)
    print('bound', T)


if __name__ == '__main__':
    try:
        if argv[1:] == ['--mutate-path']:
            USE_PATH = False
            if not classify(Q(2,5), Q(2,5), I, True):
                raise ArithmeticError('uncovered general x=2/5 after removing path square')
            raise SystemExit(0)
        if argv[1:]:
            raise SystemExit(2)
        audit.identities()
        audit.flags()
        audit.barrier()
        run()
    except ArithmeticError as exc:
        print(exc, file=stderr)
        raise SystemExit(1)
