"""GR15: exact zero-float certificate for RNdS gravito-electromagnetic (Phi+-) and scalar purely damped modes,
l = 2,3,4, three charge slices, SCC beta = s/kappa_- versus 1/2.

Standard library only. No float or complex literals, no true division, no sqrt.
All arithmetic: Python ints / Fractions / outward-rounded intervals on a 2^-120 grid.
See GR15_REPORT.md.
"""
import ast
import sys


ALLOWED_IMPORTS = ("ast", "sys", "fractions")


def zero_float_gate(source, label):
    """Return a list of violations of the zero-float policy found in `source`."""
    tree = ast.parse(source)
    banned_names = ("float", "complex", "sqrt")
    bad = []
    for node in ast.walk(tree):
        where = getattr(node, "lineno", 0)
        if isinstance(node, ast.Constant) and type(node.value).__name__ in banned_names:
            bad.append((label, where, "float/complex literal"))
        elif isinstance(node, ast.Div):
            bad.append((label, where, "true division"))
        elif isinstance(node, ast.Name) and node.id in banned_names:
            bad.append((label, where, "banned name " + node.id))
        elif isinstance(node, ast.Attribute) and node.attr in banned_names:
            bad.append((label, where, "banned attribute " + node.attr))
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name not in ALLOWED_IMPORTS:
                    bad.append((label, where, "banned import " + alias.name))
        elif isinstance(node, ast.ImportFrom):
            if node.module not in ALLOWED_IMPORTS:
                bad.append((label, where, "banned import from " + str(node.module)))
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            exponent = node.right
            if isinstance(exponent, ast.UnaryOp) and isinstance(exponent.op, ast.USub):
                bad.append((label, where, "negative exponent"))
            elif isinstance(exponent, ast.Constant) and isinstance(exponent.value, int) and exponent.value < 0:
                bad.append((label, where, "negative exponent"))
    return bad


if __name__ == "__main__":
    with open(__file__, encoding="utf-8") as handle:
        _violations = zero_float_gate(handle.read(), "self")
    if _violations:
        for _v in _violations:
            print("GATE-REJECT", *_v, file=sys.stderr)
        sys.exit(3)

from fractions import Fraction as F

UNIT = 1 << 120


def finv(q):
    return F(q.denominator, q.numerator)


class TailError(ArithmeticError):
    """A chart failed the infinite-tail induction hypotheses (step too coarse)."""


def check(test, reason):
    if not test:
        raise ArithmeticError(reason)


class I:
    """Closed interval [lo, hi]/UNIT with integer numerators."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        check(lo <= hi, "reversed grid interval")
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        other = interval(other)
        return I(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        return self + (-interval(other))

    def __rsub__(self, other):
        return interval(other) + (-self)

    def __mul__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        other = interval(other)
        products = (self.lo * other.lo, self.lo * other.hi,
                    self.hi * other.lo, self.hi * other.hi)
        return I(min(products) // UNIT, -((-max(products)) // UNIT))

    __rmul__ = __mul__

    def inv(self):
        check(self.lo * self.hi > 0, "interval denominator contains zero")
        return I(UNIT * UNIT // self.hi, -((-UNIT * UNIT) // self.lo))

    def div(self, other):
        return self * interval(other).inv()

    def norm(self):
        return max(-self.lo, self.hi)

    def within(self, lo, hi):
        return lo * UNIT < self.lo <= self.hi < hi * UNIT

    def display(self, scale):
        return "[%d, %d]/%d" % (self.lo * scale // UNIT, -((-self.hi * scale) // UNIT), scale)


class Jet:
    """First-order dual interval. tangent encloses 2^-16 times d/ds."""
    __slots__ = ("value", "tangent")

    def __init__(self, value, tangent):
        self.value, self.tangent = interval(value), interval(tangent)

    @property
    def lo(self):
        return self.value.lo

    @property
    def hi(self):
        return self.value.hi

    def __neg__(self):
        return Jet(-self.value, -self.tangent)

    def __add__(self, other):
        if isinstance(other, Jet):
            return Jet(self.value + other.value, self.tangent + other.tangent)
        return Jet(self.value + other, self.tangent)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if isinstance(other, Jet):
            return Jet(self.value * other.value,
                       self.tangent * other.value + self.value * other.tangent)
        return Jet(self.value * other, self.tangent * other)

    __rmul__ = __mul__

    def inv(self):
        reciprocal = self.value.inv()
        return Jet(reciprocal, -(reciprocal * reciprocal) * self.tangent)

    def div(self, other):
        if isinstance(other, Jet):
            return self * other.inv()
        return self * interval(other).inv()

    def norm(self):
        return self.value.norm() + self.tangent.norm()


SCALE = F(1, 1 << 16)
ZERO_FRAC = F(0)


def value(number):
    return number.value if isinstance(number, Jet) else number


def tangent(number):
    return number.tangent if isinstance(number, Jet) else ZERO


def box(lo, hi):
    lo, hi = F(lo), F(hi)
    check(lo <= hi, "reversed interval")
    return I((lo.numerator * UNIT) // lo.denominator,
             -((-hi.numerator * UNIT) // hi.denominator))


def interval(x):
    if isinstance(x, (I, Jet)):
        return x
    return box(x, x)


ZERO, ONE = interval(0), interval(1)


def absval(x):
    v = value(x)
    check(v.lo * v.hi > 0, "sign undetermined")
    return x if v.lo > 0 else -x


def ipow(x, n):
    result = ONE
    for _ in range(n):
        result = result * x
    return result


# ---------------------------------------------------------------- polynomials
def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else ZERO) + (b[i] if i < len(b) else ZERO) for i in range(n)]


def pmul(a, b):
    out = [ZERO] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = out[i + j] + x * y
    return out


def pscale(a, c):
    return [c * x for x in a]


def pscale_steps(a, rho):
    out, power = [], ONE
    for coefficient in a:
        out.append(coefficient * power)
        power = power * rho
    return out


# ------------------------------------------------------------------ the models
class Model:
    """Static RNdS background (a = 0) and one radial master equation.

    kind 'Z': Kodama-Ishibashi axial gravito-electromagnetic master field, equation
              (f d/dr)^2 Phi = (s^2 + V) Phi,  V = f/r^2 [L + 4Q^2/r^2 - q/r],
              solved in the variable u = 1/r; q is a root of q^2 - 6Mq - 4 mu2 Q^2.
    kind 'S': neutral massless scalar, (Delta phi')' = (r^4 s^2/Delta + L) phi, variable r.
    Parameters: x = r_-, y = r_+, z = r_c as intervals.
    """

    def __init__(self, kind, x, y, z, ell, qrange=None):
        self.kind, self.ell = kind, ell
        self.L = ell * (ell + 1)
        self.mu2 = (ell - 1) * (ell + 2)
        total = x + y + z
        pairs = x * y + y * z + x * z
        triple = x * y * z
        self.h = (total * total - pairs).inv()
        self.mass = self.h * (total * pairs - triple) * F(1, 2)
        self.charge2 = self.h * triple * total
        check(self.h.lo > 0 and self.mass.lo > 0 and self.charge2.lo > 0 and x.lo > 0
              and x.hi < y.lo and y.hi < z.lo, "physical subextremal parameters")
        h = self.h
        self.kappa = [h * (z - x) * (z - y) * (z + total) * F(1, 2) * (z * z).inv(),
                      h * (y - x) * (z - y) * (y + total) * F(1, 2) * (y * y).inv(),
                      h * (y - x) * (z - x) * (x + total) * F(1, 2) * (x * x).inv()]
        for kap in self.kappa:
            check(kap.lo > 0, "positive surface gravities")
        if kind == "Z":
            self.roots = [z.inv(), y.inv(), x.inv(), -(total.inv())]
            self.lead = -self.charge2
            qlo, qhi = qrange
            m, c2 = self.mass, self.charge2
            plo = box(qlo, qlo) * box(qlo, qlo) - 6 * m * box(qlo, qlo) - 4 * self.mu2 * c2
            phi_ = box(qhi, qhi) * box(qhi, qhi) - 6 * m * box(qhi, qhi) - 4 * self.mu2 * c2
            check((plo.hi < 0 < phi_.lo) or (plo.lo > 0 > phi_.hi), "q bracket sign change")
            check(box(qlo, qhi).lo > (3 * m).hi or box(qlo, qhi).hi < (3 * m).lo,
                  "q bracket on one side of 3M")
            self.q = box(qlo, qhi)
        else:
            self.roots = [z, y, x, -total]
            self.lead = -h

    def region(self, first, second):
        a, b = self.roots[first], self.roots[second]
        width = b - a
        others = [i for i in range(4) if i not in (first, second)]
        return Region(self, a, b, width, [(self.roots[i] - a).div(width) for i in others],
                      first, second)


class Region:
    def __init__(self, model, a, b, width, rho, first, second):
        self.model, self.a, self.b, self.width = model, a, b, width
        self.rho = rho                     # the two other roots in xi coordinates
        self.first, self.second = first, second
        self.xi_roots = [ZERO, ONE] + rho

    def kfac(self, xi_end):
        if self.model.kind == "Z":
            return ONE
        v = self.a if xi_end == 0 else self.b
        return v * v

    def chart_polys(self, center, s, lam=F(1)):
        """(D, E12, E21) as polynomials in the local variable w = xi - center."""
        m, W = self.model, self.width
        c = interval(center)
        d = [m.lead * ipow(W, 4)]
        for root in self.xi_roots:
            delta = c - root
            d = padd([delta * x for x in d + [ZERO]], [ZERO] + d)
        v = [self.a + W * c, W]
        if m.kind == "Z":
            v2 = pmul(v, v)
            g = padd(padd([interval(m.mu2 + 2)], pscale(v, -m.q)), pscale(v2, 4 * m.charge2))
            e21 = pscale(padd([s * s], pscale(pmul(d, g), -ONE)), W * interval(lam).inv())
        else:
            v4 = pmul(pmul(v, v), pmul(v, v))
            e21 = pscale(padd(pscale(v4, s * s), pscale(d, interval(m.L))), W * interval(lam).inv())
        return d, [W * interval(lam)], e21


def scaled(poly, rho):
    return pscale_steps(poly, rho)


def tail_bound(streams, window, order):
    err = 0
    for i in window:
        norm = max(v.norm() for v in streams[i])
        err = max(err, -((-norm) // (1 << (order - i))))
    return err


def chart_columns(region, center, step, s, order, horizon_end, lam=F(1)):
    """Transfer data of one chart at t = 1.

    horizon_end None: ordinary chart, returns the two images of (1,0), (0,1).
    horizon_end 0 or 1: Frobenius solution selected by e = -s k |W| / |D'|, returns [vector].
    """
    d, e12, e21 = region.chart_polys(center, s, lam)
    rho = interval(step)
    W = region.width
    u_stream, l_stream = [], []
    if horizon_end is None:
        d0 = d[0]
        dt = [ZERO] + [(d[j] * ipow(rho, j)).div(d0) for j in range(1, len(d))]
        bu = [(e12[0] * rho).div(d0)]
        bl = [(e21[j] * ipow(rho, j + 1)).div(d0) for j in range(len(e21))]
        du = sum((dt[j].norm() << j for j in range(1, len(dt))), 0)
        wp = sum((max(bu[j].norm() if j < len(bu) else 0, bl[j].norm()) << j
                  for j in range(len(bl))), 0)
        if not (du < UNIT and (order + 1) * (UNIT - du) >= 2 * wp):
            raise TailError("ordinary tail induction")
        ku = max(len(bl), len(dt))
        streams = []
        for init in ((ONE, ZERO), (ZERO, ONE)):
            vs = [init]
            for m in range(1, order + 1):
                a = b = ZERO
                for j in range(len(bl)):
                    if m - 1 - j >= 0:
                        left, right = vs[m - 1 - j]
                        if j < len(bu):
                            a = a + bu[j] * right
                        b = b + bl[j] * left
                for j in range(1, len(dt)):
                    if m - j >= 0:
                        left, right = vs[m - j]
                        a = a - dt[j] * (m - j) * left
                        b = b - dt[j] * (m - j) * right
                inv_m = F(1, m)
                vs.append((a * inv_m, b * inv_m))
            streams.append(vs)
        window = range(order - ku + 1, order + 1)
        out = []
        for vs in streams:
            err = tail_bound(vs, window, order)
            tail = I(-err, err)
            if isinstance(s, Jet):
                tail = Jet(tail, tail)
            out.append(tuple(sum((v[k] for v in vs), tail) for k in (0, 1)))
        return out
    # horizon chart
    d1 = d[1]
    check(d[0].lo == d[0].hi == 0, "exact horizon zero")
    h_ = [ONE] + [(d[j + 1] * ipow(rho, j)).div(d1) for j in range(1, 4)]
    bu0 = e12[0].div(d1)
    bl = [(e21[j] * ipow(rho, j)).div(d1) for j in range(len(e21))]
    e = -(s * region.kfac(horizon_end) * absval(W)).div(absval(d1))
    kdeg = max(len(bl) - 1, 3)
    du = sum((h_[j].norm() << j for j in range(1, 4)), 0)
    bs = sum((bl[j].norm() << j for j in range(1, len(bl))), 0)
    b0 = max(bu0.norm(), bl[0].norm())
    en = e.norm()
    if not (du < UNIT and (order + 1) * UNIT > en + b0 and
            (order + 1) * (UNIT - du) * UNIT >= en * (UNIT + du) + (b0 + bs) * UNIT):
        raise TailError("horizon tail induction")
    vs = [(ONE, (e * d1).div(e12[0]))]
    for n in range(1, order + 1):
        k = e + n
        det = k * k - bu0 * bl[0]
        a = b = ZERO
        for j in range(1, min(kdeg, n) + 1):
            left, right = vs[n - j]
            coeff = (e + (n - j)) * h_[j] if j < 4 else ZERO
            if j < len(bl):
                a_part_l = bl[j]
            else:
                a_part_l = ZERO
            # B_j has only the lower-left entry for j >= 1
            a = a - coeff * left
            b = b + a_part_l * left - coeff * right
        # a collects the first row rhs, b the second row rhs
        vs.append(((k * a + bu0 * b).div(det), (bl[0] * a + k * b).div(det)))
    err = tail_bound(vs, range(order - kdeg + 1, order + 1), order)
    tail = I(-err, err)
    if isinstance(s, Jet) or isinstance(e, Jet):
        tail = Jet(tail, tail)
    return [tuple(sum((v[k] for v in vs), tail) for k in (0, 1))]


# ------------------------------------------------------------------- shooting
def nominal_xi(nominal_roots, pair):
    """Nominal xi positions of the four roots (Fractions) for chart planning."""
    first, second = pair
    a, b = nominal_roots[first], nominal_roots[second]
    others = [i for i in range(4) if i not in pair]
    return [F(0), F(1)] + [(nominal_roots[i] - a) * finv(b - a) for i in others]


def chart_plan(xi_roots, start, match, divisor):
    center = F(start)
    direction = 1 if start < match else -1
    plan = []
    while center != match:
        distance = min(abs(center - z) for z in xi_roots if center != z)
        limit = min(distance * F(1, divisor), abs(match - center))
        step = F(1)
        while step > limit:
            step = step * F(1, 2)
        plan.append((center, direction * step))
        center = center + direction * step
    return plan


def shoot(region, nominal_xi_roots, start, s, order, divisor, match=F(1, 2)):
    """Selected horizon solution at xi = start continued to xi = match.

    The step is the planned dyadic step, halved until the tail hypotheses hold."""
    state = None
    mid = value(s)
    kf = region.kfac(int(start))
    lam_num = ((mid.lo + mid.hi) // 2) * ((kf.lo + kf.hi) // 2) // UNIT
    lam = F(max(lam_num >> 90, 1), 1 << 30)
    center = F(start)
    direction = 1 if start < match else -1
    while center != match:
        distance = min(abs(center - z) for z in nominal_xi_roots if center != z)
        step = F(1)
        limit = min(distance * F(1, divisor), abs(match - center))
        while step > limit:
            step = step * F(1, 2)
        while True:
            try:
                if state is None:
                    new = chart_columns(region, center, direction * step, s, order, int(start), lam)[0]
                else:
                    c0, c1 = chart_columns(region, center, direction * step, s, order, None, lam)
                    new = tuple(c0[k] * state[0] + c1[k] * state[1] for k in (0, 1))
                break
            except TailError:
                step = step * F(1, 2)
                check(step > F(1, 1 << 30), "step underflow")
        state = new
        center = center + direction * step
    return (state[0], state[1] * interval(lam))


def wronskian(left, right):
    return left[0] * right[1] - left[1] * right[0]


def exterior_det(model, nominal_roots, s, order, divisor, match=F(1, 2)):
    reg = model.region(0, 1)                      # xi = 0 cosmological, xi = 1 event
    nom = nominal_xi(nominal_roots, (0, 1))
    event = shoot(reg, nom, 1, s, order, divisor, match)
    cosmo = shoot(reg, nom, 0, s, order, divisor, match)
    return wronskian(event, cosmo)


def interior_det(model, nominal_roots, s, order, divisor):
    reg = model.region(1, 2)                      # xi = 0 event, xi = 1 inner
    nom = nominal_xi(nominal_roots, (1, 2))
    event = shoot(reg, nom, 0, s, order, divisor)
    inner = shoot(reg, nom, 1, s, order, divisor)
    return wronskian(event, inner)
# --------------------------------------------------------------------- claims
# Units: r_+ = 1, r_c = 30 (so Lambda is fixed by the three roots), r_- = x0 on three
# charge slices.  Parameter box: |r_- - x0| <= RAD, |r_c - 30| <= RAD.  Frequencies s are
# the purely damped decay rates (e^{-s t}); the grid is s = n / 2^30.
RAD = F(1, 1 << 40)
QEPS = F(1, 1 << 34)
GRID = 1 << 30
Y0, Z0 = F(1), F(30)
SLICES = {"A": F(3, 4), "B": F(13, 16), "C": F(57, 64)}
LABEL = {"S": "scalar", "P": "Phi+", "M": "Phi-"}

MODES = {
    "A": [
        ("S", 2, "n0", 69497725, 32, "<"),
        ("S", 2, "w", 139062233, 32, ">"),
        ("S", 3, "n0", 104246619, 32, "<"),
        ("S", 4, "n0", 138995506, 32, ">"),
        ("P", 2, "n0", 104247066, 32, "<"),
        ("M", 2, "n0", 104329411, 32, "<"),
        ("P", 2, "w", 139041329, 32, ">"),
        ("M", 2, "w", 139259300, 32, ">"),
        ("P", 3, "n0", 138995753, 32, ">"),
        ("M", 3, "n0", 139039719, 32, ">"),
        ("P", 4, "n0", 173744556, 32, ">"),
        ("M", 4, "n0", 173774003, 32, ">"),
    ],
    "B": [
        ("S", 2, "n0", 69423794, 32, "<"),
        ("S", 2, "w", 138918766, 32, ">"),
        ("S", 3, "n0", 104135707, 32, ">"),
        ("S", 4, "n0", 138847618, 32, ">"),
        ("P", 2, "n0", 104135947, 32, ">"),
        ("M", 2, "n0", 104224229, 32, ">"),
        ("P", 2, "w", 138895799, 32, ">"),
        ("M", 2, "w", 139129380, 32, ">"),
        ("P", 3, "n0", 138847750, 32, ">"),
        ("M", 3, "n0", 138894935, 32, ">"),
        ("P", 4, "n0", 173559616, 32, ">"),
        ("M", 4, "n0", 173591232, 32, ">"),
    ],
    "C": [
        ("S", 2, "n0", 69331307, 32, ">"),
        ("S", 2, "w", 138739531, 32, ">"),
        ("S", 3, "n0", 103996965, 32, ">"),
        ("S", 4, "n0", 138662622, 32, ">"),
        ("P", 2, "n0", 103997029, 32, ">"),
        ("M", 2, "n0", 104092862, 32, ">"),
        ("P", 2, "w", 138714152, 32, ">"),
        ("M", 2, "w", 138967561, 32, ">"),
        ("P", 3, "n0", 138662658, 32, ">"),
        ("M", 3, "n0", 138713925, 32, ">"),
        ("P", 4, "n0", 173328304, 32, ">"),
        ("M", 4, "n0", 173362667, 32, ">"),
    ],
}


def isqrt_int(n):
    """Floor of the square root of a non-negative integer (Newton, exact)."""
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def exact_q(x0, ell, kind):
    """Root q of q^2 - 6 M q - 4 mu2 Q^2 = 0 at the box centre, rounded to 2^-60.
    'P' = smaller root 3M - sqrt(...) (EM-like branch), 'M' = larger root (gravity-like)."""
    x, y, z = x0, Y0, Z0
    total, pairs, triple = x + y + z, x * y + y * z + x * z, x * y * z
    h = finv(total * total - pairs)
    mass = h * (total * pairs - triple) * F(1, 2)
    charge2 = h * triple * total
    disc = 9 * mass * mass + 4 * (ell - 1) * (ell + 2) * charge2
    scale = 1 << 60
    scaled2 = disc * scale * scale
    root = F(isqrt_int(scaled2.numerator // scaled2.denominator), scale)
    q = 3 * mass - root if kind == "P" else 3 * mass + root
    return F((q * scale).numerator // (q * scale).denominator, scale)


def build(x0, kind, ell, rad=None, qeps=None):
    rad = RAD if rad is None else rad
    qeps = QEPS if qeps is None else qeps
    x, y, z = box(x0 - rad, x0 + rad), ONE, box(Z0 - rad, Z0 + rad)
    s0 = x0 + Y0 + Z0
    if kind == "S":
        return Model("S", x, y, z, ell), [Z0, Y0, x0, -s0]
    qc = exact_q(x0, ell, kind)
    model = Model("Z", x, y, z, ell, (qc - qeps, qc + qeps))
    return model, [finv(Z0), finv(Y0), finv(x0), -finv(s0)]


def evidence(x0, kind, ell, centre, half, order, divisor, rad=None, qeps=None, match=F(1, 2)):
    model, nominal = build(x0, kind, ell, rad, qeps)
    lo, hi = F(centre - half, GRID), F(centre + half, GRID)
    d_lo = exterior_det(model, nominal, box(lo, lo), order, divisor, match)
    d_hi = exterior_det(model, nominal, box(hi, hi), order, divisor, match)
    jet = exterior_det(model, nominal, Jet(box(lo, hi), SCALE), order, divisor, match)
    inner = interior_det(model, nominal, box(lo, hi), order, divisor)
    beta = box(lo, hi) * model.kappa[2].inv()
    return {"lo": d_lo, "hi": d_hi, "slope": jet.tangent * interval(F(1 << 16)),
            "inner": inner, "beta": beta, "model": model, "nominal": nominal,
            "brk": (lo, hi)}


def overlaps(a, b):
    return a.lo <= b.hi and b.lo <= a.hi


def below(a, b):
    """Enclosure a lies strictly below enclosure b."""
    return a.hi < b.lo


def sign_change(d_lo, d_hi, direction):
    """direction +1: increasing through zero, -1: decreasing."""
    if direction > 0:
        return d_lo.hi < 0 < d_hi.lo
    return d_lo.lo > 0 > d_hi.hi


def slope_dir(ev):
    return 1 if ev["slope"].lo > 0 else -1


def certified(ev, label):
    check(ev["slope"].lo * ev["slope"].hi > 0, label + ": derivative sign")
    check(sign_change(ev["lo"], ev["hi"], slope_dir(ev)), label + ": frequency bracket signs")
    check(ev["inner"].lo * ev["inner"].hi > 0, label + ": interior Wronskian nonzero")


def match_consistency(ev, order, divisor, points):
    """Same determinant at two different matching points: enclosures must overlap."""
    model, nominal = ev["model"], ev["nominal"]
    s = box(ev["brk"][0], ev["brk"][0])
    values = [exterior_det(model, nominal, s, order, divisor, p) for p in points]
    return values[0], values[1]


def key_of(mode):
    return "%s%d%s" % (mode[0], mode[1], mode[2])


def gather(order, divisor, rad, qeps, match, points):
    evs = {}
    for name in sorted(SLICES):
        x0 = SLICES[name]
        for mode in MODES[name]:
            kind, ell, tag, centre, half, side = mode
            label = "slice %s %s l=%d [%s]" % (name, LABEL[kind], ell, tag)
            ev = evidence(x0, kind, ell, centre, half, order, divisor, rad, qeps, match)
            certified(ev, label)
            a, b = match_consistency(ev, order, divisor, points)
            check(overlaps(a, b), label + ": matching-point consistency")
            if side == "<":
                check(ev["beta"].hi < UNIT // 2, label + ": beta below 1/2")
            else:
                check(ev["beta"].lo > UNIT // 2, label + ": beta above 1/2")
            evs[(name, key_of(mode))] = ev
            print("%s  D(lo),D(hi) signs ok  dD/ds in %s  J in %s  beta in %s %s 1/2" % (
                label.ljust(26), ev["slope"].display(1), ev["inner"].display(10 ** 12),
                ev["beta"].display(10 ** 6), side))
    return evs


def hierarchy(evs):
    """Fundamental hierarchy beta_S < beta_Phi+ < beta_Phi- (same l, every slice) and
    overtone-window inversion beta_Phi+ < beta_S < beta_Phi- (l = 2)."""
    out = {}
    for name in sorted(SLICES):
        for ell in (2, 3, 4):
            s, p, m = (evs[(name, "%s%dn0" % (k, ell))]["beta"] for k in "SPM")
            check(below(s, p), "slice %s l=%d: scalar below Phi+" % (name, ell))
            check(below(p, m), "slice %s l=%d: Phi+ below Phi-" % (name, ell))
            out[(name, ell, "n0")] = (s, p, m)
        s, p, m = (evs[(name, "%s2w" % k)]["beta"] for k in "SPM")
        check(below(p, s), "slice %s: overtone window, Phi+ below scalar" % name)
        check(below(s, m), "slice %s: overtone window, scalar below Phi-" % name)
        out[(name, 2, "w")] = (s, p, m)
    # de Sitter ladder coincidence: beta_S(l+1) and beta_Phi+(l) agree to within 1e-5
    for name in sorted(SLICES):
        for ell in (2, 3):
            a = evs[(name, "S%dn0" % (ell + 1))]["beta"]
            b = evs[(name, "P%dn0" % ell)]["beta"]
            check(max(a.hi, b.hi) - min(a.lo, b.lo) < UNIT // 100000,
                  "slice %s: ladder beta_S(%d) ~ beta_Phi+(%d)" % (name, ell + 1, ell))
    # beta increases with the charge slice A < B < C for every mode present on all slices
    for mode in MODES["A"]:
        key = key_of(mode)
        a, b, c = (evs[(n, key)]["beta"] for n in "ABC")
        check(below(a, b) and below(b, c), "slice monotonicity of beta for " + key)
    # SCC window: slice B has scalar l=2 below 1/2 and both Phi above 1/2
    s, p, m = out[("B", 2, "n0")]
    check(s.hi < UNIT // 2 < p.lo, "window slice B: scalar below 1/2 below Phi+")
    # slice A: l = 2 fundamentals all below 1/2, slice C: all above 1/2
    check(all(v.hi < UNIT // 2 for v in out[("A", 2, "n0")]), "slice A l=2 all below 1/2")
    check(all(v.lo > UNIT // 2 for v in out[("C", 2, "n0")]), "slice C l=2 all above 1/2")
    return out


def verify(order, divisor, rad, qeps, match, points, mutate):
    evs = gather(order, divisor, rad, qeps, match, points)
    out = hierarchy(evs)
    for name in sorted(SLICES):
        for ell in (2, 3, 4):
            s, p, m = out[(name, ell, "n0")]
            print("slice %s l=%d  beta_S %s  <  beta_Phi+ %s  <  beta_Phi- %s" % (
                name, ell, s.display(10 ** 6), p.display(10 ** 6), m.display(10 ** 6)))
        s, p, m = out[(name, 2, "w")]
        print("slice %s l=2 window  beta_Phi+ %s  <  beta_S %s  <  beta_Phi- %s" % (
            name, p.display(10 ** 6), s.display(10 ** 6), m.display(10 ** 6)))
    if not mutate:
        print("PASS RNdS Phi+- l=2,3,4: %d certified simple purely damped modes on 3 charge slices; "
              "beta_S < beta_Phi+ < beta_Phi- at every l; window slice B has beta_S(l=2) < 1/2 < beta_Phi+(l=2)"
              % len(evs))
        return 0
    return negative_controls(evs, out, order, divisor, rad, qeps, match)


def mode_of(name, key):
    for mode in MODES[name]:
        if key_of(mode) == key:
            return mode
    raise KeyError(key)


def negative_controls(evs, out, order, divisor, rad, qeps, match):
    controls = []
    half_u = UNIT // 2

    def swapped(ev, direction=None):
        d = slope_dir(ev) if direction is None else direction
        return lambda: sign_change(ev["hi"], ev["lo"], d)

    b_s = evs[("B", "S2n0")]
    controls.append(("scalar bracket signs swapped", swapped(b_s)))
    controls.append(("window slice B: scalar beta claimed above 1/2", lambda: b_s["beta"].lo > half_u))
    c_s, c_p, c_m = out[("C", 2, "n0")]
    controls.append(("order reversed: Phi+ below scalar", lambda: below(c_p, c_s)))
    controls.append(("Phi+ and Phi- claimed to share one beta bracket", lambda: overlaps(c_p, c_m)))
    c_mev = evs[("C", "M2n0")]
    controls.append(("derivative sign reversed for Phi-",
                     lambda: sign_change(c_mev["lo"], c_mev["hi"], -slope_dir(c_mev))))
    ws, wp, wm = out[("B", 2, "w")]
    controls.append(("overtone window: scalar claimed below Phi+", lambda: below(ws, wp)))
    controls.append(("slice order reversed: beta_C below beta_A for scalar l=2",
                     lambda: below(evs[("C", "S2n0")]["beta"], evs[("A", "S2n0")]["beta"])))
    controls.append(("slice B Phi+ l=2 claimed below 1/2", lambda: evs[("B", "P2n0")]["beta"].hi < half_u))
    controls.append(("interior Wronskian claimed to vanish",
                     lambda: evs[("C", "S2n0")]["inner"].lo <= 0 <= evs[("C", "S2n0")]["inner"].hi))
    controls.append(("cross-l overreach: scalar l=3 claimed below Phi+ l=2 on slice C",
                     lambda: below(evs[("C", "S3n0")]["beta"], evs[("C", "P2n0")]["beta"])))
    controls.append(("ladder tolerance claimed 10x tighter than certified",
                     lambda: max(evs[("C", "S3n0")]["beta"].hi, evs[("C", "P2n0")]["beta"].hi)
                     - min(evs[("C", "S3n0")]["beta"].lo, evs[("C", "P2n0")]["beta"].lo) < UNIT // 10000000))

    def refit(name, kind, ell, centre, half, bracket_slice=None):
        """Evaluate a corrupted configuration; a failed certificate counts as rejection."""
        def run():
            try:
                x0 = SLICES[bracket_slice or name]
                ev = evidence(x0, kind, ell, centre, half, order, divisor, rad, qeps, match)
                return sign_change(ev["lo"], ev["hi"], slope_dir(ev)) and \
                    ev["slope"].lo * ev["slope"].hi > 0
            except ArithmeticError:
                return False
        return run

    s_mode = mode_of("B", "S2n0")
    controls.append(("scalar bracket shifted off the root",
                     refit("B", "S", 2, s_mode[3] + 3 * s_mode[4], s_mode[4])))
    p_mode = mode_of("C", "P2n0")
    controls.append(("Phi+ bracket evaluated with the Phi- root q",
                     refit("C", "M", 2, p_mode[3], p_mode[4])))
    controls.append(("scalar l=2 bracket evaluated at l=3",
                     refit("B", "S", 3, s_mode[3], s_mode[4])))
    controls.append(("slice C Phi+ bracket evaluated on slice B geometry",
                     refit("C", "P", 2, p_mode[3], p_mode[4], "B")))
    snippets = [("float literal", "x = 0.5"), ("true division", "y = a / b"),
                ("float call", "z = float(3)"), ("sqrt call", "import math\nw = math.sqrt(2)"),
                ("complex literal", "c = 1j"), ("augmented division", "t = 3\nt /= 2"),
                ("negative power", "u = 2 ** -1"), ("numpy import", "import numpy"),
                ("decimal import", "from decimal import Decimal"), ("exponent literal", "v = 1e3"),
                ("float attribute", "k = x.sqrt(3)")]
    for name, code in snippets:
        controls.append(("AST gate on " + name, lambda code=code: not zero_float_gate(code, "probe")))
    rejected = 0
    for name, accepted in controls:
        if accepted():
            print("NEGATIVE CONTROL ACCEPTED:", name)
            return 2
        rejected += 1
        print("REJECTED", name)
    print("FAIL (expected): all %d corrupted claims rejected" % rejected)
    return 1


def main(argv):
    mutate = "--mutate" in argv
    alt = "--alt" in argv
    if alt:
        order, divisor = 22, 14
        rad, qeps = F(1, 1 << 44), F(1, 1 << 38)
        match, points = F(5, 8), (F(3, 8), F(7, 8))
    else:
        order, divisor = 18, 12
        rad, qeps = RAD, QEPS
        match, points = F(1, 2), (F(1, 2), F(3, 4))
    print("series order %d, chart divisor %d, box radius 2^-%d, matching point %s" % (
        order, divisor, rad.denominator.bit_length() - 1, match))
    try:
        return verify(order, divisor, rad, qeps, match, points, mutate)
    except ArithmeticError as exc:
        print("FAIL", exc, file=sys.stderr)
        return 2 if mutate else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
