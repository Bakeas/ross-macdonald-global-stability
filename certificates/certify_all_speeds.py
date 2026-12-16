"""Rigorous check (COMPUTER-ASSISTED) of the certificates of Appendix A: one Lyapunov function for all mosquito speeds.

Usage:  python certify_all_speeds.py [certified_hosts.json] [output.txt]

Scaled model (time 1/mu, hosts N = Lh/mu, mosquitoes M = Lv/mu_v), with m = mu_v/mu > 0 ARBITRARY:
    S' = 1 - B Z S - S + r2 R,  I' = B Z S - a I,  R' = r1 I - g R,  X' = m (1 - X - b X I),  Z' = m (b X I - Z),
    a = 1 + d + r1,  g = 1 + r2,  host vector h = (d, r1, r2, B, b), all exact rational numbers.
On X = 1 - Z the function
    V = q(uW, uY, uz) + vI Phi(I/I*) + vS Phi(S/S*) + vN Phi(N/N*) + (vM/m) [X* Phi(X/X*) + Z* Phi(Z/Z*)],
    Phi(x) = x - 1 - ln x,  N = S + I + R,  uW = N/N* - 1,  uY = R/R* - 1,  uz = I/I* - 1,
has a derivative D that does NOT contain m, because
    (vM/m) (X*/X - Z*/Z) Z' = vM (b X I - Z)(Z - Z*)/(X Z).
For every record of the data file the program proves
  (C1) D < 0 on the region K of the note (which does not contain m either) for I, Z > 0, except at E*;
  (C2) the Hessian of the host part of V at E* is positive definite;      (C3) vI, vS, vM > 0 and vN >= 0.

How (C1) is proved.  With rho = Z/I and xi = I/Z, the two functions
    P1(S, I, R, rho) = S rho X N D  (0 <= rho <= c),      P2(S, Z, R, xi) = S xi X N D  (0 <= xi <= 1/c)
are polynomials with rational coefficients, computed exactly (class Pol below, Fractions only).
  * Near E* (in the chart that contains it): in coordinates x = E* + T z, T rational, each entry of the Hessian of P on
    |z|_inf <= r is enclosed by its value at 0 plus the sum of |coefficient| r^degree (exact).  If the Hessian is
    strictly diagonally dominant with negative diagonal, P is strictly concave on this convex set; P and grad P vanish
    at E* (checked exactly), so P < 0 there except at E*.
  * Elsewhere: subdivision in Bernstein form.  On a box, P is at most its largest Bernstein coefficient.  The
    coefficients of the root boxes are computed exactly and rounded up; every subdivision step only uses averages
    (x + y)/2, each rounded up with np.nextafter, so each stored number is an upper bound of the exact coefficient.
    The boxes are dyadic parts of the root box, so there is no error in their position.
A box is dropped only if it lies outside K (outward rounding), or inside the set treated near E* (outward rounding), or
if its largest coefficient is < 0.  The program needs only Python and NumPy.
"""
import json
import sys
import time
from fractions import Fraction as Fr
from math import comb, isqrt

import numpy as np

INF = np.inf
NAMES = ["W*W", "W*Y", "W*z", "Y*Y", "Y*z", "z*z", "VolI", "VolS", "VolN", "VolM"]


# ------------------------------------------------------------------ exact polynomials in four variables
class Pol(dict):
    """{exponent 4-tuple: Fraction}"""

    @staticmethod
    def const(c):
        return Pol({(0, 0, 0, 0): Fr(c)})

    @staticmethod
    def var(i):
        return Pol({tuple(int(j == i) for j in range(4)): Fr(1)})

    def __add__(self, o):
        o = o if isinstance(o, Pol) else Pol.const(o)
        r = dict(self)
        for k, v in o.items():
            r[k] = r.get(k, Fr(0)) + v
        return Pol({k: v for k, v in r.items() if v != 0})

    __radd__ = __add__

    def __neg__(self):
        return Pol({k: -v for k, v in self.items()})

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Pol) else Pol.const(o)))

    def __mul__(self, o):
        if not isinstance(o, Pol):
            return Pol({k: v * Fr(o) for k, v in self.items() if o != 0})
        r = {}
        for a, x in self.items():
            for b, y in o.items():
                k = (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])
                r[k] = r.get(k, Fr(0)) + x * y
        return Pol({k: v for k, v in r.items() if v != 0})

    __rmul__ = __mul__

    def diff(self, i):
        r = {}
        for a, x in self.items():
            if a[i]:
                b = list(a)
                b[i] -= 1
                r[tuple(b)] = x * a[i]
        return Pol(r)

    def subs(self, new):
        """Replace variable i by the polynomial new[i]."""
        pw = [[Pol.const(1)] for _ in range(4)]
        for i in range(4):
            for _ in range(max(a[i] for a in self)):
                pw[i].append(pw[i][-1] * new[i])
        out = Pol()
        for a, c in self.items():
            t = Pol.const(c)
            for i in range(4):
                if a[i]:
                    t = t * pw[i][a[i]]
            out = out + t
        return out

    def at(self, x):
        return sum((c * x[0] ** a[0] * x[1] ** a[1] * x[2] ** a[2] * x[3] ** a[3] for a, c in self.items()), Fr(0))


# ------------------------------------------------------------------ equilibrium, region, polynomials
def equilibrium(h):
    """(S*, I*, R*, Z*), exact; the equilibrium equations are checked exactly."""
    d, r1, r2, B, b = h
    a, g = 1 + d + r1, 1 + r2
    K = B * b
    assert K > a, "R0^2 <= 1: no endemic equilibrium"
    I = (K - a) / (a * b + K * (1 + d + r1 / g))
    Z = b * I / (1 + b * I)
    S = a * I / (B * Z)
    R = r1 * I / g
    assert 1 - B * Z * S - S + r2 * R == 0 and B * Z * S == a * I and r1 * I == g * R and b * (1 - Z) * I == Z
    return S, I, R, Z


DIG = 10 ** 60


def rup(x):
    """Rational upper bound of x with 60 decimals."""
    return Fr(-((-x.numerator * DIG) // x.denominator), DIG)


def rdn(x):
    return Fr((x.numerator * DIG) // x.denominator, DIG)


def region(h, w=Fr(1, 10 ** 8)):
    """The bounds of K (Lemma A.2 of the note), outward, with the relative enlargement w."""
    d, r1, r2, B, b = h
    a, g = 1 + d + r1, 1 + r2
    Z = Fr(1)
    for _ in range(400):                       # rounded up, so upper bounds of the exact iterates
        I = rup(B * Z / (B * Z + a))
        Z = rup(b * I / (b * I + 1))
    return dict(Imax=I * (1 + w), Zmax=Z * (1 + w), Smin=rdn(1 / (1 + B * Z)) * (1 - w),
                Nmin=max(rdn(1 / (1 + d)), 1 - d * I) * (1 - w), Nmax=1 + w,
                Rmax=min(rup(r1 * I / g) * (1 + w), 1 + w))


def polynomials(h, c):
    """P1 in (S, I, R, rho) and P2 in (S, Z, R, xi), exact."""
    d, r1, r2, B, b = h
    a, g = 1 + d + r1, 1 + r2
    Ss, Is, Rs, Zs = equilibrium(h)
    Ns = Ss + Is + Rs
    one = Pol.const(1)
    out = []
    for chart in (1, 2):
        S, R, t = Pol.var(0), Pol.var(2), Pol.var(3)          # t = rho (chart 1) or xi (chart 2)
        if chart == 1:
            I = Pol.var(1)
            Z = t * I
        else:
            Z = Pol.var(1)
            I = t * Z
        X, N = one - Z, S + I + R
        FS = one - B * Z * S - S + r2 * R
        FI = B * Z * S - a * I
        FR = r1 * I - g * R
        FN = FS + FI + FR
        uW, uY, uz = (N - Ns) * (1 / Ns), (R - Rs) * (1 / Rs), (I - Is) * (1 / Is)
        dW, dY, dz = FN * (1 / Ns), FR * (1 / Rs), FI * (1 / Is)
        dq = c[0] * 2 * (uW * dW) + c[1] * (uW * dY + uY * dW) + c[2] * (uW * dz + uz * dW) \
            + c[3] * 2 * (uY * dY) + c[4] * (uY * dz + uz * dY) + c[5] * 2 * (uz * dz)
        tI = (B * S * t - a) * t if chart == 1 else B * S - a * t                 # t I'/I
        tM = b * X - t if chart == 1 else (b * X * t - one) * t                    # t (b X I - Z)/Z
        P = S * t * X * N * dq
        P = P + (c[6] / Is) * (S * X * N * (I - Is) * tI)                         # vI (1/I* - 1/I) I'
        P = P + (c[7] / Ss) * (t * X * N * (S - Ss) * FS)                         # vS (1/S* - 1/S) S'
        P = P + (c[8] / Ns) * (S * t * X * (N - Ns) * FN)                         # vN (1/N* - 1/N) N'
        P = P + c[9] * (S * N * tM * (Z - Zs))                                    # vM (b X I - Z)(Z - Z*)/(X Z)
        out.append(P)
    return out, (Ss, Is, Rs, Zs)


def host_hessian_pd(c, E):
    """(C2): leading principal minors of the 3 x 3 Hessian in (S, I, R), exact (Sylvester)."""
    Ss, Is, Rs, _ = E
    Ns = Ss + Is + Rs
    J = [[1 / Ns] * 3, [Fr(0), Fr(0), 1 / Rs], [Fr(0), 1 / Is, Fr(0)]]
    Q = [[2 * c[0], c[1], c[2]], [c[1], 2 * c[3], c[4]], [c[2], c[4], 2 * c[5]]]
    H = [[sum(J[k][i] * Q[k][l] * J[l][j] for k in range(3) for l in range(3)) + c[8] / Ns ** 2 for j in range(3)]
         for i in range(3)]
    H[0][0] += c[7] / Ss ** 2
    H[1][1] += c[6] / Is ** 2
    m2 = H[0][0] * H[1][1] - H[0][1] * H[1][0]
    m3 = (H[0][0] * (H[1][1] * H[2][2] - H[1][2] * H[2][1]) - H[0][1] * (H[1][0] * H[2][2] - H[1][2] * H[2][0])
          + H[0][2] * (H[1][0] * H[2][1] - H[1][1] * H[2][0]))
    return H[0][0] > 0 and m2 > 0 and m3 > 0


# ------------------------------------------------------------------ near E* (exact)
def inverse(A):
    n = len(A)
    M = [list(r) + [Fr(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        f = M[c][c]
        M[c] = [x / f for x in M[c]]
        for r in range(n):
            if r != c:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [r[n:] for r in M]


def near_equilibrium(P, E):
    """(T^-1, r) such that P < 0 on 0 < |T^-1 (x - E)|_inf <= r, or None."""
    assert P.at(E) == 0 and all(P.diff(i).at(E) == 0 for i in range(4)), "P or grad P does not vanish at E*"
    H = np.array([[float(P.diff(i).diff(j).at(E)) for j in range(4)] for i in range(4)])
    if not np.all(np.diag(H) < 0):
        return None
    D = np.sqrt(-np.diag(H))
    w, U = np.linalg.eigh(-H / D[:, None] / D[None, :])          # floating point; only used to choose T
    if w.min() <= 0:
        return None
    T = [[Fr(float(np.float32(U[i, j] / D[i] / np.sqrt(w[j])))) for j in range(4)] for i in range(4)]   # short fractions
    Pz = P.subs([sum((T[i][j] * Pol.var(j) for j in range(4)), Pol.const(E[i])) for i in range(4)])
    Hz = [[Pz.diff(i).diff(j) for j in range(4)] for i in range(4)]
    zero = (0, 0, 0, 0)

    def dominant(r):
        for i in range(4):
            s = Hz[i][i].get(zero, Fr(0)) + sum(abs(c) * r ** sum(a) for a, c in Hz[i][i].items() if a != zero)
            s += sum(abs(c) * r ** sum(a) for j in range(4) if j != i for a, c in Hz[i][j].items())
            if s >= 0:
                return False
        return True
    r = Fr(1)
    while not dominant(r):
        r /= 2
        if r < Fr(1, 2 ** 80):
            return None
    for _ in range(6):
        if dominant(r * Fr(9, 8)):
            r *= Fr(9, 8)
    return inverse(T), r


# ------------------------------------------------------------------ Bernstein subdivision
def fup(q):
    """Smallest convenient float >= q."""
    f = float(q)
    return f if Fr(f) >= q else float(np.nextafter(f, INF))


def fdn(q):
    return -fup(-q)


def up(x):
    return np.nextafter(x, INF)


def dn(x):
    return np.nextafter(x, -INF)


def bernstein(P, lo, hi):
    """Exact Bernstein coefficients of P on [lo, hi], rounded up."""
    Q = P.subs([Pol.const(lo[i]) + (hi[i] - lo[i]) * Pol.var(i) for i in range(4)])
    deg = [max(a[i] for a in P) for i in range(4)]
    A = np.full([n + 1 for n in deg], Fr(0), dtype=object)
    for a, c in Q.items():
        A[a] = c
    for ax, n in enumerate(deg):
        M = np.array([[Fr(comb(j, i), comb(n, i)) if i <= j else Fr(0) for i in range(n + 1)] for j in range(n + 1)],
                     dtype=object)
        A = np.moveaxis(np.tensordot(M, A, axes=(1, ax)), 0, ax)
    return np.vectorize(fup, otypes=[float])(A)


def split(C, ax):
    """de Casteljau at 1/2 along axis ax (axis 0 numbers the boxes); every average is rounded up."""
    C = np.moveaxis(C, ax, 0).copy()
    n = C.shape[0] - 1
    L = np.empty_like(C)
    L[0] = C[0]
    for k in range(1, n + 1):
        C[:n - k + 1] = up(0.5 * (C[:n - k + 1] + C[1:n - k + 2]))
        L[k] = C[0]
    return np.moveaxis(L, 0, ax), np.moveaxis(C, 0, ax)


def droppable(rg, chart, near, E):
    """Returns a function (lo, hi) -> mask of the boxes that lie outside K or inside the set treated near E*."""
    fN, fn, fZ, fI = fup(rg["Nmax"]), fdn(rg["Nmin"]), fup(rg["Zmax"]), fup(rg["Imax"])
    if near is not None:
        Minv, r = near
        Mu = np.array([[fup(x) for x in row] for row in Minv])
        Md = np.array([[fdn(x) for x in row] for row in Minv])
        Eu, Ed, fr = np.array([fup(x) for x in E]), np.array([fdn(x) for x in E]), fdn(r)

    def test(lo, hi):
        if chart == 1:                                         # (S, I, R, rho), Z = rho I
            Il, Ih, Zl = lo[:, 1], hi[:, 1], dn(lo[:, 1] * lo[:, 3])
        else:                                                  # (S, Z, R, xi), I = xi Z
            Il, Ih, Zl = dn(lo[:, 1] * lo[:, 3]), up(hi[:, 1] * hi[:, 3]), lo[:, 1]
        out = (dn(dn(lo[:, 0] + Il) + lo[:, 2]) > fN) | (up(up(hi[:, 0] + Ih) + hi[:, 2]) < fn) | (Zl > fZ) | (Il > fI)
        if near is None:
            return out
        a, b = dn(lo - Eu), up(hi - Ed)                        # encloses x - E*
        ins = np.ones(len(lo), bool)
        for i in range(4):
            su, sd = np.zeros(len(lo)), np.zeros(len(lo))
            for j in range(4):
                p = np.stack([Mu[i, j] * a[:, j], Mu[i, j] * b[:, j], Md[i, j] * a[:, j], Md[i, j] * b[:, j]])
                su, sd = up(su + up(p.max(0))), dn(sd + dn(p.min(0)))
            ins &= (su <= fr) & (sd >= -fr)
        return out | ins
    return test


def negative_on(P, lo, hi, drop, limit, batch=4000):
    """Proves P < 0 on the root box [lo, hi] minus the droppable part.  Returns (proved, number of boxes, centres of some
    boxes that are left; the last item is None after a proof and is used only by find_coefficients.py)."""
    wid = [hi[i] - lo[i] for i in range(4)]
    Ld, Lu = np.array([fdn(x) for x in lo]), np.array([fup(x) for x in lo])
    Wd, Wu = np.array([fdn(x) for x in wid]), np.array([fup(x) for x in wid])
    stack = [(bernstein(P, lo, hi)[None], np.zeros((1, 4)), np.ones((1, 4)))]
    total = 0

    def left():
        return np.concatenate([Ld + (t_ + h_ / 2) * Wd for _, t_, h_ in [(C, t, h)] + stack[-200:]])
    while stack:
        C, t, h = stack.pop()
        if len(C) > batch:
            stack.append((C[batch:], t[batch:], h[batch:]))
            C, t, h = C[:batch], t[:batch], h[:batch]
        total += len(C)
        if total > limit:
            return False, total, left()
        bl = np.maximum(dn(Ld + dn(t * Wd)), 0)                 # t, t + h are exact dyadic numbers
        bh = up(Lu + up((t + h) * Wu))
        rest = ~(C.reshape(len(C), -1).max(1) < 0) & ~drop(bl, bh)
        C, t, h = C[rest], t[rest], h[rest]
        if not len(C):
            continue
        if h.max(1).min() < 2.0 ** -40:
            return False, total, left()
        # split the direction in which the coefficients vary most (a heuristic choice, irrelevant for the proof)
        var = np.stack([np.abs(np.diff(C, axis=ax)).sum(axis=ax).reshape(len(C), -1).max(1) for ax in range(1, 5)])
        dim = np.where(h.T > 2.0 ** -45, var, -1).argmax(0)
        for k in range(4):
            s = dim == k
            if s.any():
                A, B = split(C[s], k + 1)
                h2 = h[s].copy()
                h2[:, k] /= 2
                t2 = t[s].copy()
                t2[:, k] += h2[:, k]
                stack += [(A, t[s], h2), (B, t2, h2)]
    return True, total, None


def certify(h, c, limit=2_000_000):
    """h: five Fractions, c: ten Fractions.  Returns a dict; 'ok' is True only if (C1), (C2) and (C3) are proved."""
    res = dict(ok=False, C1=False, C2=False, C3=False, boxes=0, r=None, left=None)
    res["C3"] = all(x > 0 for x in (c[6], c[7], c[9])) and c[8] >= 0
    (P1, P2), E = polynomials(h, c)
    res["C2"] = host_hessian_pd(c, E)
    rg = region(h)
    Ss, Is, Rs, Zs = E
    assert rg["Smin"] < Ss < 1 and Is < rg["Imax"] and Rs < rg["Rmax"] and Zs < rg["Zmax"] < 1
    cut = Fr(float(rg["Zmax"] / rg["Imax"]))                    # chart 1: rho <= cut,  chart 2: xi <= 1/cut
    rs = Zs / Is
    home = 1 if rs < cut else 2
    Ex = [Ss, Is, Rs, rs] if home == 1 else [Ss, Zs, Rs, 1 / rs]
    near = near_equilibrium(P1 if home == 1 else P2, Ex)
    if near is None:
        return res
    res["r"] = near[1]
    for chart, P, top, e, second in ((1, P1, cut, rs, rg["Imax"]), (2, P2, 1 / cut, 1 / rs, rg["Zmax"])):
        cuts, x = [Fr(0)], Fr(float(min(top / 2, e))) / 8
        while x < top * Fr(3, 4):
            cuts.append(x)
            x *= 8
        cuts.append(top)
        drop = droppable(rg, chart, near if chart == home else None, Ex)
        for q in range(len(cuts) - 1):
            ok, n, left = negative_on(P, [rg["Smin"], Fr(0), Fr(0), cuts[q]], [rg["Nmax"], second, rg["Rmax"], cuts[q + 1]],
                                drop, limit)
            res["boxes"] += n
            if not ok:
                if chart == 2:                                 # back to (S, I, R, rho)
                    xi = np.maximum(left[:, 3], 1e-12)
                    left = np.stack([left[:, 0], left[:, 1] * xi, left[:, 2], 1 / xi], 1)
                res["left"] = left
                return res
    res["C1"] = True
    res["ok"] = res["C1"] and res["C2"] and res["C3"]
    return res


def load(path):
    return [(r["name"], [Fr(x) for x in r["host"]], [Fr(float.fromhex(x)) for x in r["coef_hex"]])
            for r in json.load(open(path))["records"]]


def main(path="certified_hosts.json", out=None):
    lines, good = [], 0
    recs = load(path)
    for name, h, c in recs:
        t0 = time.time()
        r = certify(h, c)
        good += r["ok"]
        s = "%-22s (C1) %s  (C2) %s  (C3) %s  boxes %d  r %.3g  => %s" % (
            name, r["C1"], r["C2"], r["C3"], r["boxes"], float(r["r"] or 0), "PROVED" if r["ok"] else "NOT PROVED")
        print(s + "   [%.1f s]" % (time.time() - t0), flush=True)
        lines.append(s)
    lines.append("proved: %d of %d" % (good, len(recs)))
    print(lines[-1])
    if out:
        with open(out, "w", newline="\n") as f:
            f.write("\n".join(lines) + "\n")
    return good == len(recs)


if __name__ == "__main__":
    sys.exit(0 if main(*sys.argv[1:3]) else 1)
