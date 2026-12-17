"""Rigorous check (COMPUTER-ASSISTED) of Proposition B.6 of the note (Appendix B): F > 0 for one explicit Lyapunov
function on a whole region of parameters.

Usage:  python certify_region.py N [workers] [output.json]       case N (recovered at or below equilibrium, r <= 1)
        python certify_region.py P [workers] [output.json]       case P (r >= 1)
        python certify_region.py selftest                        tests and positive controls

Notation (t, a, G, gam, sigma eps, D of this file are nu, lambda, Gamma, gamma, omega, Delta of the note).  Parameters
enter only through
    t = N/S* - 1,   a in [0, A_MAX],   h in [H_MIN, 1],
    U = a t,  G = (1-a) t  (Gamma),  gam = h (1-a) t,  zeta = 1/sigma = (1-h)(1-a) t,
and, for r2/mu <= RHO2,  1/theta >= 1 + 1/(h(1-a) RHO2 - a),  sigma eps >= 1/(t (1 - a + h(1-a) RHO2)).
The last condition on the parameters is  k <= D_BAR (1-h)  with k = a/(1-a).
State: s = S/S*, u, Y = r - 1, and e = u - (s-1).  With Q = (s-1)^2/s, f(s) = 1 - (sqrt s/(1+sqrt s))^2,
alpha(u) = min(u, 2(sqrt(1+u)-1)/(1-u/U)) for 0 < u < U and alpha(u) = u otherwise, D = u - alpha, psi = u alpha/U,
and W >= 0 as in the note, the program proves, on the region of the note and except at E*, F > 0, where
  case N (Y = -y, 0 <= y <= 1), c = CDIP if zeta > ZETA0 and c = 0 if zeta <= ZETA0:
    F = Q (f/theta - y) + (sigma eps Q + W)/theta + y D + psi + G y^2 - c y^2 (1-y)(e + G y)
      = (f Q + sigma eps Q + W)/theta + y e + y (s-1)/s + alpha (u/U - y) + G y^2 - c y^2 (1-y)(e + G y),
  case P (z = Y/(1+Y) in [0, 1)):
    (1-z) F >= (1-z) [(f Q + sigma eps Q)/theta + psi] + z (Q - D) + (e + G) z^2.

Method: subdivision of boxes in (t, a, h, s, u, y or z).  Interval arithmetic in IEEE double precision: +, -, *, / and
sqrt are correctly rounded, and after EACH operation the result is moved outward by one unit in the last place
(np.nextafter).  This assumes rounding to nearest, no extended precision and no fused multiply-add, which holds for NumPy
on x86-64.  A box is removed only if one of the following is proved for all of its points:
  1 'empty': it contains no point of the region;
  2 'sign' : case N: f/theta - y >= 0 and G - c(1-y)(e + G y) > 0; case P: D = 0.  Then every term of F is >= 0 and
             F = 0 only at E*;
  3 'value': the lower bound of F (case P: of (1-z)F) is > 0;
  4 'quad' : case P, 0 <= u < U: psi - Y D >= min(u^2/U, u^2 (A0 - Y k2)/(1-u/U)), A0 = 2/(U(sqrt(1+u)+1)),
             k2 = 1/(sqrt(1+u)+1)^2 - 1/U, and the quadratic form c_q Y^2 - Y u^2 k2/(1-u/U) + u^2 A0/(1-u/U),
             c_q = (e+G)/(1+Y), has negative discriminant.  Then F >= 0 with F = 0 only at E*.
The range 0 < t <= T_MIN is proved by hand in the note.  Only Python and NumPy are needed.
"""
import hashlib
import json
import sys
import time
from multiprocessing import Pool

import numpy as np

INF = np.inf
RHO2, D_BAR, A_MAX, H_MIN = 325.0, 29.3, 0.9553, 0.2185
T_MIN, T_MAX = 0.0125, 99.0
CDIP, ZETA0 = 1.5, 10.0
PARTS = (12, 6, 4)                    # jobs: pieces in t (geometric), a, h


# ------------------------------------------------------------------ interval arithmetic
def dn(x):
    return np.nextafter(x, -INF)


def up(x):
    return np.nextafter(x, INF)


class I:
    """Interval [lo, hi] of float arrays; every operation is rounded outward."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = np.asarray(lo, dtype=np.float64)
        self.hi = self.lo if hi is None else np.asarray(hi, dtype=np.float64)

    @staticmethod
    def of(x):
        return x if isinstance(x, I) else I(x)

    def __add__(self, o):
        o = I.of(o)
        return I(dn(self.lo + o.lo), up(self.hi + o.hi))

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, o):
        o = I.of(o)
        return I(dn(self.lo - o.hi), up(self.hi - o.lo))

    def __rsub__(self, o):
        return I.of(o) - self

    def __mul__(self, o):
        o = I.of(o)
        p = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        lo, hi = np.minimum.reduce(p), np.maximum.reduce(p)
        lo, hi = np.where(np.isnan(lo), -INF, lo), np.where(np.isnan(hi), INF, hi)       # 0 * inf proves nothing
        return I(dn(lo), up(hi))

    __rmul__ = __mul__

    def recip(self):
        ok = (self.lo > 0) | (self.hi < 0)
        lo = np.where(ok, dn(1.0 / np.where(ok, self.hi, 1.0)), -INF)
        hi = np.where(ok, up(1.0 / np.where(ok, self.lo, 1.0)), INF)
        return I(lo, hi)

    def __truediv__(self, o):
        return self * I.of(o).recip()

    def __rtruediv__(self, o):
        return I.of(o) * self.recip()

    def sq(self):
        a, b = self.lo, self.hi
        lo = np.where(a >= 0, a * a, np.where(b <= 0, b * b, 0.0))
        return I(np.where(lo > 0, dn(lo), 0.0), up(np.maximum(a * a, b * b)))

    def sqrt(self):
        return I(np.maximum(dn(np.sqrt(np.maximum(self.lo, 0.0))), 0.0), up(np.sqrt(np.maximum(self.hi, 0.0))))


# ------------------------------------------------------------------ one-variable functions at a point, as intervals
def f_at(s):
    rs = I(s).sqrt()
    return 1.0 - (rs / (rs + 1.0)).sq()


def Q_at(s):
    return (I(s) - 1.0).sq() / I(s)


def P_at(u):
    """sqrt(1+u) - 1 = u/(sqrt(1+u)+1), u >= 0."""
    x = I(np.maximum(u, 0.0))
    return x / ((x + 1.0).sqrt() + 1.0)


# ------------------------------------------------------------------ bounds on boxes
def bounds_f(sl, sh):                                      # f is decreasing
    return f_at(sh).lo, f_at(np.maximum(sl, 0.0)).hi


def bounds_Q(sl, sh):                                      # Q decreases on (0,1] and increases on [1,oo)
    lo = np.where((sl <= 1) & (sh >= 1), 0.0, np.where(sh < 1, Q_at(sh).lo, Q_at(np.maximum(sl, 1e-300)).lo))
    hi = np.where(sl > 0, np.maximum(Q_at(np.maximum(sl, 1e-300)).hi, Q_at(sh).hi), INF)
    return np.maximum(lo, 0.0), hi


def alpha_at(u, U, side):
    """Bound of alpha(u; U) at a point (alpha increases with u and decreases with U; alpha <= u)."""
    ins = (u > 0) & (u < U)
    v = 2.0 * P_at(np.where(ins, u, 0.5)) / (1.0 - I(np.where(ins, u, 0.5)) / I(np.where(ins, U, 1.0)))
    return np.where(ins, np.minimum(u, v.lo if side < 0 else v.hi), u)


def bound_D(ul, uh, Uh, alo):
    """Upper bound of D = u - alpha >= 0, and the boxes where D = 0 (u <= 0, or U <= 4, or u >= U - 2 sqrt U).
    D increases with U, so U = U_hi is the worst value; D = (P^2 - u^2/U)/(1 - u/U) where it is not 0."""
    Um = np.maximum(Uh, 4.0)
    zero = (uh <= 0) | (Uh <= 4.0) | (ul >= (I(Um) - 2.0 * I(Um).sqrt()).hi)
    ok = (uh < Uh) & (ul >= 0)
    x, V = np.where(ok, uh, 0.5), I(np.where(ok, Uh, 1.0))
    num, den = P_at(x).sq() - I(np.where(ok, ul, 0.0)).sq() / V, 1.0 - I(x) / V
    b2 = np.where(ok & (den.lo > 0), np.maximum((num / den).hi, 0.0), INF)
    return np.where(zero, 0.0, np.maximum(np.minimum(up(uh - alo), b2), 0.0)), zero


def lower_psi(ul, uh, Uh, alo):
    pos = (I(ul) * I(np.maximum(alo, 0.0)) / I(Uh)).lo
    neg = (I(uh).sq() / I(Uh)).lo
    return np.maximum(np.where(ul >= 0, pos, np.where(uh <= 0, neg, 0.0)), 0.0)


def lower_W(sh, qlo, th):
    """W = sqrt(s)(x-1)^2/x if x = q/(t sqrt s) > 1, else 0; it increases with q and decreases with s and t."""
    rs = I(sh).sqrt()
    x = (I(np.maximum(qlo, 0.0)) / (I(th) * rs)).lo
    ok = x > 1
    X = I(np.where(ok, x, 2.0))
    w = I(np.maximum(rs.lo, 0.0)) * I(np.maximum(((X - 1.0).sq() / X).lo, 0.0))
    return np.where(ok, np.maximum(w.lo, 0.0), 0.0)


def no_parameters(L, H):
    """True if no (t, a, h) of the box satisfies a <= A_MAX, h >= H_MIN and h <= 1 - k/D_BAR."""
    al = np.minimum(L[:, 1], 0.999999)
    hmax = (1.0 - I(al) / (1.0 - I(al)) / D_BAR).hi
    return (L[:, 2] > hmax) | (L[:, 1] > A_MAX) | (H[:, 2] < H_MIN)


def parameters(L, H):
    t, a, h = I(L[:, 0], H[:, 0]), I(L[:, 1], H[:, 1]), I(L[:, 2], H[:, 2])
    b = 1.0 - a
    U, G, gam, zeta = a * t, b * t, h * b * t, (1.0 - h) * b * t
    al, hh, th = I(L[:, 1]), I(H[:, 2]), I(H[:, 0])
    c = hh * (1.0 - al) * RHO2                              # largest value of h(1-a) RHO2, at (a_lo, h_hi)
    ith = (1.0 + 1.0 / I((c - al).hi)).lo
    se = (1.0 / (th * (1.0 - al + c))).lo
    return t, U, G, gam, zeta, ith, se


def shrink(sl, sh, ul, uh, el, eh):
    """Removes parts of the box that contain no point with s = u + 1 - e (two rounds)."""
    el, eh = np.maximum(el, dn(dn(ul - sh) + 1.0)), np.minimum(eh, up(up(uh - sl) + 1.0))
    for _ in range(2):
        sl, sh = np.maximum(sl, dn(dn(ul + 1.0) - eh)), np.minimum(sh, up(up(uh + 1.0) - el))
        ul, uh = np.maximum(ul, dn(dn(sl - 1.0) + el)), np.minimum(uh, up(up(sh - 1.0) + eh))
        el, eh = np.maximum(el, dn(dn(ul - sh) + 1.0)), np.minimum(eh, up(up(uh - sl) + 1.0))
    return sl, sh, ul, uh, el, eh, (el > eh) | (sl > sh) | (ul > uh)


def nan_down(x):
    return np.where(np.isnan(x), -INF, x)


def case_N(L, H):
    t, U, G, gam, zeta, ith, se = parameters(L, H)
    sl, sh, ul, uh, yl, yh = L[:, 3], H[:, 3], L[:, 4], H[:, 4], L[:, 5], H[:, 5]
    empty = (ul > U.hi) | no_parameters(L, H)
    # i/sigma = e + zeta + gam y lies in [0, t], and u <= U
    sl, sh, ul, uh, el, eh, none = shrink(sl, sh, ul, np.minimum(uh, U.hi), (-(zeta + gam * I(yh))).lo,
                                          (t - zeta - gam * I(yl)).hi)
    empty = empty | none | (sl > (1.0 + t).hi)
    flo, _ = bounds_f(sl, sh)
    Qlo, Qhi = bounds_Q(sl, sh)
    alo, ahi = alpha_at(ul, U.hi, -1), alpha_at(uh, U.lo, +1)
    y, e = I(yl, yh), I(el, eh)
    E = e + G * y                                           # (i - r)/sigma
    W = lower_W(sh, dn(el + (zeta + gam * I(yl)).lo), H[:, 0])
    gap = dn(dn(flo * ith) - yh)                            # f/theta - y
    c = np.where(zeta.hi <= ZETA0, 0.0, CDIP)
    weight = I((I(yl).sq() * (1.0 - I(yh))).lo, (I(yh).sq() * (1.0 - I(yl))).hi)          # y^2 (1-y)
    dip = nan_down((-(I(c) * weight * E)).lo)
    dip = np.where(zeta.lo > ZETA0, dip, np.minimum(dip, 0.0))      # some points of the box may have c = 0
    gyy = (G * I(yl).sq()).lo
    # first form
    T1 = nan_down(dn(np.where(gap >= 0, Qlo, Qhi) * gap))
    T2 = dn(dn(dn(se * Qlo) + W) * ith)
    T3 = dn(yl * np.maximum(dn(ul - ahi), 0.0))
    T4 = lower_psi(ul, uh, U.hi, alo)
    F1 = dn(dn(dn(dn(dn(T1 + T2) + T3) + T4) + gyy) + dip)
    # second form
    S1 = dn(dn(dn(dn(flo * Qlo) + dn(se * Qlo)) + W) * ith)
    S2 = (y * e).lo
    S3 = (y * (1.0 - 1.0 / I(np.maximum(sl, 1e-300), sh))).lo
    S4 = (I(alo, np.maximum(ahi, alo)) * (I(ul, uh) / U - y)).lo
    F2 = nan_down(dn(dn(dn(dn(dn(S1 + S2) + S3) + S4) + gyy) + dip))
    value = np.maximum(nan_down(F1), F2)
    last = up(up(c * up(1.0 - yl)) * np.maximum(E.hi, 0.0))
    sign = (gap >= 0) & (G.lo > last)
    return np.where(empty, 1, np.where(sign, 2, np.where(value > 0, 3, 0))), value


def case_P(L, H):
    t, U, G, gam, zeta, ith, se = parameters(L, H)
    sl, sh, ul, uh, zl, zh = L[:, 3], H[:, 3], L[:, 4], H[:, 4], L[:, 5], H[:, 5]
    empty = (ul > U.hi) | no_parameters(L, H)
    # 1 + Y = 1/(1-z); a box that touches z = 1 has 1 + Y unbounded and is not empty for that reason
    ol, oh = np.maximum(dn(1.0 - zh), 0.0), up(1.0 - zl)
    vl = (1.0 / I(oh)).lo
    vh = np.where(ol > 0, (1.0 / I(np.maximum(ol, 1e-300))).hi, INF)
    # i/sigma = e + G - gam (1+Y) lies in [0, t], and u <= U
    sl, sh, ul, uh, el, eh, none = shrink(sl, sh, ul, np.minimum(uh, U.hi), (gam * I(vl) - G).lo, (U + gam * I(vh)).hi)
    empty = empty | none | (sl > (1.0 + t).hi)
    alo = alpha_at(ul, U.hi, -1)
    Dhi, zero = bound_D(ul, uh, U.hi, alo)
    Qlo, _ = bounds_Q(sl, sh)
    flo, _ = bounds_f(sl, sh)
    psi = lower_psi(ul, uh, U.hi, alo)
    eG = np.maximum(np.maximum(dn(el + G.lo), (gam * I(vl)).lo), 0.0)          # e + G >= gam (1+Y) > 0
    A = np.maximum(dn(dn(dn(dn(flo * Qlo) + dn(se * Qlo)) * ith) + psi), 0.0)
    B = nan_down(dn(Qlo - Dhi))
    # (1-z) A + z B is linear in z: its minimum over the box is at an end point
    at_l = dn(dn(dn(1.0 - zl) * A) + (I(zl) * I(B)).lo)
    at_h = dn(dn(ol * A) + (I(zh) * I(B)).lo)
    value = nan_down(dn(np.minimum(at_l, at_h) + dn(eG * dn(zl * zl))))
    ok = (ul >= 0) & (uh < U.lo)
    x, V, Vl = np.where(ok, uh, 0.5), I(np.where(ok, U.hi, 1.0)), I(np.where(ok, U.lo, 1.0))
    A0 = (2.0 / (V * ((I(x) + 1.0).sqrt() + 1.0))).lo
    k2 = np.maximum((1.0 / ((I(np.where(ok, ul, 0.0)) + 1.0).sqrt() + 1.0).sq() - 1.0 / V).hi, 0.0)
    left = up(up(x * x) * up(k2 * k2))
    right = dn(dn(4.0 * dn(eG * ol)) * dn(A0 * (1.0 - I(x) / Vl).lo))
    quad = ok & (left < right)
    return np.where(empty, 1, np.where(zero, 2, np.where(quad, 4, np.where(value > 0, 3, 0)))), value


# ------------------------------------------------------------------ subdivision
def split(L, H):
    """Halves every box in the direction of largest scaled width (a heuristic choice, irrelevant for the proof)."""
    w = np.empty_like(L)
    w[:, 0] = np.log(H[:, 0] / L[:, 0]) / 0.7
    w[:, 1], w[:, 2], w[:, 5] = [(H[:, j] - L[:, j]) / 0.25 for j in (1, 2, 5)]
    w[:, 3] = np.where(L[:, 3] > 0, np.log(H[:, 3] / np.maximum(L[:, 3], 1e-300)), 3.0)
    w[:, 4] = (H[:, 4] - L[:, 4]) / (0.5 + np.maximum(np.abs(L[:, 4]), np.abs(H[:, 4])))
    k, r = w.argmax(1), np.arange(len(L))
    lo, hi = L[r, k], H[r, k]
    m = np.where((k == 0) | ((k == 3) & (lo > 0)), np.sqrt(np.maximum(lo, 1e-300) * hi), 0.5 * (lo + hi))
    m = np.where((k == 3) & (lo == 0), hi / 4.0, m)
    m = np.clip(m, lo, hi)
    L2, H1 = L.copy(), H.copy()
    H1[r, k] = m
    L2[r, k] = m
    return np.concatenate([L, L2]), np.concatenate([H1, H])


def start_boxes(case, job, nt=8, na=4, nh=2, ns=8):
    """Boxes that cover all states for the parameters of the job (end points rounded outward)."""
    t0, t1, a0, a1, h0, h1 = job
    ts, as_, hs = np.geomspace(t0, t1, nt + 1), np.linspace(a0, a1, na + 1), np.linspace(h0, h1, nh + 1)
    ts[0], ts[-1], as_[0], as_[-1], hs[0], hs[-1] = job
    L, H = [], []
    for i in range(nt):
        top = float(up(1.0 + ts[i + 1]))
        sg = np.concatenate([[0.0], np.geomspace(1e-3, top, ns)])
        sg[-1] = top
        for j in range(na):
            Uh = float(up(as_[j + 1] * ts[i + 1]))
            if case == "P" and Uh <= 4.0:
                continue                                    # D = 0 on all of it: 'sign', proved by hand
            for k in range(nh):
                for m in range(ns):
                    L.append([ts[i], as_[j], hs[k], sg[m], -top if case == "N" else 0.0, 0.0])
                    H.append([ts[i + 1], as_[j + 1], hs[k + 1], sg[m + 1], Uh, 1.0])
    return np.array(L, float).reshape(-1, 6), np.array(H, float).reshape(-1, 6)


def prove(case, job, limit=10 ** 9, batch=40000, boxes=None):
    test = case_N if case == "N" else case_P
    stack = [boxes if boxes is not None else start_boxes(case, job)]
    total, count = 0, np.zeros(5, np.int64)
    with np.errstate(all="ignore"):
        while stack:
            L, H = stack.pop()
            if len(L) > batch:
                stack.append((L[batch:], H[batch:]))
                L, H = L[:batch], H[:batch]
            if not len(L):
                continue
            why, _ = test(L, H)
            total += len(L)
            count += np.bincount(why, minlength=5)
            L, H = L[why == 0], H[why == 0]
            if not len(L):
                continue
            tiny = np.all(H - L <= 1e-13 * (1 + np.abs(L)), axis=1)
            if tiny.any() or total > limit:
                return dict(proved=False, boxes=total, removed=count[1:].tolist(),
                            why="box too small" if tiny.any() else "limit", box=[L[0].tolist(), H[0].tolist()])
            stack.append(split(L, H))
    return dict(proved=True, boxes=total, removed=count[1:].tolist())


def work(x):
    return x, prove(*x)


def jobs():
    nt, na, nh = PARTS
    ts, as_, hs = np.geomspace(T_MIN, T_MAX, nt + 1), np.linspace(0.0, A_MAX, na + 1), np.linspace(H_MIN, 1.0, nh + 1)
    ts[0], ts[-1], as_[-1], hs[0], hs[-1] = T_MIN, T_MAX, A_MAX, H_MIN, 1.0
    return [tuple(float(x) for x in (ts[i], ts[i + 1], as_[j], as_[j + 1], hs[k], hs[k + 1]))
            for i in range(nt) for j in range(na) for k in range(nh)]


def main(case, workers=1, out=None):
    J, t0, res = jobs(), time.time(), []
    if workers > 1:
        with Pool(workers) as p:
            for n, r in enumerate(p.imap_unordered(work, [(case, j) for j in J]), 1):
                res.append(r)
                if n % 48 == 0:
                    print("  %d of %d jobs, %.0f s" % (n, len(J), time.time() - t0), flush=True)
    else:
        for n, j in enumerate(J, 1):
            res.append(work((case, j)))
            if n % 48 == 0:
                print("  %d of %d jobs, %.0f s" % (n, len(J), time.time() - t0), flush=True)
    res.sort(key=lambda r: r[0][1])
    ok = len(res) == len(J) and all(r["proved"] for _, r in res)
    total = sum(r["boxes"] for _, r in res)
    rem = np.sum([r["removed"] for _, r in res], axis=0).tolist()
    sha = hashlib.sha256(open(__file__, "rb").read().replace(b"\r", b"")).hexdigest()
    print("case %s: %s.  %d jobs, %d boxes; removed by empty/sign/value/quad: %s.  [%.0f s]" % (
        case, "PROVED" if ok else "NOT PROVED", len(J), total, "/".join(map(str, rem)), time.time() - t0))
    if out:
        data = dict(case=case, proved=bool(ok), constants=dict(RHO2=RHO2, D_BAR=D_BAR, A_MAX=A_MAX, H_MIN=H_MIN, T_MIN=T_MIN,
                    T_MAX=T_MAX, CDIP=CDIP, ZETA0=ZETA0), boxes=total, removed_empty_sign_value_quad=rem,
                    sha256_of_program=sha, jobs=[dict(job=j[1], **r) for j, r in res])
        with open(out, "w", newline="\n") as f:
            f.write(json.dumps(data, indent=0).replace("\n", "").replace('{"job"', '\n{"job"') + "\n")
    return ok


# ------------------------------------------------------------------ tests (no part of the proof)
def F_direct(case, t, a, h, s, u, y):
    """F in floating point, written from its definition in the note (not from the two forms), with r2/mu = RHO2."""
    U, G, gam, zeta = a * t, (1 - a) * t, h * (1 - a) * t, (1 - h) * (1 - a) * t
    ith, se = 1 + 1 / (h * (1 - a) * RHO2 - a), 1 / (t * (1 - a + h * (1 - a) * RHO2))
    Y = -y if case == "N" else y / (1 - y)
    q = u - (s - 1) + zeta - gam * Y                         # i/sigma
    c = CDIP if zeta > ZETA0 else 0.0
    beta = Y / (1 + Y) if Y > 0 else Y + c * Y * Y * (1 + Y)
    alpha = min(u, 2 * (np.sqrt(1 + u) - 1) / (1 - u / U)) if 0 < u < U else u
    rs = np.sqrt(s)
    x = q / (t * rs)
    C = 2 * rs + 1 / s - 3 + se * (s - 1) ** 2 / s + (rs * (x - 1) ** 2 / x if x > 1 and case == "N" else 0)
    F = C * ith - (Y * (1 - 1 / s) - Y * alpha - u * alpha / U + beta * (q - zeta * (1 + Y)))
    return F if case == "N" else (1 - y) * F


def selftest(n=4000, seed=1):
    rng, bad, done = np.random.default_rng(seed), 0, 0
    for case in "NP":
        pts = []
        while len(pts) < n:
            t = float(np.exp(rng.uniform(np.log(T_MIN), np.log(T_MAX))))
            a = float(rng.uniform(0.001, A_MAX))
            h = float(rng.uniform(H_MIN, 1))
            if h >= 1 - a / (1 - a) / D_BAR:
                continue
            U, G, gam, zeta = a * t, (1 - a) * t, h * (1 - a) * t, (1 - h) * (1 - a) * t
            y = float(rng.choice([0, 1, rng.random()])) if case == "N" else float(rng.random() * .999)
            Y = -y if case == "N" else y / (1 - y)
            q = float(rng.choice([0, 1, rng.random(), rng.random() ** 4])) * t
            u = float(rng.choice([U, U * rng.random(), U * rng.random() ** 4, -(1 + G) * rng.random()]))
            s = u + 1 - (q - zeta + gam * Y)
            if s > 1e-9:
                pts.append([t, a, h, s, u, y])
        P = np.array(pts)
        w = 1e-9 * (1 + np.abs(P))
        L, H = P - w, P + w
        L[:, 5], H[:, 5] = np.clip(L[:, 5], 0, 1), np.clip(H[:, 5], 0, 1)
        with np.errstate(all="ignore"):
            why, val = (case_N if case == "N" else case_P)(L, H)
        for p, r, v in zip(P, why, val):
            F = F_direct(case, *p)
            done += 1
            tol = 1e-9 * (1 + abs(F))
            bad += (r == 1) or (r != 1 and v > F + tol) or (r in (2, 3, 4) and F < -tol)
    print("(1) lower bounds and tests against the definition at %d points: %d violations" % (done, bad))
    corner = (98.9, 98.901, 0.1233, 0.1235, 0.2185, 0.2187)
    global CDIP
    r1 = prove("N", corner, limit=3 * 10 ** 7)
    old, CDIP = CDIP, 0.0
    r2 = prove("N", corner, limit=3 * 10 ** 7)
    CDIP = old
    print("(2) parameters near t = 98.9, a = 0.1234, h = 0.2185: with the dip proved: %s; without it: %s (%s)" % (
        r1["proved"], r2["proved"], r2.get("why")))
    r3 = prove("P", (95.0, 95.5, 0.9945, 0.995, 0.01, 0.02), limit=10 ** 6, boxes=None)
    print("(3) case P outside the region (a = 0.995, h = 0.01): removed only as empty: %s" % (r3["removed"][1:] == [0, 0, 0]))
    ok = bad == 0 and r1["proved"] and not r2["proved"]
    print("self-test passed: %s" % ok)
    return ok


if __name__ == "__main__":
    if sys.argv[1] == "selftest":
        sys.exit(0 if selftest() else 1)
    sys.exit(0 if main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 1, sys.argv[3] if len(sys.argv) > 3 else None)
             else 1)
