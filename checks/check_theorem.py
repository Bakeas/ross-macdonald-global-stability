"""Numerical tests (NOT part of the proof) of the note, version 3.0.0.

Usage:  python check_theorem.py            (about a minute)

The program computes the derivative D of the Lyapunov function V of Section 5 along the scaled system (X = 1 - Z) by the
chain rule, with the partial derivatives (12), and looks for states with D >= 0.  It compares D with finite differences
of V, where V is computed from its definition.  It also solves the five-dimensional system.  Floating point only.
"""
import sys

import numpy as np
from scipy.integrate import quad, solve_ivp

GX, GW = np.polynomial.legendre.leggauss(40)
GX, GW = (GX + 1) / 2, GW / 2


class Par:
    """Scaled parameters from (d, rho1, rho2), nu = 1/S* - 1, tau = X*/Z* and the mosquito speed m.
    cN and cT are 1 in the note; other values are used as positive controls."""

    def __init__(self, d, r1, r2, nu, tau, m=1.0, cN=1.0, cT=1.0):
        self.d, self.r1, self.r2, self.m, self.cT = d, r1, r2, m, cT
        self.a = 1 + d + r1
        self.S = 1 / (1 + nu)
        self.I = nu / (1 + nu) / (1 + d + r1 / (1 + r2))
        self.R = r1 * self.I / (1 + r2)
        self.Z, self.X = 1 / (1 + tau), tau / (1 + tau)
        self.b = self.Z / (self.X * self.I)
        self.B = self.a * self.I / (self.Z * self.S)
        self.ze = self.I / self.S
        self.ch = (d + r1) / (1 + r2)
        self.Ga = (1 + self.ch) * self.ze
        self.U = d * r2 * self.ze / (1 + r2)
        self.th = r1 * r2 / ((1 + r2) * self.a)
        self.Sig = 1 + d + r1 + r2
        self.g = np.sqrt(self.Ga)
        self.L = 1 + self.g
        self.k2 = 1 + self.Ga
        self.q = cN * self.Ga / self.L                       # coefficient of z in N

    def field(self, S, I, R, X, Z):
        return (1 - self.B * Z * S - S + self.r2 * R, self.B * Z * S - self.a * I, self.r1 * I - (1 + self.r2) * R,
                self.m * (1 - X - self.b * X * I), self.m * (self.b * X * I - Z))

    def N(self, u, z):
        w, r = 1 + np.maximum(u, 0) / self.L, np.sqrt(np.clip(1 + np.minimum(u, 0) / self.k2, 0, None))
        return np.where(u >= 0, w * (1 - 2 * z / 3) + self.q * z, 1 - z + r * z / 3 + self.q * z)

    def grad(self, u, Y):
        """alpha(u) and the partial derivatives (12)"""
        L, k2 = self.L, self.k2
        up, w = np.maximum(u, 0), 1 + np.maximum(u, 0) / L
        r = np.sqrt(np.clip(1 + np.minimum(u, 0) / k2, 1e-300, None))
        al = np.where(u >= 0, up / w, 2 * np.minimum(u, 0) / (1 + r))            # -2 k^2 (1-r) = 2u/(1+r)
        T = 2 * self.cT * (1 + up) * self.Sig / (self.Ga * (self.Sig - 1))
        y = np.clip(-Y, 0, 1)
        z = y[None] * GX[:, None]
        Nz = self.N(u[None], z)
        dN = np.where(u[None] >= 0, (1 - 2 * z / 3) / L, z / (6 * k2 * r[None]))
        J = (GW[:, None] * z * dN / Nz**2).sum(0) * y
        Pu = np.where(Y < 0, -J, np.where(u <= 0, -Y**2 / (2 * k2), np.where(
            Y <= T, -Y**2 / (L * w**3), -T**2 / (1 + up) * (1 - 1 / w**2) - T**2 / (L * w**3))))
        with np.errstate(all="ignore"):
            PY = np.where(Y < 0, -y / self.N(u, y), np.where(u <= 0, (2 - r**2) * Y, np.where(Y <= T, Y / w**2, Y)))
        return al, Pu, PY

    def piece(self, S, I, R):
        """name of the piece of (10) that contains the state"""
        Y = R / self.R - 1
        u = S / self.S - 1 + self.ze * (I / self.I - 1 + self.ch * Y)
        if Y < 0:
            return "IVa" if u <= 0 else "IVb"
        return "I" if u <= 0 else "II" if Y >= 2 * self.cT * (1 + u) * self.Sig / (self.Ga * (self.Sig - 1)) else "III"

    def D(self, S, I, R, Z):
        """derivative of V, and the sum of the absolute values of its five parts"""
        X = 1 - Z
        dS, dI, dR, dX, dZ = self.field(S, I, R, X, Z)
        Y = R / self.R - 1
        u = S / self.S - 1 + self.ze * (I / self.I - 1 + self.ch * Y)
        du, dY = dS / self.S + self.ze * (dI / self.I + self.ch * dR / self.R), dR / self.R
        al, Pu, PY = self.grad(u, Y)
        parts = [(1 / self.I - 1 / I) * dI, (1 / self.S - 1 / S) * dS / self.ze,
                 self.a * self.X / (self.m * self.Z) * ((1 - self.X / X) * dX + (1 - self.Z / Z) * dZ),
                 self.th * self.a * (al / self.U * du), self.th * self.a * self.ze / (1 + self.r2) * (Pu * du + PY * dY)]
        return sum(parts), sum(abs(p) for p in parts) + 1e-300

    def V(self, S, I, R, Z):
        """V from its definition (10) and (11), scalar arguments, integrals by quadrature"""
        ell = lambda t: t - 1 - np.log(t)
        X, Y = 1 - Z, R / self.R - 1
        u = S / self.S - 1 + self.ze * (I / self.I - 1 + self.ch * Y)
        one = lambda t: np.array([t])
        Phi = quad(lambda t: float(self.grad(one(t), one(0.0))[0][0]), 0, u, epsabs=0, epsrel=1e-12)[0]
        w, T = 1 + max(u, 0) / self.L, 2 * self.cT * (1 + max(u, 0)) * self.Sig / (self.Ga * (self.Sig - 1))
        if Y < 0:
            Psi = quad(lambda t: t / float(self.N(np.array(u), t)), 0, -Y, epsabs=0, epsrel=1e-12)[0]
        elif u <= 0:
            Psi = (1 - u / self.k2) * Y * Y / 2
        else:
            Psi = Y * Y / (2 * w * w) if Y <= T else Y * Y / 2 - T * T / 2 * (1 - 1 / w**2)
        return (ell(I / self.I) + ell(S / self.S) / self.ze
                + self.a * self.X / (self.m * self.Z) * (self.X * ell(X / self.X) + self.Z * ell(Z / self.Z))
                + self.th * self.a * (Phi / self.U + self.ze / (1 + self.r2) * Psi))


def states(p, rng, n):
    """states of the four-dimensional system: random, on faces, at corners, and near the borders of the pieces"""
    def unit():
        z, h = rng.random(n), rng.random(n)
        return np.where(h < .1, 1.0, np.where(h < .4, z, np.where(h < .75, 10 ** (-9 * z), 1 - 10 ** (-9 * z))))
    case = rng.integers(0, 4, n)
    gaU = p.ch * p.ze
    u = np.where(case % 2 == 1, unit() * np.where(rng.random(n) < .5, p.U, 10 ** rng.uniform(-3, 4, n)), -unit() * p.k2 * (1 - 1e-12))
    ymax = np.maximum((1 + u + p.ze) / gaU, 0)
    T = 2 * (1 + np.maximum(u, 0)) * p.Sig / (p.Ga * (p.Sig - 1))
    yp = np.where(rng.random(n) < .25, np.minimum(T * (1 + rng.normal(size=n) * 10 ** rng.uniform(-9, -1, n)), ymax), unit() * ymax)
    Y = np.where(case >= 2, yp, -unit())
    smax = 1 + u + p.ze - gaU * Y
    s = np.where(rng.random(n) < .25, 1 + rng.normal(size=n) * 10 ** rng.uniform(-6, 0, n), unit() * smax)
    ok = (smax > 0) & (s > 0) & (s <= smax)
    u, Y, s = u[ok], Y[ok], s[ok]
    i = np.maximum((1 + u + p.ze - gaU * Y - s) / p.ze, 1e-14)
    v = i / np.sqrt(s) * np.where(rng.random(len(s)) < .7, 1.0, 10 ** rng.uniform(-3, 3, len(s)))       # worst mosquito state, or random
    return s * p.S, i * p.I, (1 + Y) * p.R, np.minimum(v * p.Z, 1 - 1e-12)


def search(p, rng, n):
    S, I, R, Z = states(p, rng, n)
    with np.errstate(all="ignore"):
        d, sc = p.D(S, I, R, Z)
    far = abs(S / p.S - 1) + abs(I / p.I - 1) + abs(R / p.R - 1) + abs(Z / p.Z - 1) > 1e-3
    q = np.where(np.isfinite(d) & far, d / sc, -1.0)
    return q.max(), int((q > 1e-9).sum()), len(S)


def parameters(rng):
    lu = lambda a, b: 10 ** rng.uniform(a, b)
    d, r1, r2, nu = lu(-6, 6), lu(-6, 6), lu(-6, 6), lu(-4, 6)
    h = rng.random()
    if h < .25:
        r2, r1 = d * lu(-.5, .5), lu(-4, 1)                     # d about rho2, rho1 small
    elif h < .45:
        r1, r2, d = lu(3, 7), lu(2, 6), lu(-2, 6)               # theta close to 1
    elif h < .55:
        d, r1, r2, nu = 1e5, 1e5, 2e5, 999.0                    # where the form of version 2.0.0 is impossible
    return d, r1, r2, nu, lu(-2, 6), lu(-3, 4)


def main():
    rng, ok, pieces = np.random.default_rng(2026), True, {}
    # 1. formula (12) and the chain rule against finite differences of V
    worst, cnt = 0.0, 0
    while cnt < 300:
        p = Par(*[10 ** rng.uniform(-1.5, 1.5) for _ in range(4)], 10 ** rng.uniform(-1, 1), 10 ** rng.uniform(-1, 1))
        y0 = np.array([z[0] for z in states(p, rng, 60)])
        if not (y0[0] > 1e-3 * p.S and y0[1] > 1e-3 * p.I and y0[2] > 1e-3 * p.R and 1e-3 < y0[3] < .999):
            continue
        f = p.field(y0[0], y0[1], y0[2], 1 - y0[3], y0[3])
        f = np.array([f[0], f[1], f[2], f[4]])
        h = 1e-3 * np.min(np.array([y0[0], y0[1], y0[2], min(y0[3], 1 - y0[3])]) / np.maximum(abs(f), 1e-12))
        if len({p.piece(*(y0 + c * h * f)[:3]) for c in (-2, 2)}) > 1:         # V has a kink between two pieces
            continue
        fd = (8 * (p.V(*(y0 + h * f)) - p.V(*(y0 - h * f))) - (p.V(*(y0 + 2 * h * f)) - p.V(*(y0 - 2 * h * f)))) / (12 * h)
        d, sc = p.D(*[np.array([t]) for t in y0])
        worst, cnt = max(worst, abs(fd - d[0]) / sc[0]), cnt + 1
        pieces[p.piece(*y0[:3])] = pieces.get(p.piece(*y0[:3]), 0) + 1
    print("1. derivative of V against finite differences of its definition, %d states (%s): largest relative difference %.1e"
          % (cnt, ", ".join("%s %d" % z for z in sorted(pieces.items())), worst))
    ok &= worst < 1e-6
    # 2. search
    best, bad, tot = -1.0, 0, 0
    for _ in range(3000):
        q, b, n = search(Par(*parameters(rng)), rng, 6000)
        best, bad, tot = max(best, q), bad + b, tot + n
    print("2. search, 3000 parameter sets, %d states: D > 0 at %d states; largest D/scale %.1e" % (tot, bad, best))
    ok &= bad == 0
    # 3. positive controls
    for name, kw in (("Gamma/L replaced by 2 Gamma/L in N", dict(cN=2.0)), ("T(u) replaced by T(u)/2", dict(cT=0.5))):
        sets = sum(search(Par(*parameters(rng), **kw), rng, 6000)[1] > 0 for _ in range(1000))
        print("3. control, %s: D > 0 found for %d of 1000 parameter sets" % (name, sets))
        ok &= sets > 0
    # 4. the speed of the mosquitoes does not enter
    A, Bp = Par(3., 700., 60., 20., 5., 1e-3), Par(3., 700., 60., 20., 5., 1e5)
    st = states(A, rng, 4000)
    (d1, sc), (d2, _) = A.D(*st), Bp.D(*st)
    print("4. D at m = 1e-3 and m = 1e5: largest relative difference %.1e" % np.max(abs(d1 - d2) / sc))
    ok &= np.max(abs(d1 - d2) / sc) < 1e-9
    # 5. simulations of the five-dimensional system, including zero rates
    far, cnt = 0.0, 0
    for d, r1, r2, nu in [(0.1825, 91.25, 324.5, 500.), (1e3, 1e3, 2e3, 999.), (5., 1e-2, 5., 1e3), (1e-3, 1e3, 1e3, 50.),
                          (0., 50., 5., 20.), (3., 0., 5., 20.), (3., 50., 0., 20.), (0., 0., 0., 4.)]:
        for m in (0.05, 1., 300.):
            p = Par(d, r1, r2, nu, 2.0, m)
            end = np.array([p.S, p.I, p.R, p.X, p.Z])
            for y0 in ([1 - 1e-6, 1e-6, 0, 1, 0], [1e-3, 0.9, 0.09, 1e-3, 1.5], [3, 0, 0, 0.5, 1e-6], [0.1, 1e-4, 2, 3, 0]):
                sol = solve_ivp(lambda t, y: p.field(*y), (0, 1500), y0, method="LSODA", rtol=1e-9, atol=1e-13)
                far, cnt = max(far, np.abs(sol.y[:, -1] - end).max() / end[[0, 1, 3, 4]].min()), cnt + 1
    print("5. simulations, %d runs (also with d = 0, rho1 = 0, rho2 = 0): largest distance to E* at the end %.1e" % (cnt, far))
    ok &= far < 1e-4
    print("all tests passed:", bool(ok))
    return ok


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
