"""Tests (NOT part of the proof) of Theorem B.1 of the note, with formulas of its own.

Usage:  python check_region.py

The program does not import certify_region.py and does not use the function F of the note.  It computes the derivative D
of the Lyapunov function V along the scaled system (X = 1 - Z) by the chain rule, from the definition of V, and looks for
states of the eventual region with D >= 0.  It also solves the five-dimensional system.  Floating point only.
"""
import os
import sys

import numpy as np
from scipy.integrate import solve_ivp


class Par:
    """Scaled parameters from (d, rho1, rho2), Rt = N/S*, tau = X*/Z* and the mosquito speed m."""

    def __init__(self, d, r1, r2, Rt, tau, m=1.0, c=None):
        self.d, self.r1, self.r2, self.Rt, self.tau, self.m = d, r1, r2, Rt, tau, m
        self.a = 1 + d + r1
        self.S = 1 / Rt
        self.I = (1 - self.S) / (1 + d + r1 / (1 + r2))
        self.R = r1 * self.I / (1 + r2)
        self.Z = 1 / (1 + tau)
        self.b = self.Z / ((1 - self.Z) * self.I)
        self.B = self.a * self.I / (self.Z * self.S)
        self.ze = self.I / self.S
        self.ch = (d + r1) / (1 + r2)
        self.U = d * r2 * self.ze / (1 + r2)
        self.th = r1 * r2 / ((1 + r2) * self.a)
        self.c = (1.5 if self.ze > 10 else 0.0) if c is None else c

    def inside(self):
        d, r1, r2 = self.d, self.r1, self.r2
        return (self.Rt <= 100 and r2 <= 325 and d * r2 <= 29.3 * (1 + r2) and d + r1 >= 0.2796 * (1 + r2)
                and d * r2 <= 21.37 * (1 + d + r1 + r2))

    def rhs(self, S, I, R, X, Z):
        return (1 - self.B * Z * S - S + self.r2 * R, self.B * Z * S - self.a * I, self.r1 * I - (1 + self.r2) * R,
                self.m * (1 - X - self.b * X * I), self.m * (self.b * X * I - Z))

    def D(self, S, I, R, Z):
        """derivative of V (divided by the sum of the absolute values of its five parts)"""
        X = 1 - Z
        dS, dI, dR, dX, dZ = self.rhs(S, I, R, X, Z)
        s, i, Y = S / self.S, I / self.I, R / self.R - 1
        u = s - 1 + self.ze * (i - 1 + self.ch * Y)
        du = dS / self.S + self.ze * (dI / self.I + self.ch * dR / self.R)
        U = self.U
        with np.errstate(all="ignore"):
            al = np.where((U > 4) & (u > 0) & (u < U - 2 * np.sqrt(U)), 2 * (np.sqrt(np.maximum(1 + u, 0)) - 1) / (1 - u / U), u)
            be = np.where(Y > 0, Y / (1 + Y), Y + self.c * Y * Y * (1 + Y))
            Xs = 1 - self.Z
            parts = [(1 / self.I - 1 / I) * dI, (1 / self.S - 1 / S) * dS / self.ze,
                     self.a * Xs / (self.m * self.Z) * ((1 - Xs / X) * dX + (1 - self.Z / Z) * dZ),
                     self.th * self.a * al / U * du, self.th * self.a * self.ze / (1 + self.r2) * be * dR / self.R]
            return sum(parts) / (sum(abs(x) for x in parts) + 1e-300)

    def state(self, z):
        """[0,1]^4 -> states with I <= 1 - S*, Z/Z* <= (1 - S*)/I*, u <= U, R >= 0, S > 0"""
        S0 = self.S
        I = np.maximum(z[0], 1e-12) * (1 - S0)
        Z = np.maximum(z[1], 1e-12) * np.minimum((1 - S0) / self.I * self.Z, 1 - 1e-9)
        k = 1 + self.d / self.r1                            # u <= U is  S + I + k R <= 1
        R = z[2] * (1 - I) / k
        S = np.maximum(z[3], 1e-12) * (1 - I - k * R)
        return S, I, R, Z


def search(p, rng, n=6000, rounds=25):
    """largest value of D/scale found (random states, then refinement around the best ones)"""
    def val(z):
        S, I, R, Z = p.state(z)
        f = p.D(S, I, R, Z)
        near = abs(S / p.S - 1) + abs(I / p.I - 1) + abs(R / p.R - 1) + abs(Z / p.Z - 1) < 1e-3
        return np.where(near | ~np.isfinite(f) | (S <= 0), -1.0, f)
    z = rng.random((4, n))
    kind = rng.random((4, n))
    z = np.where(kind < .12, 0, np.where(kind < .22, 1, np.where(kind < .6, z, z**6)))
    f = val(z)
    for k in range(rounds):
        best = np.argsort(f)[-60:]
        zb, fb = z[:, best], f[best]
        step = 0.4 * 0.8**k
        new = np.repeat(zb, 40, axis=1)
        mask = rng.random(new.shape) < .6
        new = np.clip(np.where(mask, np.where(rng.random(new.shape) < .5, new + step * (rng.random(new.shape) - .5),
                                              new * np.exp(3 * step * (rng.random(new.shape) - .5))), new), 0, 1)
        z, f = np.concatenate([zb, new], axis=1), np.concatenate([fb, val(new)])
    return f.max()


def corners():
    """extreme host parameters of the region (H1)-(H5)"""
    out = []
    for r2 in (0.01, 1.0, 5.0, 60.0, 325.0):
        dmax = 29.3 * (1 + r2) / r2 * (1 - 1e-12)
        for d in (1e-3, 0.1825, min(1.0, dmax), dmax):
            low = max(0.2796 * (1 + r2) - d, d * r2 / 21.37 - 1 - d - r2, 1e-3) * (1 + 1e-12)
            for r1 in (low, 10 * low, 2000.0, 1e5):
                if r1 >= low:
                    out.append((d, r1, r2))
    return out


def main():
    rng, ok = np.random.default_rng(7), True
    worst, count = -1.0, 0
    for h in corners():
        for Rt in (1.02, 1.2, 2.0, 5.0, 12.0, 30.0, 100.0):
            for tau in (0.05, 1e5):
                p = Par(*h, Rt, tau, m=10 ** rng.uniform(-2, 4))
                assert p.inside()
                worst, count = max(worst, search(p, rng, 2000, 12)), count + 1
    print("corner parameters of the region: %d sets, largest D/scale found: %.2e" % (count, worst))
    ok &= worst < 0
    worst, count = -1.0, 0
    while count < 600:
        d, r1, r2 = (10 ** rng.uniform(-3, 4), 10 ** rng.uniform(-2, 5), 10 ** rng.uniform(-2, np.log10(325)))
        p = Par(d, r1, r2, 1 + 10 ** rng.uniform(-2, np.log10(99)), 10 ** rng.uniform(-2, 4), 10 ** rng.uniform(-2, 4))
        if p.inside():
            worst, count = max(worst, search(p, rng, 2000, 12)), count + 1
    print("random parameters of the region:  %d sets, largest D/scale found: %.2e" % (count, worst))
    ok &= worst < 0
    p, q = Par(3., 700., 60., 20., 5., 0.01), Par(3., 700., 60., 20., 5., 1e5)
    z = rng.random((4, 1000))
    dm = np.abs(p.D(*p.state(z)) - q.D(*q.state(z))).max()
    print("D at mosquito speeds m = 0.01 and m = 1e5 differs by at most %.1e" % dm)
    ok &= dm < 1e-8
    # positive controls
    h = (0.1825, 91.25, 324.5)
    a, b = search(Par(*h, 100., 1e6), rng, 20000), search(Par(*h, 100., 1e6, c=0.0), rng, 20000)
    print("control, corner of Corollary B.2: with c = 3/2: %.2e (negative), with c = 0: %.2e (positive)" % (a, b))
    ok &= a < 0 < b
    bad = [(d, r1, r2, Rt) for d, r1, r2, Rt in [(d, r1, r2, Rt) for d in (0.1825, 5., 29.22) for r1 in (91.25, 450., 2087.)
           for r2 in (5., 40., 324.7) for Rt in (150., 300.)] if search(Par(d, r1, r2, Rt, 1e6), rng, 20000) > 0]
    print("control, outside the region (N/S* = 150 and 300): D > 0 found at %d of 54 sets, %d of them with N/S* = 150" % (
        len(bad), sum(x[3] == 150 for x in bad)))
    ok &= len(bad) > 0
    # simulations of the five-dimensional system
    far = 0.0
    sets = [(0.1825, 91.25, 324.5, 100.), (29.22, 91.25, 324.7, 100.), (29.22, 2087., 324.7, 2.), (3.65, 500., 60., 30.),
            (0.3, 1.0, 2.0, 5.), (400., 100., 0.07, 50.)]
    for h in sets:
        for m in (0.2, 30., 3000.):
            p = Par(*h, 2.0, m)
            assert p.inside()
            end = np.array([p.S, p.I, p.R, 1 - p.Z, p.Z])
            for y0 in ([1 - 1e-6, 1e-6, 0, 1, 0], [1e-3, 0.9, 0.09, 1e-3, 1.5], [3, 0, 0, 0.5, 1e-6], [0.1, 1e-4, 2, 3, 0]):
                sol = solve_ivp(lambda t, y: p.rhs(*y), (0, 400), y0, method="LSODA", rtol=1e-9, atol=1e-13)
                far = max(far, np.abs(sol.y[:, -1] / end - 1).max())
    print("simulations: %d parameter sets x 3 speeds x 4 initial values, largest relative distance to E* at time 400: %.1e" % (
        len(sets), far))
    ok &= far < 1e-4
    # coverage of the families of Table 1 (same random sets as scripts/coverage_m2.py)
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "scripts"))
    import coverage_m2 as cov
    print("coverage of the families of Table 1 (150 sets each, numerical only):")
    for name, fam in (("comparable rates", cov.comp), ("malaria-like", cov.mal), ("fast", cov.fast)):
        L = [fam() for _ in range(150)]
        star, reg = np.array([cov.cond_star(*x) for x in L]), []
        for d, r1, r2, mv, bv, bh in L:
            R, b, K = bv * bh / ((1 + d + r1) * mv), bh / mv, bv * bh / mv
            I = (1 + d + r1) * (R - 1) / ((1 + d + r1) * b + K * (1 + d + r1 / (1 + r2)))
            reg.append(Par(d, r1, r2, R / (1 + b * I), 1.0).inside())
        reg = np.array(reg)
        print("  %-18s (*): %5.1f%%   Theorem B.1: %5.1f%%   at least one: %5.1f%%" % (
            name, 100 * star.mean(), 100 * reg.mean(), 100 * (star | reg).mean()))
    print("all tests passed:", bool(ok))
    return ok


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
