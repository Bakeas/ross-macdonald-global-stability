"""Tests of the certificates of Appendix A (not part of the proof).  V, the model and the region are written again here
from their definitions; only the mutation test (3) calls the certifier.

 (1) dV/dt along the system with X = 1 - Z, by the complex-step derivative, at random states of K, for five values of
     m = mu_v/mu: must be negative (floating point);
 (2) the five-dimensional system from extreme initial values: must converge to E* (floating point);
 (3) positive control: one coefficient is changed until dV/dt > 0 is seen at a sampled state; the certifier must refuse.

Usage: python check_all_speeds.py [certified_hosts.json] [output.txt]
"""
import json
import sys
from fractions import Fraction as Fr

import numpy as np
from scipy.integrate import solve_ivp

SPEEDS = (1e-3, 1.0, 30.0, 1e3, 1e6)


class Host:
    def __init__(self, h, c):
        self.h, self.c = h, c
        d, r1, r2, B, b = h
        a, g = 1 + d + r1, 1 + r2
        Rq = B * b / a
        self.I = a * (Rq - 1) / (a * b + B * b * (1 + d + r1 / g))
        self.Z = b * self.I / (1 + b * self.I)
        self.S = a * self.I / (B * self.Z)
        self.R = r1 * self.I / g
        self.N, self.X = self.S + self.I + self.R, 1 - self.Z
        Z = 1.0
        for _ in range(400):
            I = B * Z / (B * Z + a)
            Z = b * I / (b * I + 1)
        self.bounds = (1 / (1 + B * Z), I, r1 * I / g, Z, max(1 / (1 + d), 1 - d * I))

    def V(self, y, m):
        S, I, R, Z = y
        ell = lambda x: x - 1 - np.log(x)
        N = S + I + R
        u1, u2, u3 = N / self.N - 1, R / self.R - 1, I / self.I - 1
        c = self.c
        return (c[0] * u1 * u1 + c[1] * u1 * u2 + c[2] * u1 * u3 + c[3] * u2 * u2 + c[4] * u2 * u3 + c[5] * u3 * u3
                + c[6] * ell(I / self.I) + c[7] * ell(S / self.S) + c[8] * ell(N / self.N)
                + c[9] / m * (self.X * ell((1 - Z) / self.X) + self.Z * ell(Z / self.Z)))

    def field4(self, y, m):
        d, r1, r2, B, b = self.h
        S, I, R, Z = y
        return np.array([1 - B * Z * S - S + r2 * R, B * Z * S - (1 + d + r1) * I, r1 * I - (1 + r2) * R,
                         m * (b * (1 - Z) * I - Z)])

    def field5(self, y, m):
        d, r1, r2, B, b = self.h
        S, I, R, X, Z = y
        return [1 - B * Z * S - S + r2 * R, B * Z * S - (1 + d + r1) * I, r1 * I - (1 + r2) * R,
                m * (1 - X - b * X * I), m * (b * X * I - Z)]

    def Vdot(self, y, m):
        f = self.field4(y, m)
        s = 1e-30 / np.max(np.abs(f) / y, 0)
        return np.imag(self.V(y + 1j * s * f, m)) / s

    def states(self, n, rng):
        Smin, Imax, Rmax, Zmax, Nmin = self.bounds
        S = np.exp(rng.uniform(np.log(Smin), 0, n))
        I, R = np.exp(rng.uniform(-18, 0, n)), np.exp(rng.uniform(-18, 0, n))
        Z = np.where(rng.random(n) < .5, rng.random(n), np.exp(rng.uniform(-25, 0, n)))
        k = n // 3
        e = np.exp(rng.uniform(-6, -.5, k)) * rng.normal(size=(4, k))
        S[:k], I[:k], R[:k], Z[:k] = self.S * np.exp(e[0]), self.I * np.exp(e[1]), self.R * np.exp(e[2]), self.Z * np.exp(e[3])
        N = S + I + R
        ok = (S >= Smin) & (I <= Imax) & (R <= Rmax) & (Z <= Zmax) & (N <= 1) & (N >= Nmin)
        return np.array([S, I, R, Z])[:, ok]


def main(path="certified_hosts.json", out=None):
    from certify_all_speeds import certify
    rng = np.random.default_rng(7)
    lines, good = [], True
    for rec in json.load(open(path))["records"]:
        hq = [Fr(x) for x in rec["host"]]
        c = np.array([float.fromhex(x) for x in rec["coef_hex"]])
        H = Host([float(x) for x in hq], c)
        n, worst = 0, -np.inf
        for m in SPEEDS:
            y = H.states(300000, rng)
            n, worst = n + y.shape[1], max(worst, float(H.Vdot(y, m).max()))
        E = np.array([H.S, H.I, H.R, H.X, H.Z])
        dist = 0.0
        starts = ([1 - 1e-6, 1e-6, 0, 1, 0], [1e-3, .9, .09, .01, .99], [.3, .3, .3, 2., 1e-9], [1e-6, 1e-6, .9, 1e-6, 1e-6],
                  [.5, 0, .5, .5, .5])
        for m in (1e-1, 1e3):
            for x0 in starts:
                s = solve_ivp(lambda t, x: H.field5(x, m), (0, 400), x0, method="LSODA", rtol=1e-9, atol=1e-13)
                dist = max(dist, float(np.max(np.abs(s.y[:, -1] - E) / E)))
        refused = tried = 0
        for k in (0, 3, 6, 7, 9):
            for factor in (0, -1, -10):
                cc = c.copy()
                cc[k] *= factor
                M = Host(H.h, cc)
                if M.Vdot(H.states(300000, rng), 1.0).max() > 0:
                    tried += 1
                    refused += not certify(hq, [Fr(float(x)) for x in cc], 20000)["ok"]
                    break
        ok = worst < 0 and dist < 1e-4 and tried > 0 and refused == tried
        good &= ok
        s = ("%-22s %d states, max dV/dt %.2e;  simulations: max relative distance to E* %.1e;  "
             "controls refused %d of %d  => %s") % (
            rec["name"], n, worst, dist, refused, tried, "ok" if ok else "PROBLEM")
        print(s, flush=True)
        lines.append(s)
    lines.append("all tests passed: %s" % good)
    print(lines[-1])
    if out:
        with open(out, "w", newline="\n") as f:
            f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main(*sys.argv[1:3])
