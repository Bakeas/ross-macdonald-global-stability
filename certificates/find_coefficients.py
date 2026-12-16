"""How the coefficients were found (floating point; plays no role in the proof).

A linear program fits the ten coefficients of V to sampled states of K (D <= -t * weight, t as large as possible).  Then
the rigorous certifier is run; if it stops, states from the boxes that are left are added to the program.

Usage:
  python find_coefficients.py host d r1 r2 B b              one host vector (decimal numbers)
  python find_coefficients.py random FAMILY SEED COUNT OUT   random host vectors; FAMILY = comparable or malaria
                                                             (the families of Table 1 of the note, six digits)
"""
import json
import sys
import time
from fractions import Fraction as Fr

import numpy as np
from scipy.optimize import linprog

import certify_all_speeds as cas


def rows(h, X):
    """The ten basis derivatives at the states X = (S, I, R, rho), divided by a weight that vanishes at E*."""
    d, r1, r2, B, b = map(float, h)
    a, g = 1 + d + r1, 1 + r2
    Ss, Is, Rs, Zs = map(float, cas.equilibrium(h))
    Ns = Ss + Is + Rs
    S, I, R, rho = X.T
    Z = rho * I
    x, N = 1 - Z, S + I + R
    FS, qI, FR, FN = 1 - B * Z * S - S + r2 * R, B * rho * S - a, r1 * I - g * R, 1 - N - d * I
    uW, uY, uz = N / Ns - 1, R / Rs - 1, I / Is - 1
    dW, dY, dz = FN / Ns, FR / Rs, I * qI / Is
    M = np.array([2 * uW * dW, uW * dY + uY * dW, uW * dz + uz * dW, 2 * uY * dY, uY * dz + uz * dY, 2 * uz * dz,
                  uz * qI, FS * (1 / Ss - 1 / S), FN * (1 / Ns - 1 / N), (b * x / rho - 1) * (Z - Zs) / x]).T
    E = np.array([Ss, Is, Rs, Zs / Is])
    return M / (((X - E) / (X + E)) ** 2).sum(1)[:, None]


def sample(h, n, rng):
    rg = {k: float(v) for k, v in cas.region(h).items()}
    Ss, Is, Rs, Zs = map(float, cas.equilibrium(h))
    E = np.array([Ss, Is, Rs, Zs / Is])
    S = np.exp(rng.uniform(np.log(rg["Smin"]), 0, n))
    I = np.exp(rng.uniform(np.log(1e-7), np.log(rg["Imax"]), n))
    R = np.exp(rng.uniform(np.log(Rs * 1e-4), np.log(rg["Rmax"]), n))
    N = np.where(rng.random(n) < .4, 1, rng.uniform(rg["Nmin"], 1, n))
    S = np.where((rng.random(n) < .35) & (N - I - R > 0), N - I - R, S)
    rho = np.where(rng.random(n) < .5, E[3] * np.exp(rng.normal(0, 1.2, n)), E[3] * np.exp(rng.uniform(-9, 9, n)))
    k = n // 4
    near = E * np.exp(rng.normal(size=(k, 4)) * np.exp(rng.uniform(np.log(1e-3), np.log(.7), k))[:, None])
    return inside(rg, np.concatenate([np.stack([S, I, R, rho], 1), near]))


def inside(rg, X):
    S, I, R, rho = X.T
    N = S + I + R
    return X[(N <= 1) & (N >= rg["Nmin"]) & (rho * I <= rg["Zmax"]) & (I <= rg["Imax"]) & (R <= rg["Rmax"])
             & (S >= rg["Smin"]) & (I > 0) & (rho > 0)]


def find(h, rounds=12, seeds=(0, 1), vmin=1e-7, limit=300000, verbose=False):
    """Returns (coefficients as floats, certificate) or (None, None)."""
    rg = {k: float(v) for k, v in cas.region(h).items()}
    for seed in seeds:
        rng = np.random.default_rng(seed)
        act = rows(h, sample(h, 12000, rng))
        for k in range(rounds):
            cs = np.median(np.abs(act), 0) + 1e-300
            A = act / cs
            A = A / np.abs(A).max(1)[:, None]
            o = linprog(np.r_[np.zeros(10), -1], A_ub=np.c_[A, np.ones(len(A))], b_ub=np.zeros(len(A)),
                        bounds=[(-1, 1)] * 6 + [(vmin, 1)] * 4 + [(None, 1)], method="highs")
            if o.status != 0 or o.x[-1] <= 0:
                break
            c = o.x[:-1] / cs
            c = c / np.abs(c).max()
            X = sample(h, 400000, rng)
            v = rows(h, X) @ c
            bad = int((v >= 0).sum())
            if bad:
                act = np.concatenate([act, rows(h, X[np.argsort(-v)[:1500]])])
                continue
            q = [Fr(float(x)) for x in c]
            r = cas.certify(h, q, limit)
            if verbose:
                print("  seed %d round %d: LP margin %.3g, certified: %s (%d boxes)" % (seed, k, o.x[-1], r["ok"], r["boxes"]))
            if r["ok"]:
                return c, r
            m = np.zeros((0, 4)) if r["left"] is None else inside(rg, r["left"])
            if len(m):
                act = np.concatenate([act, rows(h, m[rng.permutation(len(m))[:1500]])])
            if not len(m) or k % 3 == 2:
                act = np.concatenate([act, rows(h, sample(h, 12000, rng))])
    return None, None


def random_host(family, rng):
    """Units mu = N = M = 1; the first two families of Table 1 of the note."""
    u = lambda lo, hi: float(np.exp(rng.uniform(np.log(lo), np.log(hi))))
    if family == "comparable":
        d, r1, r2, m, R = u(.1, 10), u(.1, 10), u(.1, 10), u(.1, 10), u(1.2, 100)
    else:
        d, r1, r2, m, R = u(.1, 30), u(100, 3000), u(10, 500), u(300, 5000), u(1.6, 100)
    ratio = u(.1, 10)                                      # beta M / (beta_h N)
    a = 1 + d + r1
    return [Fr("%.6g" % x) for x in (d, r1, r2, (ratio * R * a * m) ** .5, (R * a / (ratio * m)) ** .5)]


def main(argv):
    if argv[0] == "host":
        h = [Fr(x) for x in argv[1:6]]
        c, r = find(h, verbose=True)
        print("not found" if c is None else json.dumps(dict(host=[str(x) for x in h], coef_hex=[float(x).hex() for x in c])))
        return
    family, seed, count, out = argv[1], int(argv[2]), int(argv[3]), argv[4]
    rng = np.random.default_rng(seed)
    recs, fails = [], []
    for k in range(count):
        h, t0 = random_host(family, rng), time.time()
        c, r = find(h)
        name = "%s %d" % (family, k + 1)
        if c is None:
            fails.append(dict(name=name, host=[str(x) for x in h]))
        else:
            recs.append(dict(name=name, host=[str(x) for x in h], coef_hex=[float(x).hex() for x in c]))
        print(name, "certified" if c is not None else "NOT FOUND", "%.0f s" % (time.time() - t0), flush=True)
        json.dump(dict(family=family, seed=seed, tried=k + 1, certified=len(recs), coef_order=cas.NAMES, records=recs,
                       not_found=fails), open(out, "w"), indent=1)


if __name__ == "__main__":
    main(sys.argv[1:])
