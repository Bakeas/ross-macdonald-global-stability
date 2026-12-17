"""NUMERICAL ONLY: dV/dt near E*, in 60-digit arithmetic.

For each parameter set: states E* + h in natural coordinates (s, i, r, v) = (1,1,1,1) + h, with
|h| = 1e-3 ... 1e-12, random directions (and special directions inside the interfaces u = 0, Y = 0).
dV/dt is computed from the definition of V by complex-step differentiation in mpmath (60 digits).
We record min over directions of  -dV/dt / |h|^2  at each scale; it must be positive and roughly
constant as |h| -> 0 (V' is negative definite at E*, to second order)."""
import time
import numpy as np
import mpmath as mp
from attack_lib import Params, dVdt_mp

SETS = [
    (1e5, 1e5, 2e5, 1e3, 0.5),
    (1e6, 1e6, 2e6, 1e3, 0.5),
    (1e-6, 1e-6, 1e-6, 1 + 1e-4, 0.5),
    (1e4, 1e-4, 1e4, 1e4, 0.3),
    (1e-3, 1e3, 1e3, 50.0, 0.7),
    (1e-2, 1e2, 1e-2, 1e6, 0.5),
    (1.0, 1.0, 1.0, 1 + 1e-6, 0.5),
    (1.0, 1.0, 1.0, 10.0, 0.1),
    (1e8, 1e-8, 1e8, 1e8, 0.5),
    (1e-8, 1e8, 1e-8, 1 + 1e-6, 0.5),
    (1e-8, 1e-8, 1e8, 1e8, 1 - 1e-8),
    (1e8, 1e8, 1e-8, 2.0, 1e-8),
]
SCALES = [1e-3, 1e-5, 1e-7, 1e-9, 1e-12]
NDIR = 60


def special_dirs(P):
    """directions with u = 0 (s, i only), Y = 0 (r fixed), and with u = 0, Y = 0 simultaneously."""
    out = []
    # u = (s-1) + zeta (i-1) + zeta chi (r-1) = 0 and Y = r - 1 = 0
    for sgn in (1, -1):
        h = np.array([1.0, -1.0 / P.zeta, 0.0, 0.0]) * sgn
        out.append(h / np.linalg.norm(h))
        h = np.array([1.0, -1.0 / P.zeta, 0.0, 0.7]) * sgn
        out.append(h / np.linalg.norm(h))
        # u = 0 with Y != 0
        h = np.array([0.0, -P.chi, 1.0, 0.0]) * sgn
        out.append(h / np.linalg.norm(h))
        # Y = 0, u != 0
        h = np.array([1.0, 0.3, 0.0, 0.2]) * sgn
        out.append(h / np.linalg.norm(h))
    return out


def main():
    rng = np.random.default_rng(6)
    res = []
    t0 = time.time()
    for (d, r1, r2, Rt, Xs) in SETS:
        P = Params(d, r1, r2, Rt, Xs)
        dirs = special_dirs(P) + [x / np.linalg.norm(x) for x in rng.normal(size=(NDIR, 4))]
        row = dict(params=[d, r1, r2, Rt, Xs], theta=P.theta, Gamma=P.Gam, zeta=P.zeta, scales={})
        for eps in SCALES:
            worst = mp.inf
            npos = 0
            ninf = 0
            for h in dirs:
                with mp.workdps(60):          # build the state in 60 digits (not in the default 15)
                    st = [mp.mpf(1) + mp.mpf(eps) * mp.mpf(float(c)) for c in h]
                    x = (1 - (1 - mp.mpf(P.Xs)) * st[3]) / mp.mpf(P.Xs)
                    if x <= 0:                # X < 0: not a state of the model
                        ninf += 1
                        continue
                    D, Sabs = dVdt_mp(P, *st, dps=60)
                    q = -D / mp.mpf(eps) ** 2
                if D >= 0:
                    npos += 1
                worst = min(worst, q)
            row['scales'][str(eps)] = dict(min_minusD_over_h2=float(worst), n_nonneg=npos, n_infeasible=ninf)
        res.append(row)
        print(f"{P}: " + "  ".join(f"|h|={k}: min(-D/|h|^2)={v['min_minusD_over_h2']:.4g} (D>=0: {v['n_nonneg']}, X<0 skipped: {v['n_infeasible']})"
                                    for k, v in row['scales'].items()), flush=True)
    print(f"time {time.time() - t0:.1f} s")


if __name__ == '__main__':
    main()
