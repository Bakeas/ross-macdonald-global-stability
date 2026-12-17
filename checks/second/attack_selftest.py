"""Self-tests of attack_lib.py (NUMERICAL ONLY).
(a) numpy and mpmath implementations agree on V and on dV/dt;
(b) dV/dt does not depend on the mosquito speed m;
(c) dV/dt computed from the definition agrees with the derivative formula (14) evaluated with
    alpha, b, B_u obtained by complex-step differentiation of A and B (a check of (14) and of the code);
(d) the complex-step gradient agrees with a central finite difference in mpmath (60 digits).
"""
import numpy as np
import mpmath as mp
from attack_lib import *

rng = np.random.default_rng(1)
worst = {'a_V': 0, 'a_D': 0, 'b': 0, 'c': 0, 'd': 0}
for trial in range(300):
    d, r1, r2 = 10 ** rng.uniform(-4, 4, 3)
    Rt = 1 + 10 ** rng.uniform(-3, 3)
    Xs = rng.uniform(0.05, 0.95)
    P = Params(d, r1, r2, Rt, Xs)
    # random state in (s, u, Y): pick piece uniformly
    for _ in range(5):
        Y = rng.choice([rng.uniform(-1, 0), rng.uniform(0, 3), rng.uniform(0, 50)])
        u = rng.choice([rng.uniform(-0.9 * P.M, 0), rng.uniform(0, 5), rng.uniform(0, 100)])
        smax = 1 + u + P.zeta - P.gam * Y
        if smax <= 0:
            continue
        s = rng.uniform(0.01, 1) * smax
        i = i_of(P, s, u, Y)
        if i <= 1e-9:
            continue
        v = i / np.sqrt(s) * np.exp(0.2 * rng.normal())
        if v * P.Zs >= 1:
            v = 0.99 / P.Zs
        rr = 1 + Y
        Vn = V_nat_np(P, *[np.array([z], dtype=complex) for z in (s, i, rr, v)]).real[0]
        Dn, Sn = dVdt_np(P, *[np.array([z]) for z in (s, i, rr, v)])
        with mp.workdps(40):
            prm = mp_params(P)
            Vm = V_nat_mp(P, prm, mp.mpf(s), mp.mpf(i), mp.mpf(rr), mp.mpf(v))
        Dm, Sm = dVdt_mp(P, s, i, rr, v, dps=40)
        worst['a_V'] = max(worst['a_V'], abs(Vn - float(Vm)) / (1e-300 + abs(float(Vm))))
        worst['a_D'] = max(worst['a_D'], abs(Dn[0] - float(Dm)) / float(Sm))
        # (b) other m
        P2 = Params(d, r1, r2, Rt, Xs, m=1e-3 * 10 ** rng.uniform(0, 6))
        Dm2, _ = dVdt_mp(P2, s, i, rr, v, dps=40)
        worst['b'] = max(worst['b'], float(abs(Dm2 - Dm) / Sm))
        # (c) formula (14) with alpha, B_u, b from complex-step derivatives of A and B
        with mp.workdps(40):
            prm = mp_params(P)
            YY = mp.mpf(rr) - 1; h = mp.mpf('1e-30')
            uu = (mp.mpf(s) - 1) + prm['zeta'] * (mp.mpf(i) - 1 + prm['chi'] * YY)
            alpha = mp.im(A_mp(P, mp.mpc(uu, h), prm)) / h
            Bu = mp.im(B_mp(P, mp.mpc(uu, h), mp.mpc(YY), prm)) / h
            bY = mp.im(B_mp(P, mp.mpc(uu), mp.mpc(YY, h), prm)) / h
            sm, im_, vm = mp.mpf(s), mp.mpf(i), mp.mpf(v)
            xm = (1 - prm['Zs'] * vm) / prm['Xs']
            eta = prm['U'] * prm['zeta'] / (1 + prm['r2'])
            e = uu - (sm - 1)
            omega = 1 / (prm['ah'] * prm['zeta'])
            Lcal = YY * (1 - 1 / sm) - (alpha + eta * Bu) * (YY + uu / prm['U']) + bY * (e - prm['Gam'] * YY)
            D21 = (-prm['ah'] * (1 / sm + vm * sm / im_ + im_ / vm - 3 + omega * (sm - 1)**2 / sm
                                 + (prm['Zs'] / prm['Xs']) * (vm - 1)**2 / xm) + prm['theta'] * prm['ah'] * Lcal)
        worst['c'] = max(worst['c'], float(abs(D21 - Dm) / Sm))
        # (d) finite difference of V in s, 60 digits
        with mp.workdps(60):
            prm = mp_params(P)
            hh = mp.mpf('1e-25')
            fd = (V_nat_mp(P, prm, mp.mpf(s) + hh, mp.mpf(i), mp.mpf(rr), mp.mpf(v))
                  - V_nat_mp(P, prm, mp.mpf(s) - hh, mp.mpf(i), mp.mpf(rr), mp.mpf(v))) / (2 * hh)
            hc = mp.mpf('1e-40')
            cs = mp.im(V_nat_mp(P, prm, mp.mpc(s, hc), mp.mpc(i), mp.mpc(rr), mp.mpc(v))) / hc
        worst['d'] = max(worst['d'], float(abs(fd - cs) / (abs(cs) + 1)))
for k, val in worst.items():
    print(k, val)
