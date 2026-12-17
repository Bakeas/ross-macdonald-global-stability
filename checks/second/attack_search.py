"""Search for dV/dt >= 0 (NUMERICAL ONLY).  Uses attack_lib.py only.
For each parameter set: ~40k structured + random states (all faces and corners), then Nelder-Mead
from the worst states on the worst sets, then mpmath (50 digits) re-evaluation of the worst state.
Objective: ratio = D4 / sum_k |dV/dy_k f_k|  (in [-1,1], scale free).  A violation is D4 >= 0
at a state that is not E* (checked in mpmath).
Usage: python attack_search.py [new|old|ctrl_N2|ctrl_T1] [all|special|ctrl]
'new all' took about 90 minutes of processor time."""
import sys, time, os
import numpy as np
from multiprocessing import Pool
from scipy.optimize import minimize
from attack_lib import *

NS = 40000


def gen_states(P, rng, n=NS):
    """states (s, i, r, v) covering faces, corners and the interfaces."""
    out = []
    M, zeta, gam = P.M, P.zeta, P.gam
    # (a) natural coordinates, log-uniform over huge ranges
    k = n // 4
    s = 10 ** rng.uniform(-9, 9, k)
    i = 10 ** rng.uniform(-12, 9, k)
    r = np.where(rng.random(k) < 0.1, 0.0, 10 ** rng.uniform(-12, 9, k))
    out.append((s, i, r))
    # (b) (s, u, Y) coordinates with special values
    k = n - k
    pick = rng.integers(0, 8, k)
    Y = np.select([pick == 0, pick == 1, pick == 2, pick == 3, pick == 4, pick == 5, pick == 6],
                  [np.full(k, -1.0), -1 + 10 ** rng.uniform(-12, 0, k), rng.uniform(-1, 0, k),
                   -10 ** rng.uniform(-12, -1, k), 10 ** rng.uniform(-12, -1, k),
                   rng.uniform(0, 3, k), 10 ** rng.uniform(-1, 9, k)], np.zeros(k))
    pu = rng.integers(0, 7, k)
    u = np.select([pu == 0, pu == 1, pu == 2, pu == 3, pu == 4, pu == 5],
                  [-M * rng.uniform(0, 1, k), -M * (1 - 10 ** rng.uniform(-12, 0, k)),
                   -10 ** rng.uniform(-12, 2, k), 10 ** rng.uniform(-12, 9, k),
                   rng.uniform(0, 10, k) * max(P.U, 1e-12), np.zeros(k)],
                  10 ** rng.uniform(-12, 3, k) * rng.choice([-1, 1], k))
    # put some Y exactly near the interface Y = T(u) (u >= 0)
    up = np.maximum(u, 0)
    T = 2 * (1 + up) * P.Sig / (P.Gam * (P.Sig - 1))
    nearT = (rng.random(k) < 0.12) & (u >= 0)
    Y = np.where(nearT, T * (1 + 10 ** rng.uniform(-12, -2, k) * rng.choice([-1, 1], k)), Y)
    smax = 1 + u + zeta - gam * Y
    ps = rng.integers(0, 5, k)
    frac = np.select([ps == 0, ps == 1, ps == 2, ps == 3],
                     [rng.uniform(0, 1, k), 1 - 10 ** rng.uniform(-14, 0, k), 10 ** rng.uniform(-12, 0, k),
                      np.clip(1 / np.maximum(smax, 1e-300) * (1 + 10 ** rng.uniform(-9, -1, k) * rng.choice([-1, 1], k)), 0, 1)],
                     rng.uniform(0.9, 1, k))
    s = frac * smax
    ok = (smax > 0) & (s > 0)
    s, u, Y = s[ok], u[ok], Y[ok]
    i = i_of(P, s, u, Y)
    ok = i > 0
    out.append((s[ok], i[ok], 1 + Y[ok]))
    s = np.concatenate([o[0] for o in out]); i = np.concatenate([o[1] for o in out])
    r = np.concatenate([o[2] for o in out])
    # v: mostly at the AM-GM point v = i/sqrt(s) (the worst case of the bracket), else random
    vmax = (1 - 1e-12) / P.Zs
    kk = len(s)
    v = np.where(rng.random(kk) < 0.7, i / np.sqrt(s) * np.exp(0.05 * rng.normal(size=kk)),
                 10 ** rng.uniform(-9, 9, kk))
    v = np.minimum(v, vmax)
    good = np.isfinite(s) & np.isfinite(i) & np.isfinite(r) & np.isfinite(v) & (v > 0)
    return s[good], i[good], r[good], v[good]


REL = 1e-10      # float64 result trusted only if |D| > REL * sum|terms|


def ratio_states(P, s, i, r, v):
    """ratio D/sum|terms|; states where float64 cannot decide the sign (|D| <= REL sum|terms|,
    massive cancellation at huge states) get ratio -REL and are re-checked in mpmath."""
    with np.errstate(all='ignore'):
        D, S = dVdt_np(P, s, i, r, v)
    rat = np.where(S > 0, D / S, -1.0)
    rat = np.where(np.isfinite(rat), rat, -1.0)
    unsure = (np.abs(D) <= REL * S) | ~np.isfinite(D)
    rat = np.where(unsure, -REL, rat)
    return rat, D, S, unsure


def local_opt(P, x0):
    """maximise the ratio by Nelder-Mead in (log s, asinh u, Y-param, log v)."""
    s0, i0, r0, v0 = x0
    u0 = u_of(P, s0, i0, r0)
    Y0 = r0 - 1
    def unpack(z):
        s = np.exp(z[0]); u = np.sinh(z[1]); Y = -1 + np.exp(z[2]); v = np.exp(z[3])
        return s, u, Y, v
    def obj(z):
        s, u, Y, v = unpack(z)
        i = i_of(P, s, u, Y)
        if not (i > 0 and v * P.Zs < 1 and np.isfinite(i)):
            return 1.0
        rat, _, _, _ = ratio_states(P, np.array([s]), np.array([i]), np.array([1 + Y]), np.array([v]))
        return -rat[0]
    z0 = np.array([np.log(s0), np.arcsinh(u0), np.log(max(r0, 1e-300)), np.log(v0)])
    res = minimize(obj, z0, method='Nelder-Mead', options=dict(maxiter=600, xatol=1e-10, fatol=1e-14))
    s, u, Y, v = unpack(res.x)
    return -res.fun, (s, i_of(P, s, u, Y), 1 + Y, v)


def run_set(args):
    (d, r1, r2, Rt, Xs, variant, seed, do_opt) = args
    P = Params(d, r1, r2, Rt, Xs, variant=variant)
    rng = np.random.default_rng(seed)
    s, i, r, v = gen_states(P, rng)
    rat, D, S, unsure = ratio_states(P, s, i, r, v)
    viol = (~unsure) & (D > 0)
    nviol_float = int(np.sum(viol))
    # every float violation and 8 random undecided states are re-evaluated in mpmath (40 digits)
    recheck = list(np.nonzero(viol)[0][:20])
    uidx = np.nonzero(unsure)[0]
    if len(uidx):
        recheck += list(rng.choice(uidx, size=min(8, len(uidx)), replace=False))
    mp_viol = []
    for j in recheck:
        Dm, Sm = dVdt_mp(P, s[j], i[j], r[j], v[j], dps=40)
        if Dm >= 0:
            mp_viol.append((float(s[j]), float(i[j]), float(r[j]), float(v[j]), float(Dm)))
    order = np.argsort(-rat)
    best = float(rat[order[0]])
    bstate = tuple(float(z[order[0]]) for z in (s, i, r, v))
    if do_opt:
        for j in order[:4]:
            val, st = local_opt(P, (s[j], i[j], r[j], v[j]))
            if val > best and all(np.isfinite(st)):
                best, bstate = float(val), tuple(float(z) for z in st)
    # mpmath re-evaluation of the best state
    Dm, Sm = dVdt_mp(P, *bstate, dps=50)
    dist = (abs(bstate[0] - 1) + abs(bstate[1] - 1) + abs(bstate[2] - 1) + abs(bstate[3] - 1))
    return dict(d=d, r1=r1, r2=r2, Rt=Rt, Xs=Xs, variant=variant, n=int(len(s)),
                nviol_float=nviol_float, n_unsure=int(np.sum(unsure)), n_rechecked=len(recheck),
                mp_viol=mp_viol, best_ratio_float=best, state=bstate,
                D_mp=float(Dm), ratio_mp=float(Dm / Sm) if Sm > 0 else None, dist_Estar=dist,
                theta=P.theta, Gam=P.Gam, U=P.U, zeta=P.zeta)


def families(variant='new'):
    sets = []
    vals = [1e-8, 1e-5, 1e-2, 1.0, 1e2, 1e5, 1e8]
    Rts = [1 + 1e-6, 1 + 1e-3, 2.0, 1e3, 1e8]
    for d in vals:
        for r1 in vals:
            for r2 in vals:
                for Rt in Rts:
                    sets.append((d, r1, r2, Rt, 1 - 1e-8))
    rng = np.random.default_rng(7)
    for _ in range(2000):
        d, r1, r2 = 10 ** rng.uniform(-8, 8, 3)
        Rt = 1 + 10 ** rng.uniform(-6, 8)
        Xs = float(rng.choice([0.5, 1 - 1e-4, 1 - 1e-8, 1e-3]))
        sets.append((d, r1, r2, Rt, Xs))
    # special families
    for e in np.linspace(-8, 8, 17):
        for r1 in [1e-8, 1e-4, 1e-2]:
            for Rt in [1 + 1e-6, 1.01, 2, 1e2, 1e4, 1e8]:
                for fac in [0.5, 1.0, 2.0]:
                    sets.append((10 ** e * fac, r1, 10 ** e, Rt, 1 - 1e-8))   # d about rho2, rho1 small
    for d in [1e-8, 1e-2, 1.0]:
        for Rt in [1 + 1e-6, 2, 1e3, 1e8]:
            sets.append((d, 1e8, 1e8, Rt, 1 - 1e-8))                        # theta near 1
            sets.append((d, 1e-8, 1e8, Rt, 1 - 1e-8))                       # theta near 0
            sets.append((d, 1e8, 1e-8, Rt, 1 - 1e-8))
    for d in [1e4, 1e6, 1e8]:
        for r1 in [1e-8, 1.0, 1e8]:
            for r2 in [1e-8, 1.0, 1e8]:
                sets.append((d, r1, r2, 1 + 1e-6, 1 - 1e-8))                # Gamma near 0
                sets.append((1e-8, r1, r2, 1e8, 1 - 1e-8))                  # Gamma huge
    for p in [(1e5, 1e5, 2e5), (1e6, 1e6, 2e6)]:
        for Xs in [0.5, 1 - 1e-4, 1 - 1e-8, 1 - 1e-12]:
            sets.append((*p, 1000.0, Xs))
    return sets


if __name__ == '__main__':
    variant = sys.argv[1] if len(sys.argv) > 1 else 'new'
    which = sys.argv[2] if len(sys.argv) > 2 else 'all'
    t0 = time.time()
    if which == 'all':
        sets = families(variant)
    elif which == 'special':
        sets = [(1e5, 1e5, 2e5, 1000.0, Xs) for Xs in [0.5, 1 - 1e-4, 1 - 1e-8, 1 - 1e-12]] + \
               [(1e6, 1e6, 2e6, 1000.0, Xs) for Xs in [0.5, 1 - 1e-4, 1 - 1e-8, 1 - 1e-12]]
    elif which == 'ctrl':
        sets = families(variant)[::7]
    args = [(d, r1, r2, Rt, Xs, variant, 1000 + k, False) for k, (d, r1, r2, Rt, Xs) in enumerate(sets)]
    with Pool(os.cpu_count()) as pool:
        res = pool.map(run_set, args, chunksize=4)
    # second pass: optimisation on the 300 worst sets (and every special set)
    order = sorted(range(len(res)), key=lambda k: -res[k]['best_ratio_float'])
    redo = set(order[:300]) | set(range(len(res) - 8, len(res))) if which != 'special' else set(range(len(res)))
    args2 = [(*args[k][:7], True) for k in sorted(redo)]
    with Pool(os.cpu_count()) as pool:
        res2 = pool.map(run_set, args2, chunksize=1)
    for k, r in zip(sorted(redo), res2):
        if r['best_ratio_float'] > res[k]['best_ratio_float']:
            res[k] = r
        res[k]['optimised'] = True
    nv = sum(r['nviol_float'] > 0 for r in res)
    viol_mp = [r for r in res if (r['D_mp'] >= 0 and r['dist_Estar'] > 1e-6) or r['mp_viol']]
    print('states evaluated:', sum(r['n'] for r in res), ' undecided in float:', sum(r['n_unsure'] for r in res),
          ' re-checked in mpmath:', sum(r['n_rechecked'] for r in res))
    worst = sorted(res, key=lambda r: -(r['ratio_mp'] if r['ratio_mp'] is not None else -1))[:12]
    print(f'variant={variant} sets={len(res)} states/set~{NS} time={time.time()-t0:.0f}s')
    print(f'sets with a float violation (D > 1e-12 sum|terms|): {nv}')
    print(f'sets with an mpmath-confirmed violation (D >= 0 away from E*): {len(viol_mp)}')
    for r in viol_mp[:10]:
        print('   VIOL', r['d'], r['r1'], r['r2'], r['Rt'], r['Xs'], r['mp_viol'][:2], r['state'], r['D_mp'])
    print('worst 12 sets (largest D/sum|terms| in mpmath at the best state):')
    for r in worst:
        print(f"  d={r['d']:.3g} r1={r['r1']:.3g} r2={r['r2']:.3g} Rt={r['Rt']:.6g} X*={r['Xs']:.6g} "
              f"theta={r['theta']:.3g} Gam={r['Gam']:.3g} U={r['U']:.3g}  ratio_mp={r['ratio_mp']:.4g} "
              f"D_mp={r['D_mp']:.4g} state(s,i,r,v)={tuple(float('%.6g' % z) for z in r['state'])}")
