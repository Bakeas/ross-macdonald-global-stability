"""NUMERICAL ONLY: solve the five original ODEs from extreme initial values at
ten extreme parameter sets and check that V(y(t)) decreases along the computed solutions.

* The five equations (scaled time 1/mu, host inflow 1) are integrated in log variables
  (log S, log I, log R, log X, log Z) with an implicit stiff solver (Radau, rtol 1e-11), so that
  positivity and relative accuracy of tiny components are kept.
* V is evaluated from its definition (attack_lib.V_nat_np, the V of the note with X := 1 - Z).
* On the invariant plane X + Z = 1 we report the largest increase of V between consecutive output
  times (should be <= integration noise), and the largest value of dV/dt computed along the
  trajectory by complex-step differentiation (should be <= 0).
* One run per parameter set starts with X + Z != 1 (tau != 0): then V need not decrease at once;
  we report V at the end and the distance to E*.
"""
import time
import numpy as np
from scipy.integrate import solve_ivp
from attack_lib import Params, V_nat_np, dVdt_np

SETS = [  # d, rho1, rho2, Rt (= N/S*), X* share, m (= mosquito speed / mu)
    (1e5, 1e5, 2e5, 1e3, 0.5, 1.0),
    (1e6, 1e6, 2e6, 1e3, 1 - 1e-6, 1e2),
    (1e-6, 1e-6, 1e-6, 1 + 1e-4, 0.5, 1.0),
    (1e4, 1e-4, 1e4, 1e4, 0.3, 1.0),          # d = rho2, rho1 small, theta ~ 0
    (1e-3, 1e3, 1e3, 50.0, 0.7, 1.0),         # theta ~ 1
    (1e-2, 1e2, 1e-2, 1e6, 0.5, 10.0),        # Gamma huge
    (1.0, 1.0, 1.0, 1 + 1e-6, 0.5, 1.0),      # Gamma tiny
    (1.0, 1.0, 1.0, 10.0, 0.1, 1e-3),         # slow mosquitoes
    (10.0, 0.1, 100.0, 1e3, 0.9, 1e3),        # fast mosquitoes
    (1e3, 1e-3, 1e3, 1e2, 1e-3, 1.0),         # Z* close to 1
]

INITS = [  # S, I, R, Z   (X = 1 - Z), absolute (scaled) values
    (1e-6, 1e-8, 1e-12, 1e-8),
    (1.0 - 1e-9, 1e-10, 1e-12, 1e-10),
    (1e-3, 0.9, 0.09, 0.99),
    (0.5, 1e-6, 0.5, 0.5),
    (5.0, 5.0, 5.0, 0.9999),
]
INIT_TAUS = [(0.2, 0.1, 0.1, 0.01, 0.3),   # S, I, R, X, Z with X + Z = 0.31 (tau < 0)
             (0.2, 0.1, 0.1, 0.9, 0.9)]    # X + Z = 1.8 (tau > 0); Z < 1 so that V (X := 1 - Z) is defined


def equilibrium(P):
    Ss = 1.0 / P.Rt
    Is = P.zeta * Ss
    Rs = P.r1 * Is / (1 + P.r2)
    Zs = P.Zs
    Xs = P.Xs
    B = P.ah * Is / (Zs * Ss)
    bh = Zs / (Xs * Is)
    return Ss, Is, Rs, Xs, Zs, B, bh


def rhs_log(t, y, P, B, bh):
    S, I, R, X, Z = np.exp(y)
    dS = 1 - B * Z * S - S + P.r2 * R
    dI = B * Z * S - P.ah * I
    dR = P.r1 * I - (1 + P.r2) * R
    dX = P.m * (1 - X - bh * X * I)
    dZ = P.m * (bh * X * I - Z)
    return [dS / S, dI / I, dR / R, dX / X, dZ / Z]


def jac_log(t, y, P, B, bh):
    S, I, R, X, Z = np.exp(y)
    J = np.zeros((5, 5))
    # d(dS/S)/d(log q) = (q d dS/dq)/S - delta * dS/S
    dS = 1 - B * Z * S - S + P.r2 * R
    J[0] = [-dS / S + (-B * Z * S - S) / S, 0.0, P.r2 * R / S, 0.0, -B * Z * S / S]
    dI = B * Z * S - P.ah * I
    J[1] = [B * Z * S / I, -dI / I - P.ah, 0.0, 0.0, B * Z * S / I]
    dR = P.r1 * I - (1 + P.r2) * R
    J[2] = [0.0, P.r1 * I / R, -dR / R - (1 + P.r2), 0.0, 0.0]
    dX = P.m * (1 - X - bh * X * I)
    J[3] = [0.0, -P.m * bh * I, 0.0, -dX / X + P.m * (-X - bh * X * I) / X, 0.0]
    dZ = P.m * (bh * X * I - Z)
    J[4] = [0.0, P.m * bh * X * I / Z, 0.0, P.m * bh * X * I / Z, -dZ / Z - P.m]
    return J


def run(P, init5, tmax, npts=4000):
    Ss, Is, Rs, Xs, Zs, B, bh = equilibrium(P)
    y0 = np.log(np.array(init5, dtype=float))
    teval = np.minimum(np.concatenate([[0.0], np.logspace(-8, np.log10(tmax), npts)]), tmax)
    sol = solve_ivp(rhs_log, (0.0, tmax), y0, method='Radau', t_eval=teval, args=(P, B, bh),
                    jac=jac_log, rtol=1e-11, atol=1e-12)
    S, I, R, X, Z = np.exp(sol.y)
    s, i, rr, v = S / Ss, I / Is, R / Rs, Z / Zs
    V = V_nat_np(P, s, i, rr, v)
    D, Sabs = dVdt_np(P, s, i, rr, v)
    tau = X + Z - 1
    # noise floor of V along the computed path: |grad V| . |state| * 1e-9 (the solver works with
    # relative tolerance 1e-11 in log variables, accumulated over many steps)
    noise = np.zeros_like(V)
    for k, z in enumerate((s, i, rr, v)):
        st = [np.asarray(q, dtype=complex) for q in (s, i, rr, v)]
        hh = 1e-30 * np.maximum(np.abs(z), 1e-3)
        st[k] = st[k] + 1j * hh
        noise += np.abs(V_nat_np(P, *st).imag / hh) * np.abs(z)
    noise = 1e-9 * noise + 1e-13 * np.abs(V)
    # true derivative for tau != 0: D4 + tau * ah * i * (X*/(1-Z) - Z*/Z)
    Dtrue = D + tau * P.ah * i * (P.Xs / (1 - Z) - P.Zs / Z)
    return sol, V, D, Sabs, tau, (s, i, rr, v), noise, Dtrue


def main():
    out = []
    t0 = time.time()
    for (d, r1, r2, Rt, Xs, m) in SETS:
        P = Params(d, r1, r2, Rt, Xs, m=m)
        # time horizon: many multiples of the slowest relaxation time
        rates = [1.0, m, P.zeta / (1 + P.zeta)]
        tmax = 400.0 / min(rates) if min(rates) > 1e-4 else 4e6
        tmax = min(tmax, 4e6)
        Ss, Is, Rs, Xs_, Zs, B, bh = equilibrium(P)
        for k, ini in enumerate(INITS + INIT_TAUS):
            if len(ini) == 5:
                S0, I0, R0, X0, Z0 = ini
            else:
                S0, I0, R0, Z0 = ini
                X0 = 1.0 - Z0
            sol, V, D, Sabs, tau, nat, noise, Dtrue = run(P, (S0, I0, R0, X0, Z0), tmax)
            s, i, rr, v = nat
            dist = float(np.max(np.abs(np.array([s[-1], i[-1], rr[-1], v[-1]]) - 1)))
            dV = np.diff(V)
            scale = np.abs(V[:-1]) + 1e-300
            rec = dict(params=[d, r1, r2, Rt, Xs, m], theta=P.theta, Gamma=P.Gam, init=[S0, I0, R0, X0, Z0],
                       tau0=X0 + Z0 - 1, success=bool(sol.success), nsteps=int(sol.t.size), tmax=tmax,
                       V0=float(V[0]), Vend=float(V[-1]), dist_end=dist,
                       n_increase_above_noise=int(np.sum(dV > noise[:-1] + noise[1:])),
                       max_increase_over_noise=float(np.max(dV / (noise[:-1] + noise[1:]))),
                       last_increase_above_noise_t=float(sol.t[1:][dV > noise[:-1] + noise[1:]].max())
                       if np.any(dV > noise[:-1] + noise[1:]) else None,
                       max_D_ratio=float(np.max(D / (Sabs + 1e-300))),
                       n_D_pos_gt_1e10=int(np.sum(D > 1e-10 * Sabs)),
                       n_Dtrue_pos=int(np.sum(Dtrue > 1e-10 * Sabs)),
                       last_Dtrue_pos_t=float(sol.t[Dtrue > 1e-10 * Sabs].max()) if np.any(Dtrue > 1e-10 * Sabs) else None)
            out.append(rec)
            print(f"{P}  init#{k} tau0={rec['tau0']:.3g}: ok={rec['success']} V0={rec['V0']:.4g} "
                  f"Vend={rec['Vend']:.3g} dist={dist:.2e} n(dV>noise)={rec['n_increase_above_noise']} "
                  f"max dV/noise={rec['max_increase_over_noise']:.2e} last t(dV>noise)={rec['last_increase_above_noise_t']} "
                  f"max D4/sum|.|={rec['max_D_ratio']:.2e} n(D4>0)={rec['n_D_pos_gt_1e10']} "
                  f"n(Dtrue>0)={rec['n_Dtrue_pos']} last t(Dtrue>0)={rec['last_Dtrue_pos_t']}", flush=True)
    print(f"time {time.time() - t0:.1f} s")


if __name__ == '__main__':
    main()
