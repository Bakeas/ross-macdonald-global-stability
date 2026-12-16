"""M2: coverage of (1) [Theorem A], (*) [final theorem] and the same V with c optimised numerically.
NUMERICAL ONLY (floating point; grid). Units mu = N = M = 1 and the SAME random parameter families and seed
as the orchestrator's coverage_scan.py, so the percentages are comparable.
Also prints the worked example used in the paper.
Run: python scripts/coverage_m2.py
"""
import numpy as np
from scipy.integrate import solve_ivp


def psi(x):
    return 1.0 if x <= 2 else 4 * (1 + x) ** 3 / (27 * x * x)


def base(d, r1, r2, mv, bv, bh):
    a = 1 + d + r1; g = 1 + r2; R = bv * bh / (a * mv); b = bh / mv; K = bv * b; D = K + a * b
    return a, g, R, b, K, D


def cond1(d, r1, r2, mv, bv, bh):
    a, g, R, b, K, D = base(d, r1, r2, mv, bv, bh)
    return mv / a > 1 + R * (1 + ((1 + b) * (1 + K * (d + r1 / g) / (2 * D))) ** .5)


def cond_star(d, r1, r2, mv, bv, bh):
    a, g, R, b, K, D = base(d, r1, r2, mv, bv, bh)
    Lam = 0.5 * (psi(b) * (1 + K * (d + r1 / g) / D)) ** .5
    return mv / a >= 1 + R * (2 / 27 + Lam)


def numeric_V(d, r1, r2, mv, bv, bh, nI=40, nS=25, nh=25):
    """Exact Schur complement Phi > 0 on a grid of G_0 (S + I <= 1, h in [-b(u-1)/u^2, min(H,1/I) - ...])."""
    a, g, R, b, K, D = base(d, r1, r2, mv, bv, bh)
    if mv <= a:
        return False
    F = D + K * (d + r1 / g)
    H = mv * b / (mv - a)
    I = np.concatenate([[0.0], np.geomspace(1e-9, 1, nI)])[:, None, None]
    S = (1 - I) * np.linspace(0, 1, nS)[None, :, None]
    u = 1 + b * I
    rmax = np.minimum(H, np.where(I > 0, 1 / np.maximum(I, 1e-300), np.inf))
    rho = rmax * np.linspace(0, 1, nh)[None, None, :]
    I, S, rho = np.broadcast_arrays(I, S, rho)
    u = 1 + b * I
    h = rho - b * b * I / u**2
    beta = bv  # beta M/mu with M = mu = 1
    c0 = beta * np.sqrt(psi(b) / (D * F)) / H
    for c in c0 * np.exp(np.linspace(-6, 6, 97)):
        Phi = c * mv * u + c * h * beta * S / 2 - c * c * h * h * F / (4 * u * u) - u * u * beta**2 * S**2 / (4 * D)
        if (Phi / (c * mv * u)).min() > 1e-12:
            return True
    return False


rng = np.random.default_rng(5)
lu = lambda lo, hi: float(np.exp(rng.uniform(np.log(lo), np.log(hi))))


def comp():
    d, r1, r2, mv = [lu(.1, 10) for _ in range(4)]; R = lu(1.2, 100); q = lu(.1, 10); p = R * (1 + d + r1) * mv
    return d, r1, r2, mv, (p * q) ** .5, (p / q) ** .5


def mal():
    mv = lu(300, 5000); r1 = lu(100, 3000); r2 = lu(10, 500); d = lu(.1, 30); R = lu(1.6, 100); q = lu(.1, 10)
    p = R * (1 + d + r1) * mv
    return d, r1, r2, mv, (p * q) ** .5, (p / q) ** .5


def fast():
    d, r1, r2 = [lu(.1, 10) for _ in range(3)]; mv = (1 + d + r1) * lu(3, 1000); R = lu(1.2, 30); q = lu(.1, 10)
    p = R * (1 + d + r1) * mv
    return d, r1, r2, mv, (p * q) ** .5, (p / q) ** .5


if __name__ == "__main__":
    print("Coverage (NUMERICAL ONLY; 150 parameter sets per family, families and seed of coverage_scan.py)")
    for nm, fgen in (("comparable rates", comp), ("slow host demography (malaria-like)", mal),
                     ("mu_v/a in [3, 1000]", fast)):
        L = [fgen() for _ in range(150)]
        o = np.array([(cond1(*p), cond_star(*p), numeric_V(*p)) for p in L])
        print(f"  {nm:38s} (1): {100*o[:,0].mean():5.1f}%   (*): {100*o[:,1].mean():5.1f}%   "
              f"same V, c optimised on a grid: {100*o[:,2].mean():5.1f}%   [(*) without (1): {int((o[:,1] & ~o[:,0]).sum())}, "
              f"(1) without (*): {int((o[:,0] & ~o[:,1]).sum())}]")

    # ---------------------------------------------------------------- worked example (units: days)
    print("\nWorked example (per day):")
    mu = 1 / (50 * 365); delta = 1e-3; r1 = 1 / 20; r2 = 1 / 180; mu_v = 1.0
    N = 1000.0; Lh = mu * N; beta_h = 1e-3; M = 5000.0; Lv = mu_v * M
    a = mu + delta + r1; g = mu + r2; b = beta_h / mu_v
    Rq_target = 4.0
    K = a * Rq_target / N; beta = K / (b * M)
    D = K + a * b; dm = delta / mu + r1 / g; F = D + K * dm
    Rq = beta * beta_h * N * M / (a * mu_v)
    Lam = 0.5 * np.sqrt(psi(b * N) * F / D)
    s1 = np.sqrt((1 + b * N) * (1 + K * dm / (2 * D)))
    print(f"  Lambda_h={Lh:.6g}, Lambda_v={Lv:.6g}, beta={beta:.6g}, beta_h={beta_h:.6g}, mu={mu:.6g}, mu_v={mu_v}, "
          f"delta={delta}, r1={r1}, r2={r2:.6g}")
    print(f"  a={a:.6g}, Rq={Rq:.6g} (R0={np.sqrt(Rq):.4g}), bN={b*N:.6g}, K/D={K/D:.6g}, delta/mu={delta/mu:.6g}, "
          f"r1/g={r1/g:.6g}")
    print(f"  mu_v/a = {mu_v/a:.6g};  (*) needs >= {1 + Rq*(2/27 + Lam):.6g} [Lam={Lam:.4g}];  "
          f"(1) needs > {1 + Rq*(1 + s1):.6g}")
    c1 = 1 + delta / mu + r1 / g
    Is = a * (Rq - 1) / (K * c1 + a * b); Ss = a * (1 + b * Is) / K; Rs = r1 * Is / g
    Zs = b * M * Is / (1 + b * Is); Xs = M - Zs
    print(f"  E* = (S,I,R,X,Z) = ({Ss:.6g}, {Is:.6g}, {Rs:.6g}, {Xs:.6g}, {Zs:.6g})")
    # smallest mu_v/a for which the same V works (grid, numerical), in these units
    def feas(mv_):
        # "faster mosquitoes" in the sense of the paper: b = beta_h/mu_v, M, beta (hence K, Rq) fixed,
        # i.e. beta_h = b mu_v and Lambda_v = mu_v M scale with mu_v.  Units of numeric_V: mu = N = M = 1.
        return numeric_V(delta / mu, r1 / mu, r2 / mu, mv_ / mu, beta * M / mu, b * mv_ * N / mu)
    lo, hi = a * (1 + 1e-9), a * (1 + Rq * (2 / 27 + Lam))
    if feas(hi):
        for _ in range(40):
            mid = (lo + hi) / 2
            lo, hi = (lo, mid) if feas(mid) else (mid, hi)
        print(f"  same V with c optimised on a grid works down to mu_v/a ~ {hi/a:.4g} (numerical only)")

    def rhs(t, y):
        S, I, R, X, Z = y
        return [Lh - beta * Z * S - mu * S + r2 * R, beta * Z * S - a * I, r1 * I - g * R,
                Lv - beta_h * X * I - mu_v * X, beta_h * X * I - mu_v * Z]
    for y0 in ([N * (1 - 1e-6), N * 1e-6, 1e-9, M, 1e-9], [1.0, 0.9 * N, 0.09 * N, 0.1 * M, 0.9 * M],
               [0.2 * N, 0.3 * N, 0.5 * N, 2 * M, 1e-3 * M]):
        sol = solve_ivp(rhs, (0, 3e5), y0, method="LSODA", rtol=1e-10, atol=1e-12)
        y = sol.y[:, -1]
        print(f"  simulation from {np.round(y0, 4)}: max relative error to E* at t=3e5 days: "
              f"{np.max(np.abs(y / np.array([Ss, Is, Rs, Xs, Zs]) - 1)):.1e}")
