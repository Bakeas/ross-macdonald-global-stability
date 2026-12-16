"""M2, part A4: optimizer attack on the FINAL theorem.  NUMERICAL ONLY (search); best candidates re-checked
exactly with exact_m2.py's exact model.

Parameters satisfy (*) with mu_v = T (1 + eps), T = a (1 + Rq (2/27 + Lam)), eps down to 1e-14.
delta in [1e-8, 1e2] (A = K/delta) or delta = 0 exactly (A from the proof); r2 down to 1e-8 or exactly 0.
States: I/N down to 1e-30, S in [0, N - I], R in [0, N - I - S], rho in [0, min(H, M/I)] (reachable, tau = 0)
or h in [-bM(u-1)/u^2, H] (the proof's box). c anywhere in the admissible interval of (7*).
Objectives (>= 0 is NOT a violation; < 0 would be):
  QF : smallest eigenvalue of the diagonally scaled 4x4 matrix of Q          -> minimise
  VD : -V'/(D z^2 + A mu W^2 + G Y^2 + c mu_v u phi^2), V' straight from the model -> minimise
Positive control: mu_v BELOW the (*) threshold must give violations somewhere.
Run: python scripts/attack_m2.py
"""
import itertools
import sys
import time
from fractions import Fraction as Fr

import numpy as np
from scipy.optimize import differential_evolution, minimize

sys.path.insert(0, __file__.rsplit("\\", 1)[0].rsplit("/", 1)[0])
from exact_m2 import P2, is_pd  # exact re-check

PB = [(-5, 1), (-8, 2), (-6, 2), (-8, 2), (-3, 4), (-6, 4), (-8, 3), (-4, 3), (-14, 2)]
SB = [(-30, 0), (0, 1), (0, 1), (0, 1), (0, 1)]


def psi(x):
    return 1.0 if x <= 2 else 4 * (1 + x) ** 3 / (27 * x * x)


def model(th, delta_zero=False, r2_zero=False, below=False):
    mu, delta, r1, r2, N, b = (10.0 ** v for v in th[:6])
    if delta_zero:
        delta = 0.0
    if r2_zero:
        r2 = 0.0
    Rq = 1 + 10.0 ** th[6]
    beta = 10.0 ** th[7]
    eps = 10.0 ** th[8]
    a = mu + delta + r1
    g = mu + r2
    K = a * Rq / N
    M = K / (beta * b)
    D = K + a * b
    G = K * g / r1
    dm = delta / mu + r1 / g
    F = D + K * dm
    u0 = 1 + b * N
    Lam = 0.5 * np.sqrt(psi(b * N) * F / D)
    T = a * (1 + Rq * (2 / 27 + Lam))
    mu_v = T * (1 - 0.9 * eps) if below else T * (1 + eps)
    if mu_v <= a * (1 + 1e-12):
        mu_v = a * (1 + 1e-12)
    beta_h = b * mu_v
    H = beta_h * M / (mu_v - a)
    Psi = N * N * psi(b * N)
    A2 = H * H * F / 4
    B1 = mu_v - 2 / 27 * a * Rq
    C0 = beta**2 * Psi / (4 * D)
    disc = B1 * B1 - 4 * A2 * C0
    if disc > 0 and B1 > 0:
        clo, chi = (B1 - np.sqrt(disc)) / (2 * A2), (B1 + np.sqrt(disc)) / (2 * A2)
    else:
        clo = chi = (beta / H) * np.sqrt(Psi / (D * F))
    c1 = 1 + delta / mu + r1 / g
    Is = a * (Rq - 1) / (K * c1 + a * b)
    return dict(mu=mu, delta=delta, r1=r1, r2=r2, N=N, b=b, Rq=Rq, beta=beta, a=a, g=g, K=K, M=M, D=D, G=G,
                dm=dm, F=F, u0=u0, mu_v=mu_v, beta_h=beta_h, H=H, Psi=Psi, clo=clo, chi=chi, Is=Is,
                Ss=a * (1 + b * Is) / K, Rs=r1 * Is / g, Lh=mu * N, Lv=mu_v * M, eps=eps)


def weight_A(m, c):
    if m["delta"] > 0:
        return m["K"] / m["delta"]
    kappa = c * m["mu_v"] - 2 / 27 * c * m["a"] * m["Rq"] - c * c * m["H"] ** 2 * m["F"] / 4 \
        - m["beta"] ** 2 * m["Psi"] / (4 * m["D"])
    T = (c * m["H"] * m["D"] + m["u0"] * m["beta"] * m["N"]) ** 2 / (4 * m["D"]) + c * c * m["H"] ** 2 * m["K"] * m["dm"] / 4
    kappa = max(kappa, 1e-300)
    theta = kappa / (kappa + 2 * T)
    return max(2 * m["K"] ** 2 / (theta * m["D"] * m["mu"]), 4 * c * c * m["H"] ** 2 * m["K"] ** 2 / (kappa * m["mu"]))


def qmat(m, u, S, h, c, A):
    D, K, G = m["D"], m["K"], m["G"]
    Bc = c * h * D / u + u * m["beta"] * S
    al = c * h * K / u
    dd = c * m["mu_v"] * u + c * h * m["beta"] * S
    Wz = -(K - A * m["delta"]) / 2
    return np.array([[D, Wz, 0, -Bc / 2], [Wz, A * m["mu"], 0, al / 2], [0, 0, G, -al / 2],
                     [-Bc / 2, al / 2, -al / 2, dd]])


def scaled_lmin(Q):
    d = 1 / np.sqrt(np.diag(Q))
    return np.linalg.eigvalsh(Q * np.outer(d, d))[0]


def unpack(m, s, reach):
    N = m["N"]
    I = N * 10.0 ** s[0]
    S = (N - I) * s[1]
    R = (N - I - S) * s[2]
    u = 1 + m["b"] * I
    c = m["clo"] + s[4] * (m["chi"] - m["clo"])
    if reach:
        rho = min(m["H"], m["M"] / I) * s[3]
        h = rho - m["b"] ** 2 * m["M"] * I / u**2
    else:
        hlo = -m["b"] * m["M"] * (u - 1) / u**2
        h = hlo + (m["H"] - hlo) * s[3]
        rho = None
    return I, S, R, u, h, rho, c


def make_obj(kind, delta_zero=False, r2_zero=False, below=False):
    def fun(x):
        try:
            m = model(x[:9], delta_zero, r2_zero, below)
            if kind == "QF":
                I, S, R, u, h, rho, c = unpack(m, x[9:], reach=False)
                return scaled_lmin(qmat(m, u, S, h, c, weight_A(m, c)))
            I, S, R, u, h, rho, c = unpack(m, x[9:], reach=True)
            A = weight_A(m, c)
            Z = rho * I
            X = m["M"] - Z
            b, M, beta = m["b"], m["M"], m["beta"]
            dS = m["Lh"] - beta * Z * S - m["mu"] * S + m["r2"] * R
            dI = beta * Z * S - m["a"] * I
            dR = m["r1"] * I - m["g"] * R
            dZ = m["beta_h"] * X * I - m["mu_v"] * Z
            W = S + I + R - (m["Ss"] + m["Is"] + m["Rs"])
            Y = R - m["Rs"]
            z = I - m["Is"]
            phi = rho - b * M / u
            if not np.isfinite(A) or A > 1e200:
                return 1.0
            # W' = -mu W - delta z (identity (2a), verified exactly) instead of dS + dI + dR, which
            # cancels catastrophically in floating point when it is multiplied by a huge weight A
            dW = -m["mu"] * W - m["delta"] * z
            Vd = A * W * dW + m["K"] / m["r1"] * Y * dR + (1 - m["Is"] / I + b * z) * dI \
                + c * phi * (dZ / I - Z * dI / I**2 + b * b * M * dI / u**2)
            nrm = m["D"] * z * z + A * m["mu"] * W * W + m["G"] * Y * Y + c * m["mu_v"] * u * phi * phi
            if not np.isfinite(Vd) or nrm <= 0:
                return 1.0
            return -Vd / nrm
        except (FloatingPointError, ValueError, ZeroDivisionError, np.linalg.LinAlgError):
            return 1.0
    return fun


def exact_recheck(x, delta_zero, r2_zero):
    m = model(x[:9], delta_zero, r2_zero)
    p = P2(Fr(m["mu"]), Fr(m["delta"]), Fr(m["r1"]), Fr(m["r2"]), Fr(m["mu"]) * Fr(m["N"]), Fr(m["b"]),
           Fr(m["Rq"]), Fr(m["beta"]), Fr(m["mu_v"]))
    k = 0
    while not p.cond_star() and k < 200:
        p = P2(p.mu, p.delta, p.r1, p.r2, p.Lh, p.b, p.Rq, p.beta, p.mu_v * (1 + Fr(1, 10**13)))
        k += 1
    I, S, R, u, h, rho, c = unpack(m, x[9:], reach=False)
    I = min(Fr(I), p.N); S = min(Fr(S), p.N - I); u = 1 + p.b * I
    hlo = -p.b * p.M * (u - 1) / u**2
    h = min(max(Fr(h), hlo), p.H)
    c = Fr(c)
    if p.quantities(c)[3] <= 0:              # c on the float edge of its interval: move inward
        lo, hi = p.c_roots()
        mid = Fr((lo + hi) / 2)
        for j in range(1, 40):
            c2 = c + (mid - c) * Fr(1, 10**(40 - j))
            if p.quantities(c2)[3] > 0:
                c = c2
                break
    kappa, theta, A, low = p.proof_constants(c)
    return p.cond_star(), kappa > 0, is_pd(p.Qmat(u, S, h, c, A)), p.Phi(u, S, h, c) >= u * kappa


def exact_recheck_vd(x, delta_zero, r2_zero):
    m = model(x[:9], delta_zero, r2_zero)
    p = P2(Fr(m["mu"]), Fr(m["delta"]), Fr(m["r1"]), Fr(m["r2"]), Fr(m["mu"]) * Fr(m["N"]), Fr(m["b"]),
           Fr(m["Rq"]), Fr(m["beta"]), Fr(m["mu_v"]))
    k = 0
    while not p.cond_star() and k < 200:
        p = P2(p.mu, p.delta, p.r1, p.r2, p.Lh, p.b, p.Rq, p.beta, p.mu_v * (1 + Fr(1, 10**13)))
        k += 1
    I, S, R, u, h, rho, c = unpack(m, x[9:], reach=True)
    c = Fr(c)
    if p.quantities(c)[3] <= 0:
        lo, hi = p.c_roots()
        mid = Fr((lo + hi) / 2)
        for j in range(1, 40):
            c2 = c + (mid - c) * Fr(1, 10**(40 - j))
            if p.quantities(c2)[3] > 0:
                c = c2
                break
    kappa, theta, A, low = p.proof_constants(c)
    I = min(Fr(I), p.N); S = min(Fr(S), p.N - I); R = min(Fr(R), p.N - I - S)
    rho = min(Fr(rho), p.H, p.M / I); Z = rho * I; X = p.M - Z
    if I == p.Is and S == p.Ss and R == p.Rs:
        return p.cond_star(), kappa > 0, True
    return p.cond_star(), kappa > 0, p.Vdot(S, I, R, X, Z, c, A) < 0


def run():
    t0 = time.time()
    rng = np.random.default_rng(2028)
    bounds = PB + SB
    lo = np.array([b[0] for b in bounds], float)
    hi = np.array([b[1] for b in bounds], float)
    variants = [("delta>0", False, False), ("delta=0", True, False), ("r2=0", False, True), ("delta=r2=0", True, True)]
    print("[corner sweep]", flush=True)
    for name, dz, rz in variants:
        best = (np.inf, None)
        fun = make_obj("QF", dz, rz)
        sc = [(-30, 1, 0, 1, 0), (-30, 1, 0, 1, 1), (-30, 1, 0, 0, .5), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1),
              (-0.3, 1, 0, 0, 0), (-0.3, 1, 0, 1, 1), (-1, .5, .5, 1, .5), (-6, 1, 0, 1, 1 - 1e-9)]
        for corner in itertools.product(*[(b[0], b[1]) for b in PB]):
            for s in sc:
                v = fun(np.array(list(corner) + list(s), float))
                if v < best[0]:
                    best = (v, np.array(list(corner) + list(s), float))
        print(f"   {name:10s}: min scaled lambda_min = {best[0]:.3e}   exact re-check (cond*, kappa>0, PD, Phi>=u kappa) = "
              f"{exact_recheck(best[1], dz, rz)}  ({time.time()-t0:.0f}s)", flush=True)
    for name, dz, rz in variants:
        for kind in ("QF", "VD"):
            fun = make_obj(kind, dz, rz)
            bestv, bestx = np.inf, None
            for k in range(150):
                x0 = lo + (hi - lo) * rng.random(len(lo))
                if k % 3 == 0:
                    x0[8] = -14 + 2 * rng.random(); x0[9] = -30 + 25 * rng.random()
                    x0[10] = 1 - 1e-3 * rng.random(); x0[12] = 1 - 1e-3 * rng.random()
                r = minimize(fun, x0, method="L-BFGS-B", bounds=bounds, options=dict(maxiter=300))
                if r.fun < bestv:
                    bestv, bestx = r.fun, r.x
            for seed in (1, 2):
                r = differential_evolution(fun, bounds, seed=seed, popsize=30, maxiter=400, tol=1e-12,
                                           mutation=(0.5, 1.0), recombination=0.9, polish=True)
                if r.fun < bestv:
                    bestv, bestx = r.fun, r.x
            r = differential_evolution(fun, PB[:8] + [(-14, -12)] + SB, seed=5, popsize=30, maxiter=400, tol=1e-12)
            thr = r.fun
            msg = f"   {name:10s} {kind}: best objective {bestv:.3e}; pinned at threshold (eps<=1e-12): {thr:.3e}"
            if kind == "QF":
                msg += f"; exact re-check of best = {exact_recheck(bestx, dz, rz)}"
            else:
                msg += f"; exact re-check of best (cond*, kappa>0, exact V'<0) = {exact_recheck_vd(bestx, dz, rz)}"
            print(msg + f"  ({time.time()-t0:.0f}s)", flush=True)
    print("[positive control: mu_v = T(1 - 0.9*10^s), i.e. BELOW the (*) threshold]")
    for name, dz, rz in variants[:2]:
        fun = make_obj("QF", dz, rz, below=True)
        r = differential_evolution(fun, PB[:8] + [(-3, 0)] + SB, seed=9, popsize=30, maxiter=300, tol=1e-12)
        print(f"   {name:10s}: min scaled lambda_min = {r.fun:.3e} "
              f"({'violation found: searcher not blind' if r.fun < 0 else 'no violation found'})", flush=True)
    print(f"total {time.time()-t0:.0f}s")


if __name__ == "__main__":
    np.seterr(all="ignore")
    run()
