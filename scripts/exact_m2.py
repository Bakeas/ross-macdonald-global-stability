"""M2, part A4: exact rational tests of the FINAL theorem (condition (*), delta >= 0, r2 >= 0).

Condition (*):  mu_v/a >= 1 + Rq (2/27 + Lam),  Lam = (1/2) sqrt( psi(bN) (1 + K(delta/mu + r1/g)/D) ),
                psi(x) = 1 (x <= 2),  4(1+x)^3/(27 x^2) (x >= 2).
Proof constants (all exact here): c with (7*) c mu_v > (2/27) c a Rq + c^2 H^2 F/4 + beta^2 Psi/(4D),
  kappa = c mu_v - (2/27) c a Rq - c^2 H^2 F/4 - beta^2 Psi/(4D) > 0,
  T = (c H D + u0 beta N)^2/(4D) + c^2 H^2 K dm/4,  theta = kappa/(kappa + 2T),
  delta > 0:  A = K/delta,   Q >= theta(D z^2 + P W^2 + G Y^2) + (kappa/2) phi^2
  delta = 0:  A = max(2K^2/(theta D mu), 4 c^2 H^2 K^2/(kappa mu)),
              Q >= (theta D/2) z^2 + (A mu/2) W^2 + theta G Y^2 + (kappa/4) phi^2.
Tested exactly at many states (incl. extremes): (i) Phi >= u kappa, (ii) Q positive definite,
(iii) Q minus HALF the claimed lower bound is positive definite (explicit eta), (iv) V' from the model
equals -Q and is < 0 (tau = 0), (v) on G_e (e > 0, same c): Phi >= u kappa_e on a grid of the box.
EXACT AT SAMPLES: this is evidence for the written proof, not a proof.

Run: python scripts/exact_m2.py [n_param_sets] [n_states] [seed]
"""
import math
import random
import sys
from fractions import Fraction as Fr

ONE = Fr(1)


def ldl_pivots(Amat):
    n = len(Amat)
    A = [row[:] for row in Amat]
    piv = []
    for k in range(n):
        p = A[k][k]
        piv.append(p)
        if p <= 0:
            return piv
        for i in range(k + 1, n):
            m = A[i][k] / p
            if m:
                for j in range(k + 1, n):
                    A[i][j] -= m * A[k][j]
    return piv


def is_pd(A):
    piv = ldl_pivots(A)
    return len(piv) == len(A) and all(p > 0 for p in piv)


def rat(x, den=10**12):
    return Fr(x).limit_denominator(den)


def rnd_log(rng, lo, hi, den=10**6):
    return rat(math.exp(rng.uniform(math.log(lo), math.log(hi))), den)


def psi(xv):
    return ONE if xv <= 2 else 4 * (1 + xv) ** 3 / (27 * xv**2)


class P2:
    def __init__(self, mu, delta, r1, r2, Lh, b, Rq, beta, mu_v):
        self.mu, self.delta, self.r1, self.r2 = mu, delta, r1, r2
        self.a = mu + delta + r1
        self.g = mu + r2
        self.Lh, self.N, self.b, self.Rq, self.beta, self.mu_v = Lh, Lh / mu, b, Rq, beta, mu_v
        self.K = self.a * Rq / self.N
        self.M = self.K / (beta * b)
        self.beta_h = b * mu_v
        self.Lv = mu_v * self.M
        self.D = self.K + self.a * b
        self.G = self.K * self.g / r1
        self.dm = delta / mu + r1 / self.g
        self.F = self.D + self.K * self.dm
        self.u0 = 1 + b * self.N
        c1 = 1 + delta / mu + r1 / self.g
        self.Is = self.a * (Rq - 1) / (self.K * c1 + self.a * b)
        self.Ss = self.a * (1 + b * self.Is) / self.K
        self.Rs = r1 * self.Is / self.g
        self.Zs = b * self.M * self.Is / (1 + b * self.Is)
        self.Xs = self.M - self.Zs
        self.Lam2 = psi(b * self.N) * (self.F / self.D) / 4
        if mu_v > self.a:
            self.H = self.beta_h * self.M / (mu_v - self.a)

    def cond_star(self):
        xv = self.mu_v / self.a
        lhs = xv - 1 - 2 * self.Rq / 27
        return lhs >= 0 and lhs * lhs >= self.Rq**2 * self.Lam2

    def T_float(self):
        return float(self.a) * (1 + float(self.Rq) * (2 / 27 + float(self.Lam2) ** 0.5))

    def quantities(self, c, e=Fr(0)):
        Ne = self.N + e
        He = self.beta_h * (self.M + e) / (self.mu_v - self.a) + e
        Psi = Ne**2 * psi(self.b * Ne)
        kappa = c * self.mu_v - Fr(2, 27) * c * self.b * self.M * self.beta * Ne - c * c * He * He * self.F / 4 \
            - self.beta**2 * Psi / (4 * self.D)
        return Ne, He, Psi, kappa

    def c_vertex(self):
        return 2 * (self.mu_v - Fr(2, 27) * self.a * self.Rq) / (self.H**2 * self.F)

    def c_roots(self):
        A2 = float(self.H**2 * self.F / 4)
        B1 = float(self.mu_v - Fr(2, 27) * self.a * self.Rq)
        C0 = float(self.beta**2 * self.N**2 * psi(self.b * self.N) / (4 * self.D))
        d = B1 * B1 - 4 * A2 * C0
        return (B1 - d**0.5) / (2 * A2), (B1 + d**0.5) / (2 * A2)

    def Phi(self, u, S, h, c):
        return c * self.mu_v * u + c * h * self.beta * S / 2 - c * c * h * h * self.F / (4 * u * u) \
            - u * u * self.beta**2 * S * S / (4 * self.D)

    def Qmat(self, u, S, h, c, A):
        D, K, G, mu = self.D, self.K, self.G, self.mu
        Bc = c * h * D / u + u * self.beta * S
        al = c * h * K / u
        dd = c * self.mu_v * u + c * h * self.beta * S
        WW = A * mu                          # = P = K mu/delta when A = K/delta
        Wz = -(K - A * self.delta) / 2       # 0 when A = K/delta
        return [[D, Wz, 0, -Bc / 2], [Wz, WW, 0, al / 2], [0, 0, G, -al / 2], [-Bc / 2, al / 2, -al / 2, dd]]

    def proof_constants(self, c):
        _, H, Psi, kappa = self.quantities(c)
        T = (c * H * self.D + self.u0 * self.beta * self.N) ** 2 / (4 * self.D) + c * c * H * H * self.K * self.dm / 4
        theta = kappa / (kappa + 2 * T)
        if self.delta > 0:
            A = self.K / self.delta
            low = [theta * self.D, theta * A * self.mu, theta * self.G, kappa / 2]
        else:
            A = max(2 * self.K**2 / (theta * self.D * self.mu), 4 * c * c * H * H * self.K**2 / (kappa * self.mu))
            low = [theta * self.D / 2, A * self.mu / 2, theta * self.G, kappa / 4]
        return kappa, theta, A, low

    def f(self, S, I, R, X, Z):
        return (self.Lh - self.beta * Z * S - self.mu * S + self.r2 * R, self.beta * Z * S - self.a * I,
                self.r1 * I - self.g * R, self.Lv - self.beta_h * X * I - self.mu_v * X,
                self.beta_h * X * I - self.mu_v * Z)

    def Vdot(self, S, I, R, X, Z, c, A):
        dS, dI, dR, dX, dZ = self.f(S, I, R, X, Z)
        W = S + I + R - (self.Ss + self.Is + self.Rs)
        Y = R - self.Rs
        u = 1 + self.b * I
        phi = Z / I - self.b * self.M / u
        dbr = (1 - self.Is / I + self.b * (I - self.Is)) * dI
        dphi = dZ / I - Z * dI / I**2 + self.b**2 * self.M * dI / u**2
        return A * W * (dS + dI + dR) + self.K / self.r1 * Y * dR + dbr + c * phi * dphi


def make_params(rng, fam, eps):
    if fam in ("generic", "delta0", "r20", "delta0r20"):
        mu = rnd_log(rng, 1e-3, 1); delta = rnd_log(rng, 1e-3, 10); r1 = rnd_log(rng, 1e-3, 10)
        r2 = rnd_log(rng, 1e-3, 10); Lh = rnd_log(rng, 1e-2, 1e3); b = rnd_log(rng, 1e-4, 1e2)
        Rq = 1 + rnd_log(rng, 1e-4, 50); beta = rnd_log(rng, 1e-3, 10)
        if fam in ("delta0", "delta0r20"):
            delta = Fr(0)
        if fam in ("r20", "delta0r20"):
            r2 = Fr(0)
    elif fam == "extreme":
        pick = lambda lo, hi: rat(rng.choice([lo, hi, (lo * hi) ** 0.5]), 10**12)
        mu = pick(1e-5, 1e1); delta = rng.choice([Fr(0), pick(1e-6, 1e2)]); r1 = pick(1e-6, 1e2)
        r2 = rng.choice([Fr(0), pick(1e-6, 1e2)]); Lh = pick(1e-3, 1e4); b = pick(1e-6, 1e4)
        Rq = 1 + pick(1e-8, 1e3); beta = pick(1e-4, 1e3)
    elif fam == "malaria":
        mu = rnd_log(rng, 1 / 25000, 1 / 10000); delta = rnd_log(rng, 1e-4, 1e-2)
        r1 = rnd_log(rng, 1 / 300, 1 / 20); r2 = rnd_log(rng, 1 / 1000, 1 / 50)
        Lh = mu * rnd_log(rng, 100, 1e4); b = rnd_log(rng, 1e-4, 1e-1); Rq = 1 + rnd_log(rng, 0.01, 50)
        beta = rnd_log(rng, 1e-3, 1)
    elif fam == "bN_near_2":
        mu = rnd_log(rng, 1e-2, 1); delta = rnd_log(rng, 1e-2, 1); r1 = rnd_log(rng, 1e-2, 1)
        r2 = rnd_log(rng, 1e-2, 1); Lh = rnd_log(rng, 1e-1, 10); Rq = 1 + rnd_log(rng, 0.01, 10)
        beta = rnd_log(rng, 1e-2, 1)
        b = (2 + rng.choice([Fr(-1, 10**9), Fr(0), Fr(1, 10**9)])) * mu / Lh
    else:
        raise ValueError(fam)
    p = P2(mu, delta, r1, r2, Lh, b, Rq, beta, ONE)
    mu_v = rat(p.T_float() * (1 + eps), 10**15)
    for _ in range(300):
        p = P2(mu, delta, r1, r2, Lh, b, Rq, beta, mu_v)
        if p.cond_star():
            return p
        mu_v = mu_v * (1 + Fr(1, 10**14)) + Fr(1, 10**16)
    raise RuntimeError("could not satisfy (*)")


def states(p, rng, n):
    N, H, M, Is = p.N, p.H, p.M, p.Is
    out = []
    Ivals = [N * Fr(1, 10**30), N * Fr(1, 10**12), Is * Fr(1, 10**6), Is, 10 * Is, 1000 * Is, N / 2,
             N * (1 - Fr(1, 10**9)), N]
    for I in [v for v in Ivals if 0 < v <= N]:
        u = 1 + p.b * I
        rmax = min(H, M / I)
        for S in [Fr(0), (N - I) * Fr(1, 10**20), min(p.Ss, N - I), (N - I) / 2, N - I]:
            for rr in [Fr(0), rmax * Fr(1, 10**20), min(p.b * M / u, rmax), min(p.b**2 * M * I / u**2, rmax),
                       rmax / 2, rmax]:
                for Rfrac in [Fr(0), Fr(1, 2), ONE]:
                    R = (N - I - S) * Rfrac
                    out.append((S, I, R, rr))
    for _ in range(n):
        I = N * rnd_log(rng, 1e-15, 1, 10**18) if rng.random() < 0.3 else min(N, N * rat(rng.random(), 10**9) + N * Fr(1, 10**12))
        rest = N - I
        w = [rat(rng.random() ** rng.choice([1, 4, 12]), 10**9) for _ in range(3)]
        s = sum(w) or ONE
        S, R = rest * w[0] / s, rest * w[1] / s
        rr = min(H, M / I) * rat(rng.random() ** rng.choice([1, 6, 1 / 6]), 10**9)
        out.append((S, I, R, rr))
    return out


def run(n_par, n_st, seed):
    rng = random.Random(seed)
    fams = ["generic", "extreme", "malaria", "delta0", "r20", "delta0r20", "bN_near_2"]
    eps_list = [Fr(1, 10**12), Fr(1, 10**6), Fr(1, 10**3), Fr(1, 10), ONE, Fr(10)]
    tot = dict(sets=0, delta0_sets=0, r2zero_sets=0, phi_bound=0, pd=0, eta=0, vdot=0, Ge=0, uS2=0)
    bad = []
    for k in range(n_par):
        fam = fams[k % len(fams)]
        eps = eps_list[k % len(eps_list)]
        p = make_params(rng, fam, float(eps))
        assert p.cond_star() and p.Rq > 1 and p.mu_v > p.a
        tot["sets"] += 1
        tot["delta0_sets"] += (p.delta == 0)
        tot["r2zero_sets"] += (p.r2 == 0)
        cs = [p.c_vertex()]
        lo, hi = p.c_roots()
        cs += [Fr(lo + t * (hi - lo)) for t in (1e-6, 0.5, 1 - 1e-6)]
        cs = [c for c in cs if c > 0 and p.quantities(c)[3] > 0]
        assert cs
        st = states(p, rng, n_st)
        for ci, c in enumerate(cs):
            kappa, theta, A, low = p.proof_constants(c)
            for (S, I, R, rr) in st:
                u = 1 + p.b * I
                h = rr - p.b**2 * p.M * I / u**2
                if u * S * S > p.N**2 * psi(p.b * p.N):
                    bad.append(("uS^2 > Psi", fam, k))
                else:
                    tot["uS2"] += 1
                if p.Phi(u, S, h, c) >= u * kappa:
                    tot["phi_bound"] += 1
                else:
                    bad.append(("Phi < u kappa", fam, k, float(eps), float(I / p.N), float(S / p.N), float(rr)))
                Qm = p.Qmat(u, S, h, c, A)
                if is_pd(Qm):
                    tot["pd"] += 1
                else:
                    bad.append(("Q not PD", fam, k, float(eps)))
                Qe = [[Qm[i][j] - (low[i] / 2 if i == j else 0) for j in range(4)] for i in range(4)]
                if is_pd(Qe):
                    tot["eta"] += 1
                else:
                    bad.append(("explicit eta fails", fam, k, float(eps), float(I / p.N), float(S / p.N)))
                if ci == 0 and I != p.Is:
                    Z = rr * I
                    X = p.M - Z
                    Vd = p.Vdot(S, I, R, X, Z, c, A)
                    W = S + I + R - (p.Ss + p.Is + p.Rs)
                    v = [I - p.Is, W, R - p.Rs, Z / I - p.b * p.M / u]
                    Qv = sum(Qm[i][j] * v[i] * v[j] for i in range(4) for j in range(4))
                    if Vd == -Qv and Vd < 0:
                        tot["vdot"] += 1
                    else:
                        bad.append(("V' != -Q or V' >= 0", fam, k, float(eps)))
        # (v) G_e with the same c (vertex): find e > 0 with kappa_e > 0, then test the box
        c = cs[0]
        e = p.N * Fr(1, 10**3)
        while p.quantities(c, e)[3] <= 0 and e > p.N * Fr(1, 10**40):
            e /= 10
        Ne, He, Psi_e, kap_e = p.quantities(c, e)
        if kap_e > 0:
            grid = [Fr(0), Fr(1, 10**9), Fr(1, 4), Fr(1, 2), Fr(3, 4), 1 - Fr(1, 10**9), ONE]
            for tu in grid:
                u = 1 + p.b * Ne * tu
                Smax = Ne - (u - 1) / p.b
                for tS in grid:
                    S = Smax * tS
                    hlo = -p.b * p.M * (u - 1) / u**2
                    for th in grid:
                        h = hlo + (He - hlo) * th
                        if p.Phi(u, S, h, c) >= u * kap_e:
                            tot["Ge"] += 1
                        else:
                            bad.append(("G_e box: Phi < u kappa_e", fam, k))
        else:
            bad.append(("no e > 0 found", fam, k))
        print(f"set {k:3d} [{fam:9s}] eps={float(eps):.0e} delta={float(p.delta):.2g} r2={float(p.r2):.2g} "
              f"mu_v/a={float(p.mu_v / p.a):.5g} Rq={float(p.Rq):.4g} bN={float(p.b * p.N):.4g} "
              f"failures so far: {len(bad)}", flush=True)
    print("\nTOTALS:", tot)
    print("FAILURES:", len(bad))
    for x in bad[:20]:
        print("  ", x)
    return bad


if __name__ == "__main__":
    n_par = int(sys.argv[1]) if len(sys.argv) > 1 else 70
    n_st = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 11
    sys.exit(1 if run(n_par, n_st, seed) else 0)
