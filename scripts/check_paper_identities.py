"""Second, separate symbolic check of the note main.tex.

Every displayed formula of Sections 3-5 that is an algebraic identity is entered here as it is printed in the note
and compared exactly with SymPy, with all parameters symbolic. The derivatives are taken by the chain rule along the
vector field of model (1). The numbers of the worked example in Section 6.1 are recomputed at the end.
This script does not use sym_check_m2.py. It checks identities only; the inequalities are proved in the note.

Run: python scripts/check_paper_identities.py
"""
import sys
import sympy as sp

FAILS, COUNT = [], 0


def check(name, expr):
    global COUNT
    COUNT += 1
    ok = sp.simplify(expr) == 0
    print(("[OK]   " if ok else "[FAIL] ") + name)
    if not ok:
        FAILS.append(name)


beta, mu, muv, r1, b, M = sp.symbols("beta mu mu_v r_1 b M", positive=True)
delta, r2 = sp.symbols("delta r_2", nonnegative=True)
S, I, R, X, Z, Is = sp.symbols("S I R X Z I_star", positive=True)
A, c = sp.symbols("A c", positive=True)

# ---- Section 3: notation and equilibrium (N is expressed through I*, which parametrises all cases R > 1)
a, g, K = mu + delta + r1, mu + r2, beta * b * M
D = K + a * b
sigma = delta / mu + r1 / g
F = D + K * sigma
Ss, Rs = a * (1 + b * Is) / K, r1 * Is / g
Zs = b * M * Is / (1 + b * Is)
Xs = M - Zs
N = Ss + Is + Rs + delta * Is / mu
Lh, Lv, bh = mu * N, muv * M, b * muv
Rq = K * N / a


def field(S, I, R, X, Z):
    return (Lh - beta * Z * S - mu * S + r2 * R, beta * Z * S - a * I, r1 * I - g * R,
            Lv - bh * X * I - muv * X, bh * X * I - muv * Z)


for k, v in enumerate(field(Ss, Is, Rs, Xs, Zs)):
    check(f"Lemma 3.1: E* is an equilibrium, equation {k + 1}", v)
check("Lemma 3.1: I* = a(R-1)/(ab + K(1+sigma))", a * (Rq - 1) / (a * b + K * (1 + sigma)) - Is)
check("Lemma 3.1, proof: KN - a = I*(ab + K(1+sigma))", K * N - a - Is * (a * b + K * (1 + sigma)))
check("R = beta beta_h N M/(a mu_v)", Rq - beta * bh * N * M / (a * muv))
check("F/D = 1 + (K/D) sigma", F / D - 1 - K / D * sigma)

# ---- Section 5.1
dS, dI, dR, dX, dZ = field(S, I, R, X, Z)


def ddt(e):
    return sum(sp.diff(e, v) * d for v, d in ((S, dS), (I, dI), (R, dR), (X, dX), (Z, dZ)))


W, Y, z, tau, u = S + I + R - (Ss + Is + Rs), R - Rs, I - Is, X + Z - M, 1 + b * I
rho = Z / I
phi, h, q = rho - b * M / u, rho - b**2 * M * I / u**2, beta * S * rho - a
check("inverse map: S = S* + W - Y - z", S - (Ss + W - Y - z))
check("inverse map: Z = (phi + bM/u) I", Z - (phi + b * M / u) * I)
check("(4) W' = -mu W - delta z", ddt(W) + mu * W + delta * z)
check("(4) Y' = r1 z - g Y", ddt(Y) - r1 * z + g * Y)
check("(4) tau' = -mu_v tau", ddt(tau) + muv * tau)
check("q = I'/I", q - dI / I)
check("(5) q = beta S phi + (K(W-Y) - D z)/u", q - beta * S * phi - (K * (W - Y) - D * z) / u)
check("(6) rho' = beta_h X - mu_v rho - rho q", ddt(rho) - bh * X + muv * rho + rho * q)
check("(7) phi' = -mu_v u phi - h q + beta_h tau", ddt(phi) + muv * u * phi + h * q - bh * tau)
check("proof of (7): (bM/u)' = -b^2 M I q/u^2", ddt(b * M / u) + b**2 * M * I * q / u**2)

# ---- Section 5.2 and Lemma 5.3
e, Ne, t = sp.symbols("e N_e t", positive=True)
He = bh * (M + e) / (muv - a) + e
check("(8) at rho = H_e: beta_h(M+e) - (mu_v-a)H_e = -(mu_v-a)e", bh * (M + e) - (muv - a) * He + (muv - a) * e)
check("X* + Z* = M and S* + I* + R* = N - delta I*/mu", (Ss + Is + Rs) - (N - delta * Is / mu))
check("Z*/I* = bM/(1 + b I*)", Zs / Is - b * M / (1 + b * Is))
check("Lemma 5.3(2): h = rho - bM(u-1)/u^2", h - rho + b * M * (u - 1) / u**2)
check("Lemma 5.3(2): u^2 - 4(u-1) = (u-2)^2", t**2 - 4 * (t - 1) - (t - 2) ** 2)
check("Lemma 5.3(4): 4u^3 - 27(u-1) = (2u-3)^2 (u+3)", 4 * t**3 - 27 * (t - 1) - (2 * t - 3) ** 2 * (t + 3))
f = (1 + b * (Ne - S)) * S**2
check("Lemma 5.3(3), bN_e <= 2: N_e^2 - f(S) = (N_e-S)(N_e+S-bS^2)", Ne**2 - f - (Ne - S) * (Ne + S - b * S**2))
check("Lemma 5.3(3), bN_e <= 2: lower bound with bS^2 -> 2S is (N_e-S)^2", (Ne - S) * (Ne + S - 2 * S) - (Ne - S) ** 2)
w = 1 + b * Ne
check("Lemma 5.3(3), bN_e > 2: 4w^3/(27b^2) - (w-bS)S^2 = (3bS-2w)^2 (3bS+w)/(27b^2)",
      4 * w**3 / (27 * b**2) - (w - b * S) * S**2 - (3 * b * S - 2 * w) ** 2 * (3 * b * S + w) / (27 * b**2))
check("Lemma 5.3(3): f(S) = (w - bS) S^2", f - (w - b * S) * S**2)
check("Lemma 5.3(3): 4w^3/(27b^2) = N_e^2 psi(bN_e)",
      4 * w**3 / (27 * b**2) - Ne**2 * 4 * (1 + b * Ne) ** 3 / (27 * (b * Ne) ** 2))
check("psi is continuous at 2", sp.Rational(4 * 27, 27 * 4) - 1)
check("log-derivative of psi: 3/(1+x) - 2/x", sp.diff(sp.log(4 * (1 + t) ** 3 / (27 * t**2)), t) - 3 / (1 + t) + 2 / t)
check("3/(1+x) - 2/x = (x-2)/(x(1+x))", 3 / (1 + t) - 2 / t - (t - 2) / (t * (1 + t)))

# ---- Section 5.3
J = I - Is - Is * sp.log(I / Is) + b / 2 * (I - Is) ** 2
check("J'(I) = u z/I", sp.diff(J, I) - u * z / I)
V0 = A / 2 * W**2 + K / (2 * r1) * Y**2 + J
G = K * g / r1
check("(10) V0'", ddt(V0) - (-A * mu * W**2 - G * Y**2 - D * z**2 + (K - A * delta) * W * z + u * beta * S * z * phi))
alpha, gamma = c * h * K / u, c * h * D / u + u * beta * S
QA = (D * z**2 + A * mu * W**2 + G * Y**2 + (c * muv * u + c * h * beta * S) * phi**2 - (K - A * delta) * W * z
      + alpha * phi * (W - Y) - gamma * z * phi)
check("(11) -V' = Q_A - c beta_h phi tau", -ddt(V0 + c / 2 * phi**2) - QA + c * bh * phi * tau)

# abstract symbols for the quadratic form
zz, WW, YY, pp, hh, uu, dp = sp.symbols("z_ W_ Y_ phi_ h_ u_ delta_p", positive=True)
ap = mu + dp + r1
Dp = K + ap * b
sp_ = dp / mu + r1 / g
Fp = Dp + K * sp_
P = K * mu / dp
al, ga = c * hh * K / uu, c * hh * Dp / uu + uu * beta * S
Phi = c * muv * uu + c * hh * beta * S / 2 - c**2 * hh**2 * Fp / (4 * uu**2) - uu**2 * beta**2 * S**2 / (4 * Dp)
QK = (Dp * zz**2 + P * WW**2 + G * YY**2 + (c * muv * uu + c * hh * beta * S) * pp**2 + al * pp * (WW - YY) - ga * zz * pp)
check("delta > 0, A = K/delta: the Wz term vanishes", K - (K / dp) * dp)
check("1/P + 1/G = sigma/K", 1 / P + 1 / G - sp_ / K)
check("(13) the two forms of Phi agree",
      c * muv * uu + c * hh * beta * S - ga**2 / (4 * Dp) - al**2 / 4 * (1 / P + 1 / G) - Phi)
check("(12) sum of squares", QK - Dp * (zz - ga * pp / (2 * Dp)) ** 2 - P * (WW + al * pp / (2 * P)) ** 2
      - G * (YY - al * pp / (2 * G)) ** 2 - Phi * pp**2)

# ---- Section 5.4
H_, Psi = sp.symbols("H_e Psi_e", positive=True)
kap = c * muv - sp.Rational(2, 27) * c * beta * b * M * Ne - c**2 * H_**2 * Fp / 4 - beta**2 * Psi / (4 * Dp)
check("Lemma 5.4: Phi - u kappa_e", Phi - uu * kap
      - (c * beta * (hh * S / 2 + sp.Rational(2, 27) * uu * b * M * Ne)
         + c**2 * Fp / 4 * (uu * H_**2 - hh**2 / uu**2) + uu * beta**2 / (4 * Dp) * (Psi - uu * S**2)))
x, Rs_, Lam, as_, Ns, psi = sp.symbols("x R_s Lambda a_s N_s psi", positive=True)
muvx = as_ * x                                  # x = mu_v/a
B1 = muvx - sp.Rational(2, 27) * as_ * Rs_
Fs, Ds, bts = sp.symbols("F_s D_s beta_s", positive=True)
Hx = sp.symbols("H_x", positive=True)
cs = 2 * B1 / (Hx**2 * Fs)
check("Lemma 5.5: kappa_0(c) = B1^2/(H^2 F) - beta^2 Psi_0/(4D)",
      cs * B1 - cs**2 * Hx**2 * Fs / 4 - B1**2 / (Hx**2 * Fs))
check("Lemma 5.5: beta b M N = K N = a R", beta * b * M * N - a * Rq)
check("Lemma 5.5: beta H N = a R x/(x-1)",
      (beta * (bh * M / (muv - a)) * N) - a * Rq * (muv / a) / (muv / a - 1))
check("Lemma 5.5: beta H N Lambda squared = H^2 F beta^2 N^2 psi/(4D)",
      (bts * Hx * Ns) ** 2 * (sp.sqrt(psi * Fs / Ds) / 2) ** 2 - Hx**2 * Fs * bts**2 * Ns**2 * psi / (4 * Ds))
y = x - 1 - sp.Rational(2, 27) * Rs_
check("Lemma 5.5: B1 = a(y+1)", B1 - as_ * (y + 1))
check("Lemma 5.5: (x - 2R/27)(x-1) = x y + 2R/27", (x - sp.Rational(2, 27) * Rs_) * (x - 1) - x * y - sp.Rational(2, 27) * Rs_)

# ---- Section 5.5
p, r, th, T, kp = sp.symbols("p r theta T kappa", positive=True)
check("(p-r)^2 - theta p^2 + theta/(1-theta) r^2 = (sqrt(1-theta) p - r/sqrt(1-theta))^2",
      sp.expand((p - r) ** 2 - th * p**2 + th / (1 - th) * r**2 - ((1 - th) * p**2 - 2 * p * r + r**2 / (1 - th))))
check("theta/(1-theta) = kappa/(2T) for theta = kappa/(kappa+2T)",
      (kp / (kp + 2 * T)) / (1 - kp / (kp + 2 * T)) - kp / (2 * T))
v = sp.symbols("v", real=True)
check("Young: A mu W^2 - W v - (A mu/2) W^2 + v^2/(2 A mu) = (A mu/2)(W - v/(A mu))^2",
      A * mu * WW**2 - WW * v - A * mu / 2 * WW**2 + v**2 / (2 * A * mu) - A * mu / 2 * (WW - v / (A * mu)) ** 2)
F0, D0, a0 = K + (mu + r1) * b + K * r1 / g, K + (mu + r1) * b, mu + r1
al0, ga0 = c * hh * K / uu, c * hh * D0 / uu + uu * beta * S
Phi0 = c * muv * uu + c * hh * beta * S / 2 - c**2 * hh**2 * F0 / (4 * uu**2) - uu**2 * beta**2 * S**2 / (4 * D0)
check("Lemma 5.6(2), delta = 0: completing the squares in z and Y",
      D0 * zz**2 + G * YY**2 + (c * muv * uu + c * hh * beta * S) * pp**2 - al0 * pp * YY - ga0 * zz * pp
      - D0 * (zz - ga0 * pp / (2 * D0)) ** 2 - G * (YY - al0 * pp / (2 * G)) ** 2 - Phi0 * pp**2)

# ---- Section 5.6
eta, ta = sp.symbols("eta tau_", positive=True)
C = c**2 * bh**2 / (eta * muv)
check("(15): the second inequality is a square",
      (-eta / 2 * pp**2 - C * muv / 2 * ta**2) - (-eta * pp**2 + c * bh * pp * ta - C * muv * ta**2)
      - (eta / 2) * (pp - c * bh * ta / eta) ** 2)

print(f"\n{COUNT} checks, failed: {FAILS if FAILS else 'none'}")

# ---- Section 6.1, recomputed in 30-digit arithmetic
mp = lambda s: sp.Float(s, 30)
mu_, de_, r1_, r2_ = 1 / mp(18250), mp("0.001"), mp(1) / 20, mp(1) / 180
a_, g_, N_, M_, b_ = mu_ + de_ + r1_, mu_ + r2_, mp(1000), mp(5000), mp("0.001")
be_ = 4 * a_ / (N_ * b_ * M_)
K_ = be_ * b_ * M_
D_ = K_ + a_ * b_
s_ = de_ / mu_ + r1_ / g_
L_ = sp.sqrt(1 + K_ / D_ * s_) / 2
I_ = a_ * 3 / (a_ * b_ + K_ * (1 + s_))
Z_ = b_ * M_ * I_ / (1 + b_ * I_)
print("\nSection 6.1: beta =", be_.n(6), " a =", a_.n(5), " bN =", (b_ * N_).n(5), " K/D =", (K_ / D_).n(5),
      " delta/mu =", (de_ / mu_).n(6), " r1/g =", (r1_ / g_).n(5), " Lambda =", L_.n(5))
thr = 1 + 4 * (mp(2) / 27 + L_)
print("  right side of (*) =", thr.n(5), " mu_v/a =", (1 / a_).n(5), " longest covered life span =", (1 / (thr * a_)).n(4))
print("  E* =", [x_.n(6) for x_ in (a_ * (1 + b_ * I_) / K_, I_, r1_ * I_ / g_, M_ - Z_, Z_)])
sys.exit(1 if FAILS else 0)
