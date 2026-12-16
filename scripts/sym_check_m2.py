"""M2, part A4: exact symbolic checks for the FINAL theorem (delta >= 0, r2 >= 0, condition (*)).

Every line prints OK or FAIL; exit code 1 if anything fails.
Run:  python scripts/sym_check_m2.py
"""
import sys
import sympy as sp

FAILS = []


def is_zero(expr):
    num, _ = sp.fraction(sp.cancel(sp.together(expr)))
    num = sp.expand(num)
    if num == 0:
        return True, 0
    num2 = sp.simplify(sp.radsimp(num))
    return num2 == 0, num2


def check(name, expr):
    ok, e = is_zero(expr)
    print(f"[{'OK' if ok else 'FAIL'}] {name}" + ("" if ok else f"   residual = {e}"))
    if not ok:
        FAILS.append(name)


# ---------------------------------------------------------------- parameters (delta, r2 >= 0 allowed)
Lv, beta, beta_h, mu, mu_v, r1 = sp.symbols("Lambda_v beta beta_h mu mu_v r1", positive=True)
delta, r2 = sp.symbols("delta r2", nonnegative=True)
a = mu + delta + r1
g = mu + r2
M = Lv / mu_v
b = beta_h / mu_v
K = beta * b * M
D = K + a * b
G = K * g / r1
dm = delta / mu + r1 / g
F = D + K * dm

# equilibrium parametrised by I* (bijective with Lambda_h when Rq > 1)
Is = sp.symbols("I_s", positive=True)
Ss = a * (1 + b * Is) / K
Rs = r1 * Is / g
Zs = b * M * Is / (1 + b * Is)
Xs = M - Zs
Lh = mu * (Ss + Is + Rs) + delta * Is
N = Lh / mu
Rq = beta * beta_h * N * M / (a * mu_v)

S, I, R, X, Z = sp.symbols("S I R X Z", positive=True)
state = [S, I, R, X, Z]
f = [Lh - beta * Z * S - mu * S + r2 * R,
     beta * Z * S - a * I,
     r1 * I - g * R,
     Lv - beta_h * X * I - mu_v * X,
     beta_h * X * I - mu_v * Z]


def ddt(e):
    return sum(sp.diff(e, v) * fv for v, fv in zip(state, f))


eq = {S: Ss, I: Is, R: Rs, X: Xs, Z: Zs}
for k, fv in enumerate(f):
    check(f"E* is an equilibrium: f[{k}] = 0", fv.subs(eq))
check("Rq = K N / a", Rq - K * N / a)
c1 = 1 + delta / mu + r1 / g
check("I* = a(Rq - 1)/(K(1 + delta/mu + r1/g) + a b)", Is - a * (Rq - 1) / (K * c1 + a * b))

W = S + I + R - (Ss + Is + Rs)
Y = R - Rs
z = I - Is
u = 1 + b * I
tau = X + Z - M
rho = Z / I
phi = rho - b * M / u
h = rho - b**2 * M * I / u**2
q = ddt(I) / I

check("(2a) W' = -mu W - delta z", ddt(W) - (-mu * W - delta * z))
check("(2b) Y' = r1 z - g Y", ddt(Y) - (r1 * z - g * Y))
check("(2c) tau' = -mu_v tau", ddt(tau) - (-mu_v * tau))
check("(3) q = beta S phi + [K(W-Y) - D z]/u", q - (beta * S * phi + (K * (W - Y) - D * z) / u))
check("(4) phi' = -mu_v u phi - h q + beta_h tau", ddt(phi) - (-mu_v * u * phi - h * q + beta_h * tau))
check("rho' = beta_h X - mu_v rho - rho q", ddt(rho) - (beta_h * X - mu_v * rho - rho * q))
check("q = beta S rho - a", q - (beta * S * rho - a))
check("lower bound of h: b^2 M I/u^2 = b M (u-1)/u^2", b**2 * M * I / u**2 - b * M * (u - 1) / u**2)

# (5') with a FREE weight A on W^2 (works for delta >= 0)
A = sp.symbols("A", positive=True)
bracket = I - Is - Is * sp.log(I / Is) + b / 2 * (I - Is) ** 2
check("d(bracket)/dI = u z / I", sp.diff(bracket, I) - u * z / I)
V0A = A / 2 * W**2 + K / (2 * r1) * Y**2 + bracket
check("(5') V0_A' = -A mu W^2 - G Y^2 - D z^2 + (K - A delta) W z + u beta S z phi",
      ddt(V0A) - (-A * mu * W**2 - G * Y**2 - D * z**2 + (K - A * delta) * W * z + u * beta * S * z * phi))

# full -V' with c
c = sp.symbols("c", positive=True)
VA = V0A + c / 2 * phi**2
minusVp = (A * mu * W**2 + G * Y**2 + D * z**2 - (K - A * delta) * W * z + c * mu_v * u * phi**2
           + c * h * beta * S * phi**2 + (c * h / u) * phi * (K * (W - Y) - D * z) - u * beta * S * z * phi
           - c * beta_h * phi * tau)
check("-V_A' formula (any A > 0, delta >= 0)", -ddt(VA) - minusVp)

# ---------------------------------------------------------------- quadratic form, abstract coefficients
zz, WW, YY, pp, uu, SS, hh = sp.symbols("zz WW YY pp uu SS hh", real=True)
Bc = c * hh * D / uu + uu * beta * SS          # z-phi coupling
al = c * hh * K / uu                           # W-phi and Y-phi coupling
Phi = c * mu_v * uu + c * hh * beta * SS / 2 - c**2 * hh**2 * F / (4 * uu**2) - uu**2 * beta**2 * SS**2 / (4 * D)

# delta > 0, A = K/delta, P = K mu/delta
dpos = sp.symbols("d_pos", positive=True)
sub_dpos = {delta: dpos}
P = K * mu / delta
Qpos = (D * zz**2 + P * WW**2 + G * YY**2 + (c * mu_v * uu + c * hh * beta * SS) * pp**2
        + al * pp * (WW - YY) - Bc * zz * pp)
# Q equals -V' (tau ignored) when A = K/delta and (z,W,Y,phi,u,S,h) are the state functions
stat = {zz: z, WW: W, YY: Y, pp: phi, uu: u, SS: S, hh: h}
check("delta>0, A=K/delta: -V' + c beta_h phi tau = Q(z,W,Y,phi)",
      (minusVp + c * beta_h * phi * tau).subs(A, K / delta).subs(sub_dpos) - Qpos.subs(stat).subs(sub_dpos))
SOS = (D * (zz - Bc * pp / (2 * D)) ** 2 + P * (WW + al * pp / (2 * P)) ** 2
       + G * (YY - al * pp / (2 * G)) ** 2 + Phi * pp**2)
check("delta>0: Q = D(z - B phi/2D)^2 + P(W + al phi/2P)^2 + G(Y - al phi/2G)^2 + Phi phi^2",
      (Qpos - SOS).subs(sub_dpos))

# delta = 0, free A
Q0 = (A * mu * WW**2 - K * WW * zz + D * zz**2 + G * YY**2 + (c * mu_v * uu + c * hh * beta * SS) * pp**2
      + al * pp * (WW - YY) - Bc * zz * pp)
check("delta=0: -V_A' + c beta_h phi tau = Q0(z,W,Y,phi)",
      (minusVp + c * beta_h * phi * tau).subs(delta, 0) - Q0.subs(stat).subs(delta, 0))
Rest0 = D * (zz - Bc * pp / (2 * D)) ** 2 + G * (YY - al * pp / (2 * G)) ** 2 + Phi * pp**2
check("delta=0: Q0 = A mu W^2 - W(K z - al phi) + [D(..)^2 + G(..)^2 + Phi|_{delta=0} phi^2]",
      (Q0 - (A * mu * WW**2 - WW * (K * zz - al * pp) + Rest0)).subs(delta, 0))
vv = sp.symbols("vv", real=True)
check("W-absorption: A mu W^2 - W v - (A mu/2) W^2 + v^2/(2 A mu) = (A mu/2)(W - v/(A mu))^2",
      A * mu * WW**2 - WW * vv - A * mu / 2 * WW**2 + vv**2 / (2 * A * mu) - A * mu / 2 * (WW - vv / (A * mu)) ** 2)
check("(K z - al phi)^2 <= 2K^2 z^2 + 2 al^2 phi^2  [difference = (K z + al phi)^2]",
      2 * K**2 * zz**2 + 2 * al**2 * pp**2 - (K * zz - al * pp) ** 2 - (K * zz + al * pp) ** 2)

# Phi is concave in h
check("d^2 Phi/dh^2 = -c^2 F/(2 u^2)", sp.diff(Phi, hh, 2) + c**2 * F / (2 * uu**2))

# ---------------------------------------------------------------- elementary bounds
x, w, Sv, Nv, bb = sp.symbols("x w S_ N_ b_", positive=True)
check("4/27 - x/(1+x)^3 = (2x-1)^2 (x+4) / (27 (1+x)^3)",
      sp.Rational(4, 27) - x / (1 + x) ** 3 - (2 * x - 1) ** 2 * (x + 4) / (27 * (1 + x) ** 3))
check("4w^3/(27b^2) - (w - bS)S^2 = (3bS - 2w)^2 (3bS + w)/(27 b^2)",
      4 * w**3 / (27 * bb**2) - (w - bb * Sv) * Sv**2 - (3 * bb * Sv - 2 * w) ** 2 * (3 * bb * Sv + w) / (27 * bb**2))
check("N^2 - (1 + bN - bS) S^2 = (N - S)(N + S - b S^2)",
      Nv**2 - (1 + bb * Nv - bb * Sv) * Sv**2 - (Nv - Sv) * (Nv + Sv - bb * Sv**2))
check("psi continuous at x = 2: 4*27/(27*4) = 1", sp.Rational(4) * 3**3 / (27 * 4) - 1)
check("psi(x) <= 1+x for x >= 2: 27x^2 - 4(1+x)^2 = 23(x-2)^2 + 84(x-2) + 72 >= 0",
      27 * x**2 - 4 * (1 + x) ** 2 - (23 * (x - 2) ** 2 + 84 * (x - 2) + 72))
check("  ... and (1+x) - 4(1+x)^3/(27x^2) = (1+x)(27x^2 - 4(1+x)^2)/(27x^2)",
      (1 + x) - 4 * (1 + x) ** 3 / (27 * x**2) - (1 + x) * (27 * x**2 - 4 * (1 + x) ** 2) / (27 * x**2))
check("theta-split: (x-y)^2 - theta x^2 + theta/(1-theta) y^2 = (1-theta)(x - y/(1-theta))^2",
      (sp.Symbol("X1") - sp.Symbol("Y1")) ** 2 - sp.Symbol("th") * sp.Symbol("X1") ** 2
      + sp.Symbol("th") / (1 - sp.Symbol("th")) * sp.Symbol("Y1") ** 2
      - (1 - sp.Symbol("th")) * (sp.Symbol("X1") - sp.Symbol("Y1") / (1 - sp.Symbol("th"))) ** 2)

# ---------------------------------------------------------------- choice of c and the closed form (*)
Hs, Psi = sp.symbols("H Psi", positive=True)
Gc = c * Hs**2 * F / 4 + beta**2 * Psi / (4 * D * c)
cst = (beta / Hs) * sp.sqrt(Psi / (D * F))
check("dGc/dc = 0 at c*", sp.diff(Gc, c).subs(c, cst))
check("Gc(c*) = (beta H/2) sqrt(Psi F/D)", Gc.subs(c, cst) - beta * Hs / 2 * sp.sqrt(Psi * F / D))
psi_ = sp.symbols("psi", positive=True)
Hval = beta_h * M / (mu_v - a)
Lam = sp.sqrt(psi_ * F / D) / 2
check("(beta H/2) sqrt(N^2 psi F/D) = mu_v a Rq Lam/(mu_v - a)  [H = beta_h M/(mu_v - a)]",
      beta * Hval / 2 * N * sp.sqrt(psi_ * F / D) - mu_v * a * Rq * Lam / (mu_v - a))
check("(2/27) b M beta N = (2/27) a Rq", sp.Rational(2, 27) * b * M * beta * N - sp.Rational(2, 27) * a * Rq)
xx, al_, be_, t = sp.symbols("x alpha beta' t", nonnegative=True)
check("p(x) = (x-1)(x-alpha) - x beta' at x = 1+alpha+beta'+t equals alpha + alpha t + beta' t + t + t^2",
      ((xx - 1) * (xx - al_) - xx * be_).subs(xx, 1 + al_ + be_ + t) - (al_ + al_ * t + be_ * t + t + t**2))
check("mu_v - (2/27) a Rq - mu_v a Rq Lam/(mu_v - a) = a/(x-1) * [(x-1)(x - 2Rq/27) - x Rq Lam], x = mu_v/a",
      (mu_v - sp.Rational(2, 27) * a * Rq - mu_v * a * Rq * Lam / (mu_v - a))
      - a / (mu_v / a - 1) * ((mu_v / a - 1) * (mu_v / a - 2 * Rq / 27) - (mu_v / a) * Rq * Lam))

# (1) implies (*):  Lam^2 <= s^2/2 where s^2 = (1+bN)(1 + K dm/(2D)), using psi <= 1 + bN
s2 = (1 + b * N) * (1 + K * dm / (2 * D))
check("(1+bN)(1 + K dm/D)/4 = s^2/2 - (1+bN)/4  (so Lam^2 <= s^2/2 when psi <= 1+bN)",
      (1 + b * N) * (F / D) / 4 - (s2 / 2 - (1 + b * N) / 4))

# Young for the tau term
eta, ph, ta = sp.symbols("eta ph ta", positive=True)
Cval = c**2 * beta_h**2 / (eta * mu_v)
check("Young: -eta ph^2 + c beta_h ph ta - C mu_v ta^2 + (eta/2) ph^2 + (C mu_v/2) ta^2 = -(eta/2)(ph - c beta_h ta/eta)^2",
      -eta * ph**2 + c * beta_h * ph * ta - Cval * mu_v * ta**2 + eta / 2 * ph**2 + Cval * mu_v / 2 * ta**2
      + eta / 2 * (ph - c * beta_h * ta / eta) ** 2)

print()
print("FAILED:", FAILS if FAILS else "none")
sys.exit(1 if FAILS else 0)
