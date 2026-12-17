"""Exact checks (SymPy) of the identities of the note, version 3.0.0, as they are printed there.

Usage:  python check_identities.py

The vector field is built from the five equations (scaled system).  Equation and lemma names refer to the note.
No floating point is used.
"""
import sympy as sp

ok_all = True


def check(name, expr):
    global ok_all
    ok = sp.expand(sp.numer(sp.together(expr))) == 0
    ok_all &= ok
    print("%-5s %s" % (ok, name))


# ---------------------------------------------------------------- model, scaling and equilibrium
Lh, Lv, be, bh_, mu, mv, de, r1_, r2_ = sp.symbols("L_h L_v beta beta_h mu mu_v delta r_1 r_2", positive=True)
a = mu + de + r1_
N_, M_, b = Lh / mu, Lv / mv, bh_ / mv
K = be * b * M_
ka = de / mu + r1_ / (mu + r2_)
Rq = K * N_ / a
check("R = beta beta_h L_h L_v/(mu mu_v^2 a)", Rq - be * bh_ * Lh * Lv / (mu * mv**2 * a))
Ie = a * (Rq - 1) / (a * b + K * (1 + ka))
Se, Re = a * (1 + b * Ie) / K, r1_ * Ie / (mu + r2_)
Ze = b * M_ * Ie / (1 + b * Ie)
Xe = M_ - Ze
for k, e in enumerate([Lh - be * Ze * Se - mu * Se + r2_ * Re, be * Ze * Se - a * Ie, r1_ * Ie - (mu + r2_) * Re,
                       Lv - bh_ * Xe * Ie - mv * Xe, bh_ * Xe * Ie - mv * Ze]):
    check("Lemma 3.1, equation %d at E*" % (k + 1), e)
S, I, R, X, Z = sp.symbols("S I R X Z", positive=True)
d_, p1_, p2_, m_, ah_ = de / mu, r1_ / mu, r2_ / mu, mv / mu, 1 + de / mu + r1_ / mu
B_, bb_ = be * M_ / mu, bh_ / mv * Lh / mu
U0 = {S: S * N_, I: I * N_, R: R * N_, X: X * M_, Z: Z * M_}
check("scaled system, S", (Lh - be * Z * S - mu * S + r2_ * R).subs(U0, simultaneous=True) / (N_ * mu) - (1 - B_ * Z * S - S + p2_ * R))
check("scaled system, I", (be * Z * S - a * I).subs(U0, simultaneous=True) / (N_ * mu) - (B_ * Z * S - ah_ * I))
check("scaled system, R", (r1_ * I - (mu + r2_) * R).subs(U0, simultaneous=True) / (N_ * mu) - (p1_ * I - (1 + p2_) * R))
check("scaled system, X", (Lv - bh_ * X * I - mv * X).subs(U0, simultaneous=True) / (M_ * mu) - m_ * (1 - X - bb_ * X * I))
check("scaled system, Z", (bh_ * X * I - mv * Z).subs(U0, simultaneous=True) / (M_ * mu) - m_ * (bb_ * X * I - Z))
check("R = B b/a", Rq - B_ * bb_ / ah_)

# ---------------------------------------------------------------- Section 4: equilibrium given by (d, rho1, rho2, S*, Z*)
d, p1, p2, Ss, Zs, m = sp.symbols("d rho_1 rho_2 S_s Z_s m", positive=True)
ah = 1 + d + p1
Is = (1 - Ss) / (1 + d + p1 / (1 + p2))
Rs, Xs = p1 * Is / (1 + p2), 1 - Zs
B, bb = ah * Is / (Zs * Ss), Zs / (Xs * Is)
FS, FI, FR = 1 - B * Z * S - S + p2 * R, B * Z * S - ah * I, p1 * I - (1 + p2) * R
FZ = m * (bb * (1 - Z) * I - Z)                                     # X = 1 - Z
at = {S: Ss, I: Is, R: Rs, Z: Zs}
for nm, e in zip("SIRZ", (FS, FI, FR, FZ)):
    check("equilibrium of the scaled system, " + nm, e.subs(at))
s, i, v, x, Y = S / Ss, I / Is, Z / Zs, (1 - Z) / Xs, R / Rs - 1
ze, ch = Is / Ss, (d + p1) / (1 + p2)
ga, Ga, Sig = ch * ze, (1 + ch) * ze, 1 + d + p1 + p2
U, th, om = d * p2 * ze / (1 + p2), p1 * p2 / ((1 + p2) * ah), 1 / (ah * ze)
eta = U * ze / (1 + p2)
u = (s - 1) + ze * (i - 1 + ch * Y)
e_ = u - (s - 1)
P = S + I + (1 + d / p1) * R
check("u = (P - P*)/S*", u - (P - P.subs(at, simultaneous=True)) / Ss)
check("(5) Gamma", Ga - ze * Sig / (1 + p2))
check("(5) eta/U", eta / U - Ga / Sig)
check("(5) U/Gamma", U / Ga - d * p2 / Sig)
check("(5) eta/Gamma^2", eta / Ga**2 - d * p2 / Sig**2)
check("(5) eta/gamma", eta / ga - U / (d + p1))


def dt(f):
    return sp.diff(f, S) * FS + sp.diff(f, I) * FI + sp.diff(f, R) * FR + sp.diff(f, Z) * FZ


check("(7) s'", dt(s) - (1 - s + ah * ze * (1 - v * s + th * Y)))
check("(7) i'", dt(i) - ah * (v * s - i))
check("(7) Y'", dt(Y) - (1 + p2) * (i - 1 - Y))
check("v' = m (x i - v)", dt(v) - m * (x * i - v))
check("Lemma 4.1(1): u' = -u - U Y", dt(u) + u + U * Y)
check("Lemma 4.1(1): zeta (i - 1 - Y) = e - Gamma Y", ze * (i - 1 - Y) - (e_ - Ga * Y))
check("Lemma 4.1(2): zeta i = 1 + u + zeta - gamma Y - s", ze * i - (1 + u + ze - ga * Y - s))
check("Lemma 4.1(2): u = -(1 + Gamma) at S = I = R = 0", u.subs({S: 0, I: 0, R: 0}) + 1 + Ga)

# ---------------------------------------------------------------- Lemma 5.2: derivative of V, arbitrary alpha, Psi_u, Psi_Y
al, Pu, PY, q = sp.symbols("alpha Psi_u Psi_Y sigma")               # q = sqrt(s)
grad_l = lambda z: 1 - 1 / z
logs = grad_l(i) * dt(i) + grad_l(s) * dt(s) / ze + ah * Xs / (m * Zs) * (Xs * grad_l(x) * dt(x) + Zs * grad_l(v) * dt(v))
host = th * ah * (al / U * dt(u) + ze / (1 + p2) * (Pu * dt(u) + PY * dt(Y)))
F = (2 * q + 1 / s - 3) / th - Y * (1 - 1 / s) + (al + eta * Pu) * (Y + u / U) - PY * (e_ - Ga * Y)
last = om * (s - 1) ** 2 / s + Zs / Xs * (v - 1) ** 2 / x
check("(14) derivative of V", logs + host - (-ah * th * F - ah * (v * s / i + i / v - 2 * q) - ah * last))
Vz = ah * Xs / (m * Zs) * (Xs / (1 - Z) - Zs / Z)
check("dV/dZ, and the term with tau in (26)", ah * Xs / (m * Zs) * (Xs * grad_l(x) * sp.diff(x, Z) + Zs * grad_l(v) * sp.diff(v, Z)) - Vz)
check("   m b tau I dV/dZ = a tau i (X*/(1-Z) - Z*/Z)", m * bb * I * Vz - ah * i * (Xs / (1 - Z) - Zs / Z))

# ---------------------------------------------------------------- Section 5: partial derivatives of Phi and Psi
uu, YY, L, kk, z, g, w, r, c = sp.symbols("u Y L k z g w r c", positive=True)
W, rr = 1 + uu / L, sp.sqrt(1 + uu / kk**2)
check("Phi for u >= 0: L^2 (u/L - ln(1+u/L))", sp.diff(L**2 * (uu / L - sp.log(1 + uu / L)), uu) - uu / W)
check("Phi for u <= 0", sp.simplify(sp.diff(sp.Rational(4, 3) * kk**4 * (rr**3 - 1) - 2 * kk**2 * uu, uu) + 2 * kk**2 * (1 - rr)))
T = c * (1 + uu)
P1, P2, P3 = (1 - uu / kk**2) * YY**2 / 2, YY**2 / 2 - T**2 / 2 * (1 - 1 / W**2), YY**2 / (2 * W**2)
check("(12) I, Psi_u", sp.diff(P1, uu) + YY**2 / (2 * kk**2))
check("(12) I, Psi_Y (2 - r^2 = 1 - u/k^2)", sp.diff(P1, YY) - (2 - (1 + uu / kk**2)) * YY)
check("(12) II, Psi_u", sp.diff(P2, uu) + T**2 / (1 + uu) * (1 - 1 / W**2) + T**2 / (L * W**3))
check("(12) II, Psi_Y", sp.diff(P2, YY) - YY)
check("(12) III, Psi_u", sp.diff(P3, uu) + YY**2 / (L * W**3))
check("(12) III, Psi_Y", sp.diff(P3, YY) - YY / W**2)
check("II = III at Y = T", (P2 - P3).subs(YY, T))
GG = sp.symbols("Gamma", positive=True)
Np, Nm = W * (1 - 2 * z / 3) + GG / L * z, 1 - z + rr * z / 3 + GG / L * z
check("(12) IVb, integrand", sp.diff(z / Np, uu) + z * (1 - 2 * z / 3) / (L * Np**2))
check("(12) IVa, integrand", sp.simplify(sp.diff(z / Nm, uu) + z**2 / (6 * kk**2 * rr * Nm**2)))
check("N agrees at u = 0", (Np - Nm).subs(uu, 0))

# ---------------------------------------------------------------- Section 6
p = sp.symbols("p", positive=True)
qq = 2 - r**2
check("piece I, first formula of (15)", (qq * (1 - r**2) - 2 * (1 - r)).subs(r, 1 - p) - p**2 * (1 - p) * (3 - p))
check("piece I, second formula of (15)", qq - 2 * (1 - r) - r * (2 - r))
check("piece I, last line", 2 * (1 + p) - 3 + (1 - p) ** 2 - p**2)
Sg, D = sp.symbols("Sigma D", positive=True)                        # D = d rho_2
check("piece II, eta T^2/(1+u) = epsilon (1+u)", D / Sg**2 * GG**2 * (2 * (1 + uu) * Sg / (GG * (Sg - 1))) ** 2 / (1 + uu) - 4 * D / (Sg - 1) ** 2 * (1 + uu))
check("piece II, 2(1+u)Sigma/(Sigma-1) = 2(1+u)(1+1/(Sigma-1))", Sg / (Sg - 1) - 1 - 1 / (Sg - 1))
check("piece III, bracket", 2 / w - 1 + L * (w - 1) / w - (1 + L * (w - 1)) / w**2 - (L - 1) * (w - 1) ** 2 / w**2)
check("piece III, eta T", D / Sg**2 * GG**2 * 2 * (1 + uu) * Sg / (GG * (Sg - 1)) - 2 * GG * (1 + uu) * D / (Sg * (Sg - 1)))
y, t = sp.symbols("y sigma_", positive=True)                        # t = sqrt(s)
Lg, k2 = 1 + g, 1 + g**2
C = (1 - t) ** 2 * (1 + 2 * t) / t**2
check("C(s)", 2 * t + 1 / t**2 - 3 - C)
Na = 1 - y + r * y / 3 + g**2 / Lg * y
Nb = w * (1 - sp.Rational(2, 3) * y) + g**2 / Lg * y
Fa = C - y * (1 / t**2 - 1) + 2 * k2 * (1 - r) * y + y / Na * (k2 * r**2 - g**2 + g**2 * y - t**2)
ub = Lg * (w - 1)
Fb = C - y * (1 / t**2 - 1) - ub * y / w + y / Nb * (1 + ub + g**2 * y - t**2)
a0 = 3 * Lg * (1 - t) ** 2 * (1 + 2 * t)
h = (1 + 2 * t) * (Lg * r + 3 * g**2) - 3 * Lg * t**2
a1 = (1 - t) ** 2 * h + 3 * Lg * k2 * (1 - r) ** 2 * t**2
G1 = 6 * g**4 * (1 - r) + g**3 * r * (r + 2) + g**2 * (r**2 - 4 * r + 6 * t) + Lg * (r - t) * (r + 3 * t)
H = (1 - t) * (1 + 2 * t) * (4 * Lg * w + 3 * g**2) - 3 * Lg * (1 + t) * (w - t**2)
tau2 = 1 + g**2 + Lg * (w - 1)
G2 = (3 * g**2 + Lg * w) * (2 * w * (t - 1) - Lg * (w - 1)) + 3 * Lg * w * (tau2 - t**2)
check("(19)", 3 * Lg * Na * t**2 * Fa - (a0 * (1 - y) ** 2 + a1 * y * (1 - y) + t**2 * G1 * y**2))
check("(20)", 3 * Lg * w * Nb * t**2 * Fb - (w**2 * a0 * (1 - y) ** 2 + w * (1 - t) * H * y * (1 - y) + t**2 * G2 * y**2))
K_ = sp.symbols("K", positive=True)                                 # K = k, k^2 = 1 + g^2, so g^2 = K^2 - 1


def mod_k(expr):
    """reduce a polynomial in g, K, ... modulo K^2 = 1 + g^2"""
    return sp.rem(sp.expand(expr), K_**2 - 1 - g**2, K_)


G1k = sp.Poly(sp.expand(G1.subs(t, K_ * r)), r)
check("G1 at sigma = k r: coefficient of r^2", mod_k(G1k.coeff_monomial(r**2) + 2 * Lg * K_ * (K_ - 1)))
check("G1 at sigma = k r: value at r = 0", G1k.coeff_monomial(1) - 6 * g**4)
check("G1 at sigma = k r: value at r = 1", mod_k(sp.expand((K_ + 1) * G1.subs({t: K_ * r}).subs(r, 1)
      - g**2 * ((2 * g - 4 + 6 * K_) * (K_ + 1) - 2 * Lg * K_))))
check("G1 at sigma = 0", G1.subs(t, 0) - (Lg * k2 * r**2 + (2 * g**3 - 4 * g**2 - 6 * g**4) * r + 6 * g**4))
check("   its discriminant", (2 * g**3 - 4 * g**2 - 6 * g**4) ** 2 - 4 * Lg * k2 * 6 * g**4 + 4 * g**4 * (2 + 10 * g - 7 * g**2 + 12 * g**3 - 9 * g**4))
check("   6 L k^2 - (3g^2-g+2)^2", 6 * Lg * k2 - (3 * g**2 - g + 2) ** 2 - (2 + 10 * g - 7 * g**2 + 12 * g**3 - 9 * g**4))
check("   vertex - 1", (2 * g**3 - 4 * g**2 - 6 * g**4) + 2 * Lg * k2 + 2 * (3 * g**4 - 2 * g**3 + g**2 - g - 1))
check("   value at r = 1", G1.subs({t: 0, r: 1}) - (3 * g**3 - 3 * g**2 + g + 1))
f = Lg / K_ + 3 * g**2 / t + 2 * Lg * t / K_ + 6 * g**2 - 3 * Lg * t
check("f(sigma) = h/sigma at r = sigma/k", (h / t).subs(r, t / K_) - f)
check("f(k)", mod_k(sp.numer(sp.together(f.subs(t, K_) - g**2 * (6 + 3 / K_ - Lg * (3 * K_ + 1) / (K_ * (K_ + 1)))))))
check("G2 at sigma = tau", (1 + Lg * (w - 1) / (2 * w)) ** 2 - tau2 - (Lg**2 * (w - 1) ** 2 / (4 * w**2) - Lg * (w - 1) ** 2 / w - g**2))
check("G2 at sigma = 0", G2.subs(t, 0) - (2 * g * Lg * w**2 + (1 - g - 8 * g**2) * w + 3 * g**2 * Lg))
check("   value at w = 1", G2.subs({t: 0, w: 1}) - (1 + g - 3 * g**2 + 3 * g**3))
check("   vertex: w - 1 has the sign of 4g^2 - 3g - 1 = (g-1)(4g+1)", (8 * g**2 + g - 1) - 4 * g * Lg - (g - 1) * (4 * g + 1))
check("   discriminant", 24 * g**3 * Lg**2 - (8 * g**2 + g - 1) ** 2 - (24 * g**5 - 16 * g**4 + 8 * g**3 + 15 * g**2 + 2 * g - 1))
check("H at w = 1", H.subs(w, 1) - (t - 1) * (Lg * (t - 1) * (3 * t + 1) - 3 * g**2 * (1 + 2 * t)))
check("H at w = 1 + (sigma^2 - k^2)/L", H.subs(w, 1 + (t**2 - k2) / Lg) - (-(t - 1) * (1 + 2 * t) * (4 * t**2 + 4 * g - g**2) + 3 * g * (1 + t) * (t**2 - 1 + g)))
n, ph = sp.symbols("n", positive=True), 8 * t**2 - t - 1
pp = 1 - t
check("(21)", (-H).subs(w, 1 + n) - (Lg * n * ph - pp * (Lg * pp * (3 * t + 1) + 3 * g**2 * (1 + 2 * t))))
check("(22)", G2.subs(w, 1 + n) - (2 * Lg * (Lg - pp) * n**2 + n * (2 * Lg**2 + Lg * pp * (3 * t - 1) - 6 * g**2 * pp)
                                    + 3 * g**2 * (g + 2 * t - 1) + Lg * pp * (1 + 3 * t)))
check("6 sigma^2 - phi = (1 - sigma)(1 + 2 sigma)", 6 * t**2 - ph - (1 - t) * (1 + 2 * t))
check("c", (3 * pp - 1) / (3 * pp) - (2 - 3 * t) / (3 * (1 - t)))
check("last bracket", t * (1 + 2 * t) - ph / 2 - (sp.Rational(1, 2) + 3 * t / 2 - 2 * t**2))

# ---------------------------------------------------------------- Section 7 and 8
rho_, xi = Z / I, I / Z
FZ5 = m * (bb * X * I - Z)                                          # the full equation for Z
five = lambda f_: sp.diff(f_, I) * FI + sp.diff(f_, Z) * FZ5
check("Lemma 7.2, (Z/I)'", five(rho_) - (m * bb * X + (ah - m) * rho_ - B * S * rho_**2))
check("Lemma 7.2, (I/Z)'", five(xi) - (B * S + (m - ah) * xi - m * bb * X * xi**2))
G0 = 1 / s + v * s / i + i / v - 3 + last
check("(28)", logs - (-ah * G0 + p2 * (R - Rs) / Is * (1 - 1 / s)))
zero_d = {d: 0}
ps = sp.symbols("psi")
V1dot = (logs + th * ah * ze / (1 + p2) * ps * dt(Y)).subs(zero_d)
F0 = (2 * q + 1 / s - 3) / th - Y * (1 - 1 / s) + ps * (s - 1 + Ga * Y)
check("(29)", V1dot - (-(ah * th * F0 + ah * (v * s / i + i / v - 2 * q) + ah * last) + th * ah * ps * u).subs(zero_d))
check("u' = -u for d = 0", (dt(u) + u).subs(zero_d))
sy, n0, Cs, th_ = sp.symbols("s n_0 C theta", positive=True)
F0n = Cs / th_ + y * (1 - 1 / sy) - y / n0 * (sy - 1 - GG * y)
check("(30)", F0n - (Cs / th_ + y * (sy - 1) * (1 / sy - 1 / n0) + GG * y**2 / n0))
check("F_0 for Y >= 0", Cs / th_ - YY * (1 - 1 / sy) + YY * (sy - 1 + GG * YY) - (Cs / th_ + YY * (sy - 1) ** 2 / sy + GG * YY**2))
print("all checks passed:", ok_all)
raise SystemExit(0 if ok_all else 1)
