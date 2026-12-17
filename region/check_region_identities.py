"""Exact checks (SymPy and rational arithmetic) of the identities of Appendix B of the note.

Usage:  python check_region_identities.py
"""
from fractions import Fraction as Fr

import sympy as sp

d, r1, r2, Ss, m, b = sp.symbols("d rho1 rho2 S_s m b", positive=True)
s, i, r, v = sp.symbols("s i r v", positive=True)
al, be = sp.symbols("alpha beta1")                       # arbitrary values of the two functions
ok_all = True


def check(name, expr):
    global ok_all
    ok = sp.simplify(sp.together(expr)) == 0
    ok_all &= ok
    print("%-5s %s" % (ok, name))


# parameters in terms of (d, rho1, rho2, S*, b): equilibrium of the scaled system of Appendix A
ah = 1 + d + r1
Is = (1 - Ss) / (1 + d + r1 / (1 + r2))
Rs = r1 * Is / (1 + r2)
Zs = b * Is / (1 + b * Is)
Xs = 1 - Zs
B = ah * Is / (Zs * Ss)
ze, ch = Is / Ss, (d + r1) / (1 + r2)
ga, Ga, U = ch * ze, (1 + ch) * ze, d * r2 * ze / (1 + r2)
th, om, nu = r1 * r2 / ((1 + r2) * ah), 1 / (ah * ze), 1 / Ss - 1


def field(S, I, R, Z):
    """right-hand side of the scaled system on X = 1 - Z"""
    return [1 - B * Z * S - S + r2 * R, B * Z * S - ah * I, r1 * I - (1 + r2) * R, m * (b * (1 - Z) * I - Z)]


for k, e in enumerate(field(Ss, Is, Rs, Zs)):
    check("equilibrium, equation %d" % (k + 1), e)
f = field(s * Ss, i * Is, r * Rs, v * Zs)
ds, di, dr, dv = f[0] / Ss, f[1] / Is, f[2] / Rs, f[3] / Zs
Y, x = r - 1, (1 - v * Zs) / Xs
u = (s - 1) + ze * (i - 1 + ch * Y)
Q = (s - 1) ** 2 / s
check("s' of (normalised field)", ds - (1 - s + ah * ze * (1 - v * s + th * Y)))
check("i'", di - ah * (v * s - i))
check("Y'", dr - (1 + r2) * (i - r))
check("v'", dv - m * (x * i - v))
check("Lemma B.3(1): nu = U + Gamma", nu - U - Ga)
check("Lemma B.3(1): nu = zeta (1 + d + rho1/(1+rho2))", nu - ze * (1 + d + r1 / (1 + r2)))
P = s * Ss + i * Is + (1 + d / r1) * r * Rs
check("Lemma B.3(1): u - U = (P - 1)/S*", u - U - (P - 1) / Ss)
du = ds + ze * (di + ch * dr)
check("Lemma B.3(2): u' = -u - U Y", du + u + U * Y)
check("Lemma B.3(2): P'", f[0] + f[1] + (1 + d / r1) * f[2] - (1 - P - d * r2 / r1 * r * Rs))
# derivative of V by the chain rule; alpha(u) and beta1(Y) are arbitrary numbers al, be
D = ((1 - 1 / i) * di + (1 - 1 / s) * ds / ze + ah * Xs / (m * Zs) * (1 / x - 1 / v) * Zs * dv
     + th * ah * (al / U * du + ze / (1 + r2) * be * dr))
Br = 1 / s + v * s / i + i / v - 3 + om * Q + Zs / Xs * (v - 1) ** 2 / x
L = Y * (1 - 1 / s) - al * (Y + u / U) + ze * be * (i - r)
check("Lemma B.3(3): D = -a (B - theta L), any alpha, beta1, m", D + ah * (Br - th * L))
check("   derivative of D with respect to m", sp.diff(sp.simplify(D), m))
w = sp.symbols("w", positive=True)                       # w = sqrt(s)
check("C(s) = f(s) Q", 2 * w + 1 / w**2 - 3 - (1 - (w / (1 + w)) ** 2) * (w**2 - 1) ** 2 / w**2)
check("(1 - f) Q = (sqrt s - 1)^2", (w / (1 + w)) ** 2 * (w**2 - 1) ** 2 / w**2 - (w - 1) ** 2)
# forms of F
e = u - (s - 1)
check("zeta (i - r) = e - Gamma Y", ze * (i - r) - (e - Ga * Y))
check("q = e + zeta - gamma Y", ze * i - (e + ze - ga * Y))
G, g, z_, U_, uu, YY, c, C0 = sp.symbols("G g z U u Y c C0")     # C0 = (C + omega Q + W)/theta
ee = uu - (s - 1)


def F(beta):
    return C0 - YY * (1 - 1 / s) + al * (YY + uu / U_) - beta * (ee - G * YY)


De, ps = uu - al, uu * al / U_
check("form (P)", F(YY / (1 + YY)) - (C0 + YY * Q + (ee + G) * YY**2 / (1 + YY) + ps - YY * De))
y = -YY
FN = F(YY + c * YY**2 * (1 + YY))
check("form (N)", FN - (C0 - y * Q + y * De + ps + G * y**2 - c * y**2 * (1 - y) * (ee + G * y)))
check("second form of (N)", FN - (C0 + y * ee + y * (s - 1) / s + al * (uu / U_ - y) + G * y**2
                                  - c * y**2 * (1 - y) * (ee + G * y)))
# three parameters
lam, h = U / nu, ch / (1 + ch)
check("Gamma = (1-lambda) nu", Ga - (1 - lam) * nu)
check("gamma = h (1-lambda) nu", ga - h * (1 - lam) * nu)
check("zeta = (1-h)(1-lambda) nu", ze - (1 - h) * (1 - lam) * nu)
check("1/theta", 1 / th - 1 - 1 / (h * (1 - lam) * r2 - lam))
check("omega", om - 1 / (nu * (1 - lam + h * (1 - lam) * r2)))
check("lambda/(1-lambda)", lam / (1 - lam) - d * r2 / (1 + d + r1 + r2))
check("1 - h", 1 - h - (1 + r2) / (1 + d + r1 + r2))
# alpha and the quadratic form
p, V = sp.symbols("p V", positive=True)
up = p * (p + 2)
a_ = 2 * p / (1 - up / V)
check("u - 2p/(1-u/U) = (p^2 - u^2/U)/(1-u/U)", up - a_ - (p**2 - up**2 / V) / (1 - up / V))
A0, k2 = 2 / (V * (p + 2)), 1 / (p + 2) ** 2 - 1 / V
check("psi - Y Delta where alpha(u) != u", up * a_ / V - YY * (up - a_) - up**2 * (A0 - YY * k2) / (1 - up / V))
# equilibrium and limits of the iteration (Lemma B.4); here B, b are free
BB, dd = sp.symbols("B D", positive=True)                # dd = 1 + d + rho1/(1+rho2)
I1, Iinf = (BB * b - ah) / (b * (ah + BB * dd)), (BB * b - ah) / (b * (BB + ah))
check("I* of Lemma 3.1", (Is - I1.subs(dd, 1 + d + r1 / (1 + r2))).subs(Ss, 1 - I1.subs(dd, 1 + d + r1 / (1 + r2)) * (
    1 + d + r1 / (1 + r2))))
check("S* = a (1 + b I*)/(B b)", 1 - dd * I1 - ah * (1 + b * I1) / (BB * b))
check("1 - I_inf = a (1 + b I_inf)/(B b)", 1 - Iinf - ah * (1 + b * Iinf) / (BB * b))
# quadratic part of the bracket at E*
a1, a2, a3, E, T = sp.symbols("a1 a2 a3 E T")            # T = Z*/X*
br = 1 / (1 + E * a1) + (1 + E * a3) * (1 + E * a1) / (1 + E * a2) + (1 + E * a2) / (1 + E * a3) - 3 \
    + T * (E * a3) ** 2 / (1 - T * E * a3)
check("quadratic part of the bracket", sp.series(br, E, 0, 3).removeO() - E**2 * (
    sp.Rational(3, 4) * a1**2 + (a2 - a3 - a1 / 2) ** 2 + T * a3**2))


# ------------------------------------------------------------------ Proposition B.7, rational arithmetic
def obstruction(d, r1, r2, Rt, w1, w3):
    d, r1, r2, Rt, w1, w3 = map(Fr, (d, r1, r2, Rt, w1, w3))
    ah, ch, t = 1 + d + r1, (d + r1) / (1 + r2), Rt - 1
    ze = t / (1 + d + r1 / (1 + r2))
    U, Ga, ga, th, om = d * r2 * ze / (1 + r2), (1 + ch) * ze, ch * ze, r1 * r2 / ((1 + r2) * ah), 1 / (ah * ze)
    s1, s3 = w1 * w1, w3 * w3
    Y1, u2 = (1 - (s1 - 1) / ze) / ch, s3 - 1 - Ga
    C0 = lambda w, s: (2 * w + 1 / s - 3 + om * (s - 1) ** 2 / s) / th
    K1, K3 = C0(w1, s1) - Y1 * (1 - 1 / s1), C0(w3, s3) + (1 - 1 / s3)
    inside = 0 < Y1 < 1 / ch and Ga * Y1 < u2 < U and 0 <= u2 + ze - ga * Y1 <= t
    left = -K1 * (u2 - Ga * Y1) * (1 - u2 / U)
    right = K3 * ze * (1 + Y1) * (Y1 + u2 / U)
    print("%-5s Proposition B.7 at (%g, %g, %g), N/S* = %g: Y1 = %.6f, u2 = %.4f, left - right = %.7f > 0" % (
        inside and left > right, d, r1, r2, Rt, Y1, u2, left - right))
    return inside and left > right


ok_all &= obstruction(10**5, 10**5, 2 * 10**5, 1000, "1.00388849", "10.9")
ok_all &= obstruction(10**6, 10**6, 2 * 10**6, 1000, "1.00038953", "11.55")
print("all checks passed:", ok_all)
raise SystemExit(0 if ok_all else 1)
