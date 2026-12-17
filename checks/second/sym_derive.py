"""Symbolic re-derivation of Sections 3-5 of the note (sympy, exact), written separately from ../check_identities.py.

Everything is built from the ORIGINAL scaled five-equation system (time 1/mu):
    S' = 1 - B Z S - S + rho2 R,  I' = B Z S - ah I,  R' = rho1 I - (1+rho2) R,
    X' = m (1 - X - bh X I),      Z' = m (bh X I - Z).
The equilibrium is parametrised by (d, rho1, rho2, Is, Xs); then Ss, B, bh are solved.
Only the formulas that are tested are taken from the text.  Numbers such as (0.1) or (2.1) are those of the
working draft: (0.1) is (5), (0.2) and (0.3) are in Lemma 4.1, (2.1) is (14).
Notation of these programs and of the note (version 3.0.0): A, B, b, B_u are Phi, Psi, Psi_Y, Psi_u; M is k^2; t is sqrt(s)
or an integration variable; rr is R/R*.
"""
import sympy as sp

d, r1, r2, m, Is, Xs = sp.symbols('d rho1 rho2 m Is Xs', positive=True)
S, I, R, X, Z = sp.symbols('S I R X Z', positive=True)
ah = 1 + d + r1
Zs = 1 - Xs
Rs = r1 * Is / (1 + r2)
# equilibrium of S': 1 - ah Is - Ss + rho2 Rs = 0  (B Zs Ss = ah Is)
Ss = 1 - ah * Is + r2 * Rs
B = ah * Is / (Zs * Ss)
bh = Zs / (Xs * Is)          # Zs = bh Xs Is and Xs + Zs = 1

FS = 1 - B * Z * S - S + r2 * R
FI = B * Z * S - ah * I
FR = r1 * I - (1 + r2) * R
FX = m * (1 - X - bh * X * I)
FZ = m * (bh * X * I - Z)

# check equilibrium
eq = [FS, FI, FR, FX, FZ]
subsE = {S: Ss, I: Is, R: Rs, X: Xs, Z: Zs}
print('equilibrium residuals zero:', [sp.expand(sp.numer(sp.together(e.subs(subsE)))) == 0 for e in eq])

# notation
zeta = Is / Ss
chi = (d + r1) / (1 + r2)
gam = chi * zeta
Gam = (1 + chi) * zeta
U = d * r2 * zeta / (1 + r2)
theta = r1 * r2 / ((1 + r2) * ah)
omega = 1 / (ah * zeta)
Sig = 1 + d + r1 + r2
eta = U * zeta / (1 + r2)

s, i, rr, v, x = S / Ss, I / Is, R / Rs, Z / Zs, X / Xs
Y = rr - 1
u = (s - 1) + zeta * (i - 1 + chi * Y)
e = u - (s - 1)


def zero(expr):
    """exact test that a rational function is identically 0: numerator of the
    combined fraction expands to the zero polynomial."""
    num = sp.numer(sp.together(expr))
    return sp.expand(num) == 0


def ddt(expr):
    """time derivative along the 5-dim field (chain rule)."""
    return (sp.diff(expr, S) * FS + sp.diff(expr, I) * FI + sp.diff(expr, R) * FR
            + sp.diff(expr, X) * FX + sp.diff(expr, Z) * FZ)


print('--- (0.1) ---')
print('Gamma = zeta Sig/(1+rho2):', zero(Gam - zeta * Sig / (1 + r2)))
print('eta/U = Gamma/Sig:', zero(eta / U - Gam / Sig))
print('U/Gamma = d rho2/Sig:', zero(U / Gam - d * r2 / Sig))
print('eta/Gamma^2 = d rho2/Sig^2:', zero(eta / Gam**2 - d * r2 / Sig**2))
print('eta/gamma = U/(d+rho1):', zero(eta / gam - U / (d + r1)))
print('1-theta =', sp.factor(sp.together(1 - theta)))
print('--- (0.2) ---')
print("u' = -u - U Y:", zero(ddt(u) - (-u - U * Y)))
print("Y' = (1+rho2)(i - r):", zero(ddt(Y) - (1 + r2) * (i - rr)))
print('zeta (i - r) = e - Gamma Y:', zero(zeta * (i - rr) - (e - Gam * Y)))
print('--- (0.3) ---')
# i >= 0  <=>  s <= 1 + u + zeta - gamma Y  (i is affine in (s,u,Y) with coefficient)
ss, uu, YY = sp.symbols('s u Y', real=True)
i_of = 1 + (uu - (ss - 1)) / zeta - chi * YY
print('i as function of (s,u,Y): zeta*i = 1+u+zeta-gamma Y - s:',
      zero(zeta * i_of - (1 + uu + zeta - gam * YY - ss)))
print('u at S=I=R=0 equals -(1+Gamma):', zero(u.subs({S: 0, I: 0, R: 0}) + 1 + Gam))
print('coefficients of u in (S,I,R) are positive:',
      [sp.factor(sp.together(sp.diff(u, w))) for w in (S, I, R)])

print('--- (2.1): derivative of V with generic A(u), B(u,Y) ---')
Af = sp.Function('A')
Bf = sp.Function('Bf')
alpha = sp.Function('alpha')
Bu_f = sp.Function('Bu')
b_f = sp.Function('b')
l = lambda z: z - 1 - sp.log(z)
# V on the 4-dim set: X is replaced by 1 - Z inside V (as in the published appendix)
x4 = (1 - Z) / Xs
V_log = l(i) + l(s) / zeta + (ah * Xs / (m * Zs)) * (Xs * l(x4) + Zs * l(v))
dV_log = ddt(V_log)
# the 4-dim derivative (X = 1 - Z) and the remainder proportional to tau = X + Z - 1
tau = sp.Symbol('tau')
dV_log_tau = dV_log.subs(X, 1 - Z + tau)
dV4 = dV_log_tau.subs(tau, 0)
rem = sp.cancel(sp.together((dV_log_tau - dV_log_tau.subs(tau, 0)) / tau))
claimed_log = -ah * (1 / s + v * s / i + i / v - 3 + omega * (s - 1)**2 / s
                     + (Zs / Xs) * (v - 1)**2 / x4) + theta * ah * Y * (1 - 1 / s)
print('log part, 4-dim: dV = -ah[...] + theta ah Y(1-1/s):', zero(dV4 - claimed_log))
claimed_rem = ah * i * (Xs / (1 - Z) - Zs / Z)   # = (ah X* bh I/Z*)(X*/(1-Z) - Z*/Z), since bh X* = Z*/I*
print('tau-remainder = ah i (X*/(1-Z) - Z*/Z) (exact, linear in tau):',
      zero(rem - claimed_rem))

# the host part theta ah [A(u)/U + zeta/(1+rho2) B(u,Y)], chain rule with symbols
uS, YS = sp.symbols('uS YS')
al, Bu, bY = sp.symbols('alpha_val Bu_val b_val')
du = ddt(u)
dY = ddt(Y)
dHost = theta * ah * (al * du / U + zeta / (1 + r2) * (Bu * du + bY * dY))
Lcal = -(al + eta * Bu) * (Y + u / U) + bY * (e - Gam * Y)
print('host part: d/dt = theta ah [-(alpha + eta B_u)(Y+u/U) + b(e - Gamma Y)]:',
      zero(dHost - theta * ah * Lcal))

print('--- (2.2) ---')
sq = sp.Symbol('t', positive=True)
Cs = 2 * sq + 1 / sq**2 - 3
print('C(s) = (1-sqrt s)^2 (1+2 sqrt s)/s:', zero(Cs - (1 - sq)**2 * (1 + 2 * sq) / sq**2))

print('--- natural-coordinate field used by the numerical attack (attack_lib.py) ---')
# s' = (1-s) + ah zeta (1 - v s) + theta ah zeta Y ; i' = ah (v s - i) ; r' = (1+rho2)(i - r) ;
# v' = m (x i - v) with x = (1 - Z) / X*  (4-dim field, X = 1 - Z)
FZ4 = FZ.subs(X, 1 - Z)
print("s' :", zero(ddt(s) - ((1 - s) + ah * zeta * (1 - v * s) + theta * ah * zeta * Y)))
print("i' :", zero(ddt(i) - ah * (v * s - i)))
print("r' :", zero(ddt(rr) - (1 + r2) * (i - rr)))
print("v' (X = 1 - Z):", zero(FZ4 / Zs - m * (x4 * i - v)))
