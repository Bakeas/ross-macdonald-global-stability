"""Exact identities for the boundary cases, Section 8 of the note (sympy, exact rational-function arithmetic).

(a) rho1 = 0 (R* = 0): with V0 = l(i) + l(s)/zeta + pair,
    dV0/dt = -a[1/s + vs/i + i/v - 3 + omega (s-1)^2/s + (Z*/X*)(v-1)^2/x] + rho2 R (1 - 1/s)/I*.
(b) d = 0: u' = -u, and with V0 = l(i) + l(s)/zeta + pair + theta a zeta/(1+rho2) Bt(Y)
    (Bt(Y) = B(0, Y), derivative bt(Y)), for any value bt:
    dV0/dt = -a theta F0 - a[vs/i + i/v - 2 sqrt s] - a omega (s-1)^2/s - a (Z*/X*)(v-1)^2/x
             + theta a bt u,      F0 = C(s)/theta - Y(1 - 1/s) + bt ((s-1) + Gamma Y).
(c) rho2 = 0: theta = 0 and the same as (a) without the R term.
All on the plane X = 1 - Z.
"""
import sympy as sp

S, I, R, Z, m, Is, Zs, bt = sp.symbols('S I R Z m Is Zs bt', positive=True)


def zero(e):
    return sp.expand(sp.numer(sp.together(e))) == 0


def common(d, r1, r2, Ss):
    a = 1 + d + r1
    Rs = r1 * Is / (1 + r2)
    Xs = 1 - Zs
    Lam = Ss + a * Is - r2 * Rs
    B = a * Is / (Zs * Ss)
    bh = Zs / (Xs * Is)
    FS = Lam - B * Z * S - S + r2 * R
    FI = B * Z * S - a * I
    FR = r1 * I - (1 + r2) * R
    FZ = m * (bh * (1 - Z) * I - Z)
    zeta = Is / Ss
    s, i, v, x = S / Ss, I / Is, Z / Zs, (1 - Z) / Xs
    # gradient of the logarithmic part l(i) + l(s)/zeta + (a Xs/(m Zs)) [Xs l(x) + Zs l(v)]
    VS = (1 - 1 / s) / (zeta * Ss)
    VI = (1 - 1 / i) / Is
    VZ = (a * Xs / (m * Zs)) * (Xs / (1 - Z) - Zs / Z)
    logdot = VS * FS + VI * FI + VZ * FZ
    omega = 1 / (a * zeta)
    br = 1 / s + v * s / i + i / v - 3 + omega * (s - 1) ** 2 / s + (Zs / Xs) * (v - 1) ** 2 / x
    return dict(a=a, Rs=Rs, Xs=Xs, Lam=Lam, FS=FS, FI=FI, FR=FR, zeta=zeta, s=s, i=i, v=v, x=x,
                logdot=logdot, br=br, omega=omega)


out = []
# (a) rho1 = 0
d, r2, Ss = sp.symbols('d rho2 Ss', positive=True)
c = common(d, 0, r2, Ss)
out.append(('(a) rho1 = 0: log part', zero(c['logdot'] - (-c['a'] * c['br'] + r2 * R * (1 - 1 / c['s']) / Is))))
out.append(('(a) rho1 = 0: R\' = -(1+rho2) R', zero(c['FR'] + (1 + r2) * R)))
# (c) rho2 = 0
d, r1, Ss = sp.symbols('d rho1 Ss', positive=True)
c = common(d, r1, 0, Ss)
out.append(('(c) rho2 = 0: log part (no R)', zero(c['logdot'] + c['a'] * c['br'])))
# (b) d = 0
r1, r2, Ss = sp.symbols('rho1 rho2 Ss', positive=True)
c = common(0, r1, r2, Ss)
a, zeta, s, i = c['a'], c['zeta'], c['s'], c['i']
chi = r1 / (1 + r2)
gam = chi * zeta
Gam = (1 + chi) * zeta
theta = r1 * r2 / ((1 + r2) * a)
Rs = c['Rs']
Y = R / Rs - 1
u = (s - 1) + zeta * (i - 1 + chi * Y)
udot = c['FS'] / Ss + zeta / Is * c['FI'] + zeta * chi / Rs * c['FR']
out.append(('(b) d = 0: u\' = -u', zero(udot + u)))
hostdot = theta * a * zeta / (1 + r2) * bt * c['FR'] / Rs          # d/dt [theta a zeta/(1+rho2) Bt(Y)]
total = c['logdot'] + hostdot
sq = sp.symbols('sq', positive=True)                               # sq = sqrt(s)
C = 2 * sq + 1 / s - 3
F0 = C / theta - Y * (1 - 1 / s) + bt * ((s - 1) + Gam * Y)
v = c['v']
rhs = (-a * theta * F0 - a * (v * s / i + i / v - 2 * sq) - a * c['omega'] * (s - 1) ** 2 / s
       - a * (Zs / c['Xs']) * (v - 1) ** 2 / c['x'] + theta * a * bt * u)
out.append(('(b) d = 0: derivative identity with F0', zero(total - rhs)))

for name, ok in out:
    print(f"{'OK  ' if ok else 'FAIL'} {name}")
