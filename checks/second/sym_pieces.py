"""The function B piece by piece, its derivatives, continuity, and every
identity used in Section 6 of the note (sympy, exact).
B_u and B_Y are computed here by differentiating the definitions (not copied).
Numbers such as 4.3 or (4.1) are those of the working draft: 4.3 is piece IVa, 4.4 is piece IVb, (4.1) is (21), (4.2) is (22).
Notation of these programs and of the note (version 3.0.0): A, B, b, B_u are Phi, Psi, Psi_Y, Psi_u; M is k^2; t is sqrt(s)
or an integration variable; rr is R/R*."""
import sympy as sp

def zero(expr):
    num = sp.numer(sp.together(sp.expand(expr)))
    return sp.expand(num) == 0

def show(name, ok):
    print(('OK   ' if ok else 'FAIL ') + name)
    return ok

g, Sig = sp.symbols('g Sig', positive=True)       # g = sqrt(Gamma), Sig = 1+d+rho1+rho2
u, Y, y, tt = sp.symbols('u Y y tt', real=True)
L = 1 + g
M = 1 + g**2
Gam = g**2
w = 1 + u / L                     # u >= 0
r = sp.sqrt(1 + u / M)            # u < 0
T = 2 * (1 + u) * Sig / (Gam * (Sig - 1))

# ---- alpha and A
alpha_pos = u / w
alpha_neg = -2 * M * (1 - r)
print('alpha continuous at 0, alpha\'(0+) = alpha\'(0-) = 1:',
      alpha_pos.subs(u, 0), alpha_neg.subs(u, 0),
      sp.diff(alpha_pos, u).subs(u, 0), sp.simplify(sp.diff(alpha_neg, u).subs(u, 0)))

# ---- B on the five pieces
B_I = (1 - u / M) * Y**2 / 2                         # u<0, Y>=0
B_III = Y**2 / (2 * w**2)                            # u>=0, 0<=Y<=T
B_II = Y**2 / 2 - (T**2 / 2) * (1 - 1 / w**2)        # u>=0, Y>T
N_pos = w * (1 - 2 * tt / 3) + (Gam / L) * tt        # integrand denominator, u>=0
N_neg = 1 - tt + r * tt / 3 + (Gam / L) * tt         # u<0

show('piece I: b = B_Y = (2 - r^2) Y', zero(sp.diff(B_I, Y) - (2 - r**2) * Y))
show('piece I: B_u = -Y^2/(2M)', zero(sp.diff(B_I, u) + Y**2 / (2 * M)))
show('piece III: b = Y/w^2', zero(sp.diff(B_III, Y) - Y / w**2))
show('piece III: B_u = -Y^2/(L w^3)', zero(sp.diff(B_III, u) + Y**2 / (L * w**3)))
show('piece II: b = Y', zero(sp.diff(B_II, Y) - Y))
Tp = sp.diff(T, u)
show("piece II: T' = T/(1+u)", zero(Tp - T / (1 + u)))
show("piece II: B_u = -T T'(1-1/w^2) - T^2/(L w^3)",
     zero(sp.diff(B_II, u) - (-T * Tp * (1 - 1 / w**2) - T**2 / (L * w**3))))
# IV: B = int_0^y t/N(u,t) dt ;  B_Y = -dB/dy = -y/N(u,y) by FTC; B_u = -int t N_u / N^2
show('piece IVb: N_u = (1 - 2t/3)/L', zero(sp.diff(N_pos, u) - (1 - 2 * tt / 3) / L))
NnegU = sp.diff(N_neg, u)
show('piece IVa: N_u = (t/3) dr/du, dr/du = 1/(2 M r) > 0', zero(NnegU - (tt / 3) / (2 * M * r)))

print('--- continuity of B ---')
show('u=0, Y>=0: B_I = B_III = B_II = Y^2/2 at u = 0',
     zero(B_I.subs(u, 0) - Y**2 / 2) and zero(B_III.subs(u, 0) - Y**2 / 2) and zero(B_II.subs(u, 0) - Y**2 / 2))
show('Y = T: B_III = B_II', zero(B_III.subs(Y, T) - B_II.subs(Y, T)))
show('u=0, Y<0: N_pos = N_neg at u = 0', zero(N_pos.subs(u, 0) - N_neg.subs(u, 0)))
show('Y=0: all forms vanish (B_I, B_III, B_II at Y=0 for u with T>0 => Y=0<T uses B_III)',
     zero(B_I.subs(Y, 0)) and zero(B_III.subs(Y, 0)))
print('jump of B_Y across Y=T: b_III(T) - b_II(T) =', sp.factor(sp.together((T / w**2 - T))))
print('jump of B_u across u=0 (Y>0 small): B_u(0-) - B_u(0+) =',
      sp.factor(sp.together(sp.diff(B_I, u).subs(u, 0) - sp.diff(B_III, u).subs(u, 0))))

print('--- piece I ---')
t1 = sp.Symbol('t1')            # t = 1 - r
rr = 1 - t1
k = 2 - rr**2
show('k(1-r^2) - 2(1-r) = t^2 (1-t)(3-t)', zero(k * (1 - rr**2) - 2 * (1 - rr) - t1**2 * (1 - t1) * (3 - t1)))
show('k - 2(1-r) = r(2-r)', zero(k - 2 * (1 - rr) - rr * (2 - rr)))
show('(k-1)/2 = t - t^2/2', zero((k - 1) / 2 - (t1 - t1**2 / 2)))
# exact F/Y in piece I minus the claimed bound = the dropped terms (all >= 0)
s, th, eta, Uu = sp.symbols('s theta eta U', positive=True)
rs = sp.Symbol('rs', positive=True)        # r as a symbol, u = M(rs^2 - 1)
uI = M * (rs**2 - 1)
ks = 2 - rs**2
alI = -2 * M * (1 - rs)
BuI = -Y**2 / (2 * M)
bI = ks * Y
eI = uI - (s - 1)
C = sp.Symbol('C', nonnegative=True)
F_I = C / th - Y * (1 - 1 / s) + (alI + eta * BuI) * (Y + uI / Uu) - bI * (eI - Gam * Y)
E = 1 / s + ks * s - 1 - ks + M * (ks * (1 - rs**2) - 2 * (1 - rs))
dropped = C / th + (alI + eta * BuI) * uI / Uu
show('piece I: F = Y[E + k Gamma Y - eta Y^2/(2M)] + C/theta + (alpha+eta B_u) u/U',
     zero(F_I - (Y * (E + ks * Gam * Y - eta * Y**2 / (2 * M)) + dropped)))
zet, gm = sp.symbols('zeta gamma', positive=True)
show('piece I: 1 + u + zeta = M r^2 - gamma when Gamma = zeta + gamma',
     zero((1 + uI + zet - (M * rs**2 - gm)).subs(g, sp.sqrt(zet + gm))))
s0 = M * rs**2
show('piece I case 2: E(s0) = 1/s0 + s0 (2-r)/r - 3 + r^2',
     zero(E.subs(s, s0) - (1 / s0 + s0 * (2 - rs) / rs - 3 + rs**2)))
show('(2-r)/r - (1+t)^2 = t^2 (1+t)/(1-t)... i.e. (1+t)/(1-t) >= (1+t)^2',
     zero((1 + t1) / (1 - t1) - (1 + t1)**2 - t1**2 * (1 + t1) / (1 - t1)))

print('--- piece II ---')
d_, rho1_, rho2_ = sp.symbols('d rho1 rho2', positive=True)
SigE = 1 + d_ + rho1_ + rho2_
eps1 = 4 * d_ * rho2_ / (SigE - 1)**2
# eta/Gamma^2 = d rho2/Sig^2  (checked in sym_derive.py), so eta = Gam^2 d rho2/Sig^2
etaE = Gam**2 * d_ * rho2_ / SigE**2
TE = 2 * (1 + u) * SigE / (Gam * (SigE - 1))
show('eta T^2/(1+u) = eps1 (1+u)', zero(etaE * TE**2 / (1 + u) - eps1 * (1 + u)))
show('1 - eps1 = (Sig-1-2sqrt(d rho2))... : (Sig-1)^2 - 4 d rho2 = (d-rho2)^2 + rho1(rho1+2d+2rho2)',
     zero((SigE - 1)**2 - 4 * d_ * rho2_ - ((d_ - rho2_)**2 + rho1_ * (rho1_ + 2 * d_ + 2 * rho2_))))
UE = Gam * d_ * rho2_ / SigE           # U/Gamma = d rho2/Sig
# Y >= T  =>  1+u <= Gamma Y (Sig-1)/(2 Sig);  eps1 (1+u) u/U <= eps1 Gamma Y (Sig-1) u/(2 Sig U) = 2 u Y/(Sig-1)
show('eps1 Gamma (Sig-1)/(2 Sig U) = 2/(Sig-1)',
     zero(eps1 * Gam * (SigE - 1) / (2 * SigE * UE) - 2 / (SigE - 1)))
show('Gamma T = 2(1+u)(1 + 1/(Sig-1))', zero(Gam * TE - 2 * (1 + u) * (1 + 1 / (SigE - 1))))
# exact F/Y in piece II vs the chain of the text, with generic B_u = -beta_u (beta_u >= 0)
show('(1+u)/(L w) = (1+u)/(L+u)', zero((1 + u) / (L * w) - (1 + u) / (L + u)))
show('|B_u| <= T^2/(1+u)  <=>  T^2/(1+u) - |B_u| = T^2 (1-(1+u)/(Lw))/(... ) >= 0: '
     'T^2/(1+u) - [T^2(1-1/w^2)/(1+u) + T^2/(L w^3)] = T^2 (L+u-1-u)/((1+u) L w^3)',
     zero(TE**2 / (1 + u) - (TE**2 * (1 - 1 / w**2) / (1 + u) + TE**2 / (L * w**3))
          - TE**2 * (L - 1) / ((1 + u) * L * w**3)))
# final line of piece II
al2 = u / w
Fy_low = 2 - 1 + al2 + 2 * (1 + u) * (1 + 1 / (SigE - 1)) - (1 + u) - eps1 * (1 + u) - 2 * u / (SigE - 1)
show('piece II final: = 1 + alpha + (1+u)(1-eps1) + 2/(Sig-1)',
     zero(Fy_low - (1 + al2 + (1 + u) * (1 - eps1) + 2 / (SigE - 1))))

print('--- piece III ---')
ww = sp.Symbol('w', positive=True)
uw = L * (ww - 1)
show('w^2[2/w - 1 + u/w - (1+u)/w^2] = (L-1)(w-1)^2',
     zero(ww**2 * (2 / ww - 1 + uw / ww - (1 + uw) / ww**2) - (L - 1) * (ww - 1)**2))
show('eta T = 2 Gamma (1+u) d rho2/(Sig(Sig-1))',
     zero(etaE * TE - 2 * Gam * (1 + u) * d_ * rho2_ / (SigE * (SigE - 1))))
show('eta/U = Gamma/Sig', zero(etaE / UE - Gam / SigE))
# exact F in piece III vs text
YY = sp.Symbol('YY', positive=True)
al3 = uw / ww
Bu3 = -YY**2 / (L * ww**3)
b3 = YY / ww**2
F_III = C / th - YY * (1 - 1 / s) + (al3 + eta * Bu3) * (YY + uw / Uu) - b3 * (uw - (s - 1) - Gam * YY)
text = (YY * (1 / s + s / ww**2 - 2 / ww) + C / th
        + YY * (2 / ww - 1 + uw / ww - (1 + uw) / ww**2 + Gam * YY / ww**2 + uw**2 / (Uu * ww * YY)
                - eta * YY * (YY + uw / Uu) / (L * ww**3)))
show('piece III: F = Y[(1/s + s/w^2 - 2/w) + the bracket of the text] + C/theta', zero(F_III - text))

print('--- section 4: reductions Fa, Fb and the quadratic forms ---')
t = sp.Symbol('t', positive=True)         # t = sqrt(s)
T3 = (1 - t)**2 * (1 + 2 * t)
show('C = T3/t^2', zero(2 * t + 1 / t**2 - 3 - T3 / t**2))
show('C - Y(1-1/s) at Y=-y equals [T3 - y(1-t^2)]/t^2',
     zero((T3 / t**2 + (-y) * (-(1 - 1 / t**2))) - (T3 - y * (1 - t**2)) / t**2))
# IVa: exact F with generic dropped part; beta = y/N(u,y), b = -beta
rS = sp.Symbol('r', positive=True)
NA = 1 - y + rS * y / 3 + (Gam / L) * y
betaA = y / NA
uA = M * (rS**2 - 1)
Fa = T3 / t**2 - y * (1 / t**2 - 1) + 2 * M * (1 - rS) * y + betaA * (M * rS**2 - g**2 + g**2 * y - t**2)
show('IVa: e + Gamma y = M r^2 - g^2 + g^2 y - s', zero((uA - (t**2 - 1) + Gam * y) - (M * rS**2 - g**2 + g**2 * y - t**2)))
a0 = 3 * L * T3
h1 = (1 + 2 * t) * (L * rS + 3 * g**2) - 3 * L * t**2
b1 = (1 - t)**2 * h1 + 3 * L * M * (1 - rS)**2 * t**2
G1 = 6 * g**4 * (1 - rS) + g**3 * rS * (rS + 2) + g**2 * (rS**2 - 4 * rS + 6 * t) + L * (rS - t) * (rS + 3 * t)
c1 = t**2 * G1
show('IVa: 3 L N t^2 Fa = a0 (1-y)^2 + b1 y(1-y) + c1 y^2',
     zero(3 * L * NA * t**2 * Fa - (a0 * (1 - y)**2 + b1 * y * (1 - y) + c1 * y**2)))
# IVb
wB = sp.Symbol('w', positive=True)
uB = L * (wB - 1)
NB = wB * (1 - 2 * y / 3) + (g**2 / L) * y
betaB = y / NB
Fb = T3 / t**2 - y * (1 / t**2 - 1) - y * uB / wB + betaB * (1 + uB + g**2 * y - t**2)
tau2 = 1 + g**2 + L * (wB - 1)
A0 = 3 * L * wB**2 * T3
H = (1 - t) * (1 + 2 * t) * (4 * L * wB + 3 * g**2) - 3 * L * (1 + t) * (wB - t**2)
B1 = wB * (1 - t) * H
G2 = (3 * g**2 + L * wB) * (2 * wB * (t - 1) - L * (wB - 1)) + 3 * L * wB * (tau2 - t**2)
C1 = t**2 * G2
show('IVb: 3 L w N t^2 Fb = A0 (1-y)^2 + B1 y(1-y) + C1 y^2',
     zero(3 * L * wB * NB * t**2 * Fb - (A0 * (1 - y)**2 + B1 * y * (1 - y) + C1 * y**2)))

print('--- 4.3 ---')
kk = sp.Symbol('k', positive=True)       # k = sqrt(1+g^2)
G1k = G1.subs(t, kk * rS)
coef_r2 = sp.expand(G1k).coeff(rS, 2)
show('G1(t=kr): coeff of r^2 = -2 L k (k-1) when k^2 = 1+g^2',
     zero((coef_r2 + 2 * L * kk * (kk - 1)).subs(g**2, kk**2 - 1).subs(g**3, g * (kk**2 - 1))))
G1k1 = G1k.subs(rS, 1)
show('G1(t=k, r=1) = g^2 [2g - 4 + 6k - 2Lk/(k+1)] when k^2 = 1+g^2',
     zero(sp.expand(G1k1 - g**2 * (2 * g - 4 + 6 * kk - 2 * L * kk / (kk + 1))).subs(kk**2, 1 + g**2)
          ) or zero((G1k1 - g**2 * (2 * g - 4 + 6 * kk - 2 * L * kk / (kk + 1))).subs(g, sp.sqrt(kk**2 - 1))))
G10 = sp.expand(G1.subs(t, 0))
show('G1(t=0) = L M r^2 + (2g^3 - 4g^2 - 6g^4) r + 6 g^4',
     zero(G10 - (L * M * rS**2 + (2 * g**3 - 4 * g**2 - 6 * g**4) * rS + 6 * g**4)))
show('6 L M - (3g^2 - g + 2)^2 = 2 + 10g - 7g^2 + 12g^3 - 9g^4',
     zero(6 * L * M - (3 * g**2 - g + 2)**2 - (2 + 10 * g - 7 * g**2 + 12 * g**3 - 9 * g**4)))
disc0 = (2 * g**3 - 4 * g**2 - 6 * g**4)**2 - 4 * L * M * 6 * g**4
show('disc of G1(t=0) = -4 g^4 (6LM - (3g^2-g+2)^2)',
     zero(disc0 + 4 * g**4 * (6 * L * M - (3 * g**2 - g + 2)**2)))
vert = (6 * g**4 + 4 * g**2 - 2 * g**3) / (2 * L * M)
show('vertex >= 1 <=> 3g^4 - 2g^3 + g^2 - g - 1 >= 0  (vertex - 1 = (3g^4-2g^3+g^2-g-1)/(LM))',
     zero(vert - 1 - (3 * g**4 - 2 * g**3 + g**2 - g - 1) / (L * M)))
show('G1(t=0, r=1) = 3g^3 - 3g^2 + g + 1', zero(G10.subs(rS, 1) - (3 * g**3 - 3 * g**2 + g + 1)))
ft = L / kk + 3 * g**2 / t + 2 * L * t / kk + 6 * g**2 - 3 * L * t
show('h1/t at r = t/k equals f(t)', zero((h1 / t).subs(rS, t / kk) - ft))
fk = ft.subs(t, kk)
show('f(k) = g^2 [6 + 3/k - L(3k+1)/(k(k+1))] when k^2 = 1+g^2',
     zero((fk - g**2 * (6 + 3 / kk - L * (3 * kk + 1) / (kk * (kk + 1)))).subs(g, sp.sqrt(kk**2 - 1))))
show('L(k-1) = L g^2/(k+1)', zero((L * (kk - 1) - L * g**2 / (kk + 1)).subs(g, sp.sqrt(kk**2 - 1))))

print('--- 4.4 ---')
show('tau-end: [2w(tau-1) > L(w-1)] <=> g^2 > L^2(w-1)^2/(4w^2) - L(w-1)^2/w: '
     'tau^2 - (1 + L(w-1)/(2w))^2 = g^2 - [L^2(w-1)^2/(4w^2) - L(w-1)^2/w]',
     zero(tau2 - (1 + L * (wB - 1) / (2 * wB))**2 - (g**2 - (L**2 * (wB - 1)**2 / (4 * wB**2) - L * (wB - 1)**2 / wB))))
G20 = sp.expand(G2.subs(t, 0))
show('G2(t=0) = 2gL w^2 + (1 - g - 8g^2) w + 3 g^2 L', zero(G20 - (2 * g * L * wB**2 + (1 - g - 8 * g**2) * wB + 3 * g**2 * L)))
show('G2(t=0, w=1) = 1 + g - 3g^2 + 3g^3', zero(G20.subs(wB, 1) - (1 + g - 3 * g**2 + 3 * g**3)))
show('24 g^3 L^2 - (8g^2+g-1)^2 = 24g^5 - 16g^4 + 8g^3 + 15g^2 + 2g - 1',
     zero(24 * g**3 * L**2 - (8 * g**2 + g - 1)**2 - (24 * g**5 - 16 * g**4 + 8 * g**3 + 15 * g**2 + 2 * g - 1)))
show('vertex of G2(t=0) <= 1 <=> (4g+1)(g-1) <= 0: 1 - vertex = -(4g+1)(g-1)/(4gL)',
     zero(1 - (8 * g**2 + g - 1) / (4 * g * L) + (4 * g + 1) * (g - 1) / (4 * g * L)))
show('G2 concave in t: coeff of t^2 = -3 L w', zero(sp.expand(G2).coeff(t, 2) + 3 * L * wB))
show('H decreasing in w: dH/dw = 4L(1-t)(1+2t) - 3L(1+t)', zero(sp.diff(H, wB) - (4 * L * (1 - t) * (1 + 2 * t) - 3 * L * (1 + t))))
show('H(w=1) = (t-1)[L(t-1)(3t+1) - 3g^2(1+2t)]', zero(H.subs(wB, 1) - (t - 1) * (L * (t - 1) * (3 * t + 1) - 3 * g**2 * (1 + 2 * t))))
wmin = 1 + (t**2 - M) / L
show('H(w_min) = -(t-1)(1+2t)(4t^2+4g-g^2) + 3g(1+t)(t^2-1+g)',
     zero(H.subs(wB, wmin) - (-(t - 1) * (1 + 2 * t) * (4 * t**2 + 4 * g - g**2) + 3 * g * (1 + t) * (t**2 - 1 + g))))
Hm = -(t - 1) * (1 + 2 * t) * (4 * t**2 + 4 * g - g**2) + 3 * g * (1 + t) * (t**2 - 1 + g)
show('H(w_min) convex in g: coeff of g^2 = (t-1)(1+2t) + 3(1+t)',
     zero(sp.expand(Hm).coeff(g, 2) - ((t - 1) * (1 + 2 * t) + 3 * (1 + t))))
o, p = sp.symbols('o p')
q1 = 8 * t**2 - t - 1
Ho = H.subs(wB, 1 + o)
show('(4.1) -H = L o q1 - p[L p(3t+1) + 3g^2(1+2t)], p = 1-t',
     zero(-Ho - (L * o * q1 - (1 - t) * (L * (1 - t) * (3 * t + 1) + 3 * g**2 * (1 + 2 * t)))))
G2o = G2.subs(wB, 1 + o)
pp = 1 - t
show('(4.2) G2 = 2L(L-p)o^2 + o[2L^2 + Lp(3t-1) - 6g^2 p] + 3g^2(g+2t-1) + Lp(1+3t)',
     zero(G2o - (2 * L * (L - pp) * o**2 + o * (2 * L**2 + L * pp * (3 * t - 1) - 6 * g**2 * pp)
                 + 3 * g**2 * (g + 2 * t - 1) + L * pp * (1 + 3 * t))))
show('B1^2 < 4 A0 C1  <=>  H^2 < 12 L (1+2t) t^2 G2 (ratio identity)',
     zero(4 * A0 * C1 - B1**2 - wB**2 * (1 - t)**2 * (12 * L * (1 + 2 * t) * t**2 * G2 - H**2)))
show('t(1+2t) - q1/2 = 1/2 + 3t/2 - 2t^2', zero(t * (1 + 2 * t) - q1 / 2 - (sp.Rational(1, 2) + 3 * t / 2 - 2 * t**2)))
show('q1 - 6t^2 = (2t+1)(t-1)', zero(q1 - 6 * t**2 - (2 * t + 1) * (t - 1)))
print('roots of q1:', sp.solve(q1, t), [float(z) for z in sp.solve(q1, t)])
print('q1(2/3) =', q1.subs(t, sp.Rational(2, 3)))
