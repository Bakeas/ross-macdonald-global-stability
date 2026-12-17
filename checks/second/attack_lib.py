"""NUMERICAL ONLY: V from its DEFINITION and dV/dt from the original equations.

Written separately from ../check_theorem.py; the formula (13) for F is not used:
 * V is evaluated from its definition (A and B by closed-form integrals of alpha and of t/N),
 * the gradient of V is obtained by complex-step differentiation (an automatic differentiation:
   exact up to rounding, no subtraction error),
 * dV/dt = grad V . f, where f is the original 4-dim field (X = 1 - Z) written in natural
   coordinates (s, i, r, v) = (S/S*, I/I*, R/R*, Z/Z*); this change of coordinates was checked
   exactly against the original equations in sym_derive.py.
Two implementations: numpy (vectorised, float64 complex) for the search, mpmath (any precision)
for re-evaluation of the worst points.  Variants: 'new' (the function of the note), 'ctrl_N2' (Gamma/L -> 2Gamma/L
in N), 'ctrl_T1' (factor 2 in T -> 1), 'old' (the pair of version 2.0.0, Appendix B).
Notation of these programs and of the note (version 3.0.0): A, B, b, B_u are Phi, Psi, Psi_Y, Psi_u; M is k^2; t is sqrt(s)
or an integration variable; rr is R/R*.
"""
import numpy as np
import mpmath as mp


class Params:
    def __init__(self, d, r1, r2, Rt, Xs, m=1.0, variant='new'):
        self.d, self.r1, self.r2, self.Rt, self.Xs, self.m = d, r1, r2, Rt, Xs, m
        self.variant = variant
        self.Zs = 1.0 - Xs
        self.ah = 1 + d + r1
        self.Sig = 1 + d + r1 + r2
        self.chi = (d + r1) / (1 + r2)
        self.zeta = (Rt - 1) / (1 + d + r1 / (1 + r2))
        self.gam = self.chi * self.zeta
        self.Gam = (1 + self.chi) * self.zeta
        self.U = d * r2 * self.zeta / (1 + r2)
        self.theta = r1 * r2 / ((1 + r2) * self.ah)
        self.g = np.sqrt(self.Gam)
        self.L = 1 + self.g
        self.M = 1 + self.Gam
        self.cdip = 1.5 if self.zeta > 10 else 0.0       # old pair (M5)

    def __repr__(self):
        return (f"d={self.d:.3g} rho1={self.r1:.3g} rho2={self.r2:.3g} Rt={self.Rt:.6g} X*={self.Xs:.6g} "
                f"[{self.variant}] theta={self.theta:.4g} zeta={self.zeta:.4g} Gamma={self.Gam:.4g} U={self.U:.4g}")


# ---------------------------------------------------------------- numpy implementation
def _series(z, coeffs):
    out = np.zeros_like(z)
    for c in reversed(coeffs):
        out = out * z + c
    return out

_PHI = [1.0 / (k + 2) * (-1) ** k for k in range(14)]          # (z - log1p z)/z^2 = 1/2 - z/3 + z^2/4 ...
def phi_np(z):
    small = np.abs(z) < 1e-2
    zz = np.where(small, 1.0, z)
    big = (zz - np.log1p(zz)) / zz**2
    return np.where(small, _series(z, _PHI), big)

def lfun_np(x):                     # x - 1 - ln x  (series near 1, direct log elsewhere: exact for tiny x)
    z = x - 1
    small = np.abs(z) < 1e-2
    zz = np.where(small, 0.0, z)
    xx = np.where(small, 2.0, x)
    return np.where(small, z * z * _series(z, _PHI), zz - np.log(xx))

_BIN = []                           # (1+z)^{3/2} - 1 - 3z/2 = sum_{k>=2} binom(3/2,k) z^k
_c = 1.0
for _k in range(1, 16):
    _c = _c * (1.5 - (_k - 1)) / _k
    if _k >= 2:
        _BIN.append(_c)
def g2_np(z):
    small = np.abs(z) < 1e-2
    zz = np.where(small, 0.5, z)
    big = (1 + zz) * np.sqrt(1 + zz) - 1 - 1.5 * zz
    return np.where(small, z * z * _series(z, _BIN), big)

def A_np(P, u, onep):
    """onep = 1 + u/M = r^2, computed by the caller without cancellation."""
    if P.variant == 'old':
        return A_old_np(P, u)
    ur = u.real
    zp = np.where(ur >= 0, u, 0.0) / P.L
    Apos = P.L**2 * zp * zp * phi_np(zp)                  # L^2 (z - log1p z)
    zn = np.where(ur < 0, u, 0.0) / P.M
    small = np.abs(zn) < 1e-2
    op = np.where(small | (ur >= 0), 1.0, onep)
    big = op * np.sqrt(op) - 1 - 1.5 * np.where(small, 0.5, zn)
    Aneg = (4 * P.M**2 / 3) * np.where(small, zn * zn * _series(zn, _BIN), big)
    return np.where(ur >= 0, Apos, Aneg)

def B_np(P, u, Y, onep, rr):
    """onep = 1 + u/M, rr = 1 + Y, both computed by the caller without cancellation."""
    if P.variant == 'old':
        return B_old_np(P, Y)
    ur, Yr = u.real, Y.real
    L, M, Gam, Sig = P.L, P.M, P.Gam, P.Sig
    cN = 2.0 if P.variant == 'ctrl_N2' else 1.0
    cT = 1.0 if P.variant == 'ctrl_T1' else 2.0
    up = np.where(ur >= 0, u, 0.0)
    w = 1 + up / L
    T = cT * (1 + up) * Sig / (Gam * (Sig - 1))
    B_I = (1 - u / M) * Y**2 / 2
    B_III = Y**2 / (2 * w**2)
    B_II = Y**2 / 2 - (T**2 / 2) * (1 - 1 / w**2)
    y = -Y
    # N(u,t) = a + c t
    a_pos, c_pos = w, cN * Gam / L - 2 * w / 3
    r = np.sqrt(np.where(ur < 0, onep, 1.0))
    a_neg, c_neg = 1.0, -1 + r / 3 + cN * Gam / L
    a = np.where(ur >= 0, a_pos, a_neg)
    c = np.where(ur >= 0, c_pos, c_neg)
    yy = np.where(Yr < 0, y, 0.0)
    # N(u,y) computed without cancellation: u<0: (1-y) + y(r/3 + cN Gam/L) = rr + y(...)
    Ny = np.where(ur >= 0, w * (1 - 2 * yy / 3) + cN * Gam / L * yy, np.where(Yr < 0, rr, 1.0) + yy * (r / 3 + cN * Gam / L))
    z = c * yy / a
    small = np.abs(z) < 1e-2
    zs = np.where(small, 1.0, z)
    Nr = np.where(small, 2.0, Ny / a)
    B_IV = yy * yy / a * np.where(small, _series(z, _PHI), (zs - np.log(Nr)) / zs**2)
    out = np.where(Yr >= 0,
                   np.where(ur < 0, B_I, np.where(Yr <= T.real, B_III, B_II)),
                   B_IV)
    return out

def A_old_np(P, u):
    U = P.U
    ur = u.real
    out = u * u / 2
    if U > 4:
        u1 = U - 2 * np.sqrt(U)
        K = np.sqrt(U + 1)
        def Fq(q):
            return 4 * U * (-q - (K - 1) / 2 * np.log(K - q) + (K + 1) / 2 * np.log(K + q))
        mid = (ur > 0) & (ur < u1)
        um = np.where(mid, u, 0.5 * u1)
        q = np.sqrt(1 + um)
        Amid = Fq(q) - Fq(1.0)
        q1 = np.sqrt(1 + u1)
        Au1 = Fq(q1) - Fq(1.0)
        Ahigh = Au1 + (u * u - u1 * u1) / 2
        out = np.where(mid, Amid, np.where(ur >= u1, Ahigh, out))
    return out

def B_old_np(P, Y):
    Yr = Y.real
    c = P.cdip
    Yp = np.where(Yr > 0, Y, 0.5)
    Bpos = Yp * Yp * phi_np(Yp)                           # Y - log(1+Y)
    Bneg = Y**2 / 2 + c * (Y**3 / 3 + Y**4 / 4)
    return np.where(Yr > 0, Bpos, Bneg)

def V_nat_np(P, s, i, rr, v):
    Y = rr - 1
    u = (s - 1) + P.zeta * (i - 1 + P.chi * Y)
    x = (1 - P.Zs * v) / P.Xs
    logs = lfun_np(i) + lfun_np(s) / P.zeta + (P.ah * P.Xs / (P.m * P.Zs)) * (P.Xs * lfun_np(x) + P.Zs * lfun_np(v))
    onep = (s + P.zeta * i + P.gam * rr) / P.M            # = 1 + u/M exactly
    host = P.theta * P.ah * (A_np(P, u, onep) / P.U + P.zeta / (1 + P.r2) * B_np(P, u, Y, onep, rr))
    return logs + host

def field_nat(P, s, i, rr, v):
    Y = rr - 1
    x = (1 - P.Zs * v) / P.Xs
    ds = (1 - s) + P.ah * P.zeta * (1 - v * s) + P.theta * P.ah * P.zeta * Y
    di = P.ah * (v * s - i)
    dr = (1 + P.r2) * (i - rr)
    dv = P.m * (x * i - v)
    return ds, di, dr, dv

def dVdt_np(P, s, i, rr, v):
    """returns (D4, sum of |terms|); arrays of real states."""
    st = [np.asarray(z, dtype=complex) for z in (s, i, rr, v)]
    f = field_nat(P, *[z.real for z in st])
    D = np.zeros(st[0].shape)
    Sabs = np.zeros(st[0].shape)
    for k in range(4):
        h = 1e-30 * np.maximum(np.abs(st[k].real), 1e-3)
        pert = [z.copy() for z in st]
        pert[k] = pert[k] + 1j * h
        grad = V_nat_np(P, *pert).imag / h
        term = grad * f[k]
        D += term
        Sabs += np.abs(term)
    return D, Sabs


# ---------------------------------------------------------------- mpmath implementation (scalar)
def _phi_mp(z):
    if abs(z) < mp.mpf('1e-8'):
        return sum(((-1) ** k) * z**k / (k + 2) for k in range(12))
    return (z - mp.log1p(z)) / z**2

def _l_mp(x):
    z = x - 1
    if abs(z) < mp.mpf('1e-8'):
        return z * z * _phi_mp(z)
    return z - mp.log(x)

def A_mp(P, u, prm):
    if P.variant == 'old':
        U = prm['U']
        u1 = U - 2 * mp.sqrt(U) if U > 4 else mp.mpf(0)
        if U > 4 and mp.re(u) > 0:
            K = mp.sqrt(U + 1)
            Fq = lambda q: 4 * U * (-q - (K - 1) / 2 * mp.log(K - q) + (K + 1) / 2 * mp.log(K + q))
            if mp.re(u) < u1:
                return Fq(mp.sqrt(1 + u)) - Fq(mp.mpf(1))
            return Fq(mp.sqrt(1 + u1)) - Fq(mp.mpf(1)) + (u * u - u1 * u1) / 2
        return u * u / 2
    L, M = prm['L'], prm['M']
    if mp.re(u) >= 0:
        z = u / L
        return L**2 * z * z * _phi_mp(z)
    z = u / M
    if abs(z) < mp.mpf('1e-8'):
        g2 = sum(mp.binomial(mp.mpf(3) / 2, k) * z**k for k in range(2, 14))
    else:
        g2 = (1 + z) * mp.sqrt(1 + z) - 1 - mp.mpf(3) / 2 * z
    return 4 * M**2 / 3 * g2

def B_mp(P, u, Y, prm):
    if P.variant == 'old':
        c = mp.mpf(P.cdip)
        if mp.re(Y) > 0:
            return Y * Y * _phi_mp(Y)
        return Y**2 / 2 + c * (Y**3 / 3 + Y**4 / 4)
    L, M, Gam, Sig = prm['L'], prm['M'], prm['Gam'], prm['Sig']
    cN = 2 if P.variant == 'ctrl_N2' else 1
    cT = 1 if P.variant == 'ctrl_T1' else 2
    if mp.re(Y) >= 0:
        if mp.re(u) < 0:
            return (1 - u / M) * Y**2 / 2
        w = 1 + u / L
        T = cT * (1 + u) * Sig / (Gam * (Sig - 1))
        if mp.re(Y) <= mp.re(T):
            return Y**2 / (2 * w**2)
        return Y**2 / 2 - T**2 / 2 * (1 - 1 / w**2)
    y = -Y
    if mp.re(u) >= 0:
        w = 1 + u / L
        a, c = w, cN * Gam / L - 2 * w / 3
    else:
        r = mp.sqrt(1 + u / M)
        a, c = mp.mpf(1), -1 + r / 3 + cN * Gam / L
    return y * y / a * _phi_mp(c * y / a)

def mp_params(P):
    f = lambda z: mp.mpf(z)
    d, r1, r2, Rt, Xs = f(P.d), f(P.r1), f(P.r2), f(P.Rt), f(P.Xs)
    prm = dict(d=d, r1=r1, r2=r2, Xs=Xs, Zs=1 - Xs, ah=1 + d + r1, Sig=1 + d + r1 + r2,
               chi=(d + r1) / (1 + r2), zeta=(Rt - 1) / (1 + d + r1 / (1 + r2)), m=f(P.m))
    prm['gam'] = prm['chi'] * prm['zeta']
    prm['Gam'] = (1 + prm['chi']) * prm['zeta']
    prm['U'] = d * r2 * prm['zeta'] / (1 + r2)
    prm['theta'] = r1 * r2 / ((1 + r2) * prm['ah'])
    prm['L'] = 1 + mp.sqrt(prm['Gam'])
    prm['M'] = 1 + prm['Gam']
    return prm

def V_nat_mp(P, prm, s, i, rr, v):
    Y = rr - 1
    u = (s - 1) + prm['zeta'] * (i - 1 + prm['chi'] * Y)
    x = (1 - prm['Zs'] * v) / prm['Xs']
    logs = (_l_mp(i) + _l_mp(s) / prm['zeta']
            + (prm['ah'] * prm['Xs'] / (prm['m'] * prm['Zs'])) * (prm['Xs'] * _l_mp(x) + prm['Zs'] * _l_mp(v)))
    host = prm['theta'] * prm['ah'] * (A_mp(P, u, prm) / prm['U'] + prm['zeta'] / (1 + prm['r2']) * B_mp(P, u, Y, prm))
    return logs + host

def dVdt_mp(P, s, i, rr, v, dps=50):
    with mp.workdps(dps):
        prm = mp_params(P)
        st = [mp.mpf(z) for z in (s, i, rr, v)]
        Y = st[2] - 1
        x = (1 - prm['Zs'] * st[3]) / prm['Xs']
        f = [(1 - st[0]) + prm['ah'] * prm['zeta'] * (1 - st[3] * st[0]) + prm['theta'] * prm['ah'] * prm['zeta'] * Y,
             prm['ah'] * (st[3] * st[0] - st[1]),
             (1 + prm['r2']) * (st[1] - st[2]),
             prm['m'] * (x * st[1] - st[3])]
        D = mp.mpf(0)
        Sabs = mp.mpf(0)
        for k in range(4):
            h = mp.mpf(10) ** (-dps + 5) * max(abs(st[k]), mp.mpf('1e-3'))
            pert = [mp.mpc(z) for z in st]
            pert[k] = pert[k] + mp.mpc(0, h)
            grad = mp.im(V_nat_mp(P, prm, *pert)) / h
            D += grad * f[k]
            Sabs += abs(grad * f[k])
        return D, Sabs


def u_of(P, s, i, rr):
    return (s - 1) + P.zeta * (i - 1 + P.chi * (rr - 1))

def i_of(P, s, u, Y):
    """invert u = (s-1) + zeta(i - 1 + chi Y)."""
    return 1 + (u - (s - 1)) / P.zeta - P.chi * Y
