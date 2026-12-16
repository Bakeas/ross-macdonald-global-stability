"""Re-check the delta = 0 'V' > 0' candidates of attack_m2.py in EXACT arithmetic, and recompute them in
floating point with the cancellation-free form W' = -mu W - delta z instead of (S+I+R)'."""
import sys
sys.path.insert(0, __file__.rsplit("\\", 1)[0].rsplit("/", 1)[0])
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import differential_evolution
import attack_m2 as A
from exact_m2 import P2

np.seterr(all="ignore")
for name, dz, rz in (("delta=0", True, False), ("delta=r2=0", True, True)):
    fun = A.make_obj("VD", dz, rz)
    r = differential_evolution(fun, A.PB + A.SB, seed=1, popsize=30, maxiter=400, tol=1e-12, polish=True)
    x = r.x
    m = A.model(x[:9], dz, rz)
    I, S, R, u, h, rho, c = A.unpack(m, x[9:], reach=True)
    Aw = A.weight_A(m, c)
    # float, cancellation-free
    Z = rho * I; X = m["M"] - Z
    W = S + I + R - (m["Ss"] + m["Is"] + m["Rs"]); z = I - m["Is"]
    print(f"{name}: float objective {r.fun:.3e}; A = {Aw:.3e}; W = {W:.3e}; I/N = {I/m['N']:.3e}")
    # exact
    p = P2(Fr(m["mu"]), Fr(0), Fr(m["r1"]), Fr(m["r2"]), Fr(m["mu"]) * Fr(m["N"]), Fr(m["b"]), Fr(m["Rq"]),
           Fr(m["beta"]), Fr(m["mu_v"]))
    k = 0
    while not p.cond_star() and k < 200:
        p = P2(p.mu, p.delta, p.r1, p.r2, p.Lh, p.b, p.Rq, p.beta, p.mu_v * (1 + Fr(1, 10**13))); k += 1
    cF = Fr(c)
    if p.quantities(cF)[3] <= 0:
        lo, hi = p.c_roots(); mid = Fr((lo + hi) / 2)
        for j in range(1, 40):
            c2 = cF + (mid - cF) * Fr(1, 10**(40 - j))
            if p.quantities(c2)[3] > 0:
                cF = c2; break
    kappa, theta, Aex, low = p.proof_constants(cF)
    IF = min(Fr(I), p.N); SF = min(Fr(S), p.N - IF); RF = min(Fr(R), p.N - IF - SF)
    rhoF = min(Fr(rho), p.H, p.M / IF); ZF = rhoF * IF; XF = p.M - ZF
    Vd = p.Vdot(SF, IF, RF, XF, ZF, cF, Aex)
    print(f"   exact: (*) holds {p.cond_star()}, kappa>0 {kappa > 0}, exact V' = {float(Vd):.6e}  -> V' < 0: {Vd < 0}")
