"""Exact check (SymPy) of the algebraic identities in the proof on paper of bigdog69-lab, December 16, 2026:
https://github.com/bigdog69-lab/left-to-solve-biology/tree/f14d39f1029710486298b1963403b5fb30a009ab/verification/ross-macdonald

This is a check of somebody else's proof, not of the note in this repository. It checks identities only. The inequality between
arithmetic and geometric means, the case D = 0 of the bound for H, and the final argument (compactness, convergence) were read, not checked here.
Notation as in that proof: x, u, r, w, z are S_h, I_h, R_h, S_v, I_v divided by their equilibrium values; m = mu_h, n = mu_v,
a = m + delta + r1, b = m + r2, J = I*/S*, h = beta_h I*, g = r2 R*/S*.
"""
import sys

from sympy import diff, log, simplify, symbols

m, n, dl, r1, r2, J, h, eta = symbols("m n delta r1 r2 J h eta", positive=True)
x, u, r, w, z, S, Xs = symbols("x u r w z S Xs", positive=True)
a, b = m + dl + r1, m + r2
g = r1 * r2 * J / b
count = bad = 0


def ok(name, expr):
    global count, bad
    good = simplify(expr) == 0
    count, bad = count + 1, bad + (not good)
    print(("OK    " if good else "FAIL  ") + name)


# 1. The system for the ratios, from the original model and the equilibrium relations.
I, R = J * S, r1 * J * S / b
Z = h * Xs / n
bv, bh = a * I / (Z * S), h / I
Lh, Lv = a * I + m * S - r2 * R, h * Xs + n * Xs
s_, i_, r_, x_, z_ = S * x, I * u, R * r, Xs * w, Z * z
true = [(Lh - bv * z_ * s_ - m * s_ + r2 * r_) / S, (bv * z_ * s_ - a * i_) / I, (r1 * i_ - b * r_) / R,
        (Lv - bh * x_ * i_ - n * x_) / Xs, (bh * x_ * i_ - n * z_) / Z]
F = [m * (1 - x) + a * J * (1 - x * z) + g * (r - 1), a * (x * z - u), b * (u - r), n * (1 - w) + h * (1 - w * u), n * (w * u - z)]
for name, p, q in zip("x u r w z".split(), true, F):
    ok("equation for %s'" % name, p - q)
ok("a J - g = J (m + delta + r1 m / b), so 0 < g < a J", a * J - g - J * (m + dl + r1 * m / b))

# 2. The weight: eta solves (delta - eta)(b + (r1 + eta) J) = eta r2 J. We eliminate delta.
D = eta * r2 * J / (b + (r1 + eta) * J)
el = {dl: eta + D}
P = (r1 + eta) * J / b
B = 1 + J + P
v = (x + J * u + P * r) / B
ok("b P = J (a - m - D)", (b * P - J * (a - m - D)).subs(el))
ok("(b - m - D) P = g + D", ((b - m - D) * P - (g + D)).subs(el))
ok("v' = (m + D)(1 - v) + D (x - r)/B", ((F[0] + J * F[1] + P * F[2]) / B - (m + D) * (1 - v) - D * (x - r) / B).subs(el))

# 3. The bound for H = phi(v)/D, D > 0: the slack is m (v - 1)^2/(D v).
V, Dp, q = symbols("V Dp", positive=True) + (symbols("q", real=True),)  # q = (x - r)/B
ok("slack of the bound for H (D > 0)", (-(V - 1)**2 / V + (V - 1) * q / V) - (1 - 1 / V) / Dp * ((m + Dp) * (1 - V) + Dp * q)
   - m * (V - 1)**2 / (Dp * V))

# 4. The derivative of the four classical terms.
phi = lambda y: y - 1 - log(y)
L4 = phi(x) + J * phi(u) + a * J / h * phi(w) + a * J / n * phi(z)
A, E, G = x * z / u, 1 / w, w * u / z
ok("derivative of the classical terms", -sum(diff(L4, c) * f for c, f in zip((x, u, r, w, z), F))
   - (m * (x - 1)**2 / x + a * J * n / h * (w - 1)**2 / w + (a * J - g) * (1 / x + A + E + G - 4) + g * (r / x - r + A + E + G - 3)))
ok("A F G = x", A * E * G - x)

# 5. The coefficient of g, with X = x/v and t = r/v, and the two squares.
Bs, X, t, sq = symbols("B X t sq", positive=True)
ok("J (u - r) = v (B - X - (B - 1) t)", J * (u - r) - v * (B - x / v - (B - 1) * r / v))
low = (t / X - t * V) - 3 - (1 - 1 / (t * V)) * V * (Bs - X - (Bs - 1) * t) / Bs + (V - 1)**2 / V - (V - 1) * (X - t) / Bs
shown = t / X - t + 1 / V - 4 + (1 - t) * (Bs - X - (Bs - 1) * t) / (Bs * t)
ok("coefficient of g, as displayed there", low - shown)
ok("completing the two squares", shown.subs(X, sq**2) - ((sq - 1)**2 / Bs + (Bs - sq**2) * (sq - t)**2 / (Bs * t * sq**2) + 1 / V + 2 / sq - 6))

print("%d identities, %d failures" % (count, bad))
sys.exit(1 if bad else 0)
