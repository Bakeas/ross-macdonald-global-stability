/-
# Ross–Macdonald SIRS–SI model with waning immunity: the key inequality of the
# Lyapunov function for all parameters

Core of the proof of the note "Global stability of the endemic equilibrium of a Ross–Macdonald
model with waning immunity and disease-induced death", version 3.0.0 (Vasileios Bakeas),
https://github.com/Bakeas/ross-macdonald-global-stability

Informal context. Scaled host–vector system (time 1/μ):
  S' = 1 − B Z S − S + ρ2 R,  I' = B Z S − a I,  R' = ρ1 I − (1+ρ2) R,
  X' = m (1 − X − b X I),     Z' = m (b X I − Z),     a = 1 + d + ρ1.
The Lyapunov function is V = ℓ(i) + ℓ(s)/ζ + (mosquito pair) + θ a [A(u)/U + ζ/(1+ρ2) B(u,Y)].
Its derivative is −aθF − (nonnegative terms), and the KEY INEQUALITY says F > 0 except at the
equilibrium.

This file formalises the real-inequality part of the proof (no ODE theory):
* `G1_pos`, `h1_nonneg`, `G2_pos`, `H_nonpos`, `H_sq_lt`, `Fa_pos`, `Fb_pos`: pieces IVa and IVb;
* `pieceI`, ..., `pieceIVb`, `key_inequality`: the five pieces and the key inequality;
* `F_I_pos`, ..., `F_IVb_pos`: the key inequality on each closed piece (Proposition 6.1);
* `Jint_nonneg`, `Jint_le`, `Jneg_nonneg`: the bounds for the integral J in piece IV;
* `deriv_identity`: the derivative identity (14) as an algebraic identity;
* `hasDerivAt_Apos`, `hasDerivAt_Aneg`, `pieceI_derivs`, `pieceII_derivs`, `pieceIII_derivs`,
  `pieceIV_dY`: derivatives of the explicit functions A and B;
* `F0_pos`: the inequality of the case d = 0 (part (i) of the proof of Lemma 8.1).

Notation of this file and of the note:
  A, α, B, b, B_u, M, t = √s, o, p, q1, A0, B1, C1  (here)
  Φ, α, Ψ, Ψ_Y, Ψ_u, k², σ, n, p, φ, b0, b1, σ²G2    (note).
In the comments below, "the draft" is the working draft of the proof, and the numbers refer to it:
(2.1) is (14), (2.2) is (13), section 3 is pieces (I)–(III) and section 4 is pieces (IVa)
and (IVb) of Section 6 of the note.

Proof idea of the polynomial lemmas: a quadratic that is concave (convex) in one variable is
written exactly as the linear interpolation of its end values plus (minus) a nonnegative product,
so only the end values have to be checked; square roots are replaced by a variable k (or τ, gm)
with k² = 1 + g², and every identity is closed by `ring` / `linear_combination`.
-/
import Mathlib

namespace RossMacdonaldAllParams

open Real

/-- From `0 ≤ a b` and `0 < a`, `0 ≤ b`. -/
lemma nonneg_of_mul_nonneg_pos {a b : ℝ} (ha : 0 < a) (h : 0 ≤ a * b) : 0 ≤ b := by
  by_contra hb
  nlinarith [mul_neg_of_pos_of_neg ha (not_le.mp hb)]

/-! ## Section 4.3: piece IVa -/

/-- `G1` of section 4.2 (coefficient of y² in piece IVa, divided by t²). -/
def G1 (g r t : ℝ) : ℝ :=
  6 * g ^ 4 * (1 - r) + g ^ 3 * r * (r + 2) + g ^ 2 * (r ^ 2 - 4 * r + 6 * t) + (1 + g) * (r - t) * (r + 3 * t)

/-- The constant `G1(t = 0) = L M r² + (2g³ − 4g² − 6g⁴) r + 6g⁴` is positive for `0 ≤ r ≤ 1`. -/
lemma G1_zero_pos (g r : ℝ) (hg : 0 < g) (_hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 < G1 g r 0 := by
  rcases le_total g 1 with h | h
  · -- negative discriminant: 4LM·q = (2LMr + b)² + 4g⁴(6LM − (3g²−g+2)²)
    have hpoly : 0 < 2 + 10 * g - 7 * g ^ 2 + 12 * g ^ 3 - 9 * g ^ 4 := by
      nlinarith [mul_pos hg hg, mul_pos (mul_pos hg hg) hg, sub_nonneg.mpr h,
        mul_nonneg (mul_nonneg (mul_nonneg hg.le hg.le) hg.le) (sub_nonneg.mpr h)]
    have hLM : 0 < (1 + g) * (1 + g ^ 2) := by positivity
    have key : 4 * ((1 + g) * (1 + g ^ 2)) * G1 g r 0 =
        (2 * ((1 + g) * (1 + g ^ 2)) * r + (2 * g ^ 3 - 4 * g ^ 2 - 6 * g ^ 4)) ^ 2
          + 4 * g ^ 4 * (2 + 10 * g - 7 * g ^ 2 + 12 * g ^ 3 - 9 * g ^ 4) := by
      unfold G1; ring
    have hg4 : 0 < g ^ 4 := by positivity
    have : 0 < 4 * ((1 + g) * (1 + g ^ 2)) * G1 g r 0 := by
      rw [key]; nlinarith [sq_nonneg (2 * ((1 + g) * (1 + g ^ 2)) * r + (2 * g ^ 3 - 4 * g ^ 2 - 6 * g ^ 4))]
    have h4 : 0 < 4 * ((1 + g) * (1 + g ^ 2)) := by positivity
    exact pos_of_mul_pos_right this h4.le
  · -- vertex at r ≥ 1: q(r) = q(1) + (1 − r)(−b − LM(1 + r))
    have key : G1 g r 0 = (3 * g ^ 3 - 3 * g ^ 2 + g + 1)
        + (1 - r) * ((6 * g ^ 4 + 4 * g ^ 2 - 2 * g ^ 3) - (1 + g) * (1 + g ^ 2) * (1 + r)) := by
      unfold G1; ring
    have h1 : 0 < 3 * g ^ 3 - 3 * g ^ 2 + g + 1 := by nlinarith [mul_nonneg (mul_nonneg hg.le hg.le) (sub_nonneg.mpr h)]
    have h2 : 0 ≤ (6 * g ^ 4 + 4 * g ^ 2 - 2 * g ^ 3) - (1 + g) * (1 + g ^ 2) * (1 + r) := by
      have : (1 + g) * (1 + g ^ 2) * (1 + r) ≤ (1 + g) * (1 + g ^ 2) * 2 := by
        have : 0 ≤ (1 + g) * (1 + g ^ 2) := by positivity
        nlinarith
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hg.le hg.le) hg.le) (sub_nonneg.mpr h),
        mul_nonneg (mul_nonneg hg.le hg.le) (sub_nonneg.mpr h), sub_nonneg.mpr h]
    rw [key]; nlinarith [mul_nonneg (sub_nonneg.mpr hr1) h2]

/-- Lemma 1 (`G1_pos`): `g > 0, 0 < r ≤ 1, 0 < t, t² ≤ (1+g²) r²` imply `G1 > 0`. -/
theorem G1_pos (g r t : ℝ) (hg : 0 < g) (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 < t)
    (htr : t ^ 2 ≤ (1 + g ^ 2) * r ^ 2) : 0 < G1 g r t := by
  set k := Real.sqrt (1 + g ^ 2) with hkdef
  have hk2 : k ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hk1 : 1 < k := by nlinarith [mul_pos hg hg]
  have hkr : t ≤ k * r := by
    have h1 : t ^ 2 ≤ (k * r) ^ 2 := by rw [mul_pow, hk2]; exact htr
    nlinarith [mul_nonneg hk0 hr.le]
  -- end value t = k r: concave in r, positive at r = 0 and r = 1
  have hG1k1 : 0 < G1 g 1 k := by
    have key : (k + 1) * G1 g 1 k = g ^ 2 * (2 + 2 * g + 6 * g ^ 2) := by
      unfold G1; linear_combination (6 * g ^ 2 - 3 * g * k - g - 3 * k - 1) * hk2
    have : 0 < (k + 1) * G1 g 1 k := by rw [key]; positivity
    exact pos_of_mul_pos_right this (by linarith)
  have hG1kr : 0 < G1 g r (k * r) := by
    have key : G1 g r (k * r) = (1 - r) * (6 * g ^ 4) + r * G1 g 1 k
        + 2 * (1 + g) * k * (k - 1) * r * (1 - r) := by
      unfold G1; linear_combination (-r * (g + 1) * (r - 1)) * hk2
    rw [key]
    have a1 : 0 ≤ (1 - r) * (6 * g ^ 4) := mul_nonneg (by linarith) (by positivity)
    have a2 : 0 < r * G1 g 1 k := mul_pos hr hG1k1
    have a3 : 0 ≤ 2 * (1 + g) * k * (k - 1) * r * (1 - r) := by
      have : 0 ≤ k - 1 := by linarith
      have : 0 ≤ 1 - r := by linarith
      positivity
    linarith
  have hG10 : 0 < G1 g r 0 := G1_zero_pos g r hg hr.le hr1
  -- concave in t: k r G1(t) = (k r − t) G1(0) + t G1(k r) + 3 L k r t (k r − t)
  have key : k * r * G1 g r t = (k * r - t) * G1 g r 0 + t * G1 g r (k * r)
      + 3 * (1 + g) * k * r * t * (k * r - t) := by
    unfold G1; ring
  have hkrpos : 0 < k * r := mul_pos (by linarith) hr
  have : 0 < k * r * G1 g r t := by
    rw [key]
    have b1 : 0 ≤ (k * r - t) * G1 g r 0 := mul_nonneg (by linarith) hG10.le
    have b2 : 0 < t * G1 g r (k * r) := mul_pos ht hG1kr
    have b3 : 0 ≤ 3 * (1 + g) * k * r * t * (k * r - t) := by
      have : 0 ≤ k * r - t := by linarith
      have : 0 ≤ 1 + g := by linarith
      positivity
    linarith
  exact pos_of_mul_pos_right this hkrpos.le

/-- `L (k − 1) ≤ g²` when `k² = 1 + g²`, `k ≥ 0`, `g > 0`. -/
lemma L_km1_le (g k : ℝ) (hg : 0 < g) (hk0 : 0 ≤ k) (hk2 : k ^ 2 = 1 + g ^ 2) :
    (1 + g) * (k - 1) ≤ g ^ 2 := by
  have hgk : g ≤ k := by nlinarith
  -- (k+1) L (k−1) = L g² ≤ (k+1) g²
  have h : (k + 1) * ((1 + g) * (k - 1)) = (1 + g) * g ^ 2 := by linear_combination (1 + g) * hk2
  have h2 : (1 + g) * g ^ 2 ≤ (k + 1) * g ^ 2 := by nlinarith [sq_nonneg g]
  have hk1 : 0 < k + 1 := by linarith
  nlinarith

/-- Lemma 2 (`h1_nonneg`): under the hypotheses of `G1_pos`,
`(1 + 2t)(L r + 3g²) − 3 L t² ≥ 0`. -/
theorem h1_nonneg (g r t : ℝ) (hg : 0 < g) (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 < t)
    (htr : t ^ 2 ≤ (1 + g ^ 2) * r ^ 2) :
    0 ≤ (1 + 2 * t) * ((1 + g) * r + 3 * g ^ 2) - 3 * (1 + g) * t ^ 2 := by
  set k := Real.sqrt (1 + g ^ 2) with hkdef
  have hk2 : k ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hk1 : 1 < k := by nlinarith [mul_pos hg hg]
  have hkr : t ≤ k * r := by
    have h1 : t ^ 2 ≤ (k * r) ^ 2 := by rw [mul_pow, hk2]; exact htr
    nlinarith [mul_nonneg hk0 hr.le]
  have hLk : (1 + g) * (k - 1) ≤ g ^ 2 := L_km1_le g k hg hk0 hk2
  rcases le_total t 1 with h | h
  · -- t ≤ 1: 1 + 2t ≥ 3t and L t ≤ L r + g²
    have hLt : (1 + g) * t ≤ (1 + g) * r + g ^ 2 := by
      have e1 : (1 + g) * t ≤ (1 + g) * (k * r) := mul_le_mul_of_nonneg_left hkr (by linarith)
      have e2 : (1 + g) * (k * r) = (1 + g) * r + (1 + g) * (k - 1) * r := by ring
      have e3 : (1 + g) * (k - 1) * r ≤ (1 + g) * (k - 1) := by
        have : 0 ≤ (1 + g) * (k - 1) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      linarith
    have hA : 0 ≤ (1 + g) * r + 3 * g ^ 2 := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hA, mul_nonneg ht.le (sq_nonneg g)]
  · -- 1 ≤ t ≤ k: k·h1 ≥ P(t), P concave, P(1) > 0, P(k) > 0
    have htk : t ≤ k := le_trans hkr (by nlinarith)
    set P : ℝ → ℝ := fun t => (1 + 2 * t) * ((1 + g) * t + 3 * g ^ 2 * k) - 3 * (1 + g) * k * t ^ 2
      with hP
    have hP1 : 0 < P 1 := by
      simp only [hP]
      nlinarith [mul_pos (mul_pos hg hg) (by linarith : (0:ℝ) < k - 1)]
    have hPk : 0 < P k := by
      have key : P k = k * (2 * (1 + g) * (k - 1) + g ^ 2 * (6 * k - 3 * g)) := by
        simp only [hP]; linear_combination (-3 * k * (g + 1)) * hk2
      have hgk : g < k := by nlinarith
      rw [key]
      have : 0 < 2 * (1 + g) * (k - 1) + g ^ 2 * (6 * k - 3 * g) := by
        have a : 0 < 2 * (1 + g) * (k - 1) := by
          have : 0 < k - 1 := by linarith
          positivity
        have b : 0 < g ^ 2 * (6 * k - 3 * g) := by
          have : 0 < 6 * k - 3 * g := by linarith
          positivity
        linarith
      positivity
    have interp : (k - 1) * P t = (k - t) * P 1 + (t - 1) * P k
        + (3 * (1 + g) * k - 2 * (1 + g)) * (t - 1) * (k - t) * (k - 1) := by
      simp only [hP]; ring
    have hPt : 0 ≤ P t := by
      have : 0 ≤ (k - 1) * P t := by
        rw [interp]
        have c1 : 0 ≤ (k - t) * P 1 := mul_nonneg (by linarith) hP1.le
        have c2 : 0 ≤ (t - 1) * P k := mul_nonneg (by linarith) hPk.le
        have c3 : 0 ≤ (3 * (1 + g) * k - 2 * (1 + g)) * (t - 1) * (k - t) * (k - 1) := by
          have : 0 ≤ 3 * (1 + g) * k - 2 * (1 + g) := by nlinarith
          have : 0 ≤ t - 1 := by linarith
          have : 0 ≤ k - t := by linarith
          have : 0 ≤ k - 1 := by linarith
          positivity
        linarith
      exact nonneg_of_mul_nonneg_pos (by linarith) this
    -- k·h1 ≥ P(t) because k r ≥ t
    have hkh : P t ≤ k * ((1 + 2 * t) * ((1 + g) * r + 3 * g ^ 2) - 3 * (1 + g) * t ^ 2) := by
      simp only [hP]
      have : (1 + 2 * t) * ((1 + g) * t) ≤ (1 + 2 * t) * ((1 + g) * (k * r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkr (by linarith)) (by linarith)
      nlinarith
    have : 0 ≤ k * ((1 + 2 * t) * ((1 + g) * r + 3 * g ^ 2) - 3 * (1 + g) * t ^ 2) := le_trans hPt hkh
    exact nonneg_of_mul_nonneg_pos (by linarith) this


/-! ## Section 4.4: piece IVb -/

/-- `G2` of section 4.2 (coefficient of y² in piece IVb, divided by t²). -/
def G2 (g w t : ℝ) : ℝ :=
  (3 * g ^ 2 + (1 + g) * w) * (2 * w * (t - 1) - (1 + g) * (w - 1))
    + 3 * (1 + g) * w * (1 + g ^ 2 + (1 + g) * (w - 1) - t ^ 2)

/-- `H` of section 4.2 (`B1 = w (1 − t) H`). -/
def H (g w t : ℝ) : ℝ :=
  (1 - t) * (1 + 2 * t) * (4 * (1 + g) * w + 3 * g ^ 2) - 3 * (1 + g) * (1 + t) * (w - t ^ 2)

/-- `G2(t = 0) > 0` for `g > 0`, `w ≥ 1`. -/
lemma G2_zero_pos (g w : ℝ) (hg : 0 < g) (hw : 1 ≤ w) : 0 < G2 g w 0 := by
  rcases le_total g 1 with h | h
  · have key : G2 g w 0 = (1 + g * (1 - 3 * g + 3 * g ^ 2))
        + (w - 1) * (2 * g * (1 + g) * (w + 1) + 1 - g - 8 * g ^ 2) := by
      unfold G2; ring
    have h1 : 0 < 1 + g * (1 - 3 * g + 3 * g ^ 2) := by
      have : 0 < 1 - 3 * g + 3 * g ^ 2 := by nlinarith [sq_nonneg (g - 1 / 2)]
      positivity
    have h2 : 0 ≤ 2 * g * (1 + g) * (w + 1) + 1 - g - 8 * g ^ 2 := by
      have : 2 * g * (1 + g) * 2 ≤ 2 * g * (1 + g) * (w + 1) := by
        have : 0 ≤ 2 * g * (1 + g) := by positivity
        nlinarith
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + 4 * g) (sub_nonneg.mpr h)]
    rw [key]; nlinarith [mul_nonneg (sub_nonneg.mpr hw) h2]
  · have key : 8 * g * (1 + g) * G2 g w 0 = (4 * g * (1 + g) * w + 1 - g - 8 * g ^ 2) ^ 2
        + (24 * g ^ 5 - 16 * g ^ 4 + 8 * g ^ 3 + 15 * g ^ 2 + 2 * g - 1) := by
      unfold G2; ring
    have hp : 0 < 24 * g ^ 5 - 16 * g ^ 4 + 8 * g ^ 3 + 15 * g ^ 2 + 2 * g - 1 := by
      have h4 : 0 ≤ g ^ 4 * (g - 1) := mul_nonneg (by positivity) (sub_nonneg.mpr h)
      nlinarith [pow_pos hg 3, pow_pos hg 4, pow_pos hg 2]
    have : 0 < 8 * g * (1 + g) * G2 g w 0 := by
      rw [key]; nlinarith [sq_nonneg (4 * g * (1 + g) * w + 1 - g - 8 * g ^ 2)]
    exact pos_of_mul_pos_right this (by positivity)

/-- Lemma 3 (`G2_pos`): `g > 0, w ≥ 1, 0 < t, t² ≤ 1 + g² + L(w − 1)` imply `G2 > 0`. -/
theorem G2_pos (g w t : ℝ) (hg : 0 < g) (hw : 1 ≤ w) (ht : 0 < t)
    (htw : t ^ 2 ≤ 1 + g ^ 2 + (1 + g) * (w - 1)) : 0 < G2 g w t := by
  set τ := Real.sqrt (1 + g ^ 2 + (1 + g) * (w - 1)) with hτdef
  have hτ2 : τ ^ 2 = 1 + g ^ 2 + (1 + g) * (w - 1) := Real.sq_sqrt (by nlinarith)
  have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
  have htτ : t ≤ τ := by nlinarith
  have hw0 : 0 < w := by linarith
  -- end value t = τ: 2w(τ − 1) > L(w − 1)
  have hsq : (2 * w + (1 + g) * (w - 1)) ^ 2 < (2 * w * τ) ^ 2 := by
    have e : (2 * w * τ) ^ 2 - (2 * w + (1 + g) * (w - 1)) ^ 2
        = 4 * w ^ 2 * g ^ 2 + (w - 1) ^ 2 * (1 + g) * (4 * w - (1 + g)) := by
      rw [show (2 * w * τ) ^ 2 = 4 * w ^ 2 * τ ^ 2 by ring, hτ2]; ring
    have hpos : 0 < 4 * w ^ 2 * g ^ 2 + (w - 1) ^ 2 * (1 + g) * (4 * w - (1 + g)) := by
      rcases le_total (1 + g) (4 * w) with h | h
      · have : 0 ≤ (w - 1) ^ 2 * (1 + g) * (4 * w - (1 + g)) := by
          have : 0 ≤ 4 * w - (1 + g) := by linarith
          positivity
        have : 0 < 4 * w ^ 2 * g ^ 2 := by positivity
        linarith
      · -- L > 4w: (w−1)² L (L − 4w) ≤ w² L (L − 4) = w² (g² − 2g − 3) < 4 w² g²
        have a1 : (w - 1) ^ 2 ≤ w ^ 2 := by nlinarith
        have a2 : 0 ≤ (1 + g) * ((1 + g) - 4 * w) := mul_nonneg (by linarith) (by linarith)
        have a3 : (w - 1) ^ 2 * ((1 + g) * ((1 + g) - 4 * w)) ≤ w ^ 2 * ((1 + g) * ((1 + g) - 4 * w)) :=
          mul_le_mul_of_nonneg_right a1 a2
        have a4 : (1 + g) * ((1 + g) - 4 * w) ≤ (1 + g) * ((1 + g) - 4) := by nlinarith
        have a5 : w ^ 2 * ((1 + g) * ((1 + g) - 4 * w)) ≤ w ^ 2 * ((1 + g) * ((1 + g) - 4)) :=
          mul_le_mul_of_nonneg_left a4 (by positivity)
        have a6 : w ^ 2 * ((1 + g) * ((1 + g) - 4)) < 4 * w ^ 2 * g ^ 2 := by
          have : 0 < w ^ 2 := by positivity
          nlinarith [mul_pos this (by nlinarith [mul_pos hg hg] : (0:ℝ) < 3 * g ^ 2 + 2 * g + 3)]
        nlinarith
    linarith
  have hlin : 2 * w + (1 + g) * (w - 1) < 2 * w * τ := by
    have h0 : 0 ≤ 2 * w * τ := by positivity
    by_contra hc
    push Not at hc
    have : (2 * w * τ) ^ 2 ≤ (2 * w + (1 + g) * (w - 1)) ^ 2 := by
      have := mul_self_le_mul_self h0 hc
      nlinarith
    linarith
  have hG2τ : 0 < G2 g w τ := by
    have key : G2 g w τ = (3 * g ^ 2 + (1 + g) * w) * (2 * w * (τ - 1) - (1 + g) * (w - 1)) := by
      unfold G2; linear_combination (-3 * (1 + g) * w) * hτ2
    rw [key]
    have : 0 < 2 * w * (τ - 1) - (1 + g) * (w - 1) := by linarith
    positivity
  have hG20 : 0 < G2 g w 0 := G2_zero_pos g w hg hw
  -- concave in t
  have key : τ * G2 g w t = (τ - t) * G2 g w 0 + t * G2 g w τ + 3 * (1 + g) * w * t * (τ - t) * τ := by
    unfold G2; ring
  have hτpos : 0 < τ := lt_of_lt_of_le ht htτ
  have : 0 < τ * G2 g w t := by
    rw [key]
    have b1 : 0 ≤ (τ - t) * G2 g w 0 := mul_nonneg (by linarith) hG20.le
    have b2 : 0 < t * G2 g w τ := mul_pos ht hG2τ
    have b3 : 0 ≤ 3 * (1 + g) * w * t * (τ - t) * τ := by
      have : 0 ≤ τ - t := by linarith
      have : 0 ≤ 1 + g := by linarith
      positivity
    linarith
  exact pos_of_mul_pos_right this hτpos.le

/-- If `t ≥ 1` and `t² ≤ 1 + g²` then `(1 + g)(t − 1) ≤ g²`. -/
lemma Lt1_le (g t : ℝ) (hg : 0 ≤ g) (_ht1 : 1 ≤ t) (h : t ^ 2 ≤ 1 + g ^ 2) :
    (1 + g) * (t - 1) ≤ g ^ 2 := by
  by_contra hc
  push Not at hc
  -- ((1+g) + A)² > (1 + g + g²)² ≥ (1+g)²(1+g²) with A = (1+g)(t−1)
  have hA : 0 < (1 + g) * (t - 1) - g ^ 2 := by linarith
  have hB : 0 < (1 + g) * (t - 1) + g ^ 2 + 2 * (1 + g) := by nlinarith [sq_nonneg g]
  have e : ((1 + g) * t) ^ 2 - (1 + g + g ^ 2) ^ 2 = ((1 + g) * (t - 1) - g ^ 2) * ((1 + g) * (t - 1) + g ^ 2 + 2 * (1 + g)) := by
    ring
  have e2 : (1 + g + g ^ 2) ^ 2 = (1 + g) ^ 2 * (1 + g ^ 2) + g ^ 2 := by ring
  have : (1 + g) ^ 2 * t ^ 2 ≤ (1 + g) ^ 2 * (1 + g ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
  nlinarith [mul_pos hA hB, sq_nonneg g]

/-- Lemma 4 (`H_nonpos`): `g > 0, w ≥ 1, t ≥ 1, t² ≤ 1 + g² + L(w − 1)` imply `H ≤ 0`. -/
theorem H_nonpos (g w t : ℝ) (hg : 0 < g) (hw : 1 ≤ w) (ht1 : 1 ≤ t)
    (htw : t ^ 2 ≤ 1 + g ^ 2 + (1 + g) * (w - 1)) : H g w t ≤ 0 := by
  have hHw : 4 * (1 + g) * (1 - t) * (1 + 2 * t) - 3 * (1 + g) * (1 + t) ≤ 0 := by
    have : 0 ≤ (1 + g) * (t - 1) * (1 + 2 * t) := by
      have : 0 ≤ t - 1 := by linarith
      positivity
    nlinarith
  rcases le_total (t ^ 2) (1 + g ^ 2) with hcase | hcase
  · -- H(w) ≤ H(1) = (t − 1)[L(t − 1)(3t + 1) − 3g²(1 + 2t)] ≤ 0
    have lin : H g w t = H g 1 t + (w - 1) * (4 * (1 + g) * (1 - t) * (1 + 2 * t) - 3 * (1 + g) * (1 + t)) := by
      unfold H; ring
    have h1 : H g 1 t = (t - 1) * ((1 + g) * (t - 1) * (3 * t + 1) - 3 * g ^ 2 * (1 + 2 * t)) := by
      unfold H; ring
    have hL := Lt1_le g t hg.le ht1 hcase
    have h2 : (1 + g) * (t - 1) * (3 * t + 1) - 3 * g ^ 2 * (1 + 2 * t) ≤ 0 := by
      have : (1 + g) * (t - 1) * (3 * t + 1) ≤ g ^ 2 * (3 * t + 1) :=
        mul_le_mul_of_nonneg_right hL (by linarith)
      nlinarith [sq_nonneg g]
    have h3 : H g 1 t ≤ 0 := by
      rw [h1]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h2
    have h4 : (w - 1) * (4 * (1 + g) * (1 - t) * (1 + 2 * t) - 3 * (1 + g) * (1 + t)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hHw
    linarith
  · -- t² > 1 + g²: H(w) ≤ H(w_min) = Hm(g), convex in g, Hm(0) < 0, Hm(gm) ≤ 0
    set Hm : ℝ → ℝ := fun g => -(t - 1) * (1 + 2 * t) * (4 * t ^ 2 + 4 * g - g ^ 2)
      + 3 * g * (1 + t) * (t ^ 2 - 1 + g) with hHm
    have step1 : (1 + g) * H g w t - (1 + g) * Hm g
        = ((1 + g) * (w - 1) - (t ^ 2 - 1 - g ^ 2)) * (4 * (1 + g) * (1 - t) * (1 + 2 * t) - 3 * (1 + g) * (1 + t)) := by
      simp only [hHm]; unfold H; ring
    have step2 : H g w t ≤ Hm g := by
      have : ((1 + g) * (w - 1) - (t ^ 2 - 1 - g ^ 2)) * (4 * (1 + g) * (1 - t) * (1 + 2 * t) - 3 * (1 + g) * (1 + t)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hHw
      have hL : 0 < 1 + g := by linarith
      nlinarith
    set gm := Real.sqrt (t ^ 2 - 1) with hgmdef
    have hgm2 : gm ^ 2 = t ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hgm0 : 0 ≤ gm := Real.sqrt_nonneg _
    have hggm : g ≤ gm := by nlinarith
    have hgmpos : 0 < gm := lt_of_lt_of_le hg hggm
    have hHm0 : Hm 0 ≤ 0 := by
      simp only [hHm]
      have : 0 ≤ (t - 1) * (1 + 2 * t) * (4 * t ^ 2) := by
        have : 0 ≤ t - 1 := by linarith
        positivity
      nlinarith
    have hHmgm : Hm gm ≤ 0 := by
      have key : Hm gm = (t - 1) * ((1 + gm) * (t - 1) * (3 * t + 1) - 3 * gm ^ 2 * (1 + 2 * t)) := by
        simp only [hHm]; linear_combination (8 * t ^ 2 - t - 1) * hgm2
      have hL := Lt1_le gm t hgm0 ht1 (by linarith)
      have h2 : (1 + gm) * (t - 1) * (3 * t + 1) - 3 * gm ^ 2 * (1 + 2 * t) ≤ 0 := by
        have : (1 + gm) * (t - 1) * (3 * t + 1) ≤ gm ^ 2 * (3 * t + 1) :=
          mul_le_mul_of_nonneg_right hL (by linarith)
        nlinarith [sq_nonneg gm]
      rw [key]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h2
    have interp : gm * Hm g = (gm - g) * Hm 0 + g * Hm gm
        - ((t - 1) * (1 + 2 * t) + 3 * (1 + t)) * g * (gm - g) * gm := by
      simp only [hHm]; ring
    have : gm * Hm g ≤ 0 := by
      rw [interp]
      have c1 : (gm - g) * Hm 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hHm0
      have c2 : g * Hm gm ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg.le hHmgm
      have c3 : 0 ≤ ((t - 1) * (1 + 2 * t) + 3 * (1 + t)) * g * (gm - g) * gm := by
        have : 0 ≤ (t - 1) * (1 + 2 * t) + 3 * (1 + t) := by nlinarith
        have : 0 ≤ gm - g := by linarith
        positivity
      linarith
    have hHmg : Hm g ≤ 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hgmpos hc]
    linarith

set_option maxHeartbeats 2000000 in
/-- Core of Lemma 5, with `o = w − 1`, `p = 1 − t` and `L = 1 + g` written out, and the two
identities (4.1), (4.2) as hypotheses. -/
lemma H_sq_core (g o t Hv G : ℝ) (hg : 0 < g) (ho0 : 0 ≤ o) (ht : 0 < t) (ht1 : t < 1)
    (eH : -Hv = (1 + g) * o * (8 * t ^ 2 - t - 1)
      - (1 - t) * ((1 + g) * (1 - t) * (3 * t + 1) + 3 * g ^ 2 * (1 + 2 * t)))
    (eG : G = 2 * (1 + g) * (g + t) * o ^ 2
      + o * (2 * (1 + g) ^ 2 + (1 + g) * (1 - t) * (3 * t - 1) - 6 * g ^ 2 * (1 - t))
      + (3 * g ^ 2 * (g + 2 * t - 1) + (1 + g) * (1 - t) * (1 + 3 * t)))
    (hH : Hv < 0) :
    Hv ^ 2 < 12 * (1 + g) * (1 + 2 * t) * t ^ 2 * G := by
  have hL0 : 0 < 1 + g := by linarith
  have hp0 : 0 < 1 - t := by linarith
  have hbr : 0 < (1 - t) * ((1 + g) * (1 - t) * (3 * t + 1) + 3 * g ^ 2 * (1 + 2 * t)) := by
    have : 0 < 3 * t + 1 := by linarith
    have : 0 < 1 + 2 * t := by linarith
    positivity
  have hLoq0 : 0 < (1 + g) * o * (8 * t ^ 2 - t - 1) := by linarith
  have hopos : 0 < o := by
    rcases lt_or_eq_of_le ho0 with h | h
    · exact h
    · rw [← h] at hLoq0; simp at hLoq0
  have hq1 : 0 < 8 * t ^ 2 - t - 1 := by
    by_contra hc
    have hc' : 8 * t ^ 2 - t - 1 ≤ 0 := not_lt.mp hc
    have : (1 + g) * o * (8 * t ^ 2 - t - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc'
    linarith
  have ht42 : 21 / 50 < t := by nlinarith
  have h43 : 3 * g ^ 2 * (1 - t) * (1 + 2 * t) < (1 + g) * o * (8 * t ^ 2 - t - 1) := by
    have : 0 ≤ (1 - t) * ((1 + g) * (1 - t) * (3 * t + 1)) := by
      have : 0 < 3 * t + 1 := by linarith
      positivity
    nlinarith
  have hHle : -Hv ≤ (1 + g) * o * (8 * t ^ 2 - t - 1) := by rw [eH]; linarith
  have hH2 : Hv ^ 2 ≤ ((1 + g) * o * (8 * t ^ 2 - t - 1)) ^ 2 := by nlinarith
  have hconst : 0 < 3 * g ^ 2 * (g + 2 * t - 1) + (1 + g) * (1 - t) * (1 + 3 * t) := by
    rcases le_total 0 (g + 2 * t - 1) with h | h
    · have : 0 < (1 + g) * (1 - t) * (1 + 3 * t) := by
        have : 0 < 1 + 3 * t := by linarith
        positivity
      nlinarith [mul_nonneg (sq_nonneg g) h]
    · have hg2 : g ^ 2 ≤ (1 - 2 * t) ^ 2 := by nlinarith
      have hb : -3 * g ^ 2 * (1 - 2 * t) ≤ 3 * g ^ 2 * (g + 2 * t - 1) := by nlinarith [sq_nonneg g]
      have hc : (1 - t) * (1 + 3 * t) ≤ (1 + g) * (1 - t) * (1 + 3 * t) := by
        nlinarith [mul_pos hp0 (by linarith : (0:ℝ) < 1 + 3 * t)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hg2) (by linarith : (0:ℝ) ≤ 1 - 2 * t)]
  -- reduce to L o² q1² < 12 (1 + 2t) t² G
  suffices hmain : (1 + g) * o ^ 2 * (8 * t ^ 2 - t - 1) ^ 2 < 12 * (1 + 2 * t) * t ^ 2 * G by
    have e : ((1 + g) * o * (8 * t ^ 2 - t - 1)) ^ 2
        = (1 + g) * ((1 + g) * o ^ 2 * (8 * t ^ 2 - t - 1) ^ 2) := by ring
    have h2 : (1 + g) * ((1 + g) * o ^ 2 * (8 * t ^ 2 - t - 1) ^ 2)
        < (1 + g) * (12 * (1 + 2 * t) * t ^ 2 * G) := mul_lt_mul_of_pos_left hmain hL0
    have e2 : (1 + g) * (12 * (1 + 2 * t) * t ^ 2 * G) = 12 * (1 + g) * (1 + 2 * t) * t ^ 2 * G := by ring
    linarith
  have hq6 : 8 * t ^ 2 - t - 1 ≤ 6 * t ^ 2 := by nlinarith
  have hLo2 : 0 ≤ (1 + g) * o ^ 2 := by positivity
  have h12t : 0 < 1 + 2 * t := by linarith
  rcases le_total (2 / 3) t with h23 | h23
  · -- G > 2 L (L − p) o² ≥ 2 L t o²
    have hcoef : 0 < 2 * (1 + g) ^ 2 + (1 + g) * (1 - t) * (3 * t - 1) - 6 * g ^ 2 * (1 - t) := by
      have : 0 ≤ (1 + g) * (1 - t) * (3 * t - 1) := by
        have : 0 ≤ 3 * t - 1 := by linarith
        positivity
      nlinarith [sq_nonneg g]
    have hG : 2 * (1 + g) * t * o ^ 2 < G := by
      rw [eG]
      have a : 2 * (1 + g) * t * o ^ 2 ≤ 2 * (1 + g) * (g + t) * o ^ 2 := by
        have : 0 ≤ 2 * (1 + g) * o ^ 2 * g := by positivity
        nlinarith
      nlinarith [mul_pos hopos hcoef]
    have h36 : (8 * t ^ 2 - t - 1) ^ 2 ≤ 36 * t ^ 4 := by nlinarith
    have hpos : 0 < 12 * (1 + 2 * t) * t ^ 2 := by positivity
    have b1 : 12 * (1 + 2 * t) * t ^ 2 * (2 * (1 + g) * t * o ^ 2) < 12 * (1 + 2 * t) * t ^ 2 * G :=
      mul_lt_mul_of_pos_left hG hpos
    have b2 : (1 + g) * o ^ 2 * (8 * t ^ 2 - t - 1) ^ 2 ≤ (1 + g) * o ^ 2 * (36 * t ^ 4) :=
      mul_le_mul_of_nonneg_left h36 hLo2
    have b3 : (1 + g) * o ^ 2 * (36 * t ^ 4) ≤ 12 * (1 + 2 * t) * t ^ 2 * (2 * (1 + g) * t * o ^ 2) := by
      have : 0 ≤ (1 + g) * o ^ 2 * t ^ 3 := by positivity
      nlinarith
    linarith
  · -- 0.42 < t ≤ 2/3: (1 + 2t) G > L o² (1 + 3t − 4t²)
    have hcoef : -(2 * g ^ 2 * (3 * (1 - t) - 1))
        ≤ 2 * (1 + g) ^ 2 + (1 + g) * (1 - t) * (3 * t - 1) - 6 * g ^ 2 * (1 - t) := by
      have : 0 ≤ (1 + g) * (1 - t) * (3 * t - 1) := by
        have : 0 ≤ 3 * t - 1 := by linarith
        positivity
      nlinarith [sq_nonneg g]
    have h3p : 0 ≤ 3 * (1 - t) - 1 := by linarith
    have hkey : (1 + 2 * t) * (2 * g ^ 2 * (3 * (1 - t) - 1) * o)
        ≤ (1 + g) * o ^ 2 * (8 * t ^ 2 - t - 1) := by
      have a : 2 * (3 * (1 - t) - 1) * o * (3 * g ^ 2 * (1 - t) * (1 + 2 * t))
          ≤ 2 * (3 * (1 - t) - 1) * o * ((1 + g) * o * (8 * t ^ 2 - t - 1)) :=
        mul_le_mul_of_nonneg_left h43.le (by positivity)
      have b : 2 * (3 * (1 - t) - 1) ≤ 3 * (1 - t) := by linarith
      have c : 2 * (3 * (1 - t) - 1) * ((1 + g) * o ^ 2 * (8 * t ^ 2 - t - 1))
          ≤ 3 * (1 - t) * ((1 + g) * o ^ 2 * (8 * t ^ 2 - t - 1)) :=
        mul_le_mul_of_nonneg_right b (by positivity)
      have d : 3 * (1 - t) * ((1 + 2 * t) * (2 * g ^ 2 * (3 * (1 - t) - 1) * o))
          ≤ 3 * (1 - t) * ((1 + g) * o ^ 2 * (8 * t ^ 2 - t - 1)) := by
        have e1 : 3 * (1 - t) * ((1 + 2 * t) * (2 * g ^ 2 * (3 * (1 - t) - 1) * o))
            = 2 * (3 * (1 - t) - 1) * o * (3 * g ^ 2 * (1 - t) * (1 + 2 * t)) := by ring
        have e2 : 2 * (3 * (1 - t) - 1) * o * ((1 + g) * o * (8 * t ^ 2 - t - 1))
            = 2 * (3 * (1 - t) - 1) * ((1 + g) * o ^ 2 * (8 * t ^ 2 - t - 1)) := by ring
        linarith
      exact le_of_mul_le_mul_left d (by positivity)
    have hG : (1 + g) * o ^ 2 * (1 + 3 * t - 4 * t ^ 2) < (1 + 2 * t) * G := by
      rw [eG]
      have e1 : 2 * (1 + g) * t * o ^ 2 ≤ 2 * (1 + g) * (g + t) * o ^ 2 := by
        have : 0 ≤ 2 * (1 + g) * o ^ 2 * g := by positivity
        nlinarith
      have e2 : o * (-(2 * g ^ 2 * (3 * (1 - t) - 1)))
          ≤ o * (2 * (1 + g) ^ 2 + (1 + g) * (1 - t) * (3 * t - 1) - 6 * g ^ 2 * (1 - t)) :=
        mul_le_mul_of_nonneg_left hcoef ho0
      have e3 : 0 < (1 + 2 * t) * (3 * g ^ 2 * (g + 2 * t - 1) + (1 + g) * (1 - t) * (1 + 3 * t)) :=
        mul_pos h12t hconst
      have e4 : 0 ≤ 1 + 2 * t := h12t.le
      have e5 : (1 + 2 * t) * (2 * (1 + g) * t * o ^ 2) ≤ (1 + 2 * t) * (2 * (1 + g) * (g + t) * o ^ 2) :=
        mul_le_mul_of_nonneg_left e1 e4
      have e6 : (1 + 2 * t) * (o * (-(2 * g ^ 2 * (3 * (1 - t) - 1))))
          ≤ (1 + 2 * t) * (o * (2 * (1 + g) ^ 2 + (1 + g) * (1 - t) * (3 * t - 1) - 6 * g ^ 2 * (1 - t))) :=
        mul_le_mul_of_nonneg_left e2 e4
      have e7 : (1 + g) * o ^ 2 * (1 + 3 * t - 4 * t ^ 2)
          = (1 + 2 * t) * (2 * (1 + g) * t * o ^ 2) - (1 + g) * o ^ 2 * (8 * t ^ 2 - t - 1) := by ring
      have e8 : (1 + 2 * t) * (o * (-(2 * g ^ 2 * (3 * (1 - t) - 1))))
          = -((1 + 2 * t) * (2 * g ^ 2 * (3 * (1 - t) - 1) * o)) := by ring
      have e9 : (1 + 2 * t) * (2 * (1 + g) * (g + t) * o ^ 2
          + o * (2 * (1 + g) ^ 2 + (1 + g) * (1 - t) * (3 * t - 1) - 6 * g ^ 2 * (1 - t))
          + (3 * g ^ 2 * (g + 2 * t - 1) + (1 + g) * (1 - t) * (1 + 3 * t)))
          = (1 + 2 * t) * (2 * (1 + g) * (g + t) * o ^ 2)
            + (1 + 2 * t) * (o * (2 * (1 + g) ^ 2 + (1 + g) * (1 - t) * (3 * t - 1) - 6 * g ^ 2 * (1 - t)))
            + (1 + 2 * t) * (3 * g ^ 2 * (g + 2 * t - 1) + (1 + g) * (1 - t) * (1 + 3 * t)) := by ring
      rw [e9]
      linarith
    have hpoly : (8 * t ^ 2 - t - 1) ^ 2 ≤ 12 * t ^ 2 * (1 + 3 * t - 4 * t ^ 2) := by
      have a : (8 * t ^ 2 - t - 1) ^ 2 ≤ 6 * t ^ 2 * (8 * t ^ 2 - t - 1) :=
        by nlinarith
      have b : 0 ≤ 3 + 7 * t - 16 * t ^ 2 := by
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 / 3 - t) (by linarith : (0:ℝ) ≤ 16 * t + 11 / 3)]
      have c := mul_nonneg (sq_nonneg t) b
      have e : 12 * t ^ 2 * (1 + 3 * t - 4 * t ^ 2)
          = 6 * t ^ 2 * (8 * t ^ 2 - t - 1) + 6 * (t ^ 2 * (3 + 7 * t - 16 * t ^ 2)) := by ring
      linarith only [a, c, e]
    have hfin : (1 + g) * o ^ 2 * (8 * t ^ 2 - t - 1) ^ 2
        ≤ 12 * t ^ 2 * ((1 + g) * o ^ 2 * (1 + 3 * t - 4 * t ^ 2)) := by
      have h := mul_le_mul_of_nonneg_left hpoly hLo2
      have e1 : (1 + g) * o ^ 2 * (12 * t ^ 2 * (1 + 3 * t - 4 * t ^ 2))
          = 12 * t ^ 2 * ((1 + g) * o ^ 2 * (1 + 3 * t - 4 * t ^ 2)) := by ring
      have e2 : (1 + g) * o ^ 2 * (8 * t ^ 2 - t - 1) ^ 2 = (1 + g) * o ^ 2 * ((8 * t ^ 2 - t - 1) ^ 2) := by ring
      linarith only [h, e1, e2]
    have hlt : 12 * t ^ 2 * ((1 + g) * o ^ 2 * (1 + 3 * t - 4 * t ^ 2)) < 12 * t ^ 2 * ((1 + 2 * t) * G) :=
      mul_lt_mul_of_pos_left hG (by positivity)
    have e : 12 * t ^ 2 * ((1 + 2 * t) * G) = 12 * (1 + 2 * t) * t ^ 2 * G := by ring
    linarith

/-- Lemma 5 (`H_sq_lt`): under the hypotheses of `G2_pos`, if `t < 1` and `H < 0`, then
`H² < 12 L (1 + 2t) t² G2`. (The constraint `htw` is not needed for this step.) -/
theorem H_sq_lt (g w t : ℝ) (hg : 0 < g) (hw : 1 ≤ w) (ht : 0 < t)
    (_htw : t ^ 2 ≤ 1 + g ^ 2 + (1 + g) * (w - 1)) (ht1 : t < 1) (hH : H g w t < 0) :
    H g w t ^ 2 < 12 * (1 + g) * (1 + 2 * t) * t ^ 2 * G2 g w t := by
  apply H_sq_core g (w - 1) t (H g w t) (G2 g w t) hg (by linarith) ht ht1 _ _ hH
  · unfold H; ring
  · unfold G2; ring


/-! ## Lemma 6: the two reduced functions `Fa` (piece IVa) and `Fb` (piece IVb) -/

/-- `Fa` of section 4.1 (piece IVa), with `s = t²`, `r = √(1 + u/M)`, `Y = −y`. -/
noncomputable def Fa (g r t y : ℝ) : ℝ :=
  (1 - t) ^ 2 * (1 + 2 * t) / t ^ 2 - y * (1 / t ^ 2 - 1) + 2 * (1 + g ^ 2) * (1 - r) * y
    + y / (1 - y + r * y / 3 + g ^ 2 / (1 + g) * y) * ((1 + g ^ 2) * r ^ 2 - g ^ 2 + g ^ 2 * y - t ^ 2)

/-- `Fb` of section 4.1 (piece IVb), with `s = t²`, `u = L(w − 1)`, `Y = −y`. -/
noncomputable def Fb (g w t y : ℝ) : ℝ :=
  (1 - t) ^ 2 * (1 + 2 * t) / t ^ 2 - y * (1 / t ^ 2 - 1) - y * ((1 + g) * (w - 1)) / w
    + y / (w * (1 - 2 * y / 3) + g ^ 2 / (1 + g) * y) * (1 + (1 + g) * (w - 1) + g ^ 2 * y - t ^ 2)

/-- A quadratic form `a (1−y)² + b y(1−y) + c y²` with `a ≥ 0`, `b ≥ 0`, `c > 0` is positive
for `0 < y ≤ 1`. -/
lemma quad_pos_of_nonneg {a b c y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hy : 0 < y)
    (hy1 : y ≤ 1) : 0 < a * (1 - y) ^ 2 + b * (y * (1 - y)) + c * y ^ 2 := by
  have h1 : 0 ≤ a * (1 - y) ^ 2 := by positivity
  have h2 : 0 ≤ b * (y * (1 - y)) := mul_nonneg hb (mul_nonneg hy.le (by linarith))
  have h3 : 0 < c * y ^ 2 := by positivity
  linarith

/-- A quadratic form with `a > 0`, `c > 0` and `b² < 4ac` is positive for `y > 0`. -/
lemma quad_pos_of_disc {a b c y : ℝ} (ha : 0 < a) (hdisc : b ^ 2 < 4 * a * c) (hy : 0 < y) :
    0 < a * (1 - y) ^ 2 + b * (y * (1 - y)) + c * y ^ 2 := by
  have key : 4 * a * (a * (1 - y) ^ 2 + b * (y * (1 - y)) + c * y ^ 2)
      = (2 * a * (1 - y) + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 := by ring
  have : 0 < 4 * a * (a * (1 - y) ^ 2 + b * (y * (1 - y)) + c * y ^ 2) := by
    rw [key]
    have : 0 < (4 * a * c - b ^ 2) * y ^ 2 := by
      have : 0 < 4 * a * c - b ^ 2 := by linarith
      positivity
    nlinarith [sq_nonneg (2 * a * (1 - y) + b * y)]
  exact pos_of_mul_pos_right this (by linarith)

/-- The identity `3 L N t² Fa = a0 (1−y)² + b1 y(1−y) + c1 y²` of section 4.2. -/
lemma Fa_identity (g r t y : ℝ) (hg : 0 < g) (ht : 0 < t) (hD : 1 - y + r * y / 3 + g ^ 2 / (1 + g) * y ≠ 0) :
    3 * (1 + g) * (1 - y + r * y / 3 + g ^ 2 / (1 + g) * y) * t ^ 2 * Fa g r t y
      = 3 * (1 + g) * ((1 - t) ^ 2 * (1 + 2 * t)) * (1 - y) ^ 2
        + ((1 - t) ^ 2 * ((1 + 2 * t) * ((1 + g) * r + 3 * g ^ 2) - 3 * (1 + g) * t ^ 2)
            + 3 * (1 + g) * (1 + g ^ 2) * (1 - r) ^ 2 * t ^ 2) * (y * (1 - y))
        + t ^ 2 * G1 g r t * y ^ 2 := by
  obtain ⟨D, hDdef⟩ : ∃ D, D = 1 - y + r * y / 3 + g ^ 2 / (1 + g) * y := ⟨_, rfl⟩
  rw [← hDdef] at hD ⊢
  have hL : (1 + g) ≠ 0 := by positivity
  have ht2 : t ^ 2 ≠ 0 := by positivity
  have hA1 : t ^ 2 * ((1 - t) ^ 2 * (1 + 2 * t) / t ^ 2 - y * (1 / t ^ 2 - 1) + 2 * (1 + g ^ 2) * (1 - r) * y)
      = (1 - t) ^ 2 * (1 + 2 * t) - y * (1 - t ^ 2) + 2 * (1 + g ^ 2) * (1 - r) * y * t ^ 2 := by
    field_simp
  have hDy : D * (y / D) = y := by field_simp
  have hP : (1 + g) * D = (1 + g) * (1 - y + r * y / 3) + g ^ 2 * y := by
    rw [hDdef]; field_simp
  have e : 3 * (1 + g) * D * t ^ 2 * Fa g r t y
      = 3 * ((1 + g) * D) * (t ^ 2 * ((1 - t) ^ 2 * (1 + 2 * t) / t ^ 2 - y * (1 / t ^ 2 - 1)
          + 2 * (1 + g ^ 2) * (1 - r) * y))
        + 3 * (1 + g) * t ^ 2 * (D * (y / D)) * ((1 + g ^ 2) * r ^ 2 - g ^ 2 + g ^ 2 * y - t ^ 2) := by
    unfold Fa; rw [← hDdef]; ring
  rw [e, hA1, hDy, hP]
  unfold G1
  ring

/-- Lemma 6a (`Fa_pos`): `Fa > 0` for `0 < y ≤ 1` under the hypotheses of `G1_pos`. -/
theorem Fa_pos (g r t y : ℝ) (hg : 0 < g) (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 < t)
    (htr : t ^ 2 ≤ (1 + g ^ 2) * r ^ 2) (hy : 0 < y) (hy1 : y ≤ 1) : 0 < Fa g r t y := by
  have hL : 0 < 1 + g := by linarith
  have hDpos : 0 < 1 - y + r * y / 3 + g ^ 2 / (1 + g) * y := by
    have : 0 ≤ g ^ 2 / (1 + g) * y := by positivity
    have : 0 < r * y / 3 := by positivity
    linarith
  have key := Fa_identity g r t y hg ht hDpos.ne'
  have hpos : 0 < 3 * (1 + g) * (1 - y + r * y / 3 + g ^ 2 / (1 + g) * y) * t ^ 2 * Fa g r t y := by
    rw [key]
    apply quad_pos_of_nonneg _ _ _ hy hy1
    · have : 0 ≤ (1 - t) ^ 2 * (1 + 2 * t) := by
        have : 0 ≤ 1 + 2 * t := by linarith
        positivity
      positivity
    · have h1 := h1_nonneg g r t hg hr hr1 ht htr
      have : 0 ≤ (1 - t) ^ 2 * ((1 + 2 * t) * ((1 + g) * r + 3 * g ^ 2) - 3 * (1 + g) * t ^ 2) :=
        mul_nonneg (sq_nonneg _) h1
      have : 0 ≤ 3 * (1 + g) * (1 + g ^ 2) * (1 - r) ^ 2 * t ^ 2 := by positivity
      linarith
    · have := G1_pos g r t hg hr hr1 ht htr
      positivity
  have hfac : 0 < 3 * (1 + g) * (1 - y + r * y / 3 + g ^ 2 / (1 + g) * y) * t ^ 2 := by positivity
  by_contra hc
  have hc' : Fa g r t y ≤ 0 := not_lt.mp hc
  have := mul_nonpos_of_nonneg_of_nonpos hfac.le hc'
  linarith

/-- The identity `3 L w N t² Fb = A0 (1−y)² + B1 y(1−y) + C1 y²` of section 4.2. -/
lemma Fb_identity (g w t y : ℝ) (hg : 0 < g) (hw : 0 < w) (ht : 0 < t)
    (hD : w * (1 - 2 * y / 3) + g ^ 2 / (1 + g) * y ≠ 0) :
    3 * (1 + g) * w * (w * (1 - 2 * y / 3) + g ^ 2 / (1 + g) * y) * t ^ 2 * Fb g w t y
      = 3 * (1 + g) * w ^ 2 * ((1 - t) ^ 2 * (1 + 2 * t)) * (1 - y) ^ 2
        + w * (1 - t) * H g w t * (y * (1 - y)) + t ^ 2 * G2 g w t * y ^ 2 := by
  obtain ⟨D, hDdef⟩ : ∃ D, D = w * (1 - 2 * y / 3) + g ^ 2 / (1 + g) * y := ⟨_, rfl⟩
  rw [← hDdef] at hD ⊢
  have hL : (1 + g) ≠ 0 := by positivity
  have ht2 : t ^ 2 ≠ 0 := by positivity
  have hw0 : w ≠ 0 := hw.ne'
  have hA1 : w * t ^ 2 * ((1 - t) ^ 2 * (1 + 2 * t) / t ^ 2 - y * (1 / t ^ 2 - 1) - y * ((1 + g) * (w - 1)) / w)
      = w * ((1 - t) ^ 2 * (1 + 2 * t) - y * (1 - t ^ 2)) - y * ((1 + g) * (w - 1)) * t ^ 2 := by
    field_simp
  have hDy : D * (y / D) = y := by field_simp
  have hP : (1 + g) * D = (1 + g) * w * (1 - 2 * y / 3) + g ^ 2 * y := by
    rw [hDdef]; field_simp
  have e : 3 * (1 + g) * w * D * t ^ 2 * Fb g w t y
      = 3 * ((1 + g) * D) * (w * t ^ 2 * ((1 - t) ^ 2 * (1 + 2 * t) / t ^ 2 - y * (1 / t ^ 2 - 1)
          - y * ((1 + g) * (w - 1)) / w))
        + 3 * (1 + g) * w * t ^ 2 * (D * (y / D)) * (1 + (1 + g) * (w - 1) + g ^ 2 * y - t ^ 2) := by
    unfold Fb; rw [← hDdef]; ring
  rw [e, hA1, hDy, hP]
  unfold H G2
  ring

/-- Lemma 6b (`Fb_pos`): `Fb > 0` for `0 < y ≤ 1` under the hypotheses of `G2_pos`. -/
theorem Fb_pos (g w t y : ℝ) (hg : 0 < g) (hw : 1 ≤ w) (ht : 0 < t)
    (htw : t ^ 2 ≤ 1 + g ^ 2 + (1 + g) * (w - 1)) (hy : 0 < y) (hy1 : y ≤ 1) : 0 < Fb g w t y := by
  have hL : 0 < 1 + g := by linarith
  have hw0 : 0 < w := by linarith
  have hDpos : 0 < w * (1 - 2 * y / 3) + g ^ 2 / (1 + g) * y := by
    have : 0 ≤ g ^ 2 / (1 + g) * y := by positivity
    have : 0 < w * (1 - 2 * y / 3) := mul_pos hw0 (by linarith)
    linarith
  have key := Fb_identity g w t y hg hw0 ht hDpos.ne'
  have hG2 := G2_pos g w t hg hw ht htw
  have hA0 : 0 ≤ 3 * (1 + g) * w ^ 2 * ((1 - t) ^ 2 * (1 + 2 * t)) := by
    have : 0 ≤ 1 + 2 * t := by linarith
    positivity
  have hC1 : 0 < t ^ 2 * G2 g w t := by positivity
  have hpos : 0 < 3 * (1 + g) * w * (w * (1 - 2 * y / 3) + g ^ 2 / (1 + g) * y) * t ^ 2 * Fb g w t y := by
    rw [key]
    rcases le_total 1 t with h1 | h1
    · -- t ≥ 1: H ≤ 0 and 1 − t ≤ 0, so B1 ≥ 0
      have hH := H_nonpos g w t hg hw h1 htw
      have : 0 ≤ w * (1 - t) * H g w t := by
        have : 0 ≤ w * ((t - 1) * (-H g w t)) := mul_nonneg hw0.le (mul_nonneg (by linarith) (by linarith))
        nlinarith
      exact quad_pos_of_nonneg hA0 this hC1 hy hy1
    · rcases lt_or_eq_of_le h1 with h1 | h1
      · rcases le_or_gt 0 (H g w t) with hH | hH
        · have : 0 ≤ w * (1 - t) * H g w t := mul_nonneg (mul_nonneg hw0.le (by linarith)) hH
          exact quad_pos_of_nonneg hA0 this hC1 hy hy1
        · -- t < 1, H < 0: B1² < 4 A0 C1
          have hsq := H_sq_lt g w t hg hw ht htw h1 hH
          have hA0pos : 0 < 3 * (1 + g) * w ^ 2 * ((1 - t) ^ 2 * (1 + 2 * t)) := by
            have : 0 < 1 - t := by linarith
            have : 0 < 1 + 2 * t := by linarith
            positivity
          apply quad_pos_of_disc hA0pos _ hy
          have e : 4 * (3 * (1 + g) * w ^ 2 * ((1 - t) ^ 2 * (1 + 2 * t))) * (t ^ 2 * G2 g w t)
              - (w * (1 - t) * H g w t) ^ 2
              = (w * (1 - t)) ^ 2 * (12 * (1 + g) * (1 + 2 * t) * t ^ 2 * G2 g w t - H g w t ^ 2) := by ring
          have : 0 < (w * (1 - t)) ^ 2 * (12 * (1 + g) * (1 + 2 * t) * t ^ 2 * G2 g w t - H g w t ^ 2) := by
            have : 0 < w * (1 - t) := mul_pos hw0 (by linarith)
            have : 0 < 12 * (1 + g) * (1 + 2 * t) * t ^ 2 * G2 g w t - H g w t ^ 2 := by linarith
            positivity
          linarith
      · -- t = 1: B1 = 0
        have : 0 ≤ w * (1 - t) * H g w t := by rw [h1]; simp
        exact quad_pos_of_nonneg hA0 this hC1 hy hy1
  have hfac : 0 < 3 * (1 + g) * w * (w * (1 - 2 * y / 3) + g ^ 2 / (1 + g) * y) * t ^ 2 := by positivity
  by_contra hc
  have hc' : Fb g w t y ≤ 0 := not_lt.mp hc
  have := mul_nonpos_of_nonneg_of_nonpos hfac.le hc'
  linarith


/-! ## Sections 2–4: the function F and the five pieces

`Fred θ η U Γ α Bu b s u Y` is the function `F` of (2.2),
  F = C(s)/θ − Y(1 − 1/s) + (α + η B_u)(Y + u/U) − b (e − Γ Y),   e = u − (s − 1),
with the values `α = α(u)`, `Bu = B_u(u,Y)`, `b = B_Y(u,Y)` given as numbers. -/

/-- `C(s) = 2√s + 1/s − 3`. -/
noncomputable def Cfun (s : ℝ) : ℝ := 2 * Real.sqrt s + 1 / s - 3

/-- The function `F` of (2.2) with given values of `α`, `B_u`, `b`. -/
noncomputable def Fred (θ η U Γ α Bu b s u Y : ℝ) : ℝ :=
  Cfun s / θ - Y * (1 - 1 / s) + (α + η * Bu) * (Y + u / U) - b * (u - (s - 1) - Γ * Y)

lemma Cfun_sq (t : ℝ) (ht : 0 < t) : Cfun (t ^ 2) = (1 - t) ^ 2 * (1 + 2 * t) / t ^ 2 := by
  unfold Cfun
  rw [Real.sqrt_sq ht.le]
  field_simp
  ring

lemma Cfun_nonneg (s : ℝ) (hs : 0 < s) : 0 ≤ Cfun s := by
  have ht : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hs' : s = (Real.sqrt s) ^ 2 := (Real.sq_sqrt hs.le).symm
  rw [hs', Cfun_sq _ ht]
  have : 0 ≤ 1 + 2 * Real.sqrt s := by linarith
  positivity

lemma Cfun_pos (s : ℝ) (hs : 0 < s) (h1 : s ≠ 1) : 0 < Cfun s := by
  have ht : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hs' : s = (Real.sqrt s) ^ 2 := (Real.sq_sqrt hs.le).symm
  have hne : Real.sqrt s ≠ 1 := by
    intro h; apply h1; rw [hs', h]; norm_num
  rw [hs', Cfun_sq _ ht]
  have : 0 < (1 - Real.sqrt s) ^ 2 := by
    have : 1 - Real.sqrt s ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    positivity
  have : 0 < 1 + 2 * Real.sqrt s := by linarith
  positivity

/-- Piece I, the function `E(s)` of section 3: `E ≥ 0` for `0 < s ≤ M r²`, `0 < r ≤ 1`, `M ≥ 1`. -/
lemma E_nonneg (M r s : ℝ) (hM : 1 ≤ M) (hr : 0 < r) (hr1 : r ≤ 1) (hs : 0 < s)
    (hsM : s ≤ M * r ^ 2) :
    0 ≤ 1 / s + (2 - r ^ 2) * s - 1 - (2 - r ^ 2) + M * ((2 - r ^ 2) * (1 - r ^ 2) - 2 * (1 - r)) := by
  have hc : (2 - r ^ 2) * (1 - r ^ 2) - 2 * (1 - r) = r * (1 - r) ^ 2 * (r + 2) := by ring
  rw [hc]
  have hk1 : 1 ≤ 2 - r ^ 2 := by nlinarith
  set s0 := M * r ^ 2 with hs0
  have hs0pos : 0 < s0 := by positivity
  rcases le_total 1 ((2 - r ^ 2) * s0 ^ 2) with hcase | hcase
  · -- k s0² ≥ 1: AM–GM with κ = √k, and M r (2 + r) ≥ 1
    set κ := Real.sqrt (2 - r ^ 2) with hκ
    have hκ2 : κ ^ 2 = 2 - r ^ 2 := Real.sq_sqrt (by linarith)
    have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
    have hκ1 : 1 ≤ κ := by nlinarith
    have hκr : κ ≤ 2 - r := by nlinarith
    have amgm : 2 * κ ≤ 1 / s + (2 - r ^ 2) * s := by
      have : 0 ≤ (κ * s - 1) ^ 2 := sq_nonneg _
      have e : s * (1 / s + (2 - r ^ 2) * s - 2 * κ) = (κ * s - 1) ^ 2 := by
        field_simp; rw [← hκ2]; ring
      have : 0 ≤ s * (1 / s + (2 - r ^ 2) * s - 2 * κ) := by rw [e]; exact sq_nonneg _
      have := nonneg_of_mul_nonneg_pos hs this
      linarith
    have hMr : 1 ≤ M * r * (2 + r) := by
      have h1 : (2 - r ^ 2) * r ^ 2 ≤ (2 + r) ^ 2 := by nlinarith
      have h2 : 1 ≤ (M * r * (2 + r)) ^ 2 := by
        have : (2 - r ^ 2) * s0 ^ 2 = M ^ 2 * r ^ 2 * ((2 - r ^ 2) * r ^ 2) := by rw [hs0]; ring
        have h3 : M ^ 2 * r ^ 2 * ((2 - r ^ 2) * r ^ 2) ≤ M ^ 2 * r ^ 2 * (2 + r) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        nlinarith
      have : 0 ≤ M * r * (2 + r) := by positivity
      nlinarith
    have hsq : (κ - 1) ^ 2 ≤ (1 - r) ^ 2 := by nlinarith
    have : (1 - r) ^ 2 ≤ M * (r * (1 - r) ^ 2 * (r + 2)) := by
      have e : M * (r * (1 - r) ^ 2 * (r + 2)) = (M * r * (2 + r)) * (1 - r) ^ 2 := by ring
      rw [e]; nlinarith [sq_nonneg (1 - r)]
    nlinarith
  · -- k s0² < 1: E(s) ≥ E(s0) ≥ 0
    have hss0 : s ≤ s0 := hsM
    have hmono : 0 ≤ (1 / s + (2 - r ^ 2) * s) - (1 / s0 + (2 - r ^ 2) * s0) := by
      have e : (1 / s + (2 - r ^ 2) * s) - (1 / s0 + (2 - r ^ 2) * s0)
          = (s0 - s) * (1 - (2 - r ^ 2) * s * s0) / (s * s0) := by
        field_simp; ring
      rw [e]
      have : 0 ≤ 1 - (2 - r ^ 2) * s * s0 := by
        have : (2 - r ^ 2) * s * s0 ≤ (2 - r ^ 2) * s0 * s0 := by
          have : 0 ≤ (2 - r ^ 2) * s0 := by positivity
          nlinarith
        nlinarith
      have : 0 ≤ s0 - s := by linarith
      positivity
    have hE0 : 0 ≤ 1 / s0 + (2 - r ^ 2) * s0 - 1 - (2 - r ^ 2) + M * (r * (1 - r) ^ 2 * (r + 2)) := by
      have hM' : M = s0 / r ^ 2 := by rw [hs0]; field_simp
      have e : r * s0 * (1 / s0 + (2 - r ^ 2) * s0 - 1 - (2 - r ^ 2) + M * (r * (1 - r) ^ 2 * (r + 2)))
          = (2 - r) * (s0 - r) ^ 2 + r * (1 - r) ^ 2 + r * s0 * (1 - r) ^ 2 := by
        rw [hM']; field_simp; ring
      have : 0 ≤ r * s0 * (1 / s0 + (2 - r ^ 2) * s0 - 1 - (2 - r ^ 2) + M * (r * (1 - r) ^ 2 * (r + 2))) := by
        rw [e]
        have : 0 ≤ 2 - r := by linarith
        positivity
      exact nonneg_of_mul_nonneg_pos (by positivity) this
    linarith

/-- Piece I (`u < 0` or `u = 0`, `Y > 0`), written with `r = √(1 + u/M)`, i.e. `u = M (r² − 1)`.
Here `α = −2M(1 − r)`, `B_u = −Y²/(2M)`, `b = (2 − r²) Y`. -/
theorem pieceI (g ζ γ θ η U r s Y : ℝ) (hg : 0 < g) (hζ : 0 < ζ) (hγ : 0 ≤ γ)
    (hΓ : ζ + γ = g ^ 2) (hθ : 0 < θ) (hη : 0 ≤ η) (hηζγ : η ≤ ζ * γ) (hU : 0 < U)
    (hr : 0 < r) (hr1 : r ≤ 1) (hs : 0 < s) (hY : 0 < Y)
    (hcon : s ≤ 1 + (1 + g ^ 2) * (r ^ 2 - 1) + ζ - γ * Y) :
    0 < Fred θ η U (g ^ 2) (-2 * (1 + g ^ 2) * (1 - r)) (-Y ^ 2 / (2 * (1 + g ^ 2)))
      ((2 - r ^ 2) * Y) s ((1 + g ^ 2) * (r ^ 2 - 1)) Y := by
  set M := 1 + g ^ 2 with hM
  have hM1 : 1 ≤ M := by nlinarith
  have hMpos : 0 < M := by linarith
  set E := 1 / s + (2 - r ^ 2) * s - 1 - (2 - r ^ 2) + M * ((2 - r ^ 2) * (1 - r ^ 2) - 2 * (1 - r)) with hE
  have key : Fred θ η U (g ^ 2) (-2 * M * (1 - r)) (-Y ^ 2 / (2 * M)) ((2 - r ^ 2) * Y) s (M * (r ^ 2 - 1)) Y
      = Cfun s / θ + (-2 * M * (1 - r) + η * (-Y ^ 2 / (2 * M))) * (M * (r ^ 2 - 1) / U)
        + Y * (E + (2 - r ^ 2) * g ^ 2 * Y - η * Y ^ 2 / (2 * M)) := by
    unfold Fred; rw [hE]; ring
  rw [key]
  -- the dropped terms are ≥ 0
  have d1 : 0 ≤ Cfun s / θ := div_nonneg (Cfun_nonneg s hs) hθ.le
  have d2 : 0 ≤ (-2 * M * (1 - r) + η * (-Y ^ 2 / (2 * M))) * (M * (r ^ 2 - 1) / U) := by
    have a : -2 * M * (1 - r) + η * (-Y ^ 2 / (2 * M)) ≤ 0 := by
      have : 0 ≤ 2 * M * (1 - r) := by
        have : 0 ≤ 1 - r := by linarith
        positivity
      have : 0 ≤ η * (Y ^ 2 / (2 * M)) := by positivity
      have e : η * (-Y ^ 2 / (2 * M)) = -(η * (Y ^ 2 / (2 * M))) := by ring
      linarith
    have b : M * (r ^ 2 - 1) / U ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hU.le
      apply mul_nonpos_of_nonneg_of_nonpos hMpos.le
      nlinarith
    exact mul_nonneg_of_nonpos_of_nonpos a b
  -- E ≥ 0
  have hsM : s ≤ M * r ^ 2 := by
    have : 0 ≤ γ * Y := mul_nonneg hγ hY.le
    nlinarith
  have hE0 : 0 ≤ E := E_nonneg M r s hM1 hr hr1 hs hsM
  -- η Y² /(2M) < (2 − r²) g² Y
  have hγY : γ * Y ≤ M := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have : M * (r ^ 2 - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hMpos.le (by linarith)
    have : ζ ≤ g ^ 2 := by linarith
    linarith
  have hηY : η * Y ≤ ζ * M := by
    have : η * Y ≤ ζ * γ * Y := mul_le_mul_of_nonneg_right hηζγ hY.le
    nlinarith [mul_le_mul_of_nonneg_left hγY hζ.le]
  have hlast : η * Y ^ 2 / (2 * M) < (2 - r ^ 2) * g ^ 2 * Y := by
    have h1 : η * Y ^ 2 / (2 * M) ≤ ζ * Y / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hηY hY.le]
    have h2 : ζ * Y / 2 < (2 - r ^ 2) * g ^ 2 * Y := by
      have : ζ ≤ g ^ 2 := by linarith
      have : 1 ≤ 2 - r ^ 2 := by nlinarith
      have : 0 < g ^ 2 * Y := by positivity
      nlinarith
    linarith
  have : 0 < Y * (E + (2 - r ^ 2) * g ^ 2 * Y - η * Y ^ 2 / (2 * M)) := by
    apply mul_pos hY; linarith
  linarith

/-- Piece II (`u ≥ 0`, `Y ≥ T(u)`), with `η = g⁴P/Σ²`, `U = g²P/Σ`, `P = dρ2 ≤ (Σ−1)²/4`.
Here `α = u/w`, `b = Y`, `B_u = −T T'(1 − 1/w²) − T²/(L w³)`, `T' = T/(1+u)`. -/
theorem pieceII (g Sig P θ s u Y : ℝ) (hg : 0 < g) (hSig : 1 < Sig) (hP : 0 < P)
    (hP4 : 4 * P ≤ (Sig - 1) ^ 2) (hθ : 0 < θ) (hs : 0 < s) (hu : 0 ≤ u)
    (hYT : 2 * (1 + u) * Sig / (g ^ 2 * (Sig - 1)) ≤ Y) :
    0 < Fred θ (g ^ 4 * P / Sig ^ 2) (g ^ 2 * P / Sig) (g ^ 2) (u / (1 + u / (1 + g)))
      (-(2 * (1 + u) * Sig / (g ^ 2 * (Sig - 1))) * ((2 * (1 + u) * Sig / (g ^ 2 * (Sig - 1))) / (1 + u))
          * (1 - 1 / (1 + u / (1 + g)) ^ 2)
        - (2 * (1 + u) * Sig / (g ^ 2 * (Sig - 1))) ^ 2 / ((1 + g) * (1 + u / (1 + g)) ^ 3))
      Y s u Y := by
  set T := 2 * (1 + u) * Sig / (g ^ 2 * (Sig - 1)) with hT
  set w := 1 + u / (1 + g) with hw
  set L := 1 + g with hL
  have hL0 : 0 < L := by linarith
  have hw1 : 1 ≤ w := by have : 0 ≤ u / (1 + g) := by positivity
                         linarith
  have hw0 : 0 < w := by linarith
  have hS1 : 0 < Sig - 1 := by linarith
  have hTpos : 0 < T := by positivity
  have hY : 0 < Y := lt_of_lt_of_le hTpos hYT
  have hu1 : 0 < 1 + u := by linarith
  set Bu := -T * (T / (1 + u)) * (1 - 1 / w ^ 2) - T ^ 2 / (L * w ^ 3) with hBu
  -- |B_u| ≤ T²/(1+u)
  have hBu1 : -Bu ≤ T ^ 2 / (1 + u) := by
    have e : -Bu = T ^ 2 / (1 + u) - T ^ 2 * g / ((1 + u) * L * w ^ 3) := by
      rw [hBu, hL, hw]; field_simp; ring
    have : 0 ≤ T ^ 2 * g / ((1 + u) * L * w ^ 3) := by positivity
    linarith
  have hBu0 : Bu ≤ 0 := by
    have : 0 ≤ 1 - 1 / w ^ 2 := by
      have : 1 / w ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith
    have : 0 ≤ T * (T / (1 + u)) * (1 - 1 / w ^ 2) := by positivity
    have : 0 ≤ T ^ 2 / (L * w ^ 3) := by positivity
    rw [hBu]; linarith
  -- η T²/(1+u) = ε1 (1 + u) with ε1 = 4P/(Σ−1)² ≤ 1, and ε1 (1+u)/U = 2T/(Σ−1)
  have hε : g ^ 4 * P / Sig ^ 2 * (T ^ 2 / (1 + u)) = 4 * P / (Sig - 1) ^ 2 * (1 + u) := by
    rw [hT]; field_simp; ring
  have hε1 : 4 * P / (Sig - 1) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hP4
  have hεU : 4 * P / (Sig - 1) ^ 2 * (1 + u) / (g ^ 2 * P / Sig) = 2 * T / (Sig - 1) := by
    rw [hT]; field_simp; ring
  set η := g ^ 4 * P / Sig ^ 2 with hη
  set U := g ^ 2 * P / Sig with hU
  have hηpos : 0 < η := by positivity
  have hUpos : 0 < U := by positivity
  set α := u / w with hα
  have hα0 : 0 ≤ α := by positivity
  -- lower bound of (α + η B_u)(Y + u/U)
  have hterm : α * Y - 4 * P / (Sig - 1) ^ 2 * (1 + u) * Y - 2 * u * Y / (Sig - 1)
      ≤ (α + η * Bu) * (Y + u / U) := by
    have a1 : (α + η * Bu) * (Y + u / U) = α * Y + α * (u / U) + (η * Bu) * Y + (η * Bu) * (u / U) := by ring
    have a2 : 0 ≤ α * (u / U) := by positivity
    have a3 : -(4 * P / (Sig - 1) ^ 2 * (1 + u)) ≤ η * Bu := by
      have : η * (-Bu) ≤ η * (T ^ 2 / (1 + u)) := mul_le_mul_of_nonneg_left hBu1 hηpos.le
      nlinarith
    have a4 : (η * Bu) * Y ≥ -(4 * P / (Sig - 1) ^ 2 * (1 + u)) * Y := mul_le_mul_of_nonneg_right a3 hY.le
    have a5 : (η * Bu) * (u / U) ≥ -(4 * P / (Sig - 1) ^ 2 * (1 + u)) * (u / U) :=
      mul_le_mul_of_nonneg_right a3 (by positivity)
    have a6 : 4 * P / (Sig - 1) ^ 2 * (1 + u) * (u / U) ≤ 2 * u * Y / (Sig - 1) := by
      have e : 4 * P / (Sig - 1) ^ 2 * (1 + u) * (u / U) = u * (2 * T / (Sig - 1)) := by
        rw [← hεU]; ring
      rw [e]
      have : 2 * T / (Sig - 1) ≤ 2 * Y / (Sig - 1) := by
        apply div_le_div_of_nonneg_right _ hS1.le; linarith
      have := mul_le_mul_of_nonneg_left this hu
      calc u * (2 * T / (Sig - 1)) ≤ u * (2 * Y / (Sig - 1)) := this
        _ = 2 * u * Y / (Sig - 1) := by ring
    nlinarith
  -- Γ Y ≥ Γ T = 2(1+u) + 2(1+u)/(Σ−1)
  have hGT : g ^ 2 * T = 2 * (1 + u) + 2 * (1 + u) / (Sig - 1) := by rw [hT]; field_simp; ring
  have hGY : 2 * (1 + u) + 2 * (1 + u) / (Sig - 1) ≤ g ^ 2 * Y := by
    rw [← hGT]; exact mul_le_mul_of_nonneg_left hYT (by positivity)
  have hss : 2 ≤ 1 / s + s := by
    have e : 1 / s + s - 2 = (s - 1) ^ 2 / s := by field_simp; ring
    have : 0 ≤ (s - 1) ^ 2 / s := by positivity
    linarith
  have hC : 0 ≤ Cfun s / θ := div_nonneg (Cfun_nonneg s hs) hθ.le
  -- assemble: F ≥ C/θ + Y [1 + α + (1+u)(1−ε1) + 2/(Σ−1)] > 0
  have hF : Fred θ η U (g ^ 2) α Bu Y s u Y
      = Cfun s / θ + Y * (1 / s + s - 2) + (α + η * Bu) * (Y + u / U) + Y * (-u + g ^ 2 * Y) := by
    unfold Fred; ring
  rw [hF]
  have hfin : 0 < Y * (1 / s + s - 2) + (α * Y - 4 * P / (Sig - 1) ^ 2 * (1 + u) * Y - 2 * u * Y / (Sig - 1))
      + Y * (-u + g ^ 2 * Y) := by
    have e : Y * (1 / s + s - 2) + (α * Y - 4 * P / (Sig - 1) ^ 2 * (1 + u) * Y - 2 * u * Y / (Sig - 1))
        + Y * (-u + g ^ 2 * Y)
        = Y * ((1 / s + s - 2) + α - 4 * P / (Sig - 1) ^ 2 * (1 + u) - 2 * u / (Sig - 1) - u + g ^ 2 * Y) := by
      ring
    rw [e]
    apply mul_pos hY
    have h2u : 2 * u / (Sig - 1) ≤ 2 * (1 + u) / (Sig - 1) - 2 / (Sig - 1) := by
      have : 2 * (1 + u) / (Sig - 1) - 2 / (Sig - 1) = 2 * u / (Sig - 1) := by field_simp; ring
      linarith
    have : 0 < 2 / (Sig - 1) := by positivity
    have : 0 ≤ (1 + u) * (1 - 4 * P / (Sig - 1) ^ 2) := mul_nonneg hu1.le (by linarith)
    nlinarith
  linarith

/-- Piece III (`u ≥ 0`, `0 < Y ≤ T(u)`). Here `α = u/w`, `B_u = −Y²/(L w³)`, `b = Y/w²`. -/
theorem pieceIII (g Sig P θ s u Y : ℝ) (hg : 0 < g) (hSig : 1 < Sig) (hP : 0 < P)
    (hP4 : 4 * P ≤ (Sig - 1) ^ 2) (hθ : 0 < θ) (hs : 0 < s) (hu : 0 ≤ u) (hY : 0 < Y)
    (hYT : Y ≤ 2 * (1 + u) * Sig / (g ^ 2 * (Sig - 1))) :
    0 < Fred θ (g ^ 4 * P / Sig ^ 2) (g ^ 2 * P / Sig) (g ^ 2) (u / (1 + u / (1 + g)))
      (-Y ^ 2 / ((1 + g) * (1 + u / (1 + g)) ^ 3)) (Y / (1 + u / (1 + g)) ^ 2) s u Y := by
  set T := 2 * (1 + u) * Sig / (g ^ 2 * (Sig - 1)) with hT
  set w := 1 + u / (1 + g) with hw
  set L := 1 + g with hL
  have hL0 : 0 < L := by linarith
  have hw1 : 1 ≤ w := by have : 0 ≤ u / (1 + g) := by positivity
                         linarith
  have hw0 : 0 < w := by linarith
  have hS1 : 0 < Sig - 1 := by linarith
  have hu1 : 0 < 1 + u := by linarith
  have hLw : 1 + u ≤ L * w := by rw [hw, hL]; field_simp; nlinarith
  have huLw : u ≤ L * w := by linarith
  set η := g ^ 4 * P / Sig ^ 2 with hη
  set U := g ^ 2 * P / Sig with hU
  have hηpos : 0 < η := by positivity
  have hUpos : 0 < U := by positivity
  -- F = C/θ + Y[(1/s)(1 − s/w)² + g(w−1)²/w² + g²Y/w² + u²/(U w Y) − ηY(Y + u/U)/(L w³)]
  have hF : Fred θ η U (g ^ 2) (u / w) (-Y ^ 2 / (L * w ^ 3)) (Y / w ^ 2) s u Y
      = Cfun s / θ + Y * ((1 / s) * (1 - s / w) ^ 2 + g * (w - 1) ^ 2 / w ^ 2 + g ^ 2 * Y / w ^ 2
          + u ^ 2 / (U * w * Y) - η * Y * (Y + u / U) / (L * w ^ 3)) := by
    have hu' : u = L * (w - 1) := by rw [hw, hL]; field_simp; ring
    unfold Fred
    have hY0 : Y ≠ 0 := hY.ne'
    have hs0 : s ≠ 0 := hs.ne'
    have hU0 : U ≠ 0 := hUpos.ne'
    have hw0' : w ≠ 0 := hw0.ne'
    have hL0' : L ≠ 0 := hL0.ne'
    rw [hu']
    field_simp
    rw [hL]
    ring
  rw [hF]
  -- the last term is at most (g²Y/w²)(1 + 1/Σ)/2
  have hηT : η * T ≤ g ^ 2 * (1 + u) * (Sig - 1) / (2 * Sig) := by
    have e : η * T = 2 * g ^ 2 * P * (1 + u) / (Sig * (Sig - 1)) := by rw [hη, hT]; field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ g ^ 2 * (1 + u) * Sig := by positivity
    nlinarith
  have hlast : η * Y * (Y + u / U) / (L * w ^ 3) ≤ g ^ 2 * Y / w ^ 2 * ((Sig + 1) / (2 * Sig)) := by
    have e1 : η * Y * (Y + u / U) / (L * w ^ 3) = (η * Y) * Y / (L * w ^ 3) + (η / U) * Y * u / (L * w ^ 3) := by
      field_simp
    have hηU : η / U = g ^ 2 / Sig := by rw [hη, hU]; field_simp
    rw [e1, hηU]
    have b1 : (η * Y) * Y / (L * w ^ 3) ≤ g ^ 2 * Y / w ^ 2 * ((Sig - 1) / (2 * Sig)) := by
      have : η * Y ≤ g ^ 2 * (L * w) * (Sig - 1) / (2 * Sig) := by
        have : η * Y ≤ η * T := mul_le_mul_of_nonneg_left hYT hηpos.le
        have : g ^ 2 * (1 + u) * (Sig - 1) / (2 * Sig) ≤ g ^ 2 * (L * w) * (Sig - 1) / (2 * Sig) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : 0 ≤ g ^ 2 * (Sig - 1) := by positivity
          nlinarith
        linarith
      rw [div_le_iff₀ (by positivity)]
      have e2 : g ^ 2 * Y / w ^ 2 * ((Sig - 1) / (2 * Sig)) * (L * w ^ 3)
          = (g ^ 2 * (L * w) * (Sig - 1) / (2 * Sig)) * Y := by field_simp
      rw [e2]
      exact mul_le_mul_of_nonneg_right this hY.le
    have b2 : g ^ 2 / Sig * Y * u / (L * w ^ 3) ≤ g ^ 2 * Y / w ^ 2 * (1 / Sig) := by
      rw [div_le_iff₀ (by positivity)]
      have e2 : g ^ 2 * Y / w ^ 2 * (1 / Sig) * (L * w ^ 3) = g ^ 2 / Sig * Y * (L * w) := by field_simp
      rw [e2]
      exact mul_le_mul_of_nonneg_left huLw (by positivity)
    have e3 : g ^ 2 * Y / w ^ 2 * ((Sig + 1) / (2 * Sig))
        = g ^ 2 * Y / w ^ 2 * ((Sig - 1) / (2 * Sig)) + g ^ 2 * Y / w ^ 2 * (1 / Sig) := by
      field_simp; ring
    linarith
  have hgap : 0 < g ^ 2 * Y / w ^ 2 - g ^ 2 * Y / w ^ 2 * ((Sig + 1) / (2 * Sig)) := by
    have e : g ^ 2 * Y / w ^ 2 - g ^ 2 * Y / w ^ 2 * ((Sig + 1) / (2 * Sig))
        = g ^ 2 * Y / w ^ 2 * ((Sig - 1) / (2 * Sig)) := by field_simp; ring
    rw [e]; positivity
  have h1 : 0 ≤ (1 / s) * (1 - s / w) ^ 2 := by positivity
  have h2 : 0 ≤ g * (w - 1) ^ 2 / w ^ 2 := by positivity
  have h3 : 0 ≤ u ^ 2 / (U * w * Y) := by positivity
  have h4 : 0 ≤ Cfun s / θ := div_nonneg (Cfun_nonneg s hs) hθ.le
  have : 0 < Y * ((1 / s) * (1 - s / w) ^ 2 + g * (w - 1) ^ 2 / w ^ 2 + g ^ 2 * Y / w ^ 2
          + u ^ 2 / (U * w * Y) - η * Y * (Y + u / U) / (L * w ^ 3)) := by
    apply mul_pos hY; linarith
  linarith

/-- Piece IVa (`u ≤ 0`, `Y = −y`, `0 < y ≤ 1`), with `u = M(r² − 1)`. Here `α = −2M(1 − r)`,
`B_u = −J` with any `J ≥ 0`, `b = −y/N`, `N = 1 − y + r y/3 + (g²/L) y`. Reduction to `Fa`. -/
theorem pieceIVa (g ζ γ θ η U r s y J : ℝ) (hg : 0 < g) (_hζ : 0 < ζ) (hγ : 0 ≤ γ)
    (hΓ : ζ + γ = g ^ 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hη : 0 ≤ η) (hU : 0 < U)
    (hr : 0 < r) (hr1 : r ≤ 1) (hs : 0 < s) (hy : 0 < y) (hy1 : y ≤ 1) (hJ : 0 ≤ J)
    (hcon : s ≤ 1 + (1 + g ^ 2) * (r ^ 2 - 1) + ζ + γ * y) :
    0 < Fred θ η U (g ^ 2) (-2 * (1 + g ^ 2) * (1 - r)) (-J)
      (-y / (1 - y + r * y / 3 + g ^ 2 / (1 + g) * y)) s ((1 + g ^ 2) * (r ^ 2 - 1)) (-y) := by
  set t := Real.sqrt s with htdef
  have ht : 0 < t := Real.sqrt_pos.mpr hs
  have hst : s = t ^ 2 := (Real.sq_sqrt hs.le).symm
  have htr : t ^ 2 ≤ (1 + g ^ 2) * r ^ 2 := by
    rw [← hst]; nlinarith [mul_le_mul_of_nonneg_left hy1 hγ]
  have hFa := Fa_pos g r t y hg hr hr1 ht htr hy hy1
  set N := 1 - y + r * y / 3 + g ^ 2 / (1 + g) * y with hN
  -- F − Fa = C(1/θ − 1) + [α u/U + η J (y − u/U)] ≥ 0
  have hdiff : Fred θ η U (g ^ 2) (-2 * (1 + g ^ 2) * (1 - r)) (-J) (-y / N) s ((1 + g ^ 2) * (r ^ 2 - 1)) (-y)
      = Fa g r t y + Cfun s * (1 / θ - 1)
        + ((-2 * (1 + g ^ 2) * (1 - r)) * ((1 + g ^ 2) * (r ^ 2 - 1) / U)
           + η * J * (y - (1 + g ^ 2) * (r ^ 2 - 1) / U)) := by
    unfold Fred Fa
    rw [← hN, hst, Cfun_sq t ht]
    ring
  rw [hdiff]
  have a1 : 0 ≤ Cfun s * (1 / θ - 1) := by
    apply mul_nonneg (Cfun_nonneg s hs)
    rw [sub_nonneg, le_div_iff₀ hθ0]; linarith
  have a2 : 0 ≤ (-2 * (1 + g ^ 2) * (1 - r)) * ((1 + g ^ 2) * (r ^ 2 - 1) / U) := by
    apply mul_nonneg_of_nonpos_of_nonpos
    · have : 0 ≤ 1 - r := by linarith
      have : 0 ≤ 2 * (1 + g ^ 2) * (1 - r) := by positivity
      linarith
    · apply div_nonpos_of_nonpos_of_nonneg _ hU.le
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      nlinarith
  have a3 : 0 ≤ η * J * (y - (1 + g ^ 2) * (r ^ 2 - 1) / U) := by
    apply mul_nonneg (mul_nonneg hη hJ)
    have : (1 + g ^ 2) * (r ^ 2 - 1) / U ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hU.le
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      nlinarith
    linarith
  linarith

/-- Piece IVb (`u ≥ 0`, `Y = −y`, `0 < y ≤ 1`). Here `α = u/w`, `B_u = −J` with
`0 ≤ J ≤ y β/(L w)`, `β = y/N`, `N = w(1 − 2y/3) + (g²/L) y`, `b = −β`. Reduction to `Fb`. -/
theorem pieceIVb (g Sig P θ s u y J : ℝ) (hg : 0 < g) (hSig : 1 ≤ Sig) (hP : 0 < P)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hs : 0 < s) (hu : 0 ≤ u) (hy : 0 < y) (hy1 : y ≤ 1)
    (hJ0 : 0 ≤ J)
    (hJ1 : J ≤ y * (y / ((1 + u / (1 + g)) * (1 - 2 * y / 3) + g ^ 2 / (1 + g) * y))
      / ((1 + g) * (1 + u / (1 + g))))
    (hcon : s ≤ 1 + u + g ^ 2) :
    0 < Fred θ (g ^ 4 * P / Sig ^ 2) (g ^ 2 * P / Sig) (g ^ 2) (u / (1 + u / (1 + g))) (-J)
      (-y / ((1 + u / (1 + g)) * (1 - 2 * y / 3) + g ^ 2 / (1 + g) * y)) s u (-y) := by
  set w := 1 + u / (1 + g) with hw
  have hL0 : 0 < 1 + g := by linarith
  have hw1 : 1 ≤ w := by have : 0 ≤ u / (1 + g) := by positivity
                         linarith
  have hw0 : 0 < w := by linarith
  have hu' : u = (1 + g) * (w - 1) := by rw [hw]; field_simp; ring
  set t := Real.sqrt s with htdef
  have ht : 0 < t := Real.sqrt_pos.mpr hs
  have hst : s = t ^ 2 := (Real.sq_sqrt hs.le).symm
  have htw : t ^ 2 ≤ 1 + g ^ 2 + (1 + g) * (w - 1) := by rw [← hst, ← hu']; linarith
  have hFb := Fb_pos g w t y hg hw1 ht htw hy hy1
  set N := w * (1 - 2 * y / 3) + g ^ 2 / (1 + g) * y with hN
  have hNpos : 0 < N := by
    have : 0 ≤ g ^ 2 / (1 + g) * y := by positivity
    have : 0 < w * (1 - 2 * y / 3) := mul_pos hw0 (by linarith)
    linarith
  set η := g ^ 4 * P / Sig ^ 2 with hη
  set U := g ^ 2 * P / Sig with hU
  have hηpos : 0 < η := by positivity
  have hUpos : 0 < U := by positivity
  have hdiff : Fred θ η U (g ^ 2) (u / w) (-J) (-y / N) s u (-y)
      = Fb g w t y + Cfun s * (1 / θ - 1) + ((u / w - η * J) * (-y + u / U) + u / w * y) := by
    unfold Fred Fb
    rw [← hN, hst, Cfun_sq t ht]
    rw [show (1 + g) * (w - 1) = u from hu'.symm]
    ring
  rw [hdiff]
  have a1 : 0 ≤ Cfun s * (1 / θ - 1) := by
    apply mul_nonneg (Cfun_nonneg s hs)
    rw [sub_nonneg, le_div_iff₀ hθ0]; linarith
  have hα0 : 0 ≤ u / w := by positivity
  have a2 : 0 ≤ (u / w - η * J) * (-y + u / U) + u / w * y := by
    rcases lt_or_ge (u / U) y with h | h
    · -- u/U < y
      have e : (u / w - η * J) * (-y + u / U) + u / w * y = u / w * (u / U) + η * J * (y - u / U) := by ring
      rw [e]
      have : 0 ≤ u / U := by positivity
      have : 0 ≤ η * J * (y - u / U) := mul_nonneg (mul_nonneg hηpos.le hJ0) (by linarith)
      positivity
    · -- u/U ≥ y: η J ≤ α
      have hβ : y / N ≤ (1 + g) / g ^ 2 := by
        rw [div_le_div_iff₀ hNpos (by positivity)]
        have : g ^ 2 * y ≤ (1 + g) * N := by
          rw [hN]
          have : 0 < w * (1 - 2 * y / 3) := mul_pos hw0 (by linarith)
          have e : (1 + g) * (w * (1 - 2 * y / 3) + g ^ 2 / (1 + g) * y)
              = (1 + g) * (w * (1 - 2 * y / 3)) + g ^ 2 * y := by field_simp
          rw [e]; nlinarith
        linarith
      have hJ2 : J ≤ y / (g ^ 2 * w) := by
        have : y * (y / N) / ((1 + g) * w) ≤ y * ((1 + g) / g ^ 2) / ((1 + g) * w) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hβ hy.le
        have e : y * ((1 + g) / g ^ 2) / ((1 + g) * w) = y / (g ^ 2 * w) := by field_simp
        linarith
      have hUy : U * y ≤ u := by
        have := (le_div_iff₀ hUpos).mp h
        linarith
      have hηJ : η * J ≤ u / w := by
        have b1 : η * J ≤ η * (y / (g ^ 2 * w)) := mul_le_mul_of_nonneg_left hJ2 hηpos.le
        have e : η * (y / (g ^ 2 * w)) = U * y / (Sig * w) := by rw [hη, hU]; field_simp
        have b2 : U * y / (Sig * w) ≤ u / w := by
          rw [div_le_div_iff₀ (by positivity) hw0]
          have : U * y * w ≤ u * w := mul_le_mul_of_nonneg_right hUy hw0.le
          have : u * w ≤ u * (Sig * w) := by
            have : w ≤ Sig * w := by nlinarith
            exact mul_le_mul_of_nonneg_left this hu
          nlinarith
        linarith
      have : 0 ≤ (u / w - η * J) * (-y + u / U) := mul_nonneg (by linarith) (by linarith)
      have : 0 ≤ u / w * y := mul_nonneg hα0 hy.le
      linarith
  linarith


/-! ## The key inequality for all parameters

The parameters of the draft, as functions of `d, ρ1, ρ2 > 0` and `ζ = I*/S* > 0`. -/

noncomputable def Sigf (d ρ1 ρ2 : ℝ) : ℝ := 1 + d + ρ1 + ρ2
noncomputable def chif (d ρ1 ρ2 : ℝ) : ℝ := (d + ρ1) / (1 + ρ2)
noncomputable def gamf (d ρ1 ρ2 ζ : ℝ) : ℝ := chif d ρ1 ρ2 * ζ
noncomputable def Gamf (d ρ1 ρ2 ζ : ℝ) : ℝ := (1 + chif d ρ1 ρ2) * ζ
noncomputable def Uf (d ρ2 ζ : ℝ) : ℝ := d * ρ2 * ζ / (1 + ρ2)
noncomputable def thetaf (d ρ1 ρ2 : ℝ) : ℝ := ρ1 * ρ2 / ((1 + ρ2) * (1 + d + ρ1))
noncomputable def etaf (d ρ2 ζ : ℝ) : ℝ := Uf d ρ2 ζ * ζ / (1 + ρ2)

/-- `w = 1 + u/L`, `L = 1 + √Γ`. -/
noncomputable def wf (Γ u : ℝ) : ℝ := 1 + u / (1 + Real.sqrt Γ)
/-- `r = √(1 + u/M)`, `M = 1 + Γ`. -/
noncomputable def rf (Γ u : ℝ) : ℝ := Real.sqrt (1 + u / (1 + Γ))
/-- `α(u)`. -/
noncomputable def alphaf (Γ u : ℝ) : ℝ :=
  if 0 ≤ u then u / wf Γ u else -2 * (1 + Γ) * (1 - rf Γ u)
/-- `T(u) = 2(1+u)Σ/(Γ(Σ−1))`. -/
noncomputable def Tf (Γ Sig u : ℝ) : ℝ := 2 * (1 + u) * Sig / (Γ * (Sig - 1))
/-- `N(u, t)`. -/
noncomputable def Nf (Γ u t : ℝ) : ℝ :=
  if 0 ≤ u then wf Γ u * (1 - 2 * t / 3) + Γ / (1 + Real.sqrt Γ) * t
  else 1 - t + rf Γ u * t / 3 + Γ / (1 + Real.sqrt Γ) * t
/-- `b = B_Y(u, Y)`. -/
noncomputable def bf (Γ Sig u Y : ℝ) : ℝ :=
  if 0 ≤ Y then
    (if u < 0 then (1 - u / (1 + Γ)) * Y else if Y ≤ Tf Γ Sig u then Y / wf Γ u ^ 2 else Y)
  else Y / Nf Γ u (-Y)
/-- `B_u(u, Y)` for `Y ≥ 0`. -/
noncomputable def Bupos (Γ Sig u Y : ℝ) : ℝ :=
  if u < 0 then -Y ^ 2 / (2 * (1 + Γ))
  else if Y ≤ Tf Γ Sig u then -Y ^ 2 / ((1 + Real.sqrt Γ) * wf Γ u ^ 3)
  else -(Tf Γ Sig u) * (Tf Γ Sig u / (1 + u)) * (1 - 1 / wf Γ u ^ 2)
    - Tf Γ Sig u ^ 2 / ((1 + Real.sqrt Γ) * wf Γ u ^ 3)
/-- `B_u(u, Y)`; for `Y < 0` it is `−J`, with `J` the integral of piece IV (given as a number). -/
noncomputable def Buf (Γ Sig u Y J : ℝ) : ℝ := if 0 ≤ Y then Bupos Γ Sig u Y else -J

/-- The function `F` of (2.2) for the parameters `d, ρ1, ρ2, ζ` and the state `(s, u, Y)`. -/
noncomputable def Ffull (d ρ1 ρ2 ζ s u Y J : ℝ) : ℝ :=
  Fred (thetaf d ρ1 ρ2) (etaf d ρ2 ζ) (Uf d ρ2 ζ) (Gamf d ρ1 ρ2 ζ) (alphaf (Gamf d ρ1 ρ2 ζ) u)
    (Buf (Gamf d ρ1 ρ2 ζ) (Sigf d ρ1 ρ2) u Y J) (bf (Gamf d ρ1 ρ2 ζ) (Sigf d ρ1 ρ2) u Y) s u Y

set_option maxHeartbeats 4000000 in
/-- **KEY INEQUALITY** (draft, section 2). For all `d, ρ1, ρ2, ζ > 0` and every state with
`s > 0`, `Y ≥ −1`, `u > −M`, `s ≤ 1 + u + ζ − γ Y` (that is `S > 0`, `R ≥ 0`, `I ≥ 0`), and every
number `J` with `J ≥ 0`, and `J ≤ y β/(L w)` when `u ≥ 0` (where `y = −Y`, `β = y/N(u, y)`) — this
is what the integral `J = −B_u` of piece IV satisfies, see `Jint_nonneg`, `Jint_le` — the function
`F` is positive unless `(s, u, Y) = (1, 0, 0)`. -/
theorem key_inequality (d ρ1 ρ2 ζ : ℝ) (hd : 0 < d) (h1 : 0 < ρ1) (h2 : 0 < ρ2) (hζ : 0 < ζ)
    (s u Y J : ℝ) (hs : 0 < s) (hY : -1 ≤ Y) (hu : -(1 + Gamf d ρ1 ρ2 ζ) < u)
    (hcon : s ≤ 1 + u + ζ - gamf d ρ1 ρ2 ζ * Y)
    (hJ : Y < 0 → 0 ≤ J ∧ (0 ≤ u → J ≤ (-Y) * ((-Y) / Nf (Gamf d ρ1 ρ2 ζ) u (-Y))
      / ((1 + Real.sqrt (Gamf d ρ1 ρ2 ζ)) * wf (Gamf d ρ1 ρ2 ζ) u)))
    (hne : ¬(s = 1 ∧ u = 0 ∧ Y = 0)) :
    0 < Ffull d ρ1 ρ2 ζ s u Y J := by
  unfold Ffull
  -- parameter facts
  have hρ2 : (0:ℝ) < 1 + ρ2 := by linarith
  have hchi : 0 < chif d ρ1 ρ2 := by unfold chif; positivity
  have hΓpos : 0 < Gamf d ρ1 ρ2 ζ := by unfold Gamf; positivity
  have hγ0 : 0 ≤ gamf d ρ1 ρ2 ζ := by unfold gamf; positivity
  have hζγ : ζ + gamf d ρ1 ρ2 ζ = Gamf d ρ1 ρ2 ζ := by unfold gamf Gamf; ring
  have hθ0 : 0 < thetaf d ρ1 ρ2 := by unfold thetaf; positivity
  have hθ1 : thetaf d ρ1 ρ2 ≤ 1 := by
    unfold thetaf; rw [div_le_one (by positivity)]; nlinarith [mul_pos hd h2, mul_pos h1 h2]
  have hSig : 1 < Sigf d ρ1 ρ2 := by unfold Sigf; linarith
  have hP : 0 < d * ρ2 := mul_pos hd h2
  have hP4 : 4 * (d * ρ2) ≤ (Sigf d ρ1 ρ2 - 1) ^ 2 := by
    unfold Sigf; nlinarith [sq_nonneg (d - ρ2), mul_pos h1 hd, mul_pos h1 h2, mul_pos h1 h1]
  have hUpos : 0 < Uf d ρ2 ζ := by unfold Uf; positivity
  have hηpos : 0 ≤ etaf d ρ2 ζ := by unfold etaf; positivity
  have hηζγ : etaf d ρ2 ζ ≤ ζ * gamf d ρ1 ρ2 ζ := by
    unfold etaf Uf gamf chif
    rw [div_le_iff₀ hρ2]
    have e : ζ * ((d + ρ1) / (1 + ρ2) * ζ) * (1 + ρ2) = ζ ^ 2 * (d + ρ1) := by field_simp
    rw [e]
    have e2 : d * ρ2 * ζ / (1 + ρ2) * ζ = ζ ^ 2 * (d * ρ2 / (1 + ρ2)) := by ring
    rw [e2]
    have : d * ρ2 / (1 + ρ2) ≤ d + ρ1 := by
      rw [div_le_iff₀ hρ2]; nlinarith [mul_pos h1 h2]
    nlinarith [sq_nonneg ζ]
  have hΓSig : Gamf d ρ1 ρ2 ζ = ζ * Sigf d ρ1 ρ2 / (1 + ρ2) := by
    unfold Gamf chif Sigf; field_simp; ring
  -- name the parameters
  set Γ := Gamf d ρ1 ρ2 ζ with hΓ
  set Sig := Sigf d ρ1 ρ2 with hSigd
  set γ := gamf d ρ1 ρ2 ζ with hγ
  set θ := thetaf d ρ1 ρ2 with hθ
  have hSig0 : Sig ≠ 0 := by linarith
  have hρ20 : (1 + ρ2) ≠ 0 := by linarith
  obtain ⟨g, hgdef⟩ : ∃ g, g = Real.sqrt Γ := ⟨_, rfl⟩
  have hg2 : g ^ 2 = Γ := by rw [hgdef]; exact Real.sq_sqrt hΓpos.le
  have hg : 0 < g := by rw [hgdef]; exact Real.sqrt_pos.mpr hΓpos
  have hUdef : Uf d ρ2 ζ = g ^ 2 * (d * ρ2) / Sig := by
    rw [hg2, hΓSig]; unfold Uf; field_simp
  have hηdef : etaf d ρ2 ζ = g ^ 4 * (d * ρ2) / Sig ^ 2 := by
    have : g ^ 4 = Γ ^ 2 := by rw [← hg2]; ring
    rw [this, hΓSig]; unfold etaf Uf; field_simp
  rw [← hgdef] at hJ
  have hSigpos : 0 < Sig := by linarith
  set M := 1 + Γ with hM
  have hMpos : 0 < M := by linarith
  -- the case Y = 0
  rcases lt_trichotomy Y 0 with hYneg | hY0 | hYpos
  rotate_left
  · -- Y = 0: F = C/θ + α u/U
    subst hY0
    have hb : bf Γ Sig u 0 = 0 := by
      unfold bf; simp
    have hBu : Buf Γ Sig u 0 J = 0 := by
      unfold Buf Bupos
      simp only [le_refl, ↓reduceIte]
      split_ifs with ha hb
      · simp
      · simp
      · exfalso
        have hu0 : 0 ≤ u := not_lt.mp ha
        have : 0 < Tf Γ Sig u := by
          unfold Tf
          exact div_pos (mul_pos (mul_pos two_pos (by linarith)) hSigpos) (mul_pos hΓpos (by linarith))
        exact hb this.le
    rw [hb, hBu]
    have hF : Fred θ (etaf d ρ2 ζ) (Uf d ρ2 ζ) Γ (alphaf Γ u) 0 0 s u 0 = Cfun s / θ + alphaf Γ u * u / Uf d ρ2 ζ := by
      unfold Fred; ring
    rw [hF]
    have hαu : 0 ≤ alphaf Γ u * u ∧ (u ≠ 0 → 0 < alphaf Γ u * u) := by
      unfold alphaf
      split_ifs with h0
      · have hw : 0 < wf Γ u := by
          unfold wf; have : 0 ≤ u / (1 + Real.sqrt Γ) := by positivity
          linarith
        refine ⟨by positivity, fun hne0 => ?_⟩
        have : 0 < u := lt_of_le_of_ne h0 (Ne.symm hne0)
        positivity
      · have hu0 : u < 0 := not_le.mp h0
        have hr1 : rf Γ u < 1 := by
          unfold rf
          rw [Real.sqrt_lt' (by norm_num)]
          have : u / (1 + Γ) < 0 := div_neg_of_neg_of_pos hu0 hMpos
          linarith
        have : -2 * (1 + Γ) * (1 - rf Γ u) < 0 := by
          have : 0 < 1 - rf Γ u := by linarith
          nlinarith
        exact ⟨by nlinarith, fun _ => by nlinarith⟩
    have hC := Cfun_nonneg s hs
    by_cases hs1 : s = 1
    · have hu0 : u ≠ 0 := fun h => hne ⟨hs1, h, rfl⟩
      have : 0 < alphaf Γ u * u / Uf d ρ2 ζ := div_pos (hαu.2 hu0) hUpos
      have : 0 ≤ Cfun s / θ := div_nonneg hC hθ0.le
      linarith
    · have : 0 < Cfun s / θ := div_pos (Cfun_pos s hs hs1) hθ0
      have : 0 ≤ alphaf Γ u * u / Uf d ρ2 ζ := div_nonneg hαu.1 hUpos.le
      linarith
  · -- Y > 0
    rcases lt_or_ge u 0 with hu0 | hu0
    · -- piece I
      obtain ⟨r, hr⟩ : ∃ r, r = rf Γ u := ⟨_, rfl⟩
      have hr2 : r ^ 2 = 1 + u / M := by
        rw [hr]; unfold rf; exact Real.sq_sqrt (by rw [← hM]; rw [add_div' _ _ _ hMpos.ne', le_div_iff₀ hMpos]; linarith)
      have hr0 : 0 < r := by
        rw [hr]; unfold rf; apply Real.sqrt_pos.mpr
        rw [← hM, add_div' _ _ _ hMpos.ne']; apply div_pos _ hMpos; linarith
      have hr1 : r ≤ 1 := by
        have : u / M ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu0.le hMpos.le
        nlinarith
      have hu' : u = (1 + g ^ 2) * (r ^ 2 - 1) := by
        rw [hg2, hr2, ← hM]; field_simp; ring
      have hα : alphaf Γ u = -2 * (1 + g ^ 2) * (1 - r) := by
        unfold alphaf; simp only [((not_le.mpr hu0)), ↓reduceIte]; rw [← hr, hg2]
      have hBu : Buf Γ Sig u Y J = -Y ^ 2 / (2 * (1 + g ^ 2)) := by
        unfold Buf Bupos; simp only [(hYpos.le), (hu0), ↓reduceIte]; rw [hg2]
      have hb : bf Γ Sig u Y = (2 - r ^ 2) * Y := by
        unfold bf; simp only [(hYpos.le), (hu0), ↓reduceIte]; rw [hr2, ← hM]; ring
      rw [hα, hBu, hb, ← hg2]
      have hcon' : s ≤ 1 + (1 + g ^ 2) * (r ^ 2 - 1) + ζ - γ * Y := by rw [← hu']; exact hcon
      have := pieceI g ζ γ θ (etaf d ρ2 ζ) (Uf d ρ2 ζ) r s Y hg hζ hγ0 (by rw [hg2]; exact hζγ) hθ0 hηpos hηζγ hUpos
        hr0 hr1 hs hYpos hcon'
      rw [← hu'] at this
      exact this
    · -- pieces II and III
      have hw : wf Γ u = 1 + u / (1 + g) := by unfold wf; rw [← hgdef]
      have hT : Tf Γ Sig u = 2 * (1 + u) * Sig / (g ^ 2 * (Sig - 1)) := by unfold Tf; rw [hg2]
      have hα : alphaf Γ u = u / (1 + u / (1 + g)) := by
        unfold alphaf; simp only [(hu0), ↓reduceIte]; rw [hw]
      rw [hα, hUdef, hηdef, ← hg2]
      rcases le_or_gt Y (Tf Γ Sig u) with hYT | hYT
      · -- piece III
        have hBu : Buf (g ^ 2) Sig u Y J = -Y ^ 2 / ((1 + g) * (1 + u / (1 + g)) ^ 3) := by
          rw [hg2]; unfold Buf Bupos
          simp only [(hYpos.le), ((not_lt.mpr hu0)), (hYT), ↓reduceIte]; rw [← hgdef, hw]
        have hb : bf (g ^ 2) Sig u Y = Y / (1 + u / (1 + g)) ^ 2 := by
          rw [hg2]; unfold bf
          simp only [(hYpos.le), ((not_lt.mpr hu0)), (hYT), ↓reduceIte]; rw [hw]
        rw [hBu, hb]
        exact pieceIII g Sig (d * ρ2) θ s u Y hg hSig hP hP4 hθ0 hs hu0 hYpos (by rw [← hT]; exact hYT)
      · -- piece II
        have hBu : Buf (g ^ 2) Sig u Y J
            = -(2 * (1 + u) * Sig / (g ^ 2 * (Sig - 1))) * ((2 * (1 + u) * Sig / (g ^ 2 * (Sig - 1))) / (1 + u))
                * (1 - 1 / (1 + u / (1 + g)) ^ 2)
              - (2 * (1 + u) * Sig / (g ^ 2 * (Sig - 1))) ^ 2 / ((1 + g) * (1 + u / (1 + g)) ^ 3) := by
          rw [hg2]; unfold Buf Bupos
          simp only [(hYpos.le), ((not_lt.mpr hu0)), ((not_le.mpr hYT)), ↓reduceIte]; rw [← hgdef, hw]
          unfold Tf; rw [← hg2]
        have hb : bf (g ^ 2) Sig u Y = Y := by
          rw [hg2]; unfold bf
          simp only [(hYpos.le), ((not_lt.mpr hu0)), ((not_le.mpr hYT)), ↓reduceIte]
        rw [hBu, hb]
        exact pieceII g Sig (d * ρ2) θ s u Y hg hSig hP hP4 hθ0 hs hu0 (by rw [← hT]; exact hYT.le)
  · -- Y < 0: pieces IVa and IVb, y = −Y
    obtain ⟨hJ0, hJ1⟩ := hJ hYneg
    have hy : 0 < -Y := by linarith
    have hy1 : -Y ≤ 1 := by linarith
    have hBu : Buf Γ Sig u Y J = -J := by unfold Buf; simp only [((not_le.mpr hYneg)), ↓reduceIte]
    rw [hBu]
    rcases lt_or_ge u 0 with hu0 | hu0
    · -- piece IVa
      obtain ⟨r, hr⟩ : ∃ r, r = rf Γ u := ⟨_, rfl⟩
      have hr2 : r ^ 2 = 1 + u / M := by
        rw [hr]; unfold rf; exact Real.sq_sqrt (by rw [← hM]; rw [add_div' _ _ _ hMpos.ne', le_div_iff₀ hMpos]; linarith)
      have hr0 : 0 < r := by
        rw [hr]; unfold rf; apply Real.sqrt_pos.mpr
        rw [← hM, add_div' _ _ _ hMpos.ne']; apply div_pos _ hMpos; linarith
      have hr1 : r ≤ 1 := by
        have : u / M ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu0.le hMpos.le
        nlinarith
      have hu' : u = (1 + g ^ 2) * (r ^ 2 - 1) := by
        rw [hg2, hr2, ← hM]; field_simp; ring
      have hα : alphaf Γ u = -2 * (1 + g ^ 2) * (1 - r) := by
        unfold alphaf; simp only [((not_le.mpr hu0)), ↓reduceIte]; rw [← hr, hg2]
      have hb : bf Γ Sig u Y = -(-Y) / (1 - (-Y) + r * (-Y) / 3 + g ^ 2 / (1 + g) * (-Y)) := by
        unfold bf Nf; simp only [((not_le.mpr hYneg)), ((not_le.mpr hu0)), ↓reduceIte]; rw [← hr, ← hgdef, hg2]
        ring
      rw [hα, hb, ← hg2]
      have hcon' : s ≤ 1 + (1 + g ^ 2) * (r ^ 2 - 1) + ζ + γ * (-Y) := by
        rw [← hu']; linarith
      have := pieceIVa g ζ γ θ (etaf d ρ2 ζ) (Uf d ρ2 ζ) r s (-Y) J hg hζ hγ0 (by rw [hg2]; exact hζγ) hθ0 hθ1 hηpos hUpos
        hr0 hr1 hs hy hy1 hJ0 hcon'
      rw [← hu', neg_neg] at this
      rw [neg_neg]
      exact this
    · -- piece IVb
      have hw : wf Γ u = 1 + u / (1 + g) := by unfold wf; rw [← hgdef]
      have hα : alphaf Γ u = u / (1 + u / (1 + g)) := by
        unfold alphaf; simp only [(hu0), ↓reduceIte]; rw [hw]
      have hN : Nf Γ u (-Y) = (1 + u / (1 + g)) * (1 - 2 * (-Y) / 3) + g ^ 2 / (1 + g) * (-Y) := by
        unfold Nf; simp only [(hu0), ↓reduceIte]; rw [hw, ← hgdef, hg2]
      have hb : bf Γ Sig u Y = -(-Y) / ((1 + u / (1 + g)) * (1 - 2 * (-Y) / 3) + g ^ 2 / (1 + g) * (-Y)) := by
        unfold bf; simp only [((not_le.mpr hYneg)), ↓reduceIte]; rw [hN]; ring
      rw [hα, hb, hUdef, hηdef, ← hg2]
      have hJ1' := hJ1 hu0
      rw [hN, hw] at hJ1'
      have hcon' : s ≤ 1 + u + g ^ 2 := by
        rw [hg2, ← hζγ]; nlinarith
      have := pieceIVb g Sig (d * ρ2) θ s u (-Y) J hg hSig.le hP hθ0 hθ1 hs hu0 hy hy1 hJ0 hJ1' hcon'
      rw [neg_neg] at this
      rw [neg_neg]
      exact this


/-! ## The integral `J = −B_u` of piece IV and its bounds -/

/-- The integrand `t ↦ t · ∂_u N(u,t) / N(u,t)²` for `u ≥ 0`, where `∂_u N = (1 − 2t/3)/L`. -/
noncomputable def jpos (Γ u t : ℝ) : ℝ :=
  t * (1 - 2 * t / 3) / ((1 + Real.sqrt Γ) * Nf Γ u t ^ 2)

/-- The integrand for `u < 0`, where `∂_u N = (t/3) · dr/du = t / (6 M r)`. -/
noncomputable def jneg (Γ u t : ℝ) : ℝ :=
  t * (t / (6 * (1 + Γ) * rf Γ u)) / Nf Γ u t ^ 2

/-- `J(u, y) = ∫₀^y t ∂_u N / N² dt`, so that `B_u = −J` in piece IV. -/
noncomputable def Jint (Γ u y : ℝ) : ℝ :=
  if 0 ≤ u then ∫ t in (0:ℝ)..y, jpos Γ u t else ∫ t in (0:ℝ)..y, jneg Γ u t

lemma Nf_pos_of_nonneg (Γ u t : ℝ) (hΓ : 0 < Γ) (hu : 0 ≤ u) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < Nf Γ u t := by
  unfold Nf; simp only [hu, ↓reduceIte]
  have hw : 1 ≤ wf Γ u := by
    unfold wf; have : 0 ≤ u / (1 + Real.sqrt Γ) := by positivity
    linarith
  have : 0 < wf Γ u * (1 - 2 * t / 3) := mul_pos (by linarith) (by linarith)
  have : 0 ≤ Γ / (1 + Real.sqrt Γ) * t := by positivity
  linarith

lemma Nf_pos_of_neg (Γ u t : ℝ) (hΓ : 0 < Γ) (hu : u < 0) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < Nf Γ u t := by
  unfold Nf; simp only [not_le.mpr hu, ↓reduceIte]
  have hr : 0 ≤ rf Γ u := Real.sqrt_nonneg _
  have hΓL : 0 < Γ / (1 + Real.sqrt Γ) := by positivity
  rcases lt_or_eq_of_le ht0 with h | h
  · have : 0 < Γ / (1 + Real.sqrt Γ) * t := mul_pos hΓL h
    have : 0 ≤ rf Γ u * t / 3 := by positivity
    linarith
  · rw [← h]; norm_num

/-- `J ≥ 0` for `0 ≤ y ≤ 1` (any `u`): the integrand is nonnegative. -/
theorem Jint_nonneg (Γ u y : ℝ) (hΓ : 0 < Γ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 ≤ Jint Γ u y := by
  unfold Jint
  split_ifs with hu
  · apply intervalIntegral.integral_nonneg hy0
    intro t ht
    have hN := Nf_pos_of_nonneg Γ u t hΓ hu ht.1 (le_trans ht.2 hy1)
    unfold jpos
    have : 0 ≤ 1 - 2 * t / 3 := by linarith [ht.2]
    have : 0 ≤ t := ht.1
    positivity
  · apply intervalIntegral.integral_nonneg hy0
    intro t ht
    have hN := Nf_pos_of_neg Γ u t hΓ (not_le.mp hu) ht.1 (le_trans ht.2 hy1)
    unfold jneg
    have : 0 ≤ t := ht.1
    have : 0 ≤ rf Γ u := Real.sqrt_nonneg _
    have : 0 ≤ 1 + Γ := by linarith
    positivity

/-- For `u ≥ 0` and `0 < y ≤ 1`: `J ≤ y β/(L w)` with `β = y/N(u,y)` (section 4.1, piece IVb). -/
theorem Jint_le (Γ u y : ℝ) (hΓ : 0 < Γ) (hu : 0 ≤ u) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    Jint Γ u y ≤ y * (y / Nf Γ u y) / ((1 + Real.sqrt Γ) * wf Γ u) := by
  unfold Jint; simp only [hu, ↓reduceIte]
  have hL : 0 < 1 + Real.sqrt Γ := by have := Real.sqrt_nonneg Γ; linarith
  have hw : 1 ≤ wf Γ u := by
    unfold wf; have : 0 ≤ u / (1 + Real.sqrt Γ) := by positivity
    linarith
  have hw0 : 0 < wf Γ u := by linarith
  have hNy := Nf_pos_of_nonneg Γ u y hΓ hu hy0.le hy1
  -- pointwise: jpos t ≤ t/(L w N(t)) ≤ y/(L w N(y))
  have hpt : ∀ t ∈ Set.Icc (0:ℝ) y, jpos Γ u t ≤ y / ((1 + Real.sqrt Γ) * wf Γ u * Nf Γ u y) := by
    intro t ht
    have hN := Nf_pos_of_nonneg Γ u t hΓ hu ht.1 (le_trans ht.2 hy1)
    -- 1 − 2t/3 ≤ N(t)/w
    have h1 : wf Γ u * (1 - 2 * t / 3) ≤ Nf Γ u t := by
      unfold Nf; simp only [hu, ↓reduceIte]
      have : 0 ≤ Γ / (1 + Real.sqrt Γ) * t := mul_nonneg (by positivity) ht.1
      linarith
    -- t/N(t) ≤ y/N(y): N(t) y − N(y) t = w (y − t) ≥ 0
    have h2 : t * Nf Γ u y ≤ y * Nf Γ u t := by
      unfold Nf; simp only [hu, ↓reduceIte]
      have : t * wf Γ u ≤ y * wf Γ u := mul_le_mul_of_nonneg_right ht.2 hw0.le
      nlinarith
    unfold jpos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ht0 : 0 ≤ t := ht.1
    have hq : 0 ≤ 1 - 2 * t / 3 := by linarith [ht.2]
    -- t (1 − 2t/3) · L w N(y) ≤ y · L N(t)²
    have a : t * (1 - 2 * t / 3) * wf Γ u * Nf Γ u y ≤ t * Nf Γ u t * Nf Γ u y := by
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg ht0 hNy.le)
      nlinarith
    have b : t * Nf Γ u t * Nf Γ u y ≤ y * Nf Γ u t * Nf Γ u t := by
      have := mul_le_mul_of_nonneg_left h2 hN.le
      nlinarith
    have e1 : t * (1 - 2 * t / 3) * ((1 + Real.sqrt Γ) * wf Γ u * Nf Γ u y)
        = (1 + Real.sqrt Γ) * (t * (1 - 2 * t / 3) * wf Γ u * Nf Γ u y) := by ring
    have e2 : y * ((1 + Real.sqrt Γ) * Nf Γ u t ^ 2) = (1 + Real.sqrt Γ) * (y * Nf Γ u t * Nf Γ u t) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (le_trans a b) hL.le
  have hint : ∫ t in (0:ℝ)..y, jpos Γ u t ≤ ∫ t in (0:ℝ)..y, y / ((1 + Real.sqrt Γ) * wf Γ u * Nf Γ u y) := by
    apply intervalIntegral.integral_mono_on hy0.le
    · -- integrability: jpos is continuous on [0, y]
      apply ContinuousOn.intervalIntegrable
      have hcont : ContinuousOn (fun t => Nf Γ u t) (Set.uIcc 0 y) := by
        unfold Nf; simp only [hu, ↓reduceIte]
        fun_prop
      unfold jpos
      apply ContinuousOn.div (by fun_prop) (ContinuousOn.mul continuousOn_const (hcont.pow 2))
      intro t ht
      rw [Set.uIcc_of_le hy0.le] at ht
      have := Nf_pos_of_nonneg Γ u t hΓ hu ht.1 (le_trans ht.2 hy1)
      exact mul_ne_zero hL.ne' (pow_ne_zero 2 this.ne')
    · exact intervalIntegrable_const
    · exact hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  have e : y * (y / ((1 + Real.sqrt Γ) * wf Γ u * Nf Γ u y)) = y * (y / Nf Γ u y) / ((1 + Real.sqrt Γ) * wf Γ u) := by
    field_simp
  linarith


/-! ## The derivative identity (2.1) as an algebraic identity

Scaled model with `X = 1 − Z` (four-dimensional field), host inflow `Λ` (`Λ = 1` in the draft),
equilibrium `(S*, I*, R*, Z*)`, written `Ss, Is, Rs, Zs`, `Xs = 1 − Zs`. The equilibrium relations are
`Λ = Ss + a Is − ρ2 Rs`, `Rs = ρ1 Is/(1+ρ2)`, `B Zs Ss = a Is`, `bh Xs Is = Zs`, with `a = 1 + d + ρ1`.
`V = ℓ(i) + ℓ(s)/ζ + (a Xs/(m Zs))[Xs ℓ(x) + Zs ℓ(v)] + θ a [A(u)/U + ζ/(1+ρ2) B(u, Y)]`, and
`α, Bu, b` stand for `A'(u), ∂_u B, ∂_Y B` at the point (any numbers: the identity is linear in them).
The partial derivatives `VS, VI, VR, VZ` of `V` are written out by the chain rule
(`∂u/∂S = 1/Ss`, `∂u/∂I = ζ/Is`, `∂u/∂R = ζχ/Rs`, `∂Y/∂R = 1/Rs`, `ℓ'(x) = 1 − 1/x`). -/

/-- `u' = −u − U Y` along the model. -/
theorem u_dot (d ρ1 ρ2 Is Zs Ss S I R Z : ℝ)
    (_hd : 0 ≤ d) (h1 : 0 < ρ1) (h2 : 0 ≤ ρ2) (hIs : 0 < Is) (hZs : 0 < Zs) (hSs : 0 < Ss) :
    let a := 1 + d + ρ1
    let Rs := ρ1 * Is / (1 + ρ2)
    let Λ := Ss + a * Is - ρ2 * Rs
    let B := a * Is / (Zs * Ss)
    let ζ := Is / Ss
    let χ := (d + ρ1) / (1 + ρ2)
    let U := d * ρ2 * ζ / (1 + ρ2)
    let Y := R / Rs - 1
    let u := (S / Ss - 1) + ζ * (I / Is - 1 + χ * Y)
    (Λ - B * Z * S - S + ρ2 * R) / Ss + ζ / Is * (B * Z * S - a * I) + ζ * χ / Rs * (ρ1 * I - (1 + ρ2) * R)
      = -u - U * Y := by
  intro a Rs Λ B ζ χ U Y u
  have h1' : ρ1 ≠ 0 := h1.ne'
  have h2' : (1 + ρ2) ≠ 0 := by linarith
  simp only [a, Rs, Λ, B, ζ, χ, U, Y, u]
  field_simp
  ring

/-- `Y' = (1 + ρ2)(i − r)` and `ζ (i − r) = e − Γ Y`. -/
theorem Y_dot (d ρ1 ρ2 Is Ss S I R : ℝ) (h1 : 0 < ρ1) (h2 : 0 ≤ ρ2) (hIs : 0 < Is) (hSs : 0 < Ss) :
    let Rs := ρ1 * Is / (1 + ρ2)
    let ζ := Is / Ss
    let χ := (d + ρ1) / (1 + ρ2)
    let Γ := (1 + χ) * ζ
    let Y := R / Rs - 1
    let u := (S / Ss - 1) + ζ * (I / Is - 1 + χ * Y)
    let e := u - (S / Ss - 1)
    (ρ1 * I - (1 + ρ2) * R) / Rs = (1 + ρ2) * (I / Is - R / Rs) ∧
      ζ * (I / Is - R / Rs) = e - Γ * Y := by
  intro Rs ζ χ Γ Y u e
  have h1' : ρ1 ≠ 0 := h1.ne'
  have h2' : (1 + ρ2) ≠ 0 := by linarith
  constructor
  · simp only [Rs]; field_simp
  · simp only [Rs, ζ, χ, Γ, Y, u, e]; field_simp; ring

/-- The logarithmic part: `ℓ(i) + ℓ(s)/ζ + pair` has derivative
`−a[1/s + vs/i + i/v − 3 + ω(s−1)²/s + (Zs/Xs)(v−1)²/x] + θ a Y (1 − 1/s)`. -/
theorem log_part (d ρ1 ρ2 m Is Zs Ss S I R Z : ℝ)
    (hd : 0 ≤ d) (h1 : 0 < ρ1) (h2 : 0 ≤ ρ2) (hm : 0 < m) (hIs : 0 < Is) (hZs : 0 < Zs)
    (hZs1 : Zs < 1) (hSs : 0 < Ss) (hS : 0 < S) (hI : 0 < I) (hZ : 0 < Z) (hZ1 : Z < 1) :
    let a := 1 + d + ρ1
    let Rs := ρ1 * Is / (1 + ρ2)
    let Xs := 1 - Zs
    let Λ := Ss + a * Is - ρ2 * Rs
    let B := a * Is / (Zs * Ss)
    let bh := Zs / (Xs * Is)
    let ζ := Is / Ss
    let θ := ρ1 * ρ2 / ((1 + ρ2) * a)
    let ω := 1 / (a * ζ)
    let s := S / Ss
    let i := I / Is
    let v := Z / Zs
    let x := (1 - Z) / Xs
    let Y := R / Rs - 1
    (1 - 1 / s) / (ζ * Ss) * (Λ - B * Z * S - S + ρ2 * R) + (1 - 1 / i) / Is * (B * Z * S - a * I)
        + (a * Xs / (m * Zs)) * (Xs / (1 - Z) - Zs / Z) * (m * (bh * (1 - Z) * I - Z))
      = -a * (1 / s + v * s / i + i / v - 3 + ω * (s - 1) ^ 2 / s + (Zs / Xs) * (v - 1) ^ 2 / x)
        + θ * a * Y * (1 - 1 / s) := by
  intro a Rs Xs Λ B bh ζ θ ω s i v x Y
  have h1' : ρ1 ≠ 0 := h1.ne'
  have h2' : (1 + ρ2) ≠ 0 := by linarith
  have ha : a ≠ 0 := by simp only [a]; linarith
  have hXs : Xs ≠ 0 := by simp only [Xs]; linarith
  have hX : (1 - Z) ≠ 0 := by linarith
  simp only [a, Rs, Xs, Λ, B, bh, ζ, θ, ω, s, i, v, x, Y] at *
  field_simp
  ring

/-- The host part: `θ a [A(u)/U + ζ/(1+ρ2) B(u,Y)]` has derivative
`θ a [−(α + η Bu)(Y + u/U) + b (e − Γ Y)]`, for any values `α = A'`, `Bu = ∂_u B`, `b = ∂_Y B`. -/
theorem host_part (θ a α Bu b U ζ ρ2 Γ u Y e i r du dY : ℝ) (hU : U ≠ 0) (h2 : (1 + ρ2) ≠ 0)
    (hdu : du = -u - U * Y) (hdY : dY = (1 + ρ2) * (i - r)) (hie : ζ * (i - r) = e - Γ * Y) :
    θ * a * (α * du / U + ζ / (1 + ρ2) * (Bu * du + b * dY))
      = θ * a * (-(α + U * ζ / (1 + ρ2) * Bu) * (Y + u / U) + b * (e - Γ * Y)) := by
  rw [hdu, hdY, ← hie]
  field_simp
  ring

/-- **Derivative identity (2.1)** along the four-dimensional field, for any values `α, Bu, b` of
`A'(u), ∂_u B, ∂_Y B`; hence in each of the five pieces with the `B_u, b` of that piece. -/
theorem deriv_identity (d ρ1 ρ2 m Is Zs Ss S I R Z α Bu b : ℝ)
    (hd : 0 < d) (h1 : 0 < ρ1) (h2 : 0 < ρ2) (hm : 0 < m) (hIs : 0 < Is) (hZs : 0 < Zs)
    (hZs1 : Zs < 1) (hSs : 0 < Ss) (hS : 0 < S) (hI : 0 < I) (hZ : 0 < Z) (hZ1 : Z < 1) :
    let a := 1 + d + ρ1
    let Rs := ρ1 * Is / (1 + ρ2)
    let Xs := 1 - Zs
    let Λ := Ss + a * Is - ρ2 * Rs
    let B := a * Is / (Zs * Ss)
    let bh := Zs / (Xs * Is)
    let ζ := Is / Ss
    let χ := (d + ρ1) / (1 + ρ2)
    let Γ := (1 + χ) * ζ
    let U := d * ρ2 * ζ / (1 + ρ2)
    let θ := ρ1 * ρ2 / ((1 + ρ2) * a)
    let η := U * ζ / (1 + ρ2)
    let ω := 1 / (a * ζ)
    let s := S / Ss
    let i := I / Is
    let v := Z / Zs
    let x := (1 - Z) / Xs
    let Y := R / Rs - 1
    let u := (s - 1) + ζ * (i - 1 + χ * Y)
    let e := u - (s - 1)
    let FS := Λ - B * Z * S - S + ρ2 * R
    let FI := B * Z * S - a * I
    let FR := ρ1 * I - (1 + ρ2) * R
    let FZ := m * (bh * (1 - Z) * I - Z)
    let Hu := α / U + ζ / (1 + ρ2) * Bu
    let VS := (1 - 1 / s) / (ζ * Ss) + θ * a * Hu / Ss
    let VI := (1 - 1 / i) / Is + θ * a * Hu * ζ / Is
    let VR := θ * a * (Hu * ζ * χ + ζ / (1 + ρ2) * b) / Rs
    let VZ := (a * Xs / (m * Zs)) * (Xs / (1 - Z) - Zs / Z)
    VS * FS + VI * FI + VR * FR + VZ * FZ
      = -a * (1 / s + v * s / i + i / v - 3 + ω * (s - 1) ^ 2 / s + (Zs / Xs) * (v - 1) ^ 2 / x)
        + θ * a * (Y * (1 - 1 / s) - (α + η * Bu) * (Y + u / U) + b * (e - Γ * Y)) := by
  intro a Rs Xs Λ B bh ζ χ Γ U θ η ω s i v x Y u e FS FI FR FZ Hu VS VI VR VZ
  have hlog := log_part d ρ1 ρ2 m Is Zs Ss S I R Z hd.le h1 h2.le hm hIs hZs hZs1 hSs hS hI hZ hZ1
  have hu := u_dot d ρ1 ρ2 Is Zs Ss S I R Z hd.le h1 h2.le hIs hZs hSs
  obtain ⟨hY1, hY2⟩ := Y_dot d ρ1 ρ2 Is Ss S I R h1 h2.le hIs hSs
  have hU : U ≠ 0 := by simp only [U, ζ]; have : (1 + ρ2) ≠ 0 := by linarith
                        positivity
  have h2' : (1 + ρ2) ≠ 0 := by linarith
  have hRs : Rs ≠ 0 := by simp only [Rs]; positivity
  have hhost := host_part θ a α Bu b U ζ ρ2 Γ u Y e i (R / Rs)
    (FS / Ss + ζ / Is * FI + ζ * χ / Rs * FR) (FR / Rs) hU h2' hu hY1 hY2
  -- split the left side into the log part and the host part
  have split : VS * FS + VI * FI + VR * FR + VZ * FZ
      = ((1 - 1 / s) / (ζ * Ss) * FS + (1 - 1 / i) / Is * FI + VZ * FZ)
        + θ * a * (α * (FS / Ss + ζ / Is * FI + ζ * χ / Rs * FR) / U
          + ζ / (1 + ρ2) * (Bu * (FS / Ss + ζ / Is * FI + ζ * χ / Rs * FR) + b * (FR / Rs))) := by
    simp only [VS, VI, VR, Hu]; field_simp; ring
  rw [split, hlog, hhost]
  have hY : Y = R / Rs - 1 := rfl
  simp only [η]
  ring


/-! ## The values `α, B_u, b` of each piece are the derivatives of the explicit `A`, `B`

`L > 0`, `M > 0`; `A₊(u) = L² (u/L − log(1 + u/L))` (u ≥ 0),
`A₋(u) = (4M²/3)(r³ − 1 − (3/2) u/M)`, `r = √(1 + u/M)` (u < 0); pieces I, II, III as in the draft;
piece IV: `B(u, Y) = ∫₀^{−Y} t/N(u,t) dt`, and `∂_Y B = Y/N(u, −Y) = −y/N(u, y)` by the fundamental
theorem of calculus. (The formula `∂_u B = −J` of piece IV — differentiation under the integral
sign — is not formalised; only the bounds for `J` are: `Jint_nonneg`, `Jint_le`.) -/

theorem hasDerivAt_Apos (L u : ℝ) (hL : 0 < L) (hw : 0 < 1 + u / L) :
    HasDerivAt (fun u => L ^ 2 * (u / L - Real.log (1 + u / L))) (u / (1 + u / L)) u := by
  have h1 : HasDerivAt (fun x => 1 + x / L) (1 / L) u := ((hasDerivAt_id' u).div_const L).const_add 1
  have h2 := ((hasDerivAt_id' u).div_const L).sub (h1.log hw.ne')
  have hL0 : L ≠ 0 := hL.ne'
  have huL : u + L ≠ 0 := by
    have : 0 < (u + L) / L := by rw [add_div, div_self hL0]; linarith
    exact (div_pos_iff_of_pos_right hL |>.mp this).ne'
  have hLu : L + u ≠ 0 := by rwa [add_comm]
  exact (h2.const_mul (L ^ 2)).congr_deriv (by field_simp; ring)

theorem hasDerivAt_Aneg (M u : ℝ) (hM : 0 < M) (hr : 0 < 1 + u / M) :
    HasDerivAt (fun u => 4 * M ^ 2 / 3 * (Real.sqrt (1 + u / M) ^ 3 - 1 - 3 / 2 * (u / M)))
      (-2 * M * (1 - Real.sqrt (1 + u / M))) u := by
  have h1 : HasDerivAt (fun x => 1 + x / M) (1 / M) u := ((hasDerivAt_id' u).div_const M).const_add 1
  have h2 := h1.sqrt hr.ne'
  have h3 := ((hasDerivAt_pow 3 (Real.sqrt (1 + u / M))).comp u h2)
  have h4 := ((h3.sub_const 1).sub (((hasDerivAt_id' u).div_const M).const_mul (3 / 2))).const_mul (4 * M ^ 2 / 3)
  have hs : 0 < Real.sqrt (1 + u / M) := Real.sqrt_pos.mpr hr
  have hM0 : M ≠ 0 := hM.ne'
  exact h4.congr_deriv (by push_cast; field_simp; ring)

/-- Piece I: `B = (1 − u/M) Y²/2`. -/
theorem pieceI_derivs (M u Y : ℝ) (hM : 0 < M) :
    HasDerivAt (fun u => (1 - u / M) * Y ^ 2 / 2) (-Y ^ 2 / (2 * M)) u ∧
      HasDerivAt (fun Y => (1 - u / M) * Y ^ 2 / 2) ((1 - u / M) * Y) Y := by
  have hM0 : M ≠ 0 := hM.ne'
  constructor
  · exact ((((hasDerivAt_id' u).div_const M).const_sub 1).mul_const (Y ^ 2)).div_const 2
      |>.congr_deriv (by field_simp)
  · exact (((hasDerivAt_pow 2 Y).const_mul (1 - u / M)).div_const 2).congr_deriv (by push_cast; ring)

/-- Piece III: `B = Y²/(2 w²)`, `w = 1 + u/L`. -/
theorem pieceIII_derivs (L u Y : ℝ) (hL : 0 < L) (hw : 0 < 1 + u / L) :
    HasDerivAt (fun u => Y ^ 2 / (2 * (1 + u / L) ^ 2)) (-Y ^ 2 / (L * (1 + u / L) ^ 3)) u ∧
      HasDerivAt (fun Y => Y ^ 2 / (2 * (1 + u / L) ^ 2)) (Y / (1 + u / L) ^ 2) Y := by
  have hL0 : L ≠ 0 := hL.ne'
  have hw0 : 1 + u / L ≠ 0 := hw.ne'
  constructor
  · have h1 : HasDerivAt (fun x => 1 + x / L) (1 / L) u := ((hasDerivAt_id' u).div_const L).const_add 1
    have h2 : HasDerivAt (fun x => 2 * (1 + x / L) ^ 2) (2 * ((2 : ℕ) * (1 + u / L) ^ (2 - 1) * (1 / L))) u :=
      (h1.pow 2).const_mul 2
    have h3 := (hasDerivAt_const u (Y ^ 2)).div h2 (mul_ne_zero two_ne_zero (pow_ne_zero 2 hw0))
    exact h3.congr_deriv (by push_cast; field_simp; ring)
  · exact ((hasDerivAt_pow 2 Y).div_const (2 * (1 + u / L) ^ 2)).congr_deriv (by push_cast; field_simp)

/-- Piece II: `B = Y²/2 − (T²/2)(1 − 1/w²)`, `T = c (1 + u)` with `c = 2Σ/(Γ(Σ−1))`. -/
theorem pieceII_derivs (L c u Y : ℝ) (hL : 0 < L) (hw : 0 < 1 + u / L) (hu : 0 < 1 + u) :
    HasDerivAt (fun u => Y ^ 2 / 2 - (c * (1 + u)) ^ 2 / 2 * (1 - 1 / (1 + u / L) ^ 2))
      (-(c * (1 + u)) * ((c * (1 + u)) / (1 + u)) * (1 - 1 / (1 + u / L) ^ 2)
        - (c * (1 + u)) ^ 2 / (L * (1 + u / L) ^ 3)) u ∧
      HasDerivAt (fun Y => Y ^ 2 / 2 - (c * (1 + u)) ^ 2 / 2 * (1 - 1 / (1 + u / L) ^ 2)) Y Y := by
  have hL0 : L ≠ 0 := hL.ne'
  have hw0 : 1 + u / L ≠ 0 := hw.ne'
  have hu0 : 1 + u ≠ 0 := hu.ne'
  constructor
  · have h1 : HasDerivAt (fun x => 1 + x / L) (1 / L) u := ((hasDerivAt_id' u).div_const L).const_add 1
    have hT : HasDerivAt (fun x => c * (1 + x)) (c * 1) u := ((hasDerivAt_id' u).const_add 1).const_mul c
    have hT2 : HasDerivAt (fun x => (c * (1 + x)) ^ 2 / 2) ((2 : ℕ) * (c * (1 + u)) ^ (2 - 1) * (c * 1) / 2) u :=
      (hT.pow 2).div_const 2
    have hW : HasDerivAt (fun x => (1 + x / L) ^ 2) ((2 : ℕ) * (1 + u / L) ^ (2 - 1) * (1 / L)) u :=
      h1.pow 2
    have hW2 := ((hasDerivAt_const u (1 : ℝ)).div hW (pow_ne_zero 2 hw0))
    have h3 := hT2.mul ((hasDerivAt_const u (1 : ℝ)).sub hW2)
    have h4 := (hasDerivAt_const u (Y ^ 2 / 2)).sub h3
    exact h4.congr_deriv (by simp only [Pi.sub_apply, Pi.div_apply]; push_cast; field_simp; ring)
  · exact (((hasDerivAt_pow 2 Y).div_const 2).sub_const ((c * (1 + u)) ^ 2 / 2 * (1 - 1 / (1 + u / L) ^ 2))).congr_deriv
      (by push_cast; ring)

/-- Piece IV: `∂_Y ∫₀^{−Y} t/N(u,t) dt = Y/N(u, −Y)` (= `b` of the draft) for `−1 < Y < 0`. -/
theorem pieceIV_dY (Γ u Y : ℝ) (hΓ : 0 < Γ) (hY0 : -1 < Y) (hY1 : Y < 0) :
    HasDerivAt (fun Y => ∫ t in (0:ℝ)..(-Y), t / Nf Γ u t) (Y / Nf Γ u (-Y)) Y := by
  have hNcont : Continuous (fun t => Nf Γ u t) := by
    unfold Nf; split_ifs <;> fun_prop
  have hpos : ∀ t, 0 ≤ t → t ≤ 1 → 0 < Nf Γ u t := by
    intro t ht0 ht1
    rcases le_or_gt 0 u with h | h
    · exact Nf_pos_of_nonneg Γ u t hΓ h ht0 ht1
    · exact Nf_pos_of_neg Γ u t hΓ h ht0 ht1
  set f : ℝ → ℝ := fun t => t / Nf Γ u t with hf
  have hopen : IsOpen {t : ℝ | Nf Γ u t ≠ 0} := isOpen_ne_fun hNcont continuous_const
  have hcont : ContinuousOn f {t : ℝ | Nf Γ u t ≠ 0} :=
    continuousOn_id.div hNcont.continuousOn (fun t ht => ht)
  have hy : (-Y) ∈ {t : ℝ | Nf Γ u t ≠ 0} := (hpos (-Y) (by linarith) (by linarith)).ne'
  have hint : IntervalIntegrable f MeasureTheory.volume 0 (-Y) := by
    apply ContinuousOn.intervalIntegrable
    apply hcont.mono
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact (hpos t ht.1 (by linarith [ht.2])).ne'
  have hF : HasDerivAt (fun z => ∫ t in (0:ℝ)..z, f t) (f (-Y)) (-Y) :=
    intervalIntegral.integral_hasDerivAt_right hint
      (hcont.stronglyMeasurableAtFilter hopen (-Y) hy) (hcont.continuousAt (hopen.mem_nhds hy))
  have hneg : HasDerivAt (fun x : ℝ => -x) (-1) Y := (hasDerivAt_id' Y).neg
  exact (hF.comp Y hneg).congr_deriv (by simp only [hf]; ring)

/-! ## Positivity on each CLOSED piece

`key_inequality` assigns one piece to every point (the boundary points `u = 0`, `Y = T` go to the
`u ≥ 0` side and to piece III). The proof of global stability needs more: on a common boundary of
two pieces the derivative of `V(y(t))` may be given by either formula, so `F > 0` is needed for the
formula of EVERY closed piece that contains the point. The five theorems below give this. -/

/-- `α(u)` on the closed half-line `u ≤ 0`, and on `u ≥ 0`. They agree at `u = 0`. -/
noncomputable def alphaneg (Γ u : ℝ) : ℝ := -2 * (1 + Γ) * (1 - rf Γ u)
noncomputable def alphapos (Γ u : ℝ) : ℝ := u / wf Γ u
/-- `N(u, t)` with the formula of `u ≤ 0`, and of `u ≥ 0` (equal at `u = 0`). -/
noncomputable def Nneg (Γ u t : ℝ) : ℝ := 1 - t + rf Γ u * t / 3 + Γ / (1 + Real.sqrt Γ) * t
noncomputable def Npos (Γ u t : ℝ) : ℝ := wf Γ u * (1 - 2 * t / 3) + Γ / (1 + Real.sqrt Γ) * t

/-- The function `F` with the formulas of piece I (`u ≤ 0`, `Y ≥ 0`). -/
noncomputable def F_I (d ρ1 ρ2 ζ s u Y : ℝ) : ℝ :=
  Fred (thetaf d ρ1 ρ2) (etaf d ρ2 ζ) (Uf d ρ2 ζ) (Gamf d ρ1 ρ2 ζ) (alphaneg (Gamf d ρ1 ρ2 ζ) u)
    (-Y ^ 2 / (2 * (1 + Gamf d ρ1 ρ2 ζ))) ((1 - u / (1 + Gamf d ρ1 ρ2 ζ)) * Y) s u Y
/-- Piece III (`u ≥ 0`, `0 ≤ Y ≤ T`). -/
noncomputable def F_III (d ρ1 ρ2 ζ s u Y : ℝ) : ℝ :=
  Fred (thetaf d ρ1 ρ2) (etaf d ρ2 ζ) (Uf d ρ2 ζ) (Gamf d ρ1 ρ2 ζ) (alphapos (Gamf d ρ1 ρ2 ζ) u)
    (-Y ^ 2 / ((1 + Real.sqrt (Gamf d ρ1 ρ2 ζ)) * wf (Gamf d ρ1 ρ2 ζ) u ^ 3))
    (Y / wf (Gamf d ρ1 ρ2 ζ) u ^ 2) s u Y
/-- Piece II (`u ≥ 0`, `Y ≥ T`). -/
noncomputable def F_II (d ρ1 ρ2 ζ s u Y : ℝ) : ℝ :=
  Fred (thetaf d ρ1 ρ2) (etaf d ρ2 ζ) (Uf d ρ2 ζ) (Gamf d ρ1 ρ2 ζ) (alphapos (Gamf d ρ1 ρ2 ζ) u)
    (-(Tf (Gamf d ρ1 ρ2 ζ) (Sigf d ρ1 ρ2) u) * (Tf (Gamf d ρ1 ρ2 ζ) (Sigf d ρ1 ρ2) u / (1 + u))
        * (1 - 1 / wf (Gamf d ρ1 ρ2 ζ) u ^ 2)
      - Tf (Gamf d ρ1 ρ2 ζ) (Sigf d ρ1 ρ2) u ^ 2
        / ((1 + Real.sqrt (Gamf d ρ1 ρ2 ζ)) * wf (Gamf d ρ1 ρ2 ζ) u ^ 3))
    Y s u Y
/-- Piece IVa (`u ≤ 0`, `Y ≤ 0`), with `B_u = −J`. -/
noncomputable def F_IVa (d ρ1 ρ2 ζ s u Y J : ℝ) : ℝ :=
  Fred (thetaf d ρ1 ρ2) (etaf d ρ2 ζ) (Uf d ρ2 ζ) (Gamf d ρ1 ρ2 ζ) (alphaneg (Gamf d ρ1 ρ2 ζ) u)
    (-J) (Y / Nneg (Gamf d ρ1 ρ2 ζ) u (-Y)) s u Y
/-- Piece IVb (`u ≥ 0`, `Y ≤ 0`), with `B_u = −J`. -/
noncomputable def F_IVb (d ρ1 ρ2 ζ s u Y J : ℝ) : ℝ :=
  Fred (thetaf d ρ1 ρ2) (etaf d ρ2 ζ) (Uf d ρ2 ζ) (Gamf d ρ1 ρ2 ζ) (alphapos (Gamf d ρ1 ρ2 ζ) u)
    (-J) (Y / Npos (Gamf d ρ1 ρ2 ζ) u (-Y)) s u Y

/-- The parameter facts used by all pieces. -/
lemma param_setup (d ρ1 ρ2 ζ : ℝ) (hd : 0 < d) (h1 : 0 < ρ1) (h2 : 0 < ρ2) (hζ : 0 < ζ) :
    0 < Gamf d ρ1 ρ2 ζ ∧ 0 ≤ gamf d ρ1 ρ2 ζ ∧ ζ + gamf d ρ1 ρ2 ζ = Gamf d ρ1 ρ2 ζ ∧
    0 < thetaf d ρ1 ρ2 ∧ thetaf d ρ1 ρ2 ≤ 1 ∧ 1 < Sigf d ρ1 ρ2 ∧ 0 < d * ρ2 ∧
    4 * (d * ρ2) ≤ (Sigf d ρ1 ρ2 - 1) ^ 2 ∧ 0 < Uf d ρ2 ζ ∧ 0 ≤ etaf d ρ2 ζ ∧
    etaf d ρ2 ζ ≤ ζ * gamf d ρ1 ρ2 ζ ∧
    Uf d ρ2 ζ = Gamf d ρ1 ρ2 ζ * (d * ρ2) / Sigf d ρ1 ρ2 ∧
    etaf d ρ2 ζ = Gamf d ρ1 ρ2 ζ ^ 2 * (d * ρ2) / Sigf d ρ1 ρ2 ^ 2 := by
  have hρ2 : (0:ℝ) < 1 + ρ2 := by linarith
  have hchi : 0 < chif d ρ1 ρ2 := by unfold chif; positivity
  have hΓSig : Gamf d ρ1 ρ2 ζ = ζ * Sigf d ρ1 ρ2 / (1 + ρ2) := by
    unfold Gamf chif Sigf; field_simp; ring
  have hSig : 1 < Sigf d ρ1 ρ2 := by unfold Sigf; linarith
  have hSig0 : Sigf d ρ1 ρ2 ≠ 0 := by linarith
  refine ⟨by unfold Gamf; positivity, by unfold gamf; positivity, by unfold gamf Gamf; ring,
    by unfold thetaf; positivity, ?_, hSig, mul_pos hd h2, ?_, by unfold Uf; positivity,
    by unfold etaf Uf; positivity, ?_, ?_, ?_⟩
  · unfold thetaf; rw [div_le_one (by positivity)]; nlinarith [mul_pos hd h2, mul_pos h1 h2]
  · unfold Sigf; nlinarith [sq_nonneg (d - ρ2), mul_pos h1 hd, mul_pos h1 h2, mul_pos h1 h1]
  · unfold etaf Uf gamf chif
    rw [div_le_iff₀ hρ2]
    have e : ζ * ((d + ρ1) / (1 + ρ2) * ζ) * (1 + ρ2) = ζ ^ 2 * (d + ρ1) := by field_simp
    rw [e]
    have e2 : d * ρ2 * ζ / (1 + ρ2) * ζ = ζ ^ 2 * (d * ρ2 / (1 + ρ2)) := by ring
    rw [e2]
    have : d * ρ2 / (1 + ρ2) ≤ d + ρ1 := by
      rw [div_le_iff₀ hρ2]; nlinarith [mul_pos h1 h2]
    nlinarith [sq_nonneg ζ]
  · rw [hΓSig]; unfold Uf; field_simp
  · rw [hΓSig]; unfold etaf Uf; field_simp

/-- `r = √(1 + u/M)` for `−M < u ≤ 0`. -/
lemma rf_facts (Γ u : ℝ) (hΓ : 0 < Γ) (hu : -(1 + Γ) < u) (hu0 : u ≤ 0) :
    0 < rf Γ u ∧ rf Γ u ≤ 1 ∧ rf Γ u ^ 2 = 1 + u / (1 + Γ) ∧ u = (1 + Γ) * (rf Γ u ^ 2 - 1) ∧
    (u < 0 → rf Γ u < 1) := by
  have hM : 0 < 1 + Γ := by linarith
  have hpos : 0 < 1 + u / (1 + Γ) := by
    rw [add_div' _ _ _ hM.ne']; apply div_pos _ hM; linarith
  have hsq : rf Γ u ^ 2 = 1 + u / (1 + Γ) := by unfold rf; exact Real.sq_sqrt hpos.le
  have hle : u / (1 + Γ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu0 hM.le
  have h0 : 0 < rf Γ u := by unfold rf; exact Real.sqrt_pos.mpr hpos
  refine ⟨h0, by nlinarith, hsq, by rw [hsq]; field_simp; ring, fun hneg => ?_⟩
  have : u / (1 + Γ) < 0 := div_neg_of_neg_of_pos hneg hM
  nlinarith

/-- At `Y = 0`: `F = C(s)/θ + (α + η B_u) u/U`. -/
lemma Fred_Y0 (θ η U Γ α Bu b s u : ℝ) (hθ : 0 < θ) (hU : 0 < U) (hs : 0 < s) (hb : b = 0)
    (h1 : 0 ≤ (α + η * Bu) * u) (h2 : u ≠ 0 → 0 < (α + η * Bu) * u) (hne : ¬(s = 1 ∧ u = 0)) :
    0 < Fred θ η U Γ α Bu b s u 0 := by
  have e : Fred θ η U Γ α Bu b s u 0 = Cfun s / θ + (α + η * Bu) * u / U := by
    unfold Fred; rw [hb]; field_simp; ring
  rw [e]
  have hC := Cfun_nonneg s hs
  by_cases hs1 : s = 1
  · have hu0 : u ≠ 0 := fun h => hne ⟨hs1, h⟩
    have : 0 < (α + η * Bu) * u / U := div_pos (h2 hu0) hU
    have : 0 ≤ Cfun s / θ := div_nonneg hC hθ.le
    linarith
  · have : 0 < Cfun s / θ := div_pos (Cfun_pos s hs hs1) hθ
    have : 0 ≤ (α + η * Bu) * u / U := div_nonneg h1 hU.le
    linarith

theorem F_I_pos (d ρ1 ρ2 ζ : ℝ) (hd : 0 < d) (h1 : 0 < ρ1) (h2 : 0 < ρ2) (hζ : 0 < ζ)
    (s u Y : ℝ) (hs : 0 < s) (hu : -(1 + Gamf d ρ1 ρ2 ζ) < u) (hu0 : u ≤ 0) (hY : 0 ≤ Y)
    (hcon : s ≤ 1 + u + ζ - gamf d ρ1 ρ2 ζ * Y) (hne : ¬(s = 1 ∧ u = 0 ∧ Y = 0)) :
    0 < F_I d ρ1 ρ2 ζ s u Y := by
  obtain ⟨hΓ, hγ0, hζγ, hθ0, hθ1, hSig, hP, hP4, hUpos, hηpos, hηζγ, hUdef, hηdef⟩ :=
    param_setup d ρ1 ρ2 ζ hd h1 h2 hζ
  obtain ⟨hr0, hr1, hr2, hu', hrlt⟩ := rf_facts _ u hΓ hu hu0
  unfold F_I alphaneg
  rcases eq_or_lt_of_le hY with hY0 | hYpos
  · subst hY0
    apply Fred_Y0 _ _ _ _ _ _ _ s u hθ0 hUpos hs (by simp)
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
        mul_zero, add_zero]
      have hα : -2 * (1 + Gamf d ρ1 ρ2 ζ) * (1 - rf (Gamf d ρ1 ρ2 ζ) u) ≤ 0 := by
        have : 0 ≤ 1 - rf (Gamf d ρ1 ρ2 ζ) u := by linarith
        have : 0 < 1 + Gamf d ρ1 ρ2 ζ := by linarith
        nlinarith
      nlinarith
    · intro hune
      have hneg : u < 0 := lt_of_le_of_ne hu0 hune
      have := hrlt hneg
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
        mul_zero, add_zero]
      have : 0 < 2 * (1 + Gamf d ρ1 ρ2 ζ) * (1 - rf (Gamf d ρ1 ρ2 ζ) u) := by
        have : 0 < 1 - rf (Gamf d ρ1 ρ2 ζ) u := by linarith
        positivity
      nlinarith
    · rintro ⟨a, b⟩; exact hne ⟨a, b, rfl⟩
  · obtain ⟨g, hgdef⟩ : ∃ g, g = Real.sqrt (Gamf d ρ1 ρ2 ζ) := ⟨_, rfl⟩
    have hg2 : g ^ 2 = Gamf d ρ1 ρ2 ζ := by rw [hgdef]; exact Real.sq_sqrt hΓ.le
    have hg : 0 < g := by rw [hgdef]; exact Real.sqrt_pos.mpr hΓ
    set r := rf (Gamf d ρ1 ρ2 ζ) u with hr
    have hb : (1 - u / (1 + Gamf d ρ1 ρ2 ζ)) * Y = (2 - r ^ 2) * Y := by rw [hr2]; ring
    rw [hb, ← hg2]
    have hu'' : u = (1 + g ^ 2) * (r ^ 2 - 1) := by rw [hg2]; exact hu'
    have hcon' : s ≤ 1 + (1 + g ^ 2) * (r ^ 2 - 1) + ζ - gamf d ρ1 ρ2 ζ * Y := by
      rw [← hu'']; exact hcon
    have := pieceI g ζ (gamf d ρ1 ρ2 ζ) (thetaf d ρ1 ρ2) (etaf d ρ2 ζ) (Uf d ρ2 ζ) r s Y hg hζ hγ0
      (by rw [hg2]; exact hζγ) hθ0 hηpos hηζγ hUpos hr0 hr1 hs hYpos hcon'
    rw [← hu''] at this
    exact this

theorem F_III_pos (d ρ1 ρ2 ζ : ℝ) (hd : 0 < d) (h1 : 0 < ρ1) (h2 : 0 < ρ2) (hζ : 0 < ζ)
    (s u Y : ℝ) (hs : 0 < s) (hu0 : 0 ≤ u) (hY : 0 ≤ Y)
    (hYT : Y ≤ Tf (Gamf d ρ1 ρ2 ζ) (Sigf d ρ1 ρ2) u) (hne : ¬(s = 1 ∧ u = 0 ∧ Y = 0)) :
    0 < F_III d ρ1 ρ2 ζ s u Y := by
  obtain ⟨hΓ, hγ0, hζγ, hθ0, hθ1, hSig, hP, hP4, hUpos, hηpos, hηζγ, hUdef, hηdef⟩ :=
    param_setup d ρ1 ρ2 ζ hd h1 h2 hζ
  have hw1 : 1 ≤ wf (Gamf d ρ1 ρ2 ζ) u := by
    unfold wf; have : 0 ≤ u / (1 + Real.sqrt (Gamf d ρ1 ρ2 ζ)) := by positivity
    linarith
  unfold F_III alphapos
  rcases eq_or_lt_of_le hY with hY0 | hYpos
  · subst hY0
    apply Fred_Y0 _ _ _ _ _ _ _ s u hθ0 hUpos hs (by simp)
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
        mul_zero, add_zero]
      have : 0 ≤ u / wf (Gamf d ρ1 ρ2 ζ) u := div_nonneg hu0 (by linarith)
      positivity
    · intro hune
      have hp : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hune)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
        mul_zero, add_zero]
      have : 0 < u / wf (Gamf d ρ1 ρ2 ζ) u := div_pos hp (by linarith)
      positivity
    · rintro ⟨a, b⟩; exact hne ⟨a, b, rfl⟩
  · obtain ⟨g, hgdef⟩ : ∃ g, g = Real.sqrt (Gamf d ρ1 ρ2 ζ) := ⟨_, rfl⟩
    have hg2 : g ^ 2 = Gamf d ρ1 ρ2 ζ := by rw [hgdef]; exact Real.sq_sqrt hΓ.le
    have hg : 0 < g := by rw [hgdef]; exact Real.sqrt_pos.mpr hΓ
    have hw : wf (Gamf d ρ1 ρ2 ζ) u = 1 + u / (1 + g) := by unfold wf; rw [← hgdef]
    have hT : Tf (Gamf d ρ1 ρ2 ζ) (Sigf d ρ1 ρ2) u = 2 * (1 + u) * Sigf d ρ1 ρ2 / (g ^ 2 * (Sigf d ρ1 ρ2 - 1)) := by
      unfold Tf; rw [hg2]
    have hU' : Uf d ρ2 ζ = g ^ 2 * (d * ρ2) / Sigf d ρ1 ρ2 := by rw [hUdef, hg2]
    have hη' : etaf d ρ2 ζ = g ^ 4 * (d * ρ2) / Sigf d ρ1 ρ2 ^ 2 := by
      rw [hηdef, ← hg2]; ring
    rw [hw, ← hgdef, hU', hη', ← hg2]
    exact pieceIII g (Sigf d ρ1 ρ2) (d * ρ2) (thetaf d ρ1 ρ2) s u Y hg hSig hP hP4 hθ0 hs hu0 hYpos
      (by rw [← hT]; exact hYT)

theorem F_II_pos (d ρ1 ρ2 ζ : ℝ) (hd : 0 < d) (h1 : 0 < ρ1) (h2 : 0 < ρ2) (hζ : 0 < ζ)
    (s u Y : ℝ) (hs : 0 < s) (hu0 : 0 ≤ u)
    (hYT : Tf (Gamf d ρ1 ρ2 ζ) (Sigf d ρ1 ρ2) u ≤ Y) :
    0 < F_II d ρ1 ρ2 ζ s u Y := by
  obtain ⟨hΓ, hγ0, hζγ, hθ0, hθ1, hSig, hP, hP4, hUpos, hηpos, hηζγ, hUdef, hηdef⟩ :=
    param_setup d ρ1 ρ2 ζ hd h1 h2 hζ
  obtain ⟨g, hgdef⟩ : ∃ g, g = Real.sqrt (Gamf d ρ1 ρ2 ζ) := ⟨_, rfl⟩
  have hg2 : g ^ 2 = Gamf d ρ1 ρ2 ζ := by rw [hgdef]; exact Real.sq_sqrt hΓ.le
  have hg : 0 < g := by rw [hgdef]; exact Real.sqrt_pos.mpr hΓ
  have hw : wf (Gamf d ρ1 ρ2 ζ) u = 1 + u / (1 + g) := by unfold wf; rw [← hgdef]
  have hT : Tf (Gamf d ρ1 ρ2 ζ) (Sigf d ρ1 ρ2) u = 2 * (1 + u) * Sigf d ρ1 ρ2 / (g ^ 2 * (Sigf d ρ1 ρ2 - 1)) := by
    unfold Tf; rw [hg2]
  have hU' : Uf d ρ2 ζ = g ^ 2 * (d * ρ2) / Sigf d ρ1 ρ2 := by rw [hUdef, hg2]
  have hη' : etaf d ρ2 ζ = g ^ 4 * (d * ρ2) / Sigf d ρ1 ρ2 ^ 2 := by
    rw [hηdef, ← hg2]; ring
  unfold F_II alphapos
  rw [hT, hw, ← hgdef, hU', hη', ← hg2]
  exact pieceII g (Sigf d ρ1 ρ2) (d * ρ2) (thetaf d ρ1 ρ2) s u Y hg hSig hP hP4 hθ0 hs hu0
    (by rw [← hT]; exact hYT)

theorem F_IVa_pos (d ρ1 ρ2 ζ : ℝ) (hd : 0 < d) (h1 : 0 < ρ1) (h2 : 0 < ρ2) (hζ : 0 < ζ)
    (s u Y J : ℝ) (hs : 0 < s) (hu : -(1 + Gamf d ρ1 ρ2 ζ) < u) (hu0 : u ≤ 0)
    (hY1 : -1 ≤ Y) (hY : Y ≤ 0) (hJ : 0 ≤ J)
    (hcon : s ≤ 1 + u + ζ - gamf d ρ1 ρ2 ζ * Y) (hne : ¬(s = 1 ∧ u = 0 ∧ Y = 0)) :
    0 < F_IVa d ρ1 ρ2 ζ s u Y J := by
  obtain ⟨hΓ, hγ0, hζγ, hθ0, hθ1, hSig, hP, hP4, hUpos, hηpos, hηζγ, hUdef, hηdef⟩ :=
    param_setup d ρ1 ρ2 ζ hd h1 h2 hζ
  obtain ⟨hr0, hr1, hr2, hu', hrlt⟩ := rf_facts _ u hΓ hu hu0
  unfold F_IVa alphaneg
  rcases eq_or_lt_of_le hY with hY0 | hYneg
  · subst hY0
    have hα : -(2 * (1 + Gamf d ρ1 ρ2 ζ) * (1 - rf (Gamf d ρ1 ρ2 ζ) u)) ≤ 0 := by nlinarith
    apply Fred_Y0 _ _ _ _ _ _ _ s u hθ0 hUpos hs (by simp)
    · have : -2 * (1 + Gamf d ρ1 ρ2 ζ) * (1 - rf (Gamf d ρ1 ρ2 ζ) u) + etaf d ρ2 ζ * -J ≤ 0 := by
        nlinarith [mul_nonneg hηpos hJ]
      nlinarith
    · intro hune
      have hneg : u < 0 := lt_of_le_of_ne hu0 hune
      have := hrlt hneg
      have : -2 * (1 + Gamf d ρ1 ρ2 ζ) * (1 - rf (Gamf d ρ1 ρ2 ζ) u) + etaf d ρ2 ζ * -J < 0 := by
        have : 0 < 2 * (1 + Gamf d ρ1 ρ2 ζ) * (1 - rf (Gamf d ρ1 ρ2 ζ) u) := by
          have : 0 < 1 - rf (Gamf d ρ1 ρ2 ζ) u := by linarith
          positivity
        nlinarith [mul_nonneg hηpos hJ]
      nlinarith
    · rintro ⟨a, b⟩; exact hne ⟨a, b, rfl⟩
  · obtain ⟨g, hgdef⟩ : ∃ g, g = Real.sqrt (Gamf d ρ1 ρ2 ζ) := ⟨_, rfl⟩
    have hg2 : g ^ 2 = Gamf d ρ1 ρ2 ζ := by rw [hgdef]; exact Real.sq_sqrt hΓ.le
    have hg : 0 < g := by rw [hgdef]; exact Real.sqrt_pos.mpr hΓ
    set r := rf (Gamf d ρ1 ρ2 ζ) u with hr
    have hy : 0 < -Y := by linarith
    have hy1 : -Y ≤ 1 := by linarith
    have hN : Nneg (Gamf d ρ1 ρ2 ζ) u (-Y) = 1 - (-Y) + r * (-Y) / 3 + g ^ 2 / (1 + g) * (-Y) := by
      unfold Nneg; rw [← hr, ← hgdef, hg2]
    have hb : Y / Nneg (Gamf d ρ1 ρ2 ζ) u (-Y) = -(-Y) / (1 - (-Y) + r * (-Y) / 3 + g ^ 2 / (1 + g) * (-Y)) := by
      rw [hN]; ring
    rw [hN, ← hg2]
    have hu'' : u = (1 + g ^ 2) * (r ^ 2 - 1) := by rw [hg2]; exact hu'
    have hcon' : s ≤ 1 + (1 + g ^ 2) * (r ^ 2 - 1) + ζ + gamf d ρ1 ρ2 ζ * (-Y) := by
      rw [← hu'']; linarith
    have := pieceIVa g ζ (gamf d ρ1 ρ2 ζ) (thetaf d ρ1 ρ2) (etaf d ρ2 ζ) (Uf d ρ2 ζ) r s (-Y) J hg hζ hγ0
      (by rw [hg2]; exact hζγ) hθ0 hθ1 hηpos hUpos hr0 hr1 hs hy hy1 hJ hcon'
    rw [← hu'', neg_neg] at this
    exact this

theorem F_IVb_pos (d ρ1 ρ2 ζ : ℝ) (hd : 0 < d) (h1 : 0 < ρ1) (h2 : 0 < ρ2) (hζ : 0 < ζ)
    (s u Y J : ℝ) (hs : 0 < s) (hu0 : 0 ≤ u) (hY1 : -1 ≤ Y) (hY : Y ≤ 0) (hJ0 : 0 ≤ J)
    (hJ1 : J ≤ (-Y) * ((-Y) / Npos (Gamf d ρ1 ρ2 ζ) u (-Y))
      / ((1 + Real.sqrt (Gamf d ρ1 ρ2 ζ)) * wf (Gamf d ρ1 ρ2 ζ) u))
    (hcon : s ≤ 1 + u + ζ - gamf d ρ1 ρ2 ζ * Y) (hne : ¬(s = 1 ∧ u = 0 ∧ Y = 0)) :
    0 < F_IVb d ρ1 ρ2 ζ s u Y J := by
  obtain ⟨hΓ, hγ0, hζγ, hθ0, hθ1, hSig, hP, hP4, hUpos, hηpos, hηζγ, hUdef, hηdef⟩ :=
    param_setup d ρ1 ρ2 ζ hd h1 h2 hζ
  have hw1 : 1 ≤ wf (Gamf d ρ1 ρ2 ζ) u := by
    unfold wf; have : 0 ≤ u / (1 + Real.sqrt (Gamf d ρ1 ρ2 ζ)) := by positivity
    linarith
  unfold F_IVb alphapos
  rcases eq_or_lt_of_le hY with hY0 | hYneg
  · subst hY0
    have hJz : J = 0 := by
      have : J ≤ 0 := by simpa using hJ1
      linarith
    subst hJz
    apply Fred_Y0 _ _ _ _ _ _ _ s u hθ0 hUpos hs (by simp)
    · simp only [neg_zero, mul_zero, add_zero]
      have : 0 ≤ u / wf (Gamf d ρ1 ρ2 ζ) u := div_nonneg hu0 (by linarith)
      positivity
    · intro hune
      have hp : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hune)
      simp only [neg_zero, mul_zero, add_zero]
      have : 0 < u / wf (Gamf d ρ1 ρ2 ζ) u := div_pos hp (by linarith)
      positivity
    · rintro ⟨a, b⟩; exact hne ⟨a, b, rfl⟩
  · obtain ⟨g, hgdef⟩ : ∃ g, g = Real.sqrt (Gamf d ρ1 ρ2 ζ) := ⟨_, rfl⟩
    have hg2 : g ^ 2 = Gamf d ρ1 ρ2 ζ := by rw [hgdef]; exact Real.sq_sqrt hΓ.le
    have hg : 0 < g := by rw [hgdef]; exact Real.sqrt_pos.mpr hΓ
    have hy : 0 < -Y := by linarith
    have hy1 : -Y ≤ 1 := by linarith
    have hw : wf (Gamf d ρ1 ρ2 ζ) u = 1 + u / (1 + g) := by unfold wf; rw [← hgdef]
    have hN : Npos (Gamf d ρ1 ρ2 ζ) u (-Y) = (1 + u / (1 + g)) * (1 - 2 * (-Y) / 3) + g ^ 2 / (1 + g) * (-Y) := by
      unfold Npos; rw [hw, ← hgdef, hg2]
    have hb : Y / Npos (Gamf d ρ1 ρ2 ζ) u (-Y)
        = -(-Y) / ((1 + u / (1 + g)) * (1 - 2 * (-Y) / 3) + g ^ 2 / (1 + g) * (-Y)) := by
      rw [hN]; ring
    have hU' : Uf d ρ2 ζ = g ^ 2 * (d * ρ2) / Sigf d ρ1 ρ2 := by rw [hUdef, hg2]
    have hη' : etaf d ρ2 ζ = g ^ 4 * (d * ρ2) / Sigf d ρ1 ρ2 ^ 2 := by
      rw [hηdef, ← hg2]; ring
    have hJ1' := hJ1
    rw [hN, hw, ← hgdef] at hJ1'
    rw [hN, hw, hU', hη', ← hg2]
    have hcon' : s ≤ 1 + u + g ^ 2 := by
      rw [hg2, ← hζγ]; nlinarith
    have := pieceIVb g (Sigf d ρ1 ρ2) (d * ρ2) (thetaf d ρ1 ρ2) s u (-Y) J hg hSig.le hP hθ0 hθ1 hs hu0
      hy hy1 hJ0 hJ1' hcon'
    rw [neg_neg] at this
    exact this

/-- For `u ≥ 0` the `N` of `Jint_le` is the `N` of piece IVb. -/
theorem Nf_eq_Npos (Γ u t : ℝ) (hu : 0 ≤ u) : Nf Γ u t = Npos Γ u t := by
  unfold Nf Npos; simp only [hu, ↓reduceIte]

/-- `J ≥ 0` with the formula of piece IVa (`u ≤ 0`, closed, `∂_u N = t/(6 M r)`), also at `u = 0`. -/
theorem Jneg_nonneg (Γ u y : ℝ) (hΓ : 0 < Γ) (hy0 : 0 ≤ y) :
    0 ≤ ∫ t in (0:ℝ)..y, t * (t / (6 * (1 + Γ) * rf Γ u)) / Nneg Γ u t ^ 2 := by
  apply intervalIntegral.integral_nonneg hy0
  intro t ht
  have : 0 ≤ t := ht.1
  have : 0 ≤ rf Γ u := Real.sqrt_nonneg _
  have : 0 ≤ 1 + Γ := by linarith
  positivity

/-! ## The boundary case `d = 0`

Then `U = η = 0` and `u' = −u`. The function used is `ℓ(i) + ℓ(s)/ζ + pair + θ a ζ/(1+ρ2) B(0, Y)`;
its derivative contains `−a θ F0(s, Y)` with `F0 = C(s)/θ − Y(1 − 1/s) + b(0,Y)((s − 1) + Γ Y)`,
where `b(0, Y) = Y` for `Y ≥ 0` and `Y/N(0, −Y)` for `Y < 0`. -/

noncomputable def b0 (Γ Y : ℝ) : ℝ := if 0 ≤ Y then Y else Y / Nneg Γ 0 (-Y)
noncomputable def F0 (ρ1 ρ2 ζ s Y : ℝ) : ℝ :=
  Cfun s / thetaf 0 ρ1 ρ2 - Y * (1 - 1 / s) + b0 (Gamf 0 ρ1 ρ2 ζ) Y * ((s - 1) + Gamf 0 ρ1 ρ2 ζ * Y)

/-- `F0 > 0` for `d = 0`, all `ρ1, ρ2, ζ > 0`, and every state with `s > 0`, `Y ≥ −1`,
`s ≤ 1 + ζ − γ Y` (this is `I ≥ 0` at `u = 0`), unless `(s, Y) = (1, 0)`. -/
theorem F0_pos (ρ1 ρ2 ζ : ℝ) (h1 : 0 < ρ1) (h2 : 0 < ρ2) (hζ : 0 < ζ) (s Y : ℝ) (hs : 0 < s)
    (hY : -1 ≤ Y) (hcon : s ≤ 1 + ζ - gamf 0 ρ1 ρ2 ζ * Y) (hne : ¬(s = 1 ∧ Y = 0)) :
    0 < F0 ρ1 ρ2 ζ s Y := by
  have hρ2 : (0:ℝ) < 1 + ρ2 := by linarith
  have hθ0 : 0 < thetaf 0 ρ1 ρ2 := by unfold thetaf; positivity
  have hθ1 : thetaf 0 ρ1 ρ2 ≤ 1 := by
    unfold thetaf; rw [div_le_one (by positivity)]; nlinarith [mul_pos h1 h2]
  have hΓ : 0 < Gamf 0 ρ1 ρ2 ζ := by unfold Gamf chif; positivity
  have hγ0 : 0 ≤ gamf 0 ρ1 ρ2 ζ := by unfold gamf chif; positivity
  have hζγ : ζ + gamf 0 ρ1 ρ2 ζ = Gamf 0 ρ1 ρ2 ζ := by unfold gamf Gamf; ring
  unfold F0
  rcases le_or_gt 0 Y with hY0 | hYneg
  · -- Y ≥ 0: F0 = C/θ + Y (s−1)²/s + Γ Y²
    have hb : b0 (Gamf 0 ρ1 ρ2 ζ) Y = Y := by unfold b0; simp only [hY0, ↓reduceIte]
    rw [hb]
    have e : Cfun s / thetaf 0 ρ1 ρ2 - Y * (1 - 1 / s) + Y * ((s - 1) + Gamf 0 ρ1 ρ2 ζ * Y)
        = Cfun s / thetaf 0 ρ1 ρ2 + Y * ((s - 1) ^ 2 / s) + Gamf 0 ρ1 ρ2 ζ * Y ^ 2 := by
      field_simp; ring
    rw [e]
    have hC := Cfun_nonneg s hs
    have : 0 ≤ Y * ((s - 1) ^ 2 / s) := by positivity
    rcases eq_or_lt_of_le hY0 with h0 | hpos
    · subst h0
      have hs1 : s ≠ 1 := fun h => hne ⟨h, rfl⟩
      have : 0 < Cfun s / thetaf 0 ρ1 ρ2 := div_pos (Cfun_pos s hs hs1) hθ0
      simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero]
      linarith
    · have : 0 < Gamf 0 ρ1 ρ2 ζ * Y ^ 2 := by positivity
      have : 0 ≤ Cfun s / thetaf 0 ρ1 ρ2 := div_nonneg hC hθ0.le
      linarith
  · -- Y < 0: piece IVa at u = 0 (r = 1), with η = 0
    obtain ⟨g, hgdef⟩ : ∃ g, g = Real.sqrt (Gamf 0 ρ1 ρ2 ζ) := ⟨_, rfl⟩
    have hg2 : g ^ 2 = Gamf 0 ρ1 ρ2 ζ := by rw [hgdef]; exact Real.sq_sqrt hΓ.le
    have hg : 0 < g := by rw [hgdef]; exact Real.sqrt_pos.mpr hΓ
    have hy : 0 < -Y := by linarith
    have hy1 : -Y ≤ 1 := by linarith
    have hr : rf (Gamf 0 ρ1 ρ2 ζ) 0 = 1 := by unfold rf; simp
    have hb : b0 (Gamf 0 ρ1 ρ2 ζ) Y = Y / (1 - (-Y) + 1 * (-Y) / 3 + g ^ 2 / (1 + g) * (-Y)) := by
      unfold b0 Nneg; simp only [not_le.mpr hYneg, ↓reduceIte]; rw [hr, ← hgdef, hg2]
    have hcon' : s ≤ 1 + (1 + g ^ 2) * (1 ^ 2 - 1) + ζ + gamf 0 ρ1 ρ2 ζ * (-Y) := by
      nlinarith
    have key := pieceIVa g ζ (gamf 0 ρ1 ρ2 ζ) (thetaf 0 ρ1 ρ2) 0 1 1 s (-Y) 0 hg hζ hγ0
      (by rw [hg2]; exact hζγ) hθ0 hθ1 le_rfl one_pos one_pos le_rfl hs hy hy1 le_rfl hcon'
    rw [hb, ← hg2]
    have e : Fred (thetaf 0 ρ1 ρ2) 0 1 (g ^ 2) (-2 * (1 + g ^ 2) * (1 - 1)) (-0)
        (-(-Y) / (1 - (-Y) + 1 * (-Y) / 3 + g ^ 2 / (1 + g) * (-Y))) s ((1 + g ^ 2) * (1 ^ 2 - 1)) (-(-Y))
        = Cfun s / thetaf 0 ρ1 ρ2 - Y * (1 - 1 / s)
          + Y / (1 - (-Y) + 1 * (-Y) / 3 + g ^ 2 / (1 + g) * (-Y)) * ((s - 1) + g ^ 2 * Y) := by
      unfold Fred; ring
    rw [← e]
    exact key

end RossMacdonaldAllParams

#print axioms RossMacdonaldAllParams.G1_pos
#print axioms RossMacdonaldAllParams.h1_nonneg
#print axioms RossMacdonaldAllParams.G2_pos
#print axioms RossMacdonaldAllParams.H_nonpos
#print axioms RossMacdonaldAllParams.H_sq_lt
#print axioms RossMacdonaldAllParams.Fa_pos
#print axioms RossMacdonaldAllParams.Fb_pos
#print axioms RossMacdonaldAllParams.pieceI
#print axioms RossMacdonaldAllParams.pieceII
#print axioms RossMacdonaldAllParams.pieceIII
#print axioms RossMacdonaldAllParams.pieceIVa
#print axioms RossMacdonaldAllParams.pieceIVb
#print axioms RossMacdonaldAllParams.key_inequality
#print axioms RossMacdonaldAllParams.Jint_nonneg
#print axioms RossMacdonaldAllParams.Jint_le
#print axioms RossMacdonaldAllParams.u_dot
#print axioms RossMacdonaldAllParams.Y_dot
#print axioms RossMacdonaldAllParams.log_part
#print axioms RossMacdonaldAllParams.host_part
#print axioms RossMacdonaldAllParams.deriv_identity
#print axioms RossMacdonaldAllParams.hasDerivAt_Apos
#print axioms RossMacdonaldAllParams.hasDerivAt_Aneg
#print axioms RossMacdonaldAllParams.pieceI_derivs
#print axioms RossMacdonaldAllParams.pieceII_derivs
#print axioms RossMacdonaldAllParams.pieceIII_derivs
#print axioms RossMacdonaldAllParams.pieceIV_dY
#print axioms RossMacdonaldAllParams.F_I_pos
#print axioms RossMacdonaldAllParams.F_II_pos
#print axioms RossMacdonaldAllParams.F_III_pos
#print axioms RossMacdonaldAllParams.F_IVa_pos
#print axioms RossMacdonaldAllParams.F_IVb_pos
#print axioms RossMacdonaldAllParams.Nf_eq_Npos
#print axioms RossMacdonaldAllParams.Jneg_nonneg
#print axioms RossMacdonaldAllParams.F0_pos
