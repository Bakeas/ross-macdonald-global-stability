import Mathlib
import Statements.«ross-macdonald-waning-immunity-global-stability»

/-! ═══════════════ part `AllParamsNS` ═══════════════ -/

section

/-
# Ross–Macdonald SIRS–SI model with waning immunity: the key inequality of the
# Lyapunov function for all parameters

The file `RossMacdonaldAllParams.lean` of version 3.0.0 (same statements).

Informal context. Scaled host–vector system (time 1/μ):
  S' = 1 − B Z S − S + ρ2 R,  I' = B Z S − a I,  R' = ρ1 I − (1+ρ2) R,
  X' = m (1 − X − b X I),     Z' = m (b X I − Z),     a = 1 + d + ρ1.
The Lyapunov function is V = ℓ(i) + ℓ(s)/ζ + (mosquito pair) + θ a [A(u)/U + ζ/(1+ρ2) B(u,Y)].
Its derivative is −aθF − (nonnegative terms), and the KEY INEQUALITY says F > 0 except at the
equilibrium.

This part formalises the real-inequality part of the proof:
* `G1_pos`, `h1_nonneg`, `G2_pos`, `H_nonpos`, `H_sq_lt`, `Fa_pos`, `Fb_pos`: pieces IVa and IVb;
* the five pieces and the key inequality `key_inequality`;
* the bound for the integral J of piece IVb;
* the derivative identity (14) of the note as an algebraic identity.
In the comments below, "the draft" is the working draft of the proof, and the numbers refer to it:
(2.1) is (14), (2.2) is (13), section 3 is pieces (I)–(III) and section 4 is pieces (IVa) and (IVb)
of Section 6 of the note.
Symbols: L = 1 + g, M = 1 + g² = 1 + Γ (g = √Γ), t = √s.

Proof idea of the polynomial lemmas: a quadratic that is concave (convex) in one variable is
written exactly as the linear interpolation of its end values plus (minus) a nonnegative product,
so only the end values have to be checked; square roots are replaced by a variable k (or τ, gm)
with k² = 1 + g², and every identity is closed by `ring` / `linear_combination`.
-/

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

/-- Part of `H_sq_core` (split, so that the default heartbeat limit suffices): the case `2/3 ≤ t`. -/
lemma H_sq_case1 (g o t G : ℝ) (hg : 0 < g) (hopos : 0 < o) (ht1 : t < 1) (h23 : 2 / 3 ≤ t)
    (eG : G = 2 * (1 + g) * (g + t) * o ^ 2
      + o * (2 * (1 + g) ^ 2 + (1 + g) * (1 - t) * (3 * t - 1) - 6 * g ^ 2 * (1 - t))
      + (3 * g ^ 2 * (g + 2 * t - 1) + (1 + g) * (1 - t) * (1 + 3 * t)))
    (hq1 : 0 < 8 * t ^ 2 - t - 1) (hconst : 0 < 3 * g ^ 2 * (g + 2 * t - 1) + (1 + g) * (1 - t) * (1 + 3 * t)) :
    (1 + g) * o ^ 2 * (8 * t ^ 2 - t - 1) ^ 2 < 12 * (1 + 2 * t) * t ^ 2 * G := by
  have hL0 : 0 < 1 + g := by linarith
  have hp0 : 0 < 1 - t := by linarith
  have ht : 0 < t := by linarith
  have hq6 : 8 * t ^ 2 - t - 1 ≤ 6 * t ^ 2 := by nlinarith
  have hLo2 : 0 ≤ (1 + g) * o ^ 2 := by positivity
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

/-- Part of `H_sq_core` (split): the inequality `hkey` of the case `t ≤ 2/3`. -/
lemma H_sq_case2_key (g o t : ℝ) (hg : 0 < g) (ho0 : 0 ≤ o) (ht1 : t < 1) (h23 : t ≤ 2 / 3)
    (ht42 : 21 / 50 < t)
    (h43 : 3 * g ^ 2 * (1 - t) * (1 + 2 * t) < (1 + g) * o * (8 * t ^ 2 - t - 1))
    (hq1 : 0 < 8 * t ^ 2 - t - 1) :
    (1 + 2 * t) * (2 * g ^ 2 * (3 * (1 - t) - 1) * o) ≤ (1 + g) * o ^ 2 * (8 * t ^ 2 - t - 1) := by
  have hL0 : 0 < 1 + g := by linarith
  have hp0 : 0 < 1 - t := by linarith
  have h3p : 0 ≤ 3 * (1 - t) - 1 := by linarith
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

/-- Part of `H_sq_core` (split): the bound `hG` of the case `t ≤ 2/3`. -/
lemma H_sq_case2_G (g o t G : ℝ) (hg : 0 < g) (ho0 : 0 ≤ o) (ht1 : t < 1) (h23 : t ≤ 2 / 3)
    (ht42 : 21 / 50 < t)
    (eG : G = 2 * (1 + g) * (g + t) * o ^ 2
      + o * (2 * (1 + g) ^ 2 + (1 + g) * (1 - t) * (3 * t - 1) - 6 * g ^ 2 * (1 - t))
      + (3 * g ^ 2 * (g + 2 * t - 1) + (1 + g) * (1 - t) * (1 + 3 * t)))
    (hconst : 0 < 3 * g ^ 2 * (g + 2 * t - 1) + (1 + g) * (1 - t) * (1 + 3 * t))
    (hkey : (1 + 2 * t) * (2 * g ^ 2 * (3 * (1 - t) - 1) * o) ≤ (1 + g) * o ^ 2 * (8 * t ^ 2 - t - 1)) :
    (1 + g) * o ^ 2 * (1 + 3 * t - 4 * t ^ 2) < (1 + 2 * t) * G := by
  have hL0 : 0 < 1 + g := by linarith
  have hp0 : 0 < 1 - t := by linarith
  have h12t : 0 < 1 + 2 * t := by linarith
  have hcoef : -(2 * g ^ 2 * (3 * (1 - t) - 1))
      ≤ 2 * (1 + g) ^ 2 + (1 + g) * (1 - t) * (3 * t - 1) - 6 * g ^ 2 * (1 - t) := by
    have : 0 ≤ (1 + g) * (1 - t) * (3 * t - 1) := by
      have : 0 ≤ 3 * t - 1 := by linarith
      positivity
    nlinarith [sq_nonneg g]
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

/-- Part of `H_sq_core` (split): the polynomial bound `hpoly` of the case `t ≤ 2/3`. -/
lemma H_sq_case2_poly (t : ℝ) (h23 : t ≤ 2 / 3) (ht42 : 21 / 50 < t)
    (hq1 : 0 < 8 * t ^ 2 - t - 1) (hq6 : 8 * t ^ 2 - t - 1 ≤ 6 * t ^ 2) :
    (8 * t ^ 2 - t - 1) ^ 2 ≤ 12 * t ^ 2 * (1 + 3 * t - 4 * t ^ 2) := by
  have a : (8 * t ^ 2 - t - 1) ^ 2 ≤ 6 * t ^ 2 * (8 * t ^ 2 - t - 1) :=
    by nlinarith
  have b : 0 ≤ 3 + 7 * t - 16 * t ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 / 3 - t) (by linarith : (0:ℝ) ≤ 16 * t + 11 / 3)]
  have c := mul_nonneg (sq_nonneg t) b
  have e : 12 * t ^ 2 * (1 + 3 * t - 4 * t ^ 2)
      = 6 * t ^ 2 * (8 * t ^ 2 - t - 1) + 6 * (t ^ 2 * (3 + 7 * t - 16 * t ^ 2)) := by ring
  linarith only [a, c, e]

/-- Part of `H_sq_core` (split): the case `t ≤ 2/3`. -/
lemma H_sq_case2 (g o t G : ℝ) (hg : 0 < g) (ho0 : 0 ≤ o) (ht1 : t < 1) (h23 : t ≤ 2 / 3)
    (ht42 : 21 / 50 < t)
    (eG : G = 2 * (1 + g) * (g + t) * o ^ 2
      + o * (2 * (1 + g) ^ 2 + (1 + g) * (1 - t) * (3 * t - 1) - 6 * g ^ 2 * (1 - t))
      + (3 * g ^ 2 * (g + 2 * t - 1) + (1 + g) * (1 - t) * (1 + 3 * t)))
    (hconst : 0 < 3 * g ^ 2 * (g + 2 * t - 1) + (1 + g) * (1 - t) * (1 + 3 * t))
    (h43 : 3 * g ^ 2 * (1 - t) * (1 + 2 * t) < (1 + g) * o * (8 * t ^ 2 - t - 1))
    (hq1 : 0 < 8 * t ^ 2 - t - 1) (hq6 : 8 * t ^ 2 - t - 1 ≤ 6 * t ^ 2) :
    (1 + g) * o ^ 2 * (8 * t ^ 2 - t - 1) ^ 2 < 12 * (1 + 2 * t) * t ^ 2 * G := by
  have hLo2 : 0 ≤ (1 + g) * o ^ 2 := by have : 0 < 1 + g := by linarith
                                        positivity
  have hkey := H_sq_case2_key g o t hg ho0 ht1 h23 ht42 h43 hq1
  have hG := H_sq_case2_G g o t G hg ho0 ht1 h23 ht42 eG hconst hkey
  have hpoly := H_sq_case2_poly t h23 ht42 hq1 hq6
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

/-- Core of Lemma 5, with `o = w − 1`, `p = 1 − t` and `L = 1 + g` written out, and the two
identities (4.1), (4.2) as hypotheses. (Same statement as in version 3.0.0; the proof is split into
`H_sq_case1`, `H_sq_case2*` so that the default heartbeat limit suffices.) -/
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
  have ht42 : 21 / 50 < t := by nlinarith only [hq1, ht]
  have h43 : 3 * g ^ 2 * (1 - t) * (1 + 2 * t) < (1 + g) * o * (8 * t ^ 2 - t - 1) := by
    have : 0 ≤ (1 - t) * ((1 + g) * (1 - t) * (3 * t + 1)) := by
      have : 0 < 3 * t + 1 := by linarith
      positivity
    linarith only [this, eH, hH]
  have hHle : -Hv ≤ (1 + g) * o * (8 * t ^ 2 - t - 1) := by rw [eH]; linarith
  have hH2 : Hv ^ 2 ≤ ((1 + g) * o * (8 * t ^ 2 - t - 1)) ^ 2 := by
    have h := pow_le_pow_left₀ (by linarith only [hH] : 0 ≤ -Hv) hHle 2
    rwa [neg_sq] at h
  have hconst : 0 < 3 * g ^ 2 * (g + 2 * t - 1) + (1 + g) * (1 - t) * (1 + 3 * t) := by
    rcases le_total 0 (g + 2 * t - 1) with h | h
    · have : 0 < (1 + g) * (1 - t) * (1 + 3 * t) := by
        have : 0 < 1 + 3 * t := by linarith
        positivity
      linarith only [this, mul_nonneg (sq_nonneg g) h]
    · have hg2 : g ^ 2 ≤ (1 - 2 * t) ^ 2 := pow_le_pow_left₀ hg.le (by linarith only [h]) 2
      have hb : -3 * g ^ 2 * (1 - 2 * t) ≤ 3 * g ^ 2 * (g + 2 * t - 1) := by
        linarith only [mul_pos (mul_pos hg hg) hg]
      have hc : (1 - t) * (1 + 3 * t) ≤ (1 + g) * (1 - t) * (1 + 3 * t) := by
        linarith only [mul_pos hg (mul_pos hp0 (by linarith only [ht] : (0:ℝ) < 1 + 3 * t))]
      have ht2 : t ≤ 1 / 2 := by linarith only [h, hg]
      have hcub : 0 < 24 * t ^ 3 - 39 * t ^ 2 + 20 * t - 2 := by
        linarith only [mul_nonneg (sub_nonneg.2 ht42.le) (sub_nonneg.2 ht2), mul_nonneg ht.le (sq_nonneg (t - 1 / 2)),
          sq_nonneg (t - 1 / 2), ht]
      linarith only [mul_nonneg (sub_nonneg.mpr hg2) (by linarith only [h, hg] : (0:ℝ) ≤ 1 - 2 * t), hb, hc, hcub]
  -- reduce to L o² q1² < 12 (1 + 2t) t² G
  suffices hmain : (1 + g) * o ^ 2 * (8 * t ^ 2 - t - 1) ^ 2 < 12 * (1 + 2 * t) * t ^ 2 * G by
    have e : ((1 + g) * o * (8 * t ^ 2 - t - 1)) ^ 2
        = (1 + g) * ((1 + g) * o ^ 2 * (8 * t ^ 2 - t - 1) ^ 2) := by ring
    have h2 : (1 + g) * ((1 + g) * o ^ 2 * (8 * t ^ 2 - t - 1) ^ 2)
        < (1 + g) * (12 * (1 + 2 * t) * t ^ 2 * G) := mul_lt_mul_of_pos_left hmain hL0
    have e2 : (1 + g) * (12 * (1 + 2 * t) * t ^ 2 * G) = 12 * (1 + g) * (1 + 2 * t) * t ^ 2 * G := by ring
    linarith
  have hq6 : 8 * t ^ 2 - t - 1 ≤ 6 * t ^ 2 := by linarith only [mul_pos ht hp0, hp0]
  rcases le_total (2 / 3) t with h23 | h23
  · exact H_sq_case1 g o t G hg hopos ht1 h23 eG hq1 hconst
  · exact H_sq_case2 g o t G hg ho0 ht1 h23 ht42 eG hconst h43 hq1 hq6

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
  have hM1 : 1 ≤ M := by linarith only [hM, sq_nonneg g]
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
      nlinarith only [hr, hr1]
    exact mul_nonneg_of_nonpos_of_nonpos a b
  -- E ≥ 0
  have hsM : s ≤ M * r ^ 2 := by
    have : 0 ≤ γ * Y := mul_nonneg hγ hY.le
    linarith only [this, hcon, hΓ, hγ, hM]
  have hE0 : 0 ≤ E := E_nonneg M r s hM1 hr hr1 hs hsM
  -- η Y² /(2M) < (2 − r²) g² Y
  have hγY : γ * Y ≤ M := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith only [hr, hr1]
    have : M * (r ^ 2 - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hMpos.le (by linarith)
    have : ζ ≤ g ^ 2 := by linarith
    linarith
  have hηY : η * Y ≤ ζ * M := by
    have : η * Y ≤ ζ * γ * Y := mul_le_mul_of_nonneg_right hηζγ hY.le
    linarith only [this, mul_le_mul_of_nonneg_left hγY hζ.le]
  have hlast : η * Y ^ 2 / (2 * M) < (2 - r ^ 2) * g ^ 2 * Y := by
    have h1 : η * Y ^ 2 / (2 * M) ≤ ζ * Y / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hηY hY.le]
    have h2 : ζ * Y / 2 < (2 - r ^ 2) * g ^ 2 * Y := by
      have h3 : ζ ≤ g ^ 2 := by linarith only [hΓ, hγ]
      have h4 : 1 ≤ 2 - r ^ 2 := by nlinarith only [hr, hr1]
      have h5 : 0 < g ^ 2 * Y := by positivity
      linarith only [mul_le_mul_of_nonneg_right h4 h5.le, mul_le_mul_of_nonneg_right h3 hY.le, h5]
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
      have : 1 / w ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hw1]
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
      linarith only [this, hε]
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
    rw [a1]
    linarith only [a2, a4, a5, a6]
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
    have h3 : 0 < 2 / (Sig - 1) := by positivity
    have h4 : 0 ≤ (1 + u) * (1 - 4 * P / (Sig - 1) ^ 2) := mul_nonneg hu1.le (by linarith only [hε1])
    linarith only [hss, hα0, h2u, h3, h4, hGY]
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
          rw [e]; linarith only [mul_pos hL0 this]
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
          exact (mul_le_mul_of_nonneg_right hUy hw0.le).trans
            (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hw0.le hSig) hu)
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
    unfold thetaf; rw [div_le_one (by positivity)]; linarith only [mul_pos hd h2, hd, h1, h2]
  have hSig : 1 < Sigf d ρ1 ρ2 := by unfold Sigf; linarith
  have hP : 0 < d * ρ2 := mul_pos hd h2
  have hP4 : 4 * (d * ρ2) ≤ (Sigf d ρ1 ρ2 - 1) ^ 2 := by
    unfold Sigf; linarith only [sq_nonneg (d - ρ2), mul_pos h1 hd, mul_pos h1 h2, mul_pos h1 h1]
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
      rw [div_le_iff₀ hρ2]; linarith only [mul_pos h1 h2, hd, h1]
    exact mul_le_mul_of_nonneg_left this (sq_nonneg ζ)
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
          have : 0 < 1 - rf Γ u := by linarith only [hr1]
          exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hMpos) this
        exact ⟨(mul_pos_of_neg_of_neg this hu0).le, fun _ => mul_pos_of_neg_of_neg this hu0⟩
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
        nlinarith only [hr2, this, hr0]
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
        nlinarith only [hr2, this, hr0]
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
        rw [hg2, ← hζγ]
        linarith only [hcon, mul_nonneg hγ0 (by linarith only [hy1] : 0 ≤ 1 + Y)]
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

end

/-! ═══════════════ part `Tools` ═══════════════ -/

section

/-!
# Part `Tools`: real-analysis tools that do not know the model (proof plan Section 2)

* `RSlopeLE f t q`: the right lower Dini derivative of `f` at `t` is `≤ q`.
* `decrease_of_rslope` (fencing with a linear barrier), `antitoneOn_of_rslope`.
* C1 `comparison`: `f' ≤ A - c f` gives `f t ≤ A/c + (f a - A/c) e^{-c(t-a)}`, and `comparison_eventually`.
* C2 `tendsto_of_rslope`: convergence without integrals.
* C3 `stable_of_rslope`: a trajectory that starts inside a ball and has a decreasing bound never leaves it.
* N0 `exists_good_piece`: for finitely many closed pieces, one piece contains `y t` and is visited
  frequently from the right.
-/

open Set Filter Topology

namespace RMTools

/-- The right lower Dini derivative of `f` at `t` is at most `q`. -/
def RSlopeLE (f : ℝ → ℝ) (t q : ℝ) : Prop :=
  ∀ r, q < r → ∃ᶠ z in 𝓝[>] t, slope f t z < r

lemma RSlopeLE.mono {f : ℝ → ℝ} {t q q' : ℝ} (h : RSlopeLE f t q) (hq : q ≤ q') :
    RSlopeLE f t q' := fun r hr => h r (lt_of_le_of_lt hq hr)

/-- A right derivative gives eventual upper bounds for the slopes. -/
lemma eventually_slope_lt_of_hasDerivWithinAt {f : ℝ → ℝ} {f' t : ℝ}
    (h : HasDerivWithinAt f f' (Ici t) t) {r : ℝ} (hr : f' < r) :
    ∀ᶠ z in 𝓝[>] t, slope f t z < r := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope).1 h
  rw [show Ici t \ {t} = Ioi t by ext z; simp [lt_iff_le_and_ne]] at h1
  exact h1.eventually (eventually_lt_nhds hr)

lemma eventually_slope_gt_of_hasDerivWithinAt {f : ℝ → ℝ} {f' t : ℝ}
    (h : HasDerivWithinAt f f' (Ici t) t) {r : ℝ} (hr : r < f') :
    ∀ᶠ z in 𝓝[>] t, r < slope f t z := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope).1 h
  rw [show Ici t \ {t} = Ioi t by ext z; simp [lt_iff_le_and_ne]] at h1
  exact h1.eventually (eventually_gt_nhds hr)

lemma RSlopeLE.of_hasDerivWithinAt {f : ℝ → ℝ} {f' t : ℝ}
    (h : HasDerivWithinAt f f' (Ici t) t) : RSlopeLE f t f' := fun _ hr =>
  (eventually_slope_lt_of_hasDerivWithinAt h hr).frequently

/-- If the slopes are eventually `< r` on the times where `p` holds, and `p` holds frequently, then
the right lower Dini derivative is `≤ q`. -/
lemma RSlopeLE.of_frequently {f : ℝ → ℝ} {t q : ℝ} {p : ℝ → Prop}
    (hfr : ∃ᶠ z in 𝓝[>] t, p z)
    (hb : ∀ r, q < r → ∀ᶠ z in 𝓝[>] t, p z → slope f t z < r) : RSlopeLE f t q := by
  intro r hr
  exact (hfr.and_eventually (hb r hr)).mono fun z hz => hz.2 hz.1

/-- Sum rule: a lower Dini bound plus a right derivative. -/
lemma RSlopeLE.add_hasDerivWithinAt {f g : ℝ → ℝ} {t q g' : ℝ} (hf : RSlopeLE f t q)
    (hg : HasDerivWithinAt g g' (Ici t) t) : RSlopeLE (fun z => f z + g z) t (q + g') := by
  intro r hr
  set δ := (r - q - g') / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have h1 := hf (r - g' - δ) (by rw [hδ]; linarith)
  have h2 := eventually_slope_lt_of_hasDerivWithinAt hg (show g' < g' + δ by linarith)
  refine (h1.and_eventually h2).mono fun z hz => ?_
  have : slope (fun z => f z + g z) t z = slope f t z + slope g t z := by
    simp only [slope_def_field]; ring
  rw [this]; linarith [hz.1, hz.2]

/-- Fencing with a linear barrier: if the right lower Dini derivative is `≤ -c` on `[a, b)`, then
`f x ≤ f a - c (x - a)` on `[a, b]`. -/
lemma decrease_of_rslope {f : ℝ → ℝ} {a b c : ℝ} (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ico a b, RSlopeLE f x (-c)) : ∀ x ∈ Icc a b, f x ≤ f a - c * (x - a) := by
  have := image_le_of_liminf_slope_right_le_deriv_boundary (f := f) (a := a) (b := b) hf
    (B := fun x => f a - c * (x - a)) (B' := fun _ => -c) (by simp)
    (by fun_prop)
    (fun x _ => by
      have : HasDerivAt (fun x => f a - c * (x - a)) (-c) x := by
        have := ((hasDerivAt_id x).sub_const a).const_mul c
        simpa using this.const_sub (f a)
      exact this.hasDerivWithinAt)
    (fun x hx r hr => h x hx r hr)
  exact fun x hx => this hx

lemma le_of_rslope_nonpos {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ico a b, RSlopeLE f x 0) : ∀ x ∈ Icc a b, f x ≤ f a := by
  intro x hx
  have := decrease_of_rslope (c := 0) hf (fun y hy => by simpa using h y hy) x hx
  simpa using this

/-- Nonpositive right lower Dini derivative on `[a, ∞)` gives an antitone function. -/
lemma antitoneOn_of_rslope {f : ℝ → ℝ} {a : ℝ} (hf : ContinuousOn f (Ici a))
    (h : ∀ x, a ≤ x → RSlopeLE f x 0) : AntitoneOn f (Ici a) := by
  intro x hx y hy hxy
  exact le_of_rslope_nonpos (a := x) (b := y) (hf.mono (Icc_subset_Ici_iff hxy |>.2 hx))
    (fun z hz => h z (le_trans (show a ≤ x from hx) hz.1)) y ⟨hxy, le_rfl⟩

/-! ## C1: comparison -/

/-- **C1.** If `f' ≤ A - c f` with `c > 0` on `[a, ∞)`, then
`f t ≤ A/c + (f a - A/c) e^{-c(t-a)}`. -/
lemma comparison {f f' : ℝ → ℝ} {a A c : ℝ} (hc : 0 < c) (hf : ContinuousOn f (Ici a))
    (hder : ∀ t, a ≤ t → HasDerivWithinAt f (f' t) (Ici t) t)
    (hbd : ∀ t, a ≤ t → f' t ≤ A - c * f t) :
    ∀ t, a ≤ t → f t ≤ A / c + (f a - A / c) * Real.exp (-c * (t - a)) := by
  intro t ht
  have := le_gronwallBound_of_liminf_deriv_right_le (f := f) (f' := f') (δ := f a) (K := -c)
    (ε := A) (a := a) (b := t) (hf.mono Icc_subset_Ici_self)
    (fun x hx r hr => by
      have := (eventually_slope_lt_of_hasDerivWithinAt (hder x hx.1) hr).frequently
      refine this.mono fun z hz => ?_
      simpa [slope_def_field, div_eq_inv_mul] using hz)
    le_rfl (fun x hx => by have := hbd x hx.1; linarith) t ⟨ht, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 (by linarith : (-c) ≠ 0)] at this
  have e1 : A / -c * (Real.exp (-c * (t - a)) - 1) = A / c - A / c * Real.exp (-c * (t - a)) := by
    rw [div_neg]; ring
  simp only at this
  rw [e1] at this
  linarith

/-- **C1, eventual form.** For every `ε > 0`, eventually `f ≤ A/c + ε`. -/
lemma comparison_eventually {f f' : ℝ → ℝ} {a A c : ℝ} (hc : 0 < c) (hf : ContinuousOn f (Ici a))
    (hder : ∀ t, a ≤ t → HasDerivWithinAt f (f' t) (Ici t) t)
    (hbd : ∀ t, a ≤ t → f' t ≤ A - c * f t) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, a ≤ T ∧ ∀ t, T ≤ t → f t ≤ A / c + ε := by
  have hlim : Tendsto (fun t => (f a - A / c) * Real.exp (-c * (t - a))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => -c * (t - a)) atTop atBot := by
      have : Tendsto (fun t => t - a) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
      exact this.const_mul_atTop_of_neg (by linarith)
    have h2 := Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul (f a - A / c)
  obtain ⟨T1, hT1⟩ := (hlim.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨max a T1, le_max_left _ _, fun t ht => ?_⟩
  have := comparison hc hf hder hbd t (le_trans (le_max_left _ _) ht)
  have := hT1 t (le_trans (le_max_right _ _) ht)
  linarith

/-! ## C2: convergence -/

/-- **C2.** `φ ≥ 0` continuous with nonpositive right lower Dini derivative, `y` Lipschitz, and a
uniform negative slope bound whenever `y` is far from `e` (from some time on): then `y → e`. -/
theorem tendsto_of_rslope {E : Type*} [PseudoMetricSpace E] (y : ℝ → E) (φ : ℝ → ℝ) (t0 : ℝ)
    (e : E) (K : ℝ) (hφc : ContinuousOn φ (Ici t0)) (hφb : ∀ t, t0 ≤ t → 0 ≤ φ t)
    (hy : ∀ t, t0 ≤ t → ∀ t', t0 ≤ t' → dist (y t) (y t') ≤ K * |t - t'|)
    (h0 : ∀ t, t0 ≤ t → RSlopeLE φ t 0)
    (hc : ∀ ε, 0 < ε → ∃ c, 0 < c ∧ ∃ t1, ∀ t, t1 ≤ t → ε ≤ dist (y t) e → RSlopeLE φ t (-c)) :
    Tendsto y atTop (𝓝 e) := by
  have hanti := antitoneOn_of_rslope hφc h0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨c, hc0, t1, ht1⟩ := hc (ε / 2) (by linarith)
  set K' := max K 1 with hK'
  have hK'pos : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set h := ε / (2 * K') with hh
  have hhpos : 0 < h := by rw [hh]; positivity
  -- φ has a limit: find t2 with φ t2 < inf + c h
  set L := sInf (φ '' Ici t0) with hL
  have hbdd : BddBelow (φ '' Ici t0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hφb t ht⟩
  have hne : (φ '' Ici t0).Nonempty := ⟨φ t0, t0, self_mem_Ici, rfl⟩
  obtain ⟨_, ⟨t2', ht2', rfl⟩, ht2L⟩ := exists_lt_of_csInf_lt hne (show L < L + c * h by
    nlinarith)
  set t2 := max t2' (max t0 t1)
  have ht2a : t0 ≤ t2 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hφt2 : φ t2 ≤ φ t2' := hanti ht2' ht2a (le_max_left _ _)
  refine ⟨t2, fun t ht => ?_⟩
  have ht0 : t0 ≤ t := le_trans ht2a ht
  by_contra hfar
  push Not at hfar
  -- on [t, t + h] the distance stays ≥ ε/2
  have hslope : ∀ z ∈ Ico t (t + h), RSlopeLE φ z (-c) := by
    intro z hz
    apply ht1 z (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht) hz.1)
    have hd := hy t ht0 z (le_trans ht0 hz.1)
    have habs : |t - z| ≤ h := by rw [abs_sub_comm, abs_of_nonneg (by linarith [hz.1])]; linarith [hz.2]
    have hKh : K * |t - z| ≤ ε / 2 := by
      calc K * |t - z| ≤ K' * |t - z| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        _ ≤ K' * h := mul_le_mul_of_nonneg_left habs hK'pos.le
        _ = ε / 2 := by rw [hh]; field_simp
    have := dist_triangle (y t) (y z) e
    linarith
  have hdec := decrease_of_rslope (hφc.mono (Icc_subset_Ici_iff (by linarith) |>.2 ht0)) hslope
    (t + h) ⟨by linarith, le_rfl⟩
  have hLle : L ≤ φ (t + h) := csInf_le hbdd ⟨t + h, by simp; linarith, rfl⟩
  have hφt : φ t ≤ φ t2 := hanti ht2a ht0 ht
  nlinarith

/-! ## C3: stability -/

/-- **C3.** If `y` starts in the open ball of radius `ε`, `φ` does not increase while `y` is in the
closed ball, `φ 0 < κ`, and `φ ≥ κ` whenever `y` is on the sphere, then `y` stays in the open ball.
`φ` needs to be continuous only at the times when `y` is in the closed ball. -/
theorem stable_of_rslope {E : Type*} [PseudoMetricSpace E] (y : ℝ → E) (φ : ℝ → ℝ) (e : E)
    (ε κ : ℝ) (hy : ContinuousOn y (Ici 0))
    (hφc : ∀ t, 0 ≤ t → dist (y t) e ≤ ε → ContinuousWithinAt φ (Ici 0) t)
    (h0 : dist (y 0) e < ε) (hφ0 : φ 0 < κ)
    (hsl : ∀ t, 0 ≤ t → dist (y t) e ≤ ε → RSlopeLE φ t 0)
    (hκ : ∀ t, 0 ≤ t → dist (y t) e = ε → κ ≤ φ t) :
    ∀ t, 0 ≤ t → dist (y t) e < ε := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht0, htε⟩ := hcon
  set S := Ici (0:ℝ) ∩ {s | ε ≤ dist (y s) e} with hS
  have hdc : ContinuousOn (fun s => dist (y s) e) (Ici 0) := fun s hs =>
    Filter.Tendsto.dist (hy s hs) tendsto_const_nhds
  have hSc : IsClosed S := hdc.preimage_isClosed_of_isClosed isClosed_Ici (isClosed_Ici (a := ε))
  have hSne : S.Nonempty := ⟨t, ht0, htε⟩
  have hSb : BddBelow S := ⟨0, fun s hs => hs.1⟩
  have ht1 := hSc.csInf_mem hSne hSb
  set t1 := sInf S with ht1def
  have ht10 : (0:ℝ) ≤ t1 := ht1.1
  have ht1e : ε ≤ dist (y t1) e := ht1.2
  have hbefore : ∀ s, 0 ≤ s → s < t1 → dist (y s) e < ε := by
    intro s hs hst
    by_contra hh
    push Not at hh
    have := csInf_le hSb ⟨hs, hh⟩
    linarith
  have ht1pos : 0 < t1 := by
    rcases eq_or_lt_of_le ht10 with h | h
    · rw [← h] at ht1e; exact absurd ht1e (not_le.2 h0)
    · exact h
  -- the distance at t1 is exactly ε
  have hle : dist (y t1) e ≤ ε := by
    have hcw : ContinuousWithinAt (fun s => dist (y s) e) (Ico 0 t1) t1 :=
      (hdc t1 ht10).mono Ico_subset_Ici_self
    have hcl : t1 ∈ closure (Ico 0 t1) := by
      rw [closure_Ico ht1pos.ne]; exact ⟨ht1pos.le, le_rfl⟩
    have : (𝓝[Ico 0 t1] t1).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    exact le_of_tendsto hcw (eventually_nhdsWithin_of_forall fun s hs => (hbefore s hs.1 hs.2).le)
  have heq : dist (y t1) e = ε := le_antisymm hle ht1e
  have hφc' : ContinuousOn φ (Icc 0 t1) := fun s hs => by
    have hds : dist (y s) e ≤ ε := by
      rcases eq_or_lt_of_le hs.2 with h | h
      · rw [h]; exact heq.le
      · exact (hbefore s hs.1 h).le
    exact (hφc s hs.1 hds).mono Icc_subset_Ici_self
  have hdecr := le_of_rslope_nonpos (a := 0) (b := t1) hφc'
    (fun s hs => hsl s hs.1 (hbefore s hs.1 hs.2).le) t1 ⟨ht1pos.le, le_rfl⟩
  have := hκ t1 ht10 heq
  linarith

/-! ## N0: one good piece -/

/-- **N0.** Finitely many closed pieces that cover the trajectory near `t` from the right: one of
them contains `y t` and is visited frequently as `z → t+`. -/
theorem exists_good_piece {E ι : Type*} [TopologicalSpace E] [Finite ι] (y : ℝ → E) (P : ι → Set E)
    (t : ℝ) (hcl : ∀ j, IsClosed (P j)) (hcov : ∀ᶠ z in 𝓝[>] t, ∃ j, y z ∈ P j)
    (hy : Tendsto y (𝓝[>] t) (𝓝 (y t))) :
    ∃ j, y t ∈ P j ∧ ∃ᶠ z in 𝓝[>] t, y z ∈ P j := by
  have hfr : ∃ᶠ z in 𝓝[>] t, ∃ j, y z ∈ P j := hcov.frequently
  have : ∃ j, ∃ᶠ z in 𝓝[>] t, y z ∈ P j := by
    by_contra hno
    push Not at hno
    have hall : ∀ᶠ z in 𝓝[>] t, ∀ j, ¬ y z ∈ P j := by
      rw [Filter.eventually_all]
      intro j; exact hno j
    exact hfr (hall.mono fun z hz ⟨j, hj⟩ => hz j hj)
  obtain ⟨j, hj⟩ := this
  exact ⟨j, (hcl j).mem_of_frequently_of_tendsto hj hy, hj⟩

end RMTools

end

/-! ═══════════════ part `Analysis` ═══════════════ -/

section

/-!
# Part `Analysis`: N1, N2, N3, N4 (proof plan Sections 4 and 8), pure real analysis

* `PsiB Γ u y = ∫₀^y z / N(u,z) dz` for `u ≥ 0` (piece IVb, `y = -Y`), `PsiA` the same for `u ≤ 0`
  (piece IVa). The integrands carry a harmless cut-off `max N c` that is inactive on `0 ≤ z ≤ 1`;
  it makes both functions continuous on all of `ℝ²` (N3).
* N1 `PsiB_diff_le`, N2 `PsiA_diff_le`: upper bounds of differences, no derivative in `u`.
* N4 `F0_pos_ext`: Lemma 8.1 of the note with the explicit `ε₁ = (1/θ - 1) C(1+Γ)/3`.
-/

open Set Filter Topology intervalIntegral
open RossMacdonaldAllParams

namespace RMAnalysis

/-! ## The integrands -/

/-- The cut-off constant for piece IVa: `N(u,z) ≥ min 1 (Γ/L)` for `0 ≤ z ≤ 1`. -/
noncomputable def qA (Γ : ℝ) : ℝ := min 1 (Γ / (1 + Real.sqrt Γ))

noncomputable def fB (Γ u z : ℝ) : ℝ := z / max (Npos Γ u z) (1 / 3)
noncomputable def fA (Γ u z : ℝ) : ℝ := z / max (Nneg Γ u z) (qA Γ)

/-- `Ψ` in piece IVb, as a function of `u` and `y = -Y`. -/
noncomputable def PsiB (Γ u y : ℝ) : ℝ := ∫ z in (0:ℝ)..y, fB Γ u z
/-- `Ψ` in piece IVa, as a function of `u` and `y = -Y`. -/
noncomputable def PsiA (Γ u y : ℝ) : ℝ := ∫ z in (0:ℝ)..y, fA Γ u z

lemma L_pos (Γ : ℝ) : 0 < 1 + Real.sqrt Γ := by positivity

lemma qA_pos {Γ : ℝ} (hΓ : 0 < Γ) : 0 < qA Γ := by
  unfold qA; exact lt_min one_pos (div_pos hΓ (L_pos Γ))

lemma wf_ge_one {Γ u : ℝ} (hu : 0 ≤ u) : 1 ≤ wf Γ u := by
  unfold wf; have := L_pos Γ; have : 0 ≤ u / (1 + Real.sqrt Γ) := div_nonneg hu this.le; linarith

lemma Npos_ge {Γ u z : ℝ} (hΓ : 0 < Γ) (hu : 0 ≤ u) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    1 / 3 ≤ Npos Γ u z := by
  unfold Npos
  have hw := wf_ge_one (Γ := Γ) hu
  have h1 : 0 ≤ Γ / (1 + Real.sqrt Γ) * z := mul_nonneg (div_nonneg hΓ.le (L_pos Γ).le) hz0
  nlinarith

lemma Nneg_ge {Γ u z : ℝ} (hΓ : 0 < Γ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : qA Γ ≤ Nneg Γ u z := by
  unfold Nneg
  have hr : 0 ≤ rf Γ u := Real.sqrt_nonneg _
  have hc : 0 ≤ Γ / (1 + Real.sqrt Γ) := div_nonneg hΓ.le (L_pos Γ).le
  have h1 : qA Γ ≤ 1 := min_le_left _ _
  have h2 : qA Γ ≤ Γ / (1 + Real.sqrt Γ) := min_le_right _ _
  have : 0 ≤ rf Γ u * z / 3 := by positivity
  nlinarith

lemma fB_eq {Γ u z : ℝ} (hΓ : 0 < Γ) (hu : 0 ≤ u) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    fB Γ u z = z / Npos Γ u z := by
  unfold fB; rw [max_eq_left (Npos_ge hΓ hu hz0 hz1)]

lemma fA_eq {Γ u z : ℝ} (hΓ : 0 < Γ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    fA Γ u z = z / Nneg Γ u z := by
  unfold fA; rw [max_eq_left (Nneg_ge hΓ hz0 hz1)]

lemma continuous_Npos (Γ : ℝ) : Continuous (fun p : ℝ × ℝ => Npos Γ p.1 p.2) := by
  unfold Npos wf; fun_prop

lemma continuous_Nneg (Γ : ℝ) : Continuous (fun p : ℝ × ℝ => Nneg Γ p.1 p.2) := by
  unfold Nneg rf; fun_prop

lemma continuous_fB (Γ : ℝ) : Continuous (fun p : ℝ × ℝ => fB Γ p.1 p.2) := by
  unfold fB
  refine continuous_snd.div ((continuous_Npos Γ).max continuous_const) (fun p => ?_)
  exact (lt_of_lt_of_le (show (0:ℝ) < 1 / 3 by norm_num) (le_max_right _ _)).ne'

lemma continuous_fA {Γ : ℝ} (hΓ : 0 < Γ) : Continuous (fun p : ℝ × ℝ => fA Γ p.1 p.2) := by
  unfold fA
  refine continuous_snd.div ((continuous_Nneg Γ).max continuous_const) (fun p => ?_)
  exact (lt_of_lt_of_le (qA_pos hΓ) (le_max_right _ _)).ne'

/-! ## N3: continuity of the integral pieces -/

/-- **N3 (IVb).** `PsiB` is continuous in `(u, y)`. -/
theorem continuous_PsiB (Γ : ℝ) : Continuous (fun p : ℝ × ℝ => PsiB Γ p.1 p.2) := by
  unfold PsiB
  exact intervalIntegral.continuous_parametric_primitive_of_continuous (μ := MeasureTheory.volume)
    (a₀ := 0) (f := fun u z => fB Γ u z) (continuous_fB Γ)

/-- **N3 (IVa).** `PsiA` is continuous in `(u, y)`. -/
theorem continuous_PsiA {Γ : ℝ} (hΓ : 0 < Γ) : Continuous (fun p : ℝ × ℝ => PsiA Γ p.1 p.2) := by
  unfold PsiA
  exact intervalIntegral.continuous_parametric_primitive_of_continuous (μ := MeasureTheory.volume)
    (a₀ := 0) (f := fun u z => fA Γ u z) (continuous_fA hΓ)

lemma intervalIntegrable_fB (Γ u a b : ℝ) : IntervalIntegrable (fB Γ u) MeasureTheory.volume a b :=
  ((continuous_fB Γ).comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b

lemma intervalIntegrable_fA {Γ : ℝ} (hΓ : 0 < Γ) (u a b : ℝ) :
    IntervalIntegrable (fA Γ u) MeasureTheory.volume a b :=
  ((continuous_fA hΓ).comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b

/-! ## Monotonicity of `z / N(u, z)` in `z` -/

lemma div_affine_mono {α β z1 z2 : ℝ} (hα : 0 < α) (hz1 : 0 ≤ z1) (h12 : z1 ≤ z2)
    (hN1 : 0 < α + β * z1) (hN2 : 0 < α + β * z2) :
    z1 / (α + β * z1) ≤ z2 / (α + β * z2) := by
  rw [div_le_div_iff₀ hN1 hN2]; nlinarith

lemma fB_mono {Γ u z1 z2 : ℝ} (hΓ : 0 < Γ) (hu : 0 ≤ u) (hz1 : 0 ≤ z1) (h12 : z1 ≤ z2)
    (hz2 : z2 ≤ 1) : fB Γ u z1 ≤ fB Γ u z2 := by
  rw [fB_eq hΓ hu hz1 (h12.trans hz2), fB_eq hΓ hu (hz1.trans h12) hz2]
  have e : ∀ z, Npos Γ u z = wf Γ u + (Γ / (1 + Real.sqrt Γ) - 2 * wf Γ u / 3) * z := by
    intro z; unfold Npos; ring
  have h1 := Npos_ge hΓ hu hz1 (h12.trans hz2)
  have h2 := Npos_ge hΓ hu (hz1.trans h12) hz2
  rw [e] at h1 h2 ⊢; rw [e]
  exact div_affine_mono (by linarith [wf_ge_one (Γ := Γ) hu]) hz1 h12 (by linarith) (by linarith)

lemma fA_mono {Γ u z1 z2 : ℝ} (hΓ : 0 < Γ) (hz1 : 0 ≤ z1) (h12 : z1 ≤ z2)
    (hz2 : z2 ≤ 1) : fA Γ u z1 ≤ fA Γ u z2 := by
  rw [fA_eq hΓ hz1 (h12.trans hz2), fA_eq hΓ (hz1.trans h12) hz2]
  have h1 : 0 < Nneg Γ u z1 := lt_of_lt_of_le (qA_pos hΓ) (Nneg_ge hΓ hz1 (h12.trans hz2))
  have h2 : 0 < Nneg Γ u z2 := lt_of_lt_of_le (qA_pos hΓ) (Nneg_ge hΓ (hz1.trans h12) hz2)
  have e : ∀ z, Nneg Γ u z = 1 + (-1 + rf Γ u / 3 + Γ / (1 + Real.sqrt Γ)) * z := by
    intro z; unfold Nneg; ring
  rw [e z1] at h1; rw [e z2] at h2; rw [e z1, e z2]
  exact div_affine_mono one_pos hz1 h12 h1 h2

/-- `∫_{y1}^{y2} f ≤ (y2 - y1) f(y2)` for a function that increases on `[0, 1]`. -/
lemma integral_le_of_mono {f : ℝ → ℝ} {y1 y2 : ℝ} (hint : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b)
    (hm : ∀ z1 z2, 0 ≤ z1 → z1 ≤ z2 → z2 ≤ 1 → f z1 ≤ f z2)
    (h1 : 0 ≤ y1) (h1' : y1 ≤ 1) (h2 : 0 ≤ y2) (h2' : y2 ≤ 1) :
    ∫ z in y1..y2, f z ≤ (y2 - y1) * f y2 := by
  rcases le_total y1 y2 with h | h
  · have := intervalIntegral.integral_mono_on h (hint y1 y2) intervalIntegrable_const
      (fun z hz => hm z y2 (h1.trans hz.1) hz.2 h2')
    simpa [mul_comm] using this
  · rw [intervalIntegral.integral_symm]
    have := intervalIntegral.integral_mono_on h intervalIntegrable_const (hint y2 y1)
      (fun z hz => hm y2 z h2 hz.1 (hz.2.trans h1'))
    simp at this
    nlinarith

/-! ## N1 and N2 -/

/-- Pointwise part of N1. -/
lemma fB_sub_le {Γ u1 u2 z : ℝ} (hΓ : 0 < Γ) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) :
    fB Γ u2 z - fB Γ u1 z ≤ max (u1 - u2) 0 / ((1 + Real.sqrt Γ) * wf Γ u1) * fB Γ u2 z := by
  rw [fB_eq hΓ hu1 hz0 hz1, fB_eq hΓ hu2 hz0 hz1]
  have hL := L_pos Γ
  have hw1 := wf_ge_one (Γ := Γ) hu1
  have hw2 := wf_ge_one (Γ := Γ) hu2
  have hN1 := Npos_ge hΓ hu1 hz0 hz1
  have hN2 := Npos_ge hΓ hu2 hz0 hz1
  have hc : 0 ≤ Γ / (1 + Real.sqrt Γ) * z := mul_nonneg (div_nonneg hΓ.le hL.le) hz0
  have ediff : Npos Γ u1 z - Npos Γ u2 z = (u1 - u2) / (1 + Real.sqrt Γ) * (1 - 2 * z / 3) := by
    unfold Npos wf; ring
  have hN1w : wf Γ u1 * (1 - 2 * z / 3) ≤ Npos Γ u1 z := by unfold Npos; linarith
  rcases le_total u1 u2 with h | h
  · rw [max_eq_right (by linarith)]
    simp only [zero_div, zero_mul, tsub_le_iff_right, zero_add]
    have : Npos Γ u1 z ≤ Npos Γ u2 z := by
      have : (u1 - u2) / (1 + Real.sqrt Γ) * (1 - 2 * z / 3) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)
          (by linarith)
      linarith
    exact div_le_div_of_nonneg_left hz0 (by linarith) this
  · rw [max_eq_left (by linarith)]
    have e1 : z / Npos Γ u2 z - z / Npos Γ u1 z
        = z * (Npos Γ u1 z - Npos Γ u2 z) / (Npos Γ u1 z * Npos Γ u2 z) := by
      field_simp
    rw [e1, ediff]
    have hpos1 : 0 < Npos Γ u1 z := by linarith
    have hpos2 : 0 < Npos Γ u2 z := by linarith
    rw [div_le_iff₀ (mul_pos hpos1 hpos2)]
    have key : (u1 - u2) / ((1 + Real.sqrt Γ) * wf Γ u1) * (z / Npos Γ u2 z)
        * (Npos Γ u1 z * Npos Γ u2 z)
        = (u1 - u2) / (1 + Real.sqrt Γ) * z * (Npos Γ u1 z / wf Γ u1) := by
      field_simp
    rw [key]
    have hq : 1 - 2 * z / 3 ≤ Npos Γ u1 z / wf Γ u1 := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hnn : 0 ≤ (u1 - u2) / (1 + Real.sqrt Γ) * z := mul_nonneg (div_nonneg (by linarith) hL.le) hz0
    nlinarith

/-- **N1.** For `u1, u2 ≥ 0` and `y1, y2 ∈ [0,1]`,
`Ψ(u2,-y2) - Ψ(u1,-y1) ≤ (y2-y1) y2/N(u2,y2) + max(u1-u2,0) y1²/(L w(u1) N(u2,y1))`. -/
theorem PsiB_diff_le {Γ u1 u2 y1 y2 : ℝ} (hΓ : 0 < Γ) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2)
    (hy1 : 0 ≤ y1) (hy1' : y1 ≤ 1) (hy2 : 0 ≤ y2) (hy2' : y2 ≤ 1) :
    PsiB Γ u2 y2 - PsiB Γ u1 y1 ≤ (y2 - y1) * fB Γ u2 y2
      + max (u1 - u2) 0 / ((1 + Real.sqrt Γ) * wf Γ u1) * (y1 * fB Γ u2 y1) := by
  have hint2 := intervalIntegrable_fB Γ u2
  have hint1 := intervalIntegrable_fB Γ u1
  have split : PsiB Γ u2 y2 - PsiB Γ u1 y1
      = (∫ z in y1..y2, fB Γ u2 z) + ∫ z in (0:ℝ)..y1, (fB Γ u2 z - fB Γ u1 z) := by
    unfold PsiB
    rw [intervalIntegral.integral_sub (hint2 0 y1) (hint1 0 y1),
      ← intervalIntegral.integral_interval_sub_left (hint2 0 y2) (hint2 0 y1)]
    ring
  rw [split]
  have A := integral_le_of_mono (f := fB Γ u2) hint2
    (fun z1 z2 h0 h12 h2 => fB_mono hΓ hu2 h0 h12 h2) hy1 hy1' hy2 hy2'
  have hK : 0 ≤ max (u1 - u2) 0 / ((1 + Real.sqrt Γ) * wf Γ u1) :=
    div_nonneg (le_max_right _ _) (mul_nonneg (L_pos Γ).le (by linarith [wf_ge_one (Γ := Γ) hu1]))
  have B : ∫ z in (0:ℝ)..y1, (fB Γ u2 z - fB Γ u1 z)
      ≤ max (u1 - u2) 0 / ((1 + Real.sqrt Γ) * wf Γ u1) * (y1 * fB Γ u2 y1) := by
    have := intervalIntegral.integral_mono_on hy1 ((hint2 0 y1).sub (hint1 0 y1))
      intervalIntegrable_const (fun z hz => (fB_sub_le hΓ hu1 hu2 hz.1 (hz.2.trans hy1')).trans
        (mul_le_mul_of_nonneg_left (fB_mono hΓ hu2 hz.1 hz.2 hy1') hK))
    simp at this
    linarith
  linarith

/-- **N2.** For `u1 ≤ u2` and `y1, y2 ∈ [0,1]`, `Ψ(u2,-y2) - Ψ(u1,-y1) ≤ (y2-y1) y2/N(u2,y2)`
(piece IVa). -/
theorem PsiA_diff_le {Γ u1 u2 y1 y2 : ℝ} (hΓ : 0 < Γ) (hu : u1 ≤ u2)
    (hy1 : 0 ≤ y1) (hy1' : y1 ≤ 1) (hy2 : 0 ≤ y2) (hy2' : y2 ≤ 1) :
    PsiA Γ u2 y2 - PsiA Γ u1 y1 ≤ (y2 - y1) * fA Γ u2 y2 := by
  have hint2 := intervalIntegrable_fA hΓ u2
  have hint1 := intervalIntegrable_fA hΓ u1
  have split : PsiA Γ u2 y2 - PsiA Γ u1 y1
      = (∫ z in y1..y2, fA Γ u2 z) + ∫ z in (0:ℝ)..y1, (fA Γ u2 z - fA Γ u1 z) := by
    unfold PsiA
    rw [intervalIntegral.integral_sub (hint2 0 y1) (hint1 0 y1),
      ← intervalIntegral.integral_interval_sub_left (hint2 0 y2) (hint2 0 y1)]
    ring
  rw [split]
  have A := integral_le_of_mono (f := fA Γ u2) hint2
    (fun z1 z2 h0 h12 h2 => fA_mono hΓ h0 h12 h2) hy1 hy1' hy2 hy2'
  have B : ∫ z in (0:ℝ)..y1, (fA Γ u2 z - fA Γ u1 z) ≤ 0 := by
    have := intervalIntegral.integral_mono_on (g := fun _ => (0:ℝ)) hy1
      ((hint2 0 y1).sub (hint1 0 y1))
      intervalIntegrable_const (fun z hz => by
        show fA Γ u2 z - fA Γ u1 z ≤ 0
        rw [fA_eq hΓ hz.1 (hz.2.trans hy1'), fA_eq hΓ hz.1 (hz.2.trans hy1')]
        have hr : rf Γ u1 ≤ rf Γ u2 := by
          unfold rf; apply Real.sqrt_le_sqrt
          have : 0 < 1 + Γ := by linarith
          have := div_le_div_of_nonneg_right hu this.le
          linarith
        have hN1 := Nneg_ge (u := u1) hΓ hz.1 (hz.2.trans hy1')
        have hq := qA_pos hΓ
        have hle : Nneg Γ u1 z ≤ Nneg Γ u2 z := by
          unfold Nneg; nlinarith [hz.1]
        have := div_le_div_of_nonneg_left hz.1 (by linarith) hle
        linarith)
    simpa using this
  linarith

/-- The first part of the splitting alone (used when `y1 = 0`). -/
theorem PsiA_le_of_zero {Γ u y : ℝ} (hΓ : 0 < Γ) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    PsiA Γ u y ≤ y * fA Γ u y := by
  have := integral_le_of_mono (f := fA Γ u) (y1 := 0) (y2 := y) (intervalIntegrable_fA hΓ u)
    (fun z1 z2 h0 h12 h2 => fA_mono hΓ h0 h12 h2) le_rfl zero_le_one hy hy'
  unfold PsiA; simpa using this

/-! ## N4: Lemma 8.1 with an explicit constant -/

/-- `ε₁ = (1/θ - 1) C(1+Γ)/3` for `d = 0`. -/
noncomputable def eps1 (ρ1 ρ2 ζ : ℝ) : ℝ :=
  (1 / thetaf 0 ρ1 ρ2 - 1) * Cfun (1 + Gamf 0 ρ1 ρ2 ζ) / 3

lemma theta0_pos {ρ1 ρ2 : ℝ} (h1 : 0 < ρ1) (h2 : 0 < ρ2) : 0 < thetaf 0 ρ1 ρ2 := by
  unfold thetaf; positivity

lemma theta0_lt_one {ρ1 ρ2 : ℝ} (h1 : 0 < ρ1) (h2 : 0 < ρ2) : thetaf 0 ρ1 ρ2 < 1 := by
  unfold thetaf; rw [div_lt_one (by positivity)]; nlinarith [mul_pos h1 h2]

lemma Gam0_pos {ρ1 ρ2 ζ : ℝ} (h1 : 0 < ρ1) (h2 : 0 < ρ2) (hζ : 0 < ζ) : 0 < Gamf 0 ρ1 ρ2 ζ := by
  unfold Gamf chif; positivity

theorem eps1_pos {ρ1 ρ2 ζ : ℝ} (h1 : 0 < ρ1) (h2 : 0 < ρ2) (hζ : 0 < ζ) : 0 < eps1 ρ1 ρ2 ζ := by
  unfold eps1
  have hθ := theta0_pos h1 h2
  have hθ1 := theta0_lt_one h1 h2
  have hG := Gam0_pos h1 h2 hζ
  have : 0 < 1 / thetaf 0 ρ1 ρ2 - 1 := by rw [sub_pos, lt_div_iff₀ hθ]; linarith
  have : 0 < Cfun (1 + Gamf 0 ρ1 ρ2 ζ) := Cfun_pos _ (by linarith) (by linarith)
  positivity

/-- `C(t²) = 2t + 1/t² - 3` increases for `t ≥ 1`, and `-y/t²` increases too. -/
lemma Fa_one_lower {g t0 t y : ℝ} (hg : 0 < g) (ht0 : 1 ≤ t0) (htt : t0 ≤ t) (hy : 0 < y)
    (hy1 : y ≤ 1) : Fa g 1 t0 y - 3 * (t ^ 2 - t0 ^ 2) ≤ Fa g 1 t y := by
  have hL : 0 < 1 + g := by linarith
  set n0 := 1 - y + 1 * y / 3 + g ^ 2 / (1 + g) * y with hn0
  have hn0' : 1 / 3 ≤ n0 := by
    have : 0 ≤ g ^ 2 / (1 + g) * y := by positivity
    rw [hn0]; nlinarith
  have hn0p : 0 < n0 := by linarith
  have ht0p : 0 < t0 := by linarith
  have htp : 0 < t := by linarith
  have e : Fa g 1 t y - Fa g 1 t0 y
      = 2 * (t - t0) + (1 - y) * (1 / t ^ 2 - 1 / t0 ^ 2) - y / n0 * (t ^ 2 - t0 ^ 2) := by
    unfold Fa; rw [← hn0]; field_simp; ring
  have h1 : 2 * (t - t0) + (1 - y) * (1 / t ^ 2 - 1 / t0 ^ 2) ≥ 0 := by
    have e2 : 1 / t ^ 2 - 1 / t0 ^ 2 = -((t - t0) * (t + t0) / (t ^ 2 * t0 ^ 2)) := by
      field_simp; ring
    rw [e2]
    have hq : (t + t0) / (t ^ 2 * t0 ^ 2) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul htt htt ht0p.le htp.le, mul_le_mul ht0 ht0 zero_le_one ht0p.le]
    have hq0 : 0 ≤ (t + t0) / (t ^ 2 * t0 ^ 2) := by positivity
    have : (t - t0) * (t + t0) / (t ^ 2 * t0 ^ 2) = (t - t0) * ((t + t0) / (t ^ 2 * t0 ^ 2)) := by
      ring
    rw [this]
    have h0 : 0 ≤ t - t0 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hq h0, mul_nonneg h0 hq0]
  have h2 : y / n0 * (t ^ 2 - t0 ^ 2) ≤ 3 * (t ^ 2 - t0 ^ 2) := by
    have : y / n0 ≤ 3 := by rw [div_le_iff₀ hn0p]; linarith
    have : 0 ≤ t ^ 2 - t0 ^ 2 := by nlinarith
    nlinarith
  linarith

/-- `C(s) = 2√s + 1/s - 3` increases on `[1, ∞)`. -/
lemma Cfun_mono {s0 s : ℝ} (h0 : 1 ≤ s0) (h : s0 ≤ s) : Cfun s0 ≤ Cfun s := by
  obtain ⟨t0, rfl, ht0p⟩ : ∃ t, t ^ 2 = s0 ∧ 0 < t :=
    ⟨Real.sqrt s0, Real.sq_sqrt (by linarith), Real.sqrt_pos.2 (by linarith)⟩
  obtain ⟨t, rfl, htp⟩ : ∃ t, t ^ 2 = s ∧ 0 < t :=
    ⟨Real.sqrt s, Real.sq_sqrt (by nlinarith), Real.sqrt_pos.2 (by nlinarith)⟩
  have ht0 : 1 ≤ t0 := by nlinarith
  have htt : t0 ≤ t := by nlinarith
  rw [Cfun_sq t0 ht0p, Cfun_sq t htp]
  have e : (1 - t) ^ 2 * (1 + 2 * t) / t ^ 2 - (1 - t0) ^ 2 * (1 + 2 * t0) / t0 ^ 2
      = 2 * (t - t0) - (t - t0) * ((t + t0) / (t ^ 2 * t0 ^ 2)) := by
    field_simp; ring
  have hq : (t + t0) / (t ^ 2 * t0 ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul htt htt ht0p.le htp.le, mul_le_mul ht0 ht0 zero_le_one ht0p.le]
  have h0 : 0 ≤ t - t0 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hq h0]

/-- `F0 = Fa(g, 1, √s, -Y) + C(s) (1/θ - 1)` for `-1 ≤ Y < 0`. -/
lemma F0_eq_Fa {ρ1 ρ2 ζ s Y : ℝ} (h1 : 0 < ρ1) (h2 : 0 < ρ2) (hζ : 0 < ζ) (hs : 0 < s)
    (hY1 : -1 ≤ Y) (hY : Y < 0) :
    F0 ρ1 ρ2 ζ s Y = Fa (Real.sqrt (Gamf 0 ρ1 ρ2 ζ)) 1 (Real.sqrt s) (-Y)
      + Cfun s * (1 / thetaf 0 ρ1 ρ2 - 1) := by
  have hG := Gam0_pos h1 h2 hζ
  obtain ⟨g, hgdef⟩ : ∃ g, g = Real.sqrt (Gamf 0 ρ1 ρ2 ζ) := ⟨_, rfl⟩
  have hg2 : g ^ 2 = Gamf 0 ρ1 ρ2 ζ := by rw [hgdef]; exact Real.sq_sqrt hG.le
  have hg : 0 < g := by rw [hgdef]; exact Real.sqrt_pos.mpr hG
  have hr : rf (Gamf 0 ρ1 ρ2 ζ) 0 = 1 := by unfold rf; simp
  have hb : b0 (Gamf 0 ρ1 ρ2 ζ) Y = Y / (1 - (-Y) + 1 * (-Y) / 3 + g ^ 2 / (1 + g) * (-Y)) := by
    unfold b0 Nneg; simp only [not_le.mpr hY, ↓reduceIte]; rw [hr, ← hgdef, hg2]
  have hθ := theta0_pos h1 h2
  have hn : 0 < 1 - (-Y) + 1 * (-Y) / 3 + g ^ 2 / (1 + g) * (-Y) := by
    have : 0 ≤ g ^ 2 / (1 + g) * (-Y) := by
      have : 0 < 1 + g := by positivity
      have : 0 ≤ -Y := by linarith
      positivity
    nlinarith
  unfold F0
  rw [hb, ← hgdef]
  obtain ⟨t, rfl, htp⟩ : ∃ t, t ^ 2 = s ∧ 0 < t :=
    ⟨Real.sqrt s, Real.sq_sqrt hs.le, Real.sqrt_pos.2 hs⟩
  rw [Real.sqrt_sq htp.le, Cfun_sq t htp, ← hg2]
  unfold Fa
  have hL : (1 + g) ≠ 0 := by positivity
  field_simp
  ring

/-- **N4 (Lemma 8.1 with an explicit constant).** For `d = 0`: if `Y ≥ -1`, `s > 0`, and
(`Y ≥ 0` or `s ≤ 1 + Γ + ε₁`), then `F0(s, Y) > 0` unless `(s, Y) = (1, 0)`. -/
theorem F0_pos_ext {ρ1 ρ2 ζ : ℝ} (h1 : 0 < ρ1) (h2 : 0 < ρ2) (hζ : 0 < ζ) {s Y : ℝ} (hs : 0 < s)
    (hY : -1 ≤ Y) (hcon : 0 ≤ Y ∨ s ≤ 1 + Gamf 0 ρ1 ρ2 ζ + eps1 ρ1 ρ2 ζ)
    (hne : ¬(s = 1 ∧ Y = 0)) : 0 < F0 ρ1 ρ2 ζ s Y := by
  have hθ0 := theta0_pos h1 h2
  have hθ1 := theta0_lt_one h1 h2
  have hG := Gam0_pos h1 h2 hζ
  have hθinv : 0 < 1 / thetaf 0 ρ1 ρ2 - 1 := by rw [sub_pos, lt_div_iff₀ hθ0]; linarith
  rcases le_or_gt 0 Y with hY0 | hYneg
  · unfold F0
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
  · have hcon' := hcon.resolve_left (not_le.2 hYneg)
    rw [F0_eq_Fa h1 h2 hζ hs hY hYneg]
    obtain ⟨g, hgdef⟩ : ∃ g, g = Real.sqrt (Gamf 0 ρ1 ρ2 ζ) := ⟨_, rfl⟩
    have hg2 : g ^ 2 = Gamf 0 ρ1 ρ2 ζ := by rw [hgdef]; exact Real.sq_sqrt hG.le
    have hg : 0 < g := by rw [hgdef]; exact Real.sqrt_pos.mpr hG
    rw [← hgdef]
    have hy : 0 < -Y := by linarith
    have hy1 : -Y ≤ 1 := by linarith
    have htp : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
    have hts : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    rcases le_or_gt s (1 + Gamf 0 ρ1 ρ2 ζ) with hsG | hsG
    · have hFa := Fa_pos g 1 (Real.sqrt s) (-Y) hg one_pos le_rfl htp
        (by rw [hts, hg2]; linarith) hy hy1
      have : 0 ≤ Cfun s * (1 / thetaf 0 ρ1 ρ2 - 1) := mul_nonneg (Cfun_nonneg s hs) hθinv.le
      linarith
    · set s0 := 1 + Gamf 0 ρ1 ρ2 ζ with hs0
      have hs0p : 0 < s0 := by linarith
      have ht0p : 0 < Real.sqrt s0 := Real.sqrt_pos.2 hs0p
      have ht0s : Real.sqrt s0 ^ 2 = s0 := Real.sq_sqrt hs0p.le
      have ht01 : 1 ≤ Real.sqrt s0 := by
        rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
      have htt : Real.sqrt s0 ≤ Real.sqrt s := Real.sqrt_le_sqrt hsG.le
      have hlow := Fa_one_lower hg ht01 htt hy hy1
      have hFa0 := Fa_pos g 1 (Real.sqrt s0) (-Y) hg one_pos le_rfl ht0p
        (by rw [ht0s, hg2]; linarith) hy hy1
      have hCm : Cfun s0 ≤ Cfun s := Cfun_mono (by linarith) hsG.le
      have hCe : Cfun s0 * (1 / thetaf 0 ρ1 ρ2 - 1) = 3 * eps1 ρ1 ρ2 ζ := by
        unfold eps1; rw [← hs0]; ring
      have : Cfun s0 * (1 / thetaf 0 ρ1 ρ2 - 1) ≤ Cfun s * (1 / thetaf 0 ρ1 ρ2 - 1) :=
        mul_le_mul_of_nonneg_right hCm hθinv.le
      rw [hts, ht0s] at hlow
      linarith

end RMAnalysis

end

/-! ═══════════════ part `Defs` ═══════════════ -/

section

/-!
# Ross-Macdonald SIRS-SI model with waning immunity: the definitions used by the three statements

(The definitions of the statement file, copied verbatim. The three theorems are stated in parts `T1`, `T2`, `T3`.)

The definitions `State`, `Params`, `Legal`, `InInterior`, `field`, `R0`, `EndemicEq`, `ForwardSolution`, `LyapunovStable`,
`GloballyAttracting`, `GloballyAsymptoticallyStable` and the statement T1 are those of pull request 38 (Theodore Pavlove) of
https://github.com/lefttosolve-bio/left-to-solve-biology (file Statements/ross-macdonald-waning-immunity-global-stability.lean).

Model, in the order x 0 = S_h, x 1 = I_h, x 2 = R_h, x 3 = S_v (X in our notes), x 4 = I_v (Z in our notes):
  S_h' = Lamh - betav I_v S_h - muh S_h + r2 R_h
  I_h' = betav I_v S_h - (muh + delt + r1) I_h
  R_h' = r1 I_h - (r2 + muh) R_h
  S_v' = Lamv - betah S_v I_h - muv S_v
  I_v' = betah S_v I_h - muv I_v
-/

open Set Filter Topology

namespace RossMacdonaldMain

abbrev State : Type := Fin 5 → ℝ

structure Params where
  Lamh : ℝ
  Lamv : ℝ
  betah : ℝ
  betav : ℝ
  muh : ℝ
  muv : ℝ
  delt : ℝ
  r1 : ℝ
  r2 : ℝ

/-- All parameters positive, except the disease-induced death rate, which is nonnegative. -/
def Params.Legal (P : Params) : Prop :=
  0 < P.Lamh ∧ 0 < P.Lamv ∧ 0 < P.betah ∧ 0 < P.betav ∧ 0 < P.muh ∧ 0 < P.muv ∧
    0 ≤ P.delt ∧ 0 < P.r1 ∧ 0 < P.r2

/-- As `Legal`, but the recovery rate and the waning rate may also be zero. -/
def Params.LegalNonneg (P : Params) : Prop :=
  0 < P.Lamh ∧ 0 < P.Lamv ∧ 0 < P.betah ∧ 0 < P.betav ∧ 0 < P.muh ∧ 0 < P.muv ∧
    0 ≤ P.delt ∧ 0 ≤ P.r1 ∧ 0 ≤ P.r2

def InInterior (x : State) : Prop := ∀ i : Fin 5, 0 < x i
def InOrthant (x : State) : Prop := ∀ i : Fin 5, 0 ≤ x i

noncomputable def field (P : Params) (x : State) : State :=
  ![ P.Lamh - P.betav * x 4 * x 0 - P.muh * x 0 + P.r2 * x 2,
     P.betav * x 4 * x 0 - (P.muh + P.delt + P.r1) * x 1,
     P.r1 * x 1 - (P.r2 + P.muh) * x 2,
     P.Lamv - P.betah * x 3 * x 1 - P.muv * x 3,
     P.betah * x 3 * x 1 - P.muv * x 4 ]

noncomputable def R0 (P : Params) : ℝ :=
  Real.sqrt (P.betah * P.betav * P.Lamh * P.Lamv /
    (P.muh * P.muv ^ 2 * (P.muh + P.delt + P.r1)))

/-! ## T1: the statement of pull request 38 -/

def EndemicEq (P : Params) (e : State) : Prop := field P e = 0 ∧ InInterior e

def ForwardSolution (P : Params) (x : ℝ → State) : Prop :=
  IsIntegralCurveOn x (fun _ : ℝ => field P) (Set.Ici 0) ∧ ∀ t ∈ Set.Ici (0 : ℝ), InInterior (x t)

def LyapunovStable (P : Params) (e : State) : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ d : ℝ, 0 < d ∧
    ∀ x : ℝ → State, ForwardSolution P x → dist (x 0) e < d →
      ∀ t ∈ Set.Ici (0 : ℝ), dist (x t) e < eps

def GloballyAttracting (P : Params) (e : State) : Prop :=
  ∀ x : ℝ → State, ForwardSolution P x → Filter.Tendsto x Filter.atTop (nhds e)

def GloballyAsymptoticallyStable (P : Params) (e : State) : Prop :=
  LyapunovStable P e ∧ GloballyAttracting P e

def IsSolution (P : Params) (x : ℝ → State) : Prop :=
  IsIntegralCurveOn x (fun _ : ℝ => field P) (Set.Ici 0)

def EndemicEq' (P : Params) (e : State) : Prop := field P e = 0 ∧ InOrthant e ∧ 0 < e 1

end RossMacdonaldMain

end

/-! ═══════════════ part `Equilibrium` ═══════════════ -/

section

/-!
# Part `Equilibrium`: existence and uniqueness of the endemic equilibrium (Lemma 3.1 of the note)

For parameters with `Lamh, Lamv, betah, betav, muh, muv > 0` and `delt, r1, r2 ≥ 0`:
* `field_estar`: the explicit point `estar P` is an equilibrium;
* `eq_estar`: every equilibrium with `I > 0` equals `estar P`;
* `R0_gt_one_iff`: `1 < R0 P ↔ a < K N`, and then `estar P` has `I* > 0`.
-/

open Set Filter Topology

namespace RossMacdonaldMain

/-- Positivity hypotheses common to `Legal` and `LegalNonneg`. -/
def Params.Pos (P : Params) : Prop :=
  0 < P.Lamh ∧ 0 < P.Lamv ∧ 0 < P.betah ∧ 0 < P.betav ∧ 0 < P.muh ∧ 0 < P.muv ∧
    0 ≤ P.delt ∧ 0 ≤ P.r1 ∧ 0 ≤ P.r2

lemma Params.Legal.pos {P : Params} (h : P.Legal) : P.Pos :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1.le, h.2.2.2.2.2.2.2.2.le⟩

lemma Params.LegalNonneg.pos {P : Params} (h : P.LegalNonneg) : P.Pos := h

/-- `a = μ + δ + r1`. -/
noncomputable def aP (P : Params) : ℝ := P.muh + P.delt + P.r1
/-- `b = βh/μv`. -/
noncomputable def bP (P : Params) : ℝ := P.betah / P.muv
/-- `M = Λv/μv`. -/
noncomputable def MP (P : Params) : ℝ := P.Lamv / P.muv
/-- `N = Λh/μ`. -/
noncomputable def NP (P : Params) : ℝ := P.Lamh / P.muh
/-- `K = β b M`. -/
noncomputable def KP (P : Params) : ℝ := P.betav * bP P * MP P
/-- `κ = δ/μ + r1/(μ + r2)`. -/
noncomputable def kapP (P : Params) : ℝ := P.delt / P.muh + P.r1 / (P.muh + P.r2)

noncomputable def Istar (P : Params) : ℝ :=
  (KP P * NP P - aP P) / (aP P * bP P + KP P * (1 + kapP P))
noncomputable def Zstar (P : Params) : ℝ := bP P * MP P * Istar P / (1 + bP P * Istar P)

/-- The equilibrium of Lemma 3.1. -/
noncomputable def estar (P : Params) : State :=
  ![aP P * (1 + bP P * Istar P) / KP P, Istar P, P.r1 * Istar P / (P.muh + P.r2),
    MP P - Zstar P, Zstar P]

section

lemma aP_pos {P : Params} (hP : P.Pos) : 0 < aP P := by
  obtain ⟨_, _, _, _, h5, _, h7, h8, _⟩ := hP; unfold aP; linarith
lemma bP_pos {P : Params} (hP : P.Pos) : 0 < bP P := by
  obtain ⟨_, _, h3, _, _, h6, _⟩ := hP; unfold bP; positivity
lemma MP_pos {P : Params} (hP : P.Pos) : 0 < MP P := by
  obtain ⟨_, h2, _, _, _, h6, _⟩ := hP; unfold MP; positivity
lemma NP_pos {P : Params} (hP : P.Pos) : 0 < NP P := by
  obtain ⟨h1, _, _, _, h5, _⟩ := hP; unfold NP; positivity
lemma KP_pos {P : Params} (hP : P.Pos) : 0 < KP P := by
  have := bP_pos hP; have := MP_pos hP
  obtain ⟨_, _, _, h4, _⟩ := hP; unfold KP; positivity
lemma kapP_nonneg {P : Params} (hP : P.Pos) : 0 ≤ kapP P := by
  obtain ⟨_, _, _, _, h5, _, h7, h8, h9⟩ := hP; unfold kapP
  have : 0 < P.muh + P.r2 := by linarith
  positivity
lemma den_pos {P : Params} (hP : P.Pos) : 0 < aP P * bP P + KP P * (1 + kapP P) := by
  have := aP_pos hP; have := bP_pos hP; have := KP_pos hP; have := kapP_nonneg hP
  positivity

/-- `R0 > 1` is `K N > a`. -/
lemma R0_gt_one_iff {P : Params} (hP : P.Pos) : 1 < R0 P ↔ aP P < KP P * NP P := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hP
  have ha := aP_pos ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have e : P.betah * P.betav * P.Lamh * P.Lamv / (P.muh * P.muv ^ 2 * (P.muh + P.delt + P.r1))
      = KP P * NP P / aP P := by
    unfold KP NP aP bP MP; field_simp
  unfold R0
  rw [e, Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ ha, one_mul]

lemma Istar_pos {P : Params} (hP : P.Pos) (hR : 1 < R0 P) : 0 < Istar P := by
  have := (R0_gt_one_iff hP).1 hR
  unfold Istar; exact div_pos (by linarith) (den_pos hP)

/-- The relation that defines `I*`. -/
lemma Istar_rel {P : Params} (hP : P.Pos) : Istar P * (aP P * bP P + KP P * (1 + kapP P)) = KP P * NP P - aP P := by
  unfold Istar; field_simp [(den_pos hP).ne']

lemma betah_eq {P : Params} (hP : P.Pos) : P.betah = bP P * P.muv := by
  obtain ⟨_, _, _, _, _, h6, _⟩ := hP; unfold bP; field_simp
lemma Lamv_eq {P : Params} (hP : P.Pos) : P.Lamv = MP P * P.muv := by
  obtain ⟨_, _, _, _, _, h6, _⟩ := hP; unfold MP; field_simp

/-- `estar P` is an equilibrium (when `I* > 0`). -/
theorem field_estar {P : Params} (hP : P.Pos) (hI : 0 < Istar P) : field P (estar P) = 0 := by
  have hb := bP_pos hP; have hM := MP_pos hP; have hK := KP_pos hP; have ha := aP_pos hP
  have hrel := Istar_rel hP
  have hβ := betah_eq hP
  have hΛ := Lamv_eq hP
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hP
  set I := Istar P with hIdef
  have hden : (1 + bP P * I) ≠ 0 := by positivity
  have hmu2 : P.muh + P.r2 ≠ 0 := by linarith
  have hL : P.Lamh = P.muh * (I * (aP P * bP P + KP P * (1 + kapP P)) + aP P) / KP P := by
    rw [hrel]; unfold NP; field_simp; ring
  funext k
  fin_cases k
  · simp only [field, estar, Zstar, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
    rw [← hIdef, hL]
    unfold KP kapP aP at *
    field_simp
    ring
  · simp only [field, estar, Zstar, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
    rw [← hIdef]
    unfold KP aP at *
    field_simp
    ring
  · simp only [field, estar, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, Pi.zero_apply]
    field_simp
    ring
  · simp only [field, estar, Zstar, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, Pi.zero_apply]
    rw [← hIdef, hβ, hΛ]
    field_simp
    ring
  · simp only [field, estar, Zstar, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, Pi.zero_apply]
    rw [← hIdef, hβ]
    field_simp
    ring

/-- Every equilibrium with `I > 0` is `estar P`. -/
theorem eq_estar {P : Params} (hP : P.Pos) {e : State} (he : field P e = 0) (hI : 0 < e 1) : e = estar P := by
  have hb := bP_pos hP; have hM := MP_pos hP; have hK := KP_pos hP; have ha := aP_pos hP
  have hβ := betah_eq hP
  have hΛ := Lamv_eq hP
  have hden := den_pos hP
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hP
  have e0 := congrFun he 0
  have e1 := congrFun he 1
  have e2 := congrFun he 2
  have e3 := congrFun he 3
  have e4 := congrFun he 4
  simp only [field, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.zero_apply] at e0 e1 e2 e3 e4
  rw [hβ, hΛ] at e3; rw [hβ] at e4
  have hmu2 : 0 < P.muh + P.r2 := by linarith
  -- X + Z = M
  have hXZ : P.muv * (e 3 + e 4 - MP P) = 0 := by linear_combination -e3 - e4
  have hX : e 3 = MP P - e 4 := by
    rcases mul_eq_zero.1 hXZ with h | h
    · linarith
    · linarith
  -- b X I = Z
  have hbZ : P.muv * (bP P * e 3 * e 1 - e 4) = 0 := by linear_combination e4
  have hbZ' : bP P * e 3 * e 1 = e 4 := by
    rcases mul_eq_zero.1 hbZ with h | h
    · linarith
    · linarith
  have hZ : e 4 * (1 + bP P * e 1) = bP P * MP P * e 1 := by
    rw [hX] at hbZ'; linear_combination -hbZ'
  have hZpos : 0 < e 4 := by
    have : 0 < 1 + bP P * e 1 := by positivity
    have : 0 < bP P * MP P * e 1 := by positivity
    nlinarith
  -- R = r1 I / (μ + r2)
  have hR : e 2 = P.r1 * e 1 / (P.muh + P.r2) := by
    rw [eq_div_iff hmu2.ne']; linear_combination -e2
  -- K S = a (1 + b I)
  have hS0 : P.betav * e 4 * e 0 = aP P * e 1 := by unfold aP; linear_combination e1
  have hS : KP P * e 0 = aP P * (1 + bP P * e 1) := by
    have : (KP P * e 0 - aP P * (1 + bP P * e 1)) * e 1 = 0 := by
      unfold KP
      linear_combination (-(P.betav * e 0)) * hZ + (1 + bP P * e 1) * hS0
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hS' : e 0 = aP P * (1 + bP P * e 1) / KP P := by
    rw [eq_div_iff hK.ne']; linarith
  -- the linear relation for I
  have hLam : P.Lamh = P.muh * e 0 + (P.muh + P.delt) * e 1 + P.muh * e 2 := by
    unfold aP at hS0; linear_combination e0 + e1 + e2
  have hIrel : e 1 * (aP P * bP P + KP P * (1 + kapP P)) = KP P * NP P - aP P := by
    unfold NP kapP
    rw [hLam, hS', hR]
    field_simp
    ring
  have hI1 : e 1 = Istar P := by
    unfold Istar; rw [eq_div_iff hden.ne']; exact hIrel
  have hZ1 : e 4 = Zstar P := by
    unfold Zstar; rw [← hI1]
    have : 0 < 1 + bP P * e 1 := by positivity
    rw [eq_div_iff this.ne']; exact hZ
  funext k
  fin_cases k
  · simp only [estar, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [← hI1]; exact hS'
  · simp only [estar, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact hI1
  · simp only [estar, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    rw [← hI1]; exact hR
  · simp only [estar, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    rw [← hZ1]; exact hX
  · simp only [estar, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    exact hZ1

end

/-- T1, first part: exactly one endemic equilibrium. -/
theorem existsUnique_endemic {P : Params} (hP : P.Legal) (hR : 1 < R0 P) :
    ∃! e : State, EndemicEq P e := by
  have hP' := hP.pos
  have hI := Istar_pos hP' hR
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hP
  refine ⟨estar P, ⟨field_estar hP' hI, ?_⟩, fun e he => eq_estar hP' he.1 (he.2 1)⟩
  have hb := bP_pos hP'; have hM := MP_pos hP'; have hK := KP_pos hP'; have ha := aP_pos hP'
  have hZ : 0 < Zstar P := by unfold Zstar; positivity
  have hXZ : Zstar P < MP P := by
    unfold Zstar
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hb hI, mul_pos (mul_pos hb hI) hM]
  intro k
  fin_cases k
  · simp only [estar, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; positivity
  · simp only [estar, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact hI
  · simp only [estar, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    have : 0 < P.muh + P.r2 := by linarith
    positivity
  · simp only [estar, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; linarith
  · simp only [estar, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; exact hZ

end RossMacdonaldMain

end

/-! ═══════════════ part `Ctx` ═══════════════ -/

section

/-!
# Part `Ctx`: normalised systems parametrised by their equilibrium

A normalised system (`Lamh`-scaled hosts, time in units of `1/muh`, mosquitoes scaled by `Lamv/muv`)
with an endemic equilibrium is determined by seven numbers `d, ρ1, ρ2, m, S*, I*, Z*`
(the same parametrisation as `deriv_identity` of part `AllParamsNS`):
`a = 1 + d + ρ1`, `R* = ρ1 I*/(1+ρ2)`, `X* = 1 - Z*`, `Λ = S* + a I* - ρ2 R*`,
`B = a I*/(Z* S*)`, `b = Z*/(X* I*)`, and the system is `field (c.P)` with
`Lamh = Λ, Lamv = m, betah = m b, betav = B, muh = 1, muv = m`.
-/

open Set Filter Topology

namespace RossMacdonaldMain

structure Ctx where
  d : ℝ
  ρ1 : ℝ
  ρ2 : ℝ
  m : ℝ
  Ss : ℝ
  Is : ℝ
  Zs : ℝ
  hd : 0 ≤ d
  h1 : 0 < ρ1
  h2 : 0 < ρ2
  hm : 0 < m
  hSs : 0 < Ss
  hIs : 0 < Is
  hZs : 0 < Zs
  hZs1 : Zs < 1

namespace Ctx

noncomputable def a (c : Ctx) : ℝ := 1 + c.d + c.ρ1
noncomputable def Rs (c : Ctx) : ℝ := c.ρ1 * c.Is / (1 + c.ρ2)
noncomputable def Xs (c : Ctx) : ℝ := 1 - c.Zs
noncomputable def Λ (c : Ctx) : ℝ := c.Ss + c.a * c.Is - c.ρ2 * c.Rs
noncomputable def B (c : Ctx) : ℝ := c.a * c.Is / (c.Zs * c.Ss)
noncomputable def bh (c : Ctx) : ℝ := c.Zs / (c.Xs * c.Is)

/-- The normalised parameters. -/
noncomputable def P (c : Ctx) : Params := ⟨c.Λ, c.m, c.m * c.bh, c.B, 1, c.m, c.d, c.ρ1, c.ρ2⟩

/-- The endemic equilibrium. -/
noncomputable def e (c : Ctx) : State := ![c.Ss, c.Is, c.Rs, c.Xs, c.Zs]

lemma a_pos (c : Ctx) : 0 < c.a := by unfold a; linarith [c.hd, c.h1]
lemma one_lt_a (c : Ctx) : 1 < c.a := by unfold a; linarith [c.hd, c.h1]
lemma Rs_pos (c : Ctx) : 0 < c.Rs := by unfold Rs; have := c.h1; have := c.h2; have := c.hIs; positivity
lemma Xs_pos (c : Ctx) : 0 < c.Xs := by unfold Xs; linarith [c.hZs1]
lemma Xs_lt_one (c : Ctx) : c.Xs < 1 := by unfold Xs; linarith [c.hZs]
lemma B_pos (c : Ctx) : 0 < c.B := by
  unfold B; have := c.a_pos; have := c.hIs; have := c.hZs; have := c.hSs; positivity
lemma bh_pos (c : Ctx) : 0 < c.bh := by
  unfold bh; have := c.Xs_pos; have := c.hIs; have := c.hZs; positivity
lemma Λ_pos (c : Ctx) : 0 < c.Λ := by
  unfold Λ Rs a
  have h1 := c.h1; have h2 := c.h2; have := c.hd; have := c.hIs; have := c.hSs
  have e : c.Ss + (1 + c.d + c.ρ1) * c.Is - c.ρ2 * (c.ρ1 * c.Is / (1 + c.ρ2))
      = c.Ss + c.Is * (1 + c.d) + c.ρ1 * c.Is / (1 + c.ρ2) := by
    field_simp; ring
  rw [e]; positivity

lemma P_legal (c : Ctx) : c.P.Legal :=
  ⟨c.Λ_pos, c.hm, mul_pos c.hm c.bh_pos, c.B_pos, one_pos, c.hm, c.hd, c.h1, c.h2⟩

/-- Equilibrium relations. -/
lemma B_rel (c : Ctx) : c.B * c.Zs * c.Ss = c.a * c.Is := by
  unfold B; have := c.hZs; have := c.hSs; field_simp
lemma bh_rel (c : Ctx) : c.bh * c.Xs * c.Is = c.Zs := by
  unfold bh; have := c.Xs_pos; have := c.hIs; field_simp
lemma Rs_rel (c : Ctx) : c.ρ1 * c.Is = (1 + c.ρ2) * c.Rs := by
  unfold Rs; have := c.h2; field_simp

lemma e_interior (c : Ctx) : InInterior c.e := by
  intro k
  fin_cases k
  · exact c.hSs
  · exact c.hIs
  · exact c.Rs_pos
  · exact c.Xs_pos
  · exact c.hZs

lemma field_e (c : Ctx) : field c.P c.e = 0 := by
  have hB := c.B_rel; have hb := c.bh_rel; have hR := c.Rs_rel
  funext k
  fin_cases k
  · simp only [field, P, e, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val,
      Pi.zero_apply]
    unfold Λ a at *; linear_combination -hB
  · simp only [field, P, e, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.zero_apply]
    unfold a at *; linear_combination hB
  · simp only [field, P, e, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, Pi.zero_apply]
    linear_combination hR
  · simp only [field, P, e, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, Pi.zero_apply]
    unfold Xs at *; linear_combination (-c.m) * hb
  · simp only [field, P, e, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, Pi.zero_apply]
    linear_combination c.m * hb

end Ctx

end RossMacdonaldMain

end

/-! ═══════════════ part `Transfer` ═══════════════ -/

section

/-!
# Part `Transfer`: from general parameters to the normalised system (proof plan Section 1)

`scale P x` divides hosts by `Lamh/muh` and mosquitoes by `Lamv/muv`; time is multiplied by `muh`.
* `field_normP`: `field (normP P) (scale P y) = (1/muh) • scale P (field P y)`;
* `forward_normP`: solutions are mapped to solutions of `normP P`;
* `gas_of_normP`: global asymptotic stability transfers back;
* `exists_ctx`: a normalised system with an endemic equilibrium is `c.P` with equilibrium `c.e`.
-/

open Set Filter Topology

namespace RossMacdonaldMain

noncomputable def sc (P : Params) : State :=
  ![P.muh / P.Lamh, P.muh / P.Lamh, P.muh / P.Lamh, P.muv / P.Lamv, P.muv / P.Lamv]

noncomputable def scale (P : Params) (x : State) : State := fun k => sc P k * x k

noncomputable def normP (P : Params) : Params :=
  ⟨1, P.muv / P.muh, P.betah * P.Lamh / P.muh ^ 2, P.betav * P.Lamv / (P.muv * P.muh), 1,
    P.muv / P.muh, P.delt / P.muh, P.r1 / P.muh, P.r2 / P.muh⟩

section

lemma sc_pos {P : Params} (hP : P.Pos) (k : Fin 5) : 0 < sc P k := by
  obtain ⟨h1, h2, _, _, h5, h6, _⟩ := hP
  fin_cases k <;> simp [sc] <;> positivity

lemma field_normP {P : Params} (hP : P.Pos) (y : State) :
    field (normP P) (scale P y) = fun k => (1 / P.muh) * (sc P k * field P y k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hP
  funext k
  fin_cases k <;> simp [field, normP, scale, sc] <;> field_simp

lemma normP_legal {P : Params} (hP : P.Pos) (hL : P.Legal) : (normP P).Legal := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hL
  refine ⟨one_pos, ?_, ?_, ?_, one_pos, ?_, ?_, ?_, ?_⟩ <;> simp only [normP] <;> positivity

lemma interior_scale {P : Params} (hP : P.Pos) {y : State} (hy : InInterior y) : InInterior (scale P y) :=
  fun k => mul_pos (sc_pos hP k) (hy k)

lemma endemic_normP {P : Params} (hP : P.Pos) {e : State} (he : EndemicEq P e) : EndemicEq (normP P) (scale P e) := by
  refine ⟨?_, interior_scale hP he.2⟩
  rw [field_normP hP, he.1]
  funext k; simp

lemma forward_normP {P : Params} (hP : P.Pos) {x : ℝ → State} (hx : ForwardSolution P x) :
    ForwardSolution (normP P) (fun τ => scale P (x (τ / P.muh))) := by
  have hmu : 0 < P.muh := hP.2.2.2.2.1
  refine ⟨fun τ hτ => ?_, fun τ hτ => interior_scale hP (hx.2 _ (div_nonneg hτ hmu.le))⟩
  show HasDerivWithinAt _ (field (normP P) (scale P (x (τ / P.muh)))) _ _
  have hτ' : τ / P.muh ∈ Ici (0:ℝ) := div_nonneg hτ hmu.le
  have h1 : HasDerivWithinAt x (field P (x (τ / P.muh))) (Ici 0) (τ / P.muh) := hx.1 _ hτ'
  have h2 : HasDerivWithinAt (fun τ : ℝ => τ / P.muh) (1 / P.muh) (Ici 0) τ := by
    have := (hasDerivAt_id τ).div_const P.muh
    simpa using this.hasDerivWithinAt
  rw [field_normP hP, hasDerivWithinAt_pi]
  intro k
  have h1k : HasDerivWithinAt (fun t => x t k) (field P (x (τ / P.muh)) k) (Ici 0) (τ / P.muh) :=
    hasDerivWithinAt_pi.1 h1 k
  have h3 : HasDerivWithinAt (fun τ => x (τ / P.muh) k)
      (field P (x (τ / P.muh)) k * (1 / P.muh)) (Ici 0) τ :=
    HasDerivWithinAt.comp (h := fun τ : ℝ => τ / P.muh) τ h1k h2
      (fun s hs => div_nonneg hs hmu.le)
  have h4 := h3.const_mul (sc P k)
  show HasDerivWithinAt (fun τ => sc P k * x (τ / P.muh) k)
    (1 / P.muh * (sc P k * field P (x (τ / P.muh)) k)) (Ici 0) τ
  exact h4.congr_deriv (by ring)

lemma dist_scale_le {P : Params} (hP : P.Pos) (y z : State) :
    dist (scale P y) (scale P z) ≤ max (P.muh / P.Lamh) (P.muv / P.Lamv) * dist y z := by
  have hsc := sc_pos hP
  have hmax : ∀ k, sc P k ≤ max (P.muh / P.Lamh) (P.muv / P.Lamv) := by
    intro k; fin_cases k <;> simp [sc]
  have h0 : 0 ≤ max (P.muh / P.Lamh) (P.muv / P.Lamv) := le_trans (hsc 0).le (hmax 0)
  rw [dist_pi_le_iff (mul_nonneg h0 dist_nonneg)]
  intro k
  simp only [scale, Real.dist_eq]
  rw [← mul_sub, abs_mul, abs_of_pos (hsc k)]
  exact mul_le_mul (hmax k) ((Real.dist_eq _ _).symm ▸ dist_le_pi_dist y z k) (abs_nonneg _) h0

lemma dist_le_scale {P : Params} (hP : P.Pos) (y z : State) :
    min (P.muh / P.Lamh) (P.muv / P.Lamv) * dist y z ≤ dist (scale P y) (scale P z) := by
  have hsc := sc_pos hP
  have hmin : ∀ k, min (P.muh / P.Lamh) (P.muv / P.Lamv) ≤ sc P k := by
    intro k; fin_cases k <;> simp [sc]
  have hpos : 0 < min (P.muh / P.Lamh) (P.muv / P.Lamv) := by
    obtain ⟨h1, h2, _, _, h5, h6, _⟩ := hP
    exact lt_min (by positivity) (by positivity)
  rw [mul_comm, ← le_div_iff₀ hpos, dist_pi_le_iff (div_nonneg dist_nonneg hpos.le)]
  intro k
  rw [le_div_iff₀ hpos]
  have := dist_le_pi_dist (scale P y) (scale P z) k
  simp only [scale, Real.dist_eq] at this ⊢
  rw [← mul_sub, abs_mul, abs_of_pos (hsc k)] at this
  calc |y k - z k| * min (P.muh / P.Lamh) (P.muv / P.Lamv)
      ≤ |y k - z k| * sc P k := mul_le_mul_of_nonneg_left (hmin k) (abs_nonneg _)
    _ = sc P k * |y k - z k| := mul_comm _ _
    _ ≤ _ := this

/-- Global asymptotic stability of the normalised system gives it for `P`. -/
theorem gas_of_normP {P : Params} (hP : P.Pos) {e : State} (h : GloballyAsymptoticallyStable (normP P) (scale P e)) :
    GloballyAsymptoticallyStable P e := by
  have hmu : 0 < P.muh := hP.2.2.2.2.1
  set σM := max (P.muh / P.Lamh) (P.muv / P.Lamv) with hσM
  set σm := min (P.muh / P.Lamh) (P.muv / P.Lamv) with hσm
  have hσm : 0 < σm := by
    obtain ⟨h1, h2, _, _, h5, h6, _⟩ := hP
    exact lt_min (by positivity) (by positivity)
  have hσM : 0 < σM := lt_of_lt_of_le hσm (min_le_max)
  constructor
  · intro ε hε
    obtain ⟨δ', hδ', hst⟩ := h.1 (σm * ε) (mul_pos hσm hε)
    refine ⟨δ' / σM, div_pos hδ' hσM, fun x hx h0 t ht => ?_⟩
    have hx' := forward_normP hP hx
    have h0' : dist ((fun τ => scale P (x (τ / P.muh))) 0) (scale P e) < δ' := by
      simp only [zero_div]
      calc dist (scale P (x 0)) (scale P e) ≤ σM * dist (x 0) e := dist_scale_le hP _ _
        _ < σM * (δ' / σM) := mul_lt_mul_of_pos_left h0 hσM
        _ = δ' := by field_simp
    have := hst _ hx' h0' (P.muh * t) (mul_nonneg hmu.le ht)
    simp only [mul_div_cancel_left₀ t hmu.ne'] at this
    have h2 := dist_le_scale hP (x t) e
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hσm.le]
  · intro x hx
    have hx' := forward_normP hP hx
    have hlim := h.2 _ hx'
    have hlim2 : Tendsto (fun t => scale P (x t)) atTop (𝓝 (scale P e)) := by
      have := hlim.comp (tendsto_id.const_mul_atTop hmu)
      refine this.congr fun t => ?_
      simp only [Function.comp, id]
      rw [mul_div_cancel_left₀ t hmu.ne']
    rw [Metric.tendsto_atTop] at hlim2 ⊢
    intro ε hε
    obtain ⟨T, hT⟩ := hlim2 (σm * ε) (mul_pos hσm hε)
    refine ⟨T, fun t ht => ?_⟩
    have := hT t ht
    have h2 := dist_le_scale hP (x t) e
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hσm.le]

end

lemma Params.ext' {P Q : Params} (h1 : P.Lamh = Q.Lamh) (h2 : P.Lamv = Q.Lamv)
    (h3 : P.betah = Q.betah) (h4 : P.betav = Q.betav) (h5 : P.muh = Q.muh) (h6 : P.muv = Q.muv)
    (h7 : P.delt = Q.delt) (h8 : P.r1 = Q.r1) (h9 : P.r2 = Q.r2) : P = Q := by
  cases P; cases Q; simp_all

/-- A normalised system with an endemic equilibrium is `c.P` with equilibrium `c.e`. -/
theorem exists_ctx {P' : Params} (hP' : P'.Legal) (hL : P'.Lamh = 1) (hm : P'.muh = 1)
    (hv : P'.Lamv = P'.muv) {e' : State} (he : EndemicEq P' e') :
    ∃ c : Ctx, c.P = P' ∧ c.e = e' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hP'
  have E0 := congrFun he.1 0
  have E1 := congrFun he.1 1
  have E2 := congrFun he.1 2
  have E3 := congrFun he.1 3
  have E4 := congrFun he.1 4
  simp only [field, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.zero_apply] at E0 E1 E2 E3 E4
  rw [hL, hm] at E0; rw [hm] at E1 E2; rw [hv] at E3
  have hpos := he.2
  have hp0 := hpos 0; have hp1 := hpos 1; have hp3 := hpos 3; have hp4 := hpos 4
  have hX : e' 3 = 1 - e' 4 := by
    have : P'.muv * (e' 3 + e' 4 - 1) = 0 := by linear_combination -E3 - E4
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hZ1 : e' 4 < 1 := by linarith
  refine ⟨⟨P'.delt, P'.r1, P'.r2, P'.muv, e' 0, e' 1, e' 4, h7, h8, h9, h6, hp0, hp1, hp4, hZ1⟩,
    ?_, ?_⟩
  · have hR : P'.r1 * e' 1 / (1 + P'.r2) = e' 2 := by
      rw [div_eq_iff (by linarith)]; linear_combination E2
    refine Params.ext' ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl rfl
    · simp only [Ctx.P, Ctx.Λ, Ctx.a, Ctx.Rs]; rw [hR, hL]; linear_combination -E0 - E1
    · simp only [Ctx.P]; exact hv.symm
    · simp only [Ctx.P, Ctx.bh, Ctx.Xs]; rw [← hX]; field_simp; linear_combination -E4
    · simp only [Ctx.P, Ctx.B, Ctx.a]; field_simp; linear_combination -E1
    · simp only [Ctx.P]; exact hm.symm
    · rfl
  · funext k
    fin_cases k
    · rfl
    · rfl
    · simp only [Ctx.e, Ctx.Rs]
      show P'.r1 * e' 1 / (1 + P'.r2) = e' 2
      rw [div_eq_iff (by linarith)]; linear_combination E2
    · simp only [Ctx.e, Ctx.Xs]
      show 1 - e' 4 = e' 3
      rw [hX]
    · rfl

/-- **Reduction of T1 to the normalised core.** -/
theorem T1_of_core (core : ∀ c : Ctx, GloballyAsymptoticallyStable c.P c.e) :
    ∀ P : Params, P.Legal → 1 < R0 P →
      (∃! e : State, EndemicEq P e) ∧ ∀ e : State, EndemicEq P e → GloballyAsymptoticallyStable P e := by
  intro P hP hR
  refine ⟨existsUnique_endemic hP hR, fun e he => ?_⟩
  apply gas_of_normP hP.pos
  obtain ⟨c, hc, hce⟩ := exists_ctx (normP_legal hP.pos hP) rfl rfl rfl (endemic_normP hP.pos he)
  rw [← hc, ← hce]
  exact core c

end RossMacdonaldMain

end

/-! ═══════════════ part `Coords` ═══════════════ -/

section

/-!
# Part `Coords`: coordinates, the logarithmic part of `V`, and the derivative identity

For `c : Ctx` and a state `z`: `s = S/S*`, `i = I/I*`, `Y = R/R* - 1`, `v = Z/Z*`, `x = (1-Z)/X*`,
`u = (s-1) + ζ (i - 1 + χ Y)`. `Vlog` is the logarithmic (Volterra) part of `V`.
`deriv_total`: for ANY numbers `α, Bu, b` (the derivatives of the `u`- and `Y`-parts in a piece), the
derivative of `V` along the true field (with `X` free, `T = X + Z - 1`) equals
`-(a θ F + Wrest) + pert`, `pert = a T i (X*/(1-Z) - Z*/Z)` (from `deriv_identity` of part `AllParamsNS`).
-/

open Set Filter Topology
open RossMacdonaldAllParams

namespace RossMacdonaldMain

/-- `ℓ(w) = w - 1 - ln w`. -/
noncomputable def ell (w : ℝ) : ℝ := w - 1 - Real.log w

lemma hasDerivAt_ell {w : ℝ} (hw : w ≠ 0) : HasDerivAt ell (1 - 1 / w) w := by
  have h := ((hasDerivAt_id w).sub_const 1).sub (Real.hasDerivAt_log hw)
  rw [one_div]
  exact h

lemma ell_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ ell w := by
  unfold ell; have := Real.log_le_sub_one_of_pos hw; linarith

lemma ell_eq_zero {w : ℝ} (hw : 0 < w) (h : ell w = 0) : w = 1 := by
  unfold ell at h
  by_contra hne
  have := Real.log_lt_sub_one_of_pos hw hne
  linarith

/-- `ℓ(w) ≥ -1 - ln w`, so a bound on `ℓ` gives a lower bound on `w`. -/
lemma le_of_ell_le {w K : ℝ} (hw : 0 < w) (h : ell w ≤ K) : Real.exp (-1 - K) ≤ w := by
  unfold ell at h
  have : -1 - K ≤ Real.log w := by linarith
  calc Real.exp (-1 - K) ≤ Real.exp (Real.log w) := Real.exp_le_exp.2 this
    _ = w := Real.exp_log hw

/-- The domain of `V`: `S, I > 0`, `R ≥ 0`, `0 < Z < 1`. -/
def Dom : Set State := {z | 0 < z 0 ∧ 0 < z 1 ∧ 0 ≤ z 2 ∧ 0 < z 4 ∧ z 4 < 1}

namespace Ctx

noncomputable def ζ (c : Ctx) : ℝ := c.Is / c.Ss
noncomputable def χ (c : Ctx) : ℝ := (c.d + c.ρ1) / (1 + c.ρ2)
noncomputable def cm (c : Ctx) : ℝ := c.a * c.Xs / (c.m * c.Zs)
noncomputable def ω (c : Ctx) : ℝ := 1 / (c.a * c.ζ)
noncomputable def θ (c : Ctx) : ℝ := thetaf c.d c.ρ1 c.ρ2
noncomputable def Γ (c : Ctx) : ℝ := Gamf c.d c.ρ1 c.ρ2 c.ζ
noncomputable def γ (c : Ctx) : ℝ := gamf c.d c.ρ1 c.ρ2 c.ζ
noncomputable def U (c : Ctx) : ℝ := Uf c.d c.ρ2 c.ζ
noncomputable def η (c : Ctx) : ℝ := etaf c.d c.ρ2 c.ζ

noncomputable def sC (c : Ctx) (z : State) : ℝ := z 0 / c.Ss
noncomputable def iC (c : Ctx) (z : State) : ℝ := z 1 / c.Is
noncomputable def YC (c : Ctx) (z : State) : ℝ := z 2 / c.Rs - 1
noncomputable def vC (c : Ctx) (z : State) : ℝ := z 4 / c.Zs
noncomputable def xC (c : Ctx) (z : State) : ℝ := (1 - z 4) / c.Xs
noncomputable def uC (c : Ctx) (z : State) : ℝ := (c.sC z - 1) + c.ζ * (c.iC z - 1 + c.χ * c.YC z)


noncomputable def Vlog (c : Ctx) (z : State) : ℝ :=
  ell (c.iC z) + ell (c.sC z) / c.ζ + c.cm * (c.Xs * ell (c.xC z) + c.Zs * ell (c.vC z))

noncomputable def Wrest (c : Ctx) (z : State) : ℝ :=
  c.a * (c.vC z * c.sC z / c.iC z + c.iC z / c.vC z - 2 * Real.sqrt (c.sC z))
    + c.a * c.ω * (c.sC z - 1) ^ 2 / c.sC z + c.a * (c.Zs / c.Xs) * (c.vC z - 1) ^ 2 / c.xC z

noncomputable def pert (c : Ctx) (z : State) : ℝ :=
  c.a * (z 3 + z 4 - 1) * c.iC z * (c.Xs / (1 - z 4) - c.Zs / z 4)

/-! ### positivity of the constants -/

lemma ζ_pos (c : Ctx) : 0 < c.ζ := by unfold ζ; exact div_pos c.hIs c.hSs
lemma χ_pos (c : Ctx) : 0 < c.χ := by
  unfold χ; have := c.hd; have := c.h1; have := c.h2; positivity
lemma cm_pos (c : Ctx) : 0 < c.cm := by
  unfold cm; have := c.a_pos; have := c.Xs_pos; have := c.hm; have := c.hZs; positivity
lemma ω_pos (c : Ctx) : 0 < c.ω := by unfold ω; have := c.a_pos; have := c.ζ_pos; positivity
lemma θ_pos (c : Ctx) : 0 < c.θ := by
  unfold θ thetaf; have := c.hd; have := c.h1; have := c.h2; positivity
lemma θ_lt_one (c : Ctx) : c.θ < 1 := by
  unfold θ thetaf
  have := c.hd; have := c.h1; have := c.h2
  rw [div_lt_one (by positivity)]; nlinarith [mul_pos c.h1 c.h2]
lemma Γ_pos (c : Ctx) : 0 < c.Γ := by
  unfold Γ Gamf chif; have := c.hd; have := c.h1; have := c.h2; have := c.ζ_pos; positivity
lemma γ_nonneg (c : Ctx) : 0 ≤ c.γ := by
  unfold γ gamf chif; have := c.hd; have := c.h1; have := c.h2; have := c.ζ_pos; positivity
lemma ζγ_eq (c : Ctx) : c.ζ + c.γ = c.Γ := by unfold γ Γ gamf Gamf; ring

/-! ### simple facts about the coordinates -/

lemma sC_pos (c : Ctx) {z : State} (hz : z ∈ Dom) : 0 < c.sC z := div_pos hz.1 c.hSs
lemma iC_pos (c : Ctx) {z : State} (hz : z ∈ Dom) : 0 < c.iC z := div_pos hz.2.1 c.hIs
lemma vC_pos (c : Ctx) {z : State} (hz : z ∈ Dom) : 0 < c.vC z := div_pos hz.2.2.2.1 c.hZs
lemma xC_pos (c : Ctx) {z : State} (hz : z ∈ Dom) : 0 < c.xC z :=
  div_pos (by linarith [hz.2.2.2.2]) c.Xs_pos
lemma YC_ge (c : Ctx) {z : State} (hz : z ∈ Dom) : -1 ≤ c.YC z := by
  unfold YC; have := div_nonneg hz.2.2.1 c.Rs_pos.le; linarith

/-- `s ≤ 1 + u + ζ - γ Y` (this is `I ≥ 0`). -/
lemma con (c : Ctx) {z : State} (hz : z ∈ Dom) : c.sC z ≤ 1 + c.uC z + c.ζ - c.γ * c.YC z := by
  have e : 1 + c.uC z + c.ζ - c.γ * c.YC z - c.sC z = c.ζ * c.iC z := by
    unfold uC γ gamf χ chif; ring
  have := mul_pos c.ζ_pos (c.iC_pos hz)
  linarith

/-- `u > -(1 + Γ)`. -/
lemma u_gt (c : Ctx) {z : State} (hz : z ∈ Dom) : -(1 + c.Γ) < c.uC z := by
  have e : c.uC z + (1 + c.Γ) = c.sC z + c.ζ * c.iC z + c.γ * (c.YC z + 1) := by
    unfold uC γ Γ gamf Gamf χ chif; ring
  have h1 := c.sC_pos hz
  have h2 := mul_pos c.ζ_pos (c.iC_pos hz)
  have h3 := mul_nonneg c.γ_nonneg (by linarith [c.YC_ge hz] : 0 ≤ c.YC z + 1)
  linarith

lemma Vlog_nonneg (c : Ctx) {z : State} (hz : z ∈ Dom) : 0 ≤ c.Vlog z := by
  unfold Vlog
  have := ell_nonneg (c.iC_pos hz)
  have := div_nonneg (ell_nonneg (c.sC_pos hz)) c.ζ_pos.le
  have := mul_nonneg c.Xs_pos.le (ell_nonneg (c.xC_pos hz))
  have := mul_nonneg c.hZs.le (ell_nonneg (c.vC_pos hz))
  have := c.cm_pos
  positivity

lemma Wrest_nonneg (c : Ctx) {z : State} (hz : z ∈ Dom) : 0 ≤ c.Wrest z := by
  unfold Wrest
  have hs := c.sC_pos hz; have hi := c.iC_pos hz; have hv := c.vC_pos hz; have hx := c.xC_pos hz
  have ha := c.a_pos; have hω := c.ω_pos; have hX := c.Xs_pos; have hZ := c.hZs
  have h1 : 0 ≤ c.vC z * c.sC z / c.iC z + c.iC z / c.vC z - 2 * Real.sqrt (c.sC z) := by
    have hq : Real.sqrt (c.sC z) ^ 2 = c.sC z := Real.sq_sqrt hs.le
    have e : c.vC z * c.sC z / c.iC z + c.iC z / c.vC z - 2 * Real.sqrt (c.sC z)
        = (c.vC z * Real.sqrt (c.sC z) - c.iC z) ^ 2 / (c.iC z * c.vC z) := by
      field_simp; linear_combination (-(c.vC z) ^ 2) * hq
    rw [e]; positivity
  have := mul_nonneg ha.le h1
  positivity

/-! ### derivative of the logarithmic part along a curve -/

lemma hasDerivWithinAt_Vlog (c : Ctx) {y : ℝ → State} {t dS dI dZ : ℝ}
    (hS : HasDerivWithinAt (fun t => y t 0) dS (Ici t) t)
    (hI : HasDerivWithinAt (fun t => y t 1) dI (Ici t) t)
    (hZ : HasDerivWithinAt (fun t => y t 4) dZ (Ici t) t) (hz : y t ∈ Dom) :
    HasDerivWithinAt (fun t => c.Vlog (y t))
      ((1 - 1 / c.sC (y t)) / (c.ζ * c.Ss) * dS + (1 - 1 / c.iC (y t)) / c.Is * dI
        + c.cm * (c.Xs / (1 - y t 4) - c.Zs / y t 4) * dZ) (Ici t) t := by
  have hs := c.sC_pos hz; have hi := c.iC_pos hz; have hv := c.vC_pos hz; have hx := c.xC_pos hz
  have hZ1 : 1 - y t 4 ≠ 0 := by linarith [hz.2.2.2.2]
  have hZ0 : y t 4 ≠ 0 := hz.2.2.2.1.ne'
  have ei := (hasDerivAt_ell hi.ne').comp_hasDerivWithinAt t (hI.div_const c.Is)
  have es := ((hasDerivAt_ell hs.ne').comp_hasDerivWithinAt t (hS.div_const c.Ss)).div_const c.ζ
  have ex := (hasDerivAt_ell hx.ne').comp_hasDerivWithinAt t ((hZ.const_sub 1).div_const c.Xs)
  have ev := (hasDerivAt_ell hv.ne').comp_hasDerivWithinAt t (hZ.div_const c.Zs)
  have := (ei.add es).add (((ex.const_mul c.Xs).add (ev.const_mul c.Zs)).const_mul c.cm)
  have h2 : HasDerivWithinAt (fun t => c.Vlog (y t)) _ (Ici t) t := this
  refine h2.congr_deriv ?_
  unfold sC iC xC vC
  have hXs := c.Xs_pos; have hZs := c.hZs; have hSs := c.hSs; have hIs := c.hIs
  have hζ := c.ζ_pos
  field_simp
  ring

/-! ### the derivative identity (δ > 0) -/

/-- Components of the field of `c.P`. -/
lemma field_P (c : Ctx) (z : State) :
    field c.P z 0 = c.Λ - c.B * z 4 * z 0 - 1 * z 0 + c.ρ2 * z 2 ∧
    field c.P z 1 = c.B * z 4 * z 0 - (1 + c.d + c.ρ1) * z 1 ∧
    field c.P z 2 = c.ρ1 * z 1 - (c.ρ2 + 1) * z 2 ∧
    field c.P z 3 = c.m - c.m * c.bh * z 3 * z 1 - c.m * z 3 ∧
    field c.P z 4 = c.m * c.bh * z 3 * z 1 - c.m * z 4 := by
  simp [field, P]

/-- The derivative of `u` along the field: `u' = -u - U Y`. -/
lemma du_eq (c : Ctx) (z : State) :
    field c.P z 0 / c.Ss + c.ζ * (field c.P z 1 / c.Is) + c.ζ * c.χ * (field c.P z 2 / c.Rs)
      = -c.uC z - c.U * c.YC z := by
  obtain ⟨h0, h1, h2, -, -⟩ := c.field_P z
  rw [h0, h1, h2]
  have := u_dot c.d c.ρ1 c.ρ2 c.Is c.Zs c.Ss (z 0) (z 1) (z 2) (z 4) c.hd c.h1 c.h2.le c.hIs
    c.hZs c.hSs
  simp only at this
  unfold uC sC iC YC U Uf ζ χ Λ B Rs a
  linear_combination this

/-- `Y' = (1 + ρ2)(i - 1 - Y)`, and `ζ (i - 1 - Y) = u - (s - 1) - Γ Y`. -/
lemma dY_eq (c : Ctx) (z : State) :
    field c.P z 2 / c.Rs = (1 + c.ρ2) * (c.iC z - 1 - c.YC z) ∧
      c.ζ * (c.iC z - 1 - c.YC z) = c.uC z - (c.sC z - 1) - c.Γ * c.YC z := by
  obtain ⟨-, -, h2, -, -⟩ := c.field_P z
  have hR := c.Rs_pos
  constructor
  · rw [h2]; unfold iC YC; unfold Rs at *
    have := c.h1; have := c.h2; have := c.hIs; field_simp; ring
  · unfold uC Γ Gamf chif χ; ring

/-- The right side of `deriv_identity` in the names of `Ctx`. -/
noncomputable def RHSid (c : Ctx) (α Bu b : ℝ) (z : State) : ℝ :=
  -c.a * (1 / c.sC z + c.vC z * c.sC z / c.iC z + c.iC z / c.vC z - 3
      + c.ω * (c.sC z - 1) ^ 2 / c.sC z + (c.Zs / c.Xs) * (c.vC z - 1) ^ 2 / c.xC z)
    + c.θ * c.a * (c.YC z * (1 - 1 / c.sC z) - (α + c.η * Bu) * (c.YC z + c.uC z / c.U)
      + b * ((c.uC z - (c.sC z - 1)) - c.Γ * c.YC z))

/-- `deriv_identity` of part `AllParamsNS` (field with `X = 1 - Z`), in the names of `Ctx`. -/
lemma deriv_id_ctx (c : Ctx) (hd : 0 < c.d) {z : State} (hz : z ∈ Dom) (α Bu b : ℝ) :
    (1 - 1 / c.sC z) / (c.ζ * c.Ss) * field c.P z 0 + (1 - 1 / c.iC z) / c.Is * field c.P z 1
      + c.cm * (c.Xs / (1 - z 4) - c.Zs / z 4) * (c.m * (c.bh * (1 - z 4) * z 1 - z 4))
      + c.θ * c.a * (α / c.U * (field c.P z 0 / c.Ss + c.ζ * (field c.P z 1 / c.Is)
          + c.ζ * c.χ * (field c.P z 2 / c.Rs))
        + c.ζ / (1 + c.ρ2) * (Bu * (field c.P z 0 / c.Ss + c.ζ * (field c.P z 1 / c.Is)
          + c.ζ * c.χ * (field c.P z 2 / c.Rs)) + b * (field c.P z 2 / c.Rs)))
    = c.RHSid α Bu b z := by
  obtain ⟨h0, h1, h2, -, -⟩ := c.field_P z
  have key := deriv_identity c.d c.ρ1 c.ρ2 c.m c.Is c.Zs c.Ss (z 0) (z 1) (z 2) (z 4) α Bu b
    hd c.h1 c.h2 c.hm c.hIs c.hZs c.hZs1 c.hSs hz.1 hz.2.1 hz.2.2.2.1 hz.2.2.2.2
  simp only at key
  rw [h0, h1, h2]
  unfold RHSid uC sC iC vC xC YC cm θ U η Γ ω ζ χ Λ B bh Rs a Xs
  unfold thetaf etaf Uf Gamf chif
  linear_combination key

lemma RHSid_eq (c : Ctx) {z : State} (hz : z ∈ Dom) (α Bu b : ℝ) :
    c.RHSid α Bu b z
      = -(c.a * c.θ * Fred c.θ c.η c.U c.Γ α Bu b (c.sC z) (c.uC z) (c.YC z) + c.Wrest z) := by
  have hθ := c.θ_pos.ne'
  have hs := (c.sC_pos hz).ne'
  have hv := (c.vC_pos hz).ne'
  have hi := (c.iC_pos hz).ne'
  have hx := (c.xC_pos hz).ne'
  unfold RHSid Fred Cfun Wrest
  field_simp
  ring

lemma VZ_pert (c : Ctx) {z : State} (hz : z ∈ Dom) :
    c.cm * (c.Xs / (1 - z 4) - c.Zs / z 4) * (c.m * c.bh * (z 3 + z 4 - 1) * z 1) = c.pert z := by
  have hXs := c.Xs_pos.ne'; have hZs := c.hZs.ne'; have hm := c.hm.ne'; have hIs := c.hIs.ne'
  unfold cm bh pert iC
  field_simp

/-- **The derivative identity** (`δ > 0`): the chain-rule derivative of `V_j` (with partial derivatives
`α, Bu, b` of the `u`, `Y` parts) along the true field equals `-(a θ F + Wrest) + pert`. -/
theorem deriv_total (c : Ctx) (hd : 0 < c.d) {z : State} (hz : z ∈ Dom) (α Bu b : ℝ) :
    (1 - 1 / c.sC z) / (c.ζ * c.Ss) * field c.P z 0 + (1 - 1 / c.iC z) / c.Is * field c.P z 1
      + c.cm * (c.Xs / (1 - z 4) - c.Zs / z 4) * field c.P z 4
      + c.θ * c.a * (α / c.U * (field c.P z 0 / c.Ss + c.ζ * (field c.P z 1 / c.Is)
          + c.ζ * c.χ * (field c.P z 2 / c.Rs))
        + c.ζ / (1 + c.ρ2) * (Bu * (field c.P z 0 / c.Ss + c.ζ * (field c.P z 1 / c.Is)
          + c.ζ * c.χ * (field c.P z 2 / c.Rs)) + b * (field c.P z 2 / c.Rs)))
    = -(c.a * c.θ * Fred c.θ c.η c.U c.Γ α Bu b (c.sC z) (c.uC z) (c.YC z) + c.Wrest z)
      + c.pert z := by
  have K := c.deriv_id_ctx hd hz α Bu b
  have B := c.RHSid_eq hz α Bu b
  have C := c.VZ_pert hz
  obtain ⟨-, -, -, -, h4⟩ := c.field_P z
  rw [h4]
  linear_combination K + B + C

end Ctx

end RossMacdonaldMain

end

/-! ═══════════════ part `VPos` ═══════════════ -/

section

/-!
# Part `VPos`: the Lyapunov function `V` for `δ > 0` (Section 4 of the note)

`V = Vlog + θ a (Φ(u)/U + ζ/(1+ρ2) Ψ(u, Y))`, with `Φ` and `Ψ` as in (4.1)-(4.4) of the note;
`Ψ` in pieces IVa/IVb uses `PsiA`/`PsiB` of `Analysis` (with `y = -Y`).
* `continuous_Phi`, `Phi_nonneg`; agreement of the pieces of `Ψ`, `continuousOn_Psi`, `Psi_nonneg`;
* `continuousOn_V` on `Dom`, `V_nonneg`, `V_eq_zero`.
-/

open Set Filter Topology
open RossMacdonaldAllParams RMAnalysis

namespace RossMacdonaldMain

namespace Ctx

/-- `L = 1 + √Γ`, `M = 1 + Γ` (`= k²` of the note), `Σ`. -/
noncomputable def L (c : Ctx) : ℝ := 1 + Real.sqrt c.Γ
noncomputable def Mk (c : Ctx) : ℝ := 1 + c.Γ
noncomputable def Sg (c : Ctx) : ℝ := Sigf c.d c.ρ1 c.ρ2

noncomputable def Tu (c : Ctx) (u : ℝ) : ℝ := Tf c.Γ c.Sg u
noncomputable def wu (c : Ctx) (u : ℝ) : ℝ := wf c.Γ u

noncomputable def Phipos (c : Ctx) (u : ℝ) : ℝ := c.L ^ 2 * (u / c.L - Real.log (1 + u / c.L))
noncomputable def Phineg (c : Ctx) (u : ℝ) : ℝ :=
  4 * c.Mk ^ 2 / 3 * (Real.sqrt (1 + u / c.Mk) ^ 3 - 1 - 3 / 2 * (u / c.Mk))
noncomputable def Phi (c : Ctx) (u : ℝ) : ℝ := if 0 ≤ u then c.Phipos u else c.Phineg u

noncomputable def PsiI (c : Ctx) (u Y : ℝ) : ℝ := (1 - u / c.Mk) * Y ^ 2 / 2
noncomputable def PsiII (c : Ctx) (u Y : ℝ) : ℝ := Y ^ 2 / 2 - c.Tu u ^ 2 / 2 * (1 - 1 / c.wu u ^ 2)
noncomputable def PsiIII (c : Ctx) (u Y : ℝ) : ℝ := Y ^ 2 / (2 * c.wu u ^ 2)
noncomputable def PsiIVa (c : Ctx) (u Y : ℝ) : ℝ := PsiA c.Γ u (-Y)
noncomputable def PsiIVb (c : Ctx) (u Y : ℝ) : ℝ := PsiB c.Γ u (-Y)

noncomputable def Psi (c : Ctx) (u Y : ℝ) : ℝ :=
  if u ≤ 0 then (if 0 ≤ Y then c.PsiI u Y else c.PsiIVa u Y)
  else (if Y ≤ 0 then c.PsiIVb u Y else if Y ≤ c.Tu u then c.PsiIII u Y else c.PsiII u Y)

/-- The Lyapunov function (`δ > 0`). -/
noncomputable def V (c : Ctx) (z : State) : ℝ :=
  c.Vlog z + c.θ * c.a * (c.Phi (c.uC z) / c.U + c.ζ / (1 + c.ρ2) * c.Psi (c.uC z) (c.YC z))

/-! ### constants -/

lemma L_pos (c : Ctx) : 0 < c.L := by unfold L; positivity
lemma L_ge_one (c : Ctx) : 1 ≤ c.L := by unfold L; have := Real.sqrt_nonneg c.Γ; linarith
lemma Mk_pos (c : Ctx) : 0 < c.Mk := by unfold Mk; linarith [c.Γ_pos]
lemma Sg_gt_one (c : Ctx) : 1 < c.Sg := by unfold Sg Sigf; linarith [c.hd, c.h1, c.h2]
lemma U_pos (c : Ctx) (hd : 0 < c.d) : 0 < c.U := by
  unfold U Uf; have := c.h2; have := c.ζ_pos; positivity
lemma Tu_pos (c : Ctx) {u : ℝ} (hu : 0 ≤ u) : 0 < c.Tu u := by
  unfold Tu Tf; have := c.Γ_pos; have := c.Sg_gt_one
  have : 0 < c.Sg - 1 := by linarith
  have : 0 < c.Sg := by linarith
  positivity
lemma wu_ge_one (c : Ctx) {u : ℝ} (hu : 0 ≤ u) : 1 ≤ c.wu u := wf_ge_one hu
lemma wu_pos (c : Ctx) {u : ℝ} (hu : 0 ≤ u) : 0 < c.wu u := lt_of_lt_of_le one_pos (c.wu_ge_one hu)
lemma wu_zero (c : Ctx) : c.wu 0 = 1 := by unfold wu wf; simp

/-! ### `Φ` -/

lemma Phipos_zero (c : Ctx) : c.Phipos 0 = 0 := by unfold Phipos; simp
lemma Phineg_zero (c : Ctx) : c.Phineg 0 = 0 := by unfold Phineg; simp

lemma Phi_eq_pos (c : Ctx) {u : ℝ} (hu : 0 ≤ u) : c.Phi u = c.Phipos u := by unfold Phi; simp [hu]
lemma Phi_eq_neg (c : Ctx) {u : ℝ} (hu : u ≤ 0) : c.Phi u = c.Phineg u := by
  unfold Phi
  rcases eq_or_lt_of_le hu with h | h
  · subst h; simp [c.Phipos_zero, c.Phineg_zero]
  · simp [not_le.2 h]

lemma continuousOn_Phipos (c : Ctx) : ContinuousOn c.Phipos (Ici 0) := by
  have hL := c.L_pos
  have h1 : Continuous fun u : ℝ => u / c.L := continuous_id.div_const c.L
  have h2 : Continuous fun u : ℝ => 1 + u / c.L := continuous_const.add h1
  have h3 : ContinuousOn (fun u : ℝ => Real.log (1 + u / c.L)) (Ici 0) :=
    h2.continuousOn.log (fun u hu => by
      have : 0 ≤ u / c.L := div_nonneg hu hL.le
      linarith)
  have h4 : ContinuousOn (fun u : ℝ => c.L ^ 2 * (u / c.L - Real.log (1 + u / c.L))) (Ici 0) :=
    continuousOn_const.mul (h1.continuousOn.sub h3)
  exact h4

lemma continuous_Phineg (c : Ctx) : Continuous c.Phineg := by unfold Phineg; fun_prop

lemma continuous_Phi (c : Ctx) : Continuous c.Phi := by
  rw [← continuousOn_univ]
  have h1 : ContinuousOn c.Phi (Iic 0) :=
    c.continuous_Phineg.continuousOn.congr (fun u hu => c.Phi_eq_neg hu)
  have h2 : ContinuousOn c.Phi (Ici 0) :=
    c.continuousOn_Phipos.congr (fun u hu => c.Phi_eq_pos hu)
  have := h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici
  rwa [Iic_union_Ici] at this

lemma Phipos_nonneg (c : Ctx) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ c.Phipos u := by
  have hL := c.L_pos
  unfold Phipos
  have h0 : 0 ≤ u / c.L := div_nonneg hu hL.le
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u / c.L)
  have : 0 ≤ u / c.L - Real.log (1 + u / c.L) := by linarith
  positivity

lemma Phineg_nonneg (c : Ctx) {u : ℝ} (hu : -c.Mk < u) (hu0 : u ≤ 0) : 0 ≤ c.Phineg u := by
  have hM := c.Mk_pos
  unfold Phineg
  have h1 : 0 ≤ 1 + u / c.Mk := by
    have : -1 < u / c.Mk := by rw [lt_div_iff₀ hM]; linarith
    linarith
  set r := Real.sqrt (1 + u / c.Mk) with hr
  have hr2 : r ^ 2 = 1 + u / c.Mk := Real.sq_sqrt h1
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have e : r ^ 3 - 1 - 3 / 2 * (u / c.Mk) = (r - 1) ^ 2 * (r + 1 / 2) := by
    have : u / c.Mk = r ^ 2 - 1 := by linarith
    rw [this]; ring
  rw [e]; positivity

lemma Phi_nonneg (c : Ctx) {u : ℝ} (hu : -c.Mk < u) : 0 ≤ c.Phi u := by
  rcases le_total 0 u with h | h
  · rw [c.Phi_eq_pos h]; exact c.Phipos_nonneg h
  · rw [c.Phi_eq_neg h]; exact c.Phineg_nonneg hu h

/-! ### `Ψ`: agreement of the pieces -/

lemma PsiI_zero (c : Ctx) (u : ℝ) : c.PsiI u 0 = 0 := by unfold PsiI; simp
lemma PsiIII_zero (c : Ctx) (u : ℝ) : c.PsiIII u 0 = 0 := by unfold PsiIII; simp
lemma PsiIVa_zero (c : Ctx) (u : ℝ) : c.PsiIVa u 0 = 0 := by unfold PsiIVa PsiA; simp
lemma PsiIVb_zero (c : Ctx) (u : ℝ) : c.PsiIVb u 0 = 0 := by unfold PsiIVb PsiB; simp

lemma PsiIVa_eq_IVb_zero (c : Ctx) {Y : ℝ} (hY : -1 ≤ Y) (hY0 : Y ≤ 0) : c.PsiIVa 0 Y = c.PsiIVb 0 Y := by
  unfold PsiIVa PsiIVb PsiA PsiB
  have hΓ := c.Γ_pos
  apply intervalIntegral.integral_congr
  intro z hz
  rw [Set.uIcc_of_le (by linarith : (0:ℝ) ≤ -Y)] at hz
  rw [fA_eq hΓ hz.1 (by linarith [hz.2]), fB_eq hΓ le_rfl hz.1 (by linarith [hz.2])]
  unfold Nneg Npos rf wf
  simp only [zero_div, add_zero, Real.sqrt_one, one_mul]
  congr 1
  ring

lemma PsiI_eq_III_zero (c : Ctx) (Y : ℝ) : c.PsiI 0 Y = c.PsiIII 0 Y := by
  unfold PsiI PsiIII; rw [c.wu_zero]; ring

lemma PsiI_eq_II_zero (c : Ctx) (Y : ℝ) : c.PsiI 0 Y = c.PsiII 0 Y := by
  unfold PsiI PsiII; rw [c.wu_zero]; ring

lemma PsiIII_eq_II_T (c : Ctx) (u : ℝ) (hu : 0 ≤ u) : c.PsiIII u (c.Tu u) = c.PsiII u (c.Tu u) := by
  unfold PsiIII PsiII
  have := c.wu_pos hu
  field_simp
  ring

lemma Psi_I (c : Ctx) {u Y : ℝ} (hu : u ≤ 0) (hY : 0 ≤ Y) : c.Psi u Y = c.PsiI u Y := by
  unfold Psi; simp [hu, hY]

lemma Psi_IVa (c : Ctx) {u Y : ℝ} (hu : u ≤ 0) (hY : Y ≤ 0) : c.Psi u Y = c.PsiIVa u Y := by
  unfold Psi
  simp only [hu, ↓reduceIte]
  by_cases h : 0 ≤ Y
  · have : Y = 0 := le_antisymm hY h
    subst this; simp [c.PsiI_zero, c.PsiIVa_zero]
  · simp [h]

lemma Psi_IVb (c : Ctx) {u Y : ℝ} (hu : 0 ≤ u) (hY1 : -1 ≤ Y) (hY : Y ≤ 0) :
    c.Psi u Y = c.PsiIVb u Y := by
  rcases eq_or_lt_of_le hu with h | h
  · subst h
    rw [c.Psi_IVa le_rfl hY, c.PsiIVa_eq_IVb_zero hY1 hY]
  · unfold Psi; simp [not_le.2 h, hY]

lemma Psi_III (c : Ctx) {u Y : ℝ} (hu : 0 ≤ u) (hY : 0 ≤ Y) (hYT : Y ≤ c.Tu u) :
    c.Psi u Y = c.PsiIII u Y := by
  rcases eq_or_lt_of_le hu with h | h
  · subst h; rw [c.Psi_I le_rfl hY, c.PsiI_eq_III_zero]
  · unfold Psi
    simp only [not_le.2 h, ↓reduceIte, hYT]
    by_cases h0 : Y ≤ 0
    · have : Y = 0 := le_antisymm h0 hY
      subst this; simp [c.PsiIVb_zero, c.PsiIII_zero]
    · simp [h0]

lemma Psi_II (c : Ctx) {u Y : ℝ} (hu : 0 ≤ u) (hYT : c.Tu u ≤ Y) : c.Psi u Y = c.PsiII u Y := by
  have hT := c.Tu_pos hu
  rcases eq_or_lt_of_le hu with h | h
  · subst h; rw [c.Psi_I le_rfl (by linarith), c.PsiI_eq_II_zero]
  · unfold Psi
    simp only [not_le.2 h, ↓reduceIte, not_le.2 (lt_of_lt_of_le hT hYT)]
    by_cases h1 : Y ≤ c.Tu u
    · have : Y = c.Tu u := le_antisymm h1 hYT
      subst this; simp [c.PsiIII_eq_II_T u hu]
    · simp [h1]

/-! ### `Ψ`: continuity -/

lemma continuousOn_Psi (c : Ctx) : ContinuousOn (fun p : ℝ × ℝ => c.Psi p.1 p.2) {p | -1 ≤ p.2} := by
  have hΓ := c.Γ_pos
  -- the five closed pieces in the (u, Y) plane
  have cI : ContinuousOn (fun p : ℝ × ℝ => c.Psi p.1 p.2) {p | p.1 ≤ 0 ∧ 0 ≤ p.2} := by
    refine ContinuousOn.congr (f := fun p : ℝ × ℝ => c.PsiI p.1 p.2) ?_ ?_
    · unfold PsiI; fun_prop
    · intro p hp; exact c.Psi_I hp.1 hp.2
  have cIVa : ContinuousOn (fun p : ℝ × ℝ => c.Psi p.1 p.2) {p | p.1 ≤ 0 ∧ p.2 ≤ 0} := by
    refine ContinuousOn.congr (f := fun p : ℝ × ℝ => c.PsiIVa p.1 p.2) ?_ ?_
    · unfold PsiIVa
      exact ((continuous_PsiA hΓ).comp (continuous_fst.prodMk continuous_snd.neg)).continuousOn
    · intro p hp; exact c.Psi_IVa hp.1 hp.2
  have cIVb : ContinuousOn (fun p : ℝ × ℝ => c.Psi p.1 p.2) {p | 0 ≤ p.1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 0} := by
    refine ContinuousOn.congr (f := fun p : ℝ × ℝ => c.PsiIVb p.1 p.2) ?_ ?_
    · unfold PsiIVb
      exact ((continuous_PsiB c.Γ).comp (continuous_fst.prodMk continuous_snd.neg)).continuousOn
    · intro p hp; exact c.Psi_IVb hp.1 hp.2.1 hp.2.2
  have cIII : ContinuousOn (fun p : ℝ × ℝ => c.Psi p.1 p.2)
      {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ c.Tu p.1} := by
    refine ContinuousOn.congr (f := fun p : ℝ × ℝ => c.PsiIII p.1 p.2) ?_ ?_
    · unfold PsiIII wu
      have hnum : Continuous (fun p : ℝ × ℝ => p.2 ^ 2) := by fun_prop
      have hden : Continuous (fun p : ℝ × ℝ => 2 * wf c.Γ p.1 ^ 2) := by unfold wf; fun_prop
      exact hnum.continuousOn.div hden.continuousOn (fun p hp =>
        (mul_pos two_pos (pow_pos (lt_of_lt_of_le one_pos (wf_ge_one hp.1)) 2)).ne')
    · intro p hp; exact c.Psi_III hp.1 hp.2.1 hp.2.2
  have cII : ContinuousOn (fun p : ℝ × ℝ => c.Psi p.1 p.2) {p | 0 ≤ p.1 ∧ c.Tu p.1 ≤ p.2} := by
    refine ContinuousOn.congr (f := fun p : ℝ × ℝ => c.PsiII p.1 p.2) ?_ ?_
    · unfold PsiII wu
      have h1 : Continuous (fun p : ℝ × ℝ => p.2 ^ 2 / 2) := by fun_prop
      have h2 : Continuous (fun p : ℝ × ℝ => c.Tu p.1 ^ 2 / 2) := by unfold Tu Tf; fun_prop
      have h3 : Continuous (fun p : ℝ × ℝ => wf c.Γ p.1 ^ 2) := by unfold wf; fun_prop
      have h4 : ContinuousOn (fun p : ℝ × ℝ => 1 / wf c.Γ p.1 ^ 2) {p | 0 ≤ p.1 ∧ c.Tu p.1 ≤ p.2} :=
        continuousOn_const.div h3.continuousOn (fun p hp =>
          (pow_pos (lt_of_lt_of_le one_pos (wf_ge_one hp.1)) 2).ne')
      exact h1.continuousOn.sub (h2.continuousOn.mul (continuousOn_const.sub h4))
    · intro p hp; exact c.Psi_II hp.1 hp.2
  have closed1 : IsClosed {p : ℝ × ℝ | p.1 ≤ 0 ∧ 0 ≤ p.2} :=
    (isClosed_le continuous_fst continuous_const).inter (isClosed_le continuous_const continuous_snd)
  have closed2 : IsClosed {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≤ 0} :=
    (isClosed_le continuous_fst continuous_const).inter (isClosed_le continuous_snd continuous_const)
  have closed3 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 0} :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  have hTc : Continuous fun p : ℝ × ℝ => c.Tu p.1 := by unfold Tu Tf; fun_prop
  have closed4 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ c.Tu p.1} :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd hTc))
  have closed5 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1 ∧ c.Tu p.1 ≤ p.2} :=
    (isClosed_le continuous_const continuous_fst).inter (isClosed_le hTc continuous_snd)
  have h12 := cI.union_of_isClosed cIVa closed1 closed2
  have h123 := h12.union_of_isClosed cIVb (closed1.union closed2) closed3
  have h1234 := h123.union_of_isClosed cIII ((closed1.union closed2).union closed3) closed4
  have hall := h1234.union_of_isClosed cII (((closed1.union closed2).union closed3).union closed4)
    closed5
  refine hall.mono ?_
  intro p hp
  simp only [mem_ofPred_eq] at hp
  simp only [mem_union, mem_ofPred_eq]
  rcases le_total p.1 0 with h1 | h1
  · rcases le_total 0 p.2 with h2 | h2
    · left; left; left; left; exact ⟨h1, h2⟩
    · left; left; left; right; exact ⟨h1, h2⟩
  · rcases le_total p.2 0 with h2 | h2
    · left; left; right; exact ⟨h1, hp, h2⟩
    · rcases le_total p.2 (c.Tu p.1) with h3 | h3
      · left; right; exact ⟨h1, h2, h3⟩
      · right; exact ⟨h1, h3⟩

/-! ### `Ψ ≥ 0`, and `Ψ = 0` only at `Y = 0` -/

lemma PsiA_pos (c : Ctx) {u y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) : 0 < PsiA c.Γ u y := by
  have hΓ := c.Γ_pos
  unfold PsiA
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_fA hΓ u 0 y) _ hy
  intro z hz
  rw [fA_eq hΓ hz.1.le (by linarith [hz.2])]
  exact div_pos hz.1 (lt_of_lt_of_le (qA_pos hΓ) (Nneg_ge hΓ hz.1.le (by linarith [hz.2])))

lemma PsiB_pos (c : Ctx) {u y : ℝ} (hu : 0 ≤ u) (hy : 0 < y) (hy1 : y ≤ 1) : 0 < PsiB c.Γ u y := by
  have hΓ := c.Γ_pos
  unfold PsiB
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_fB c.Γ u 0 y) _ hy
  intro z hz
  rw [fB_eq hΓ hu hz.1.le (by linarith [hz.2])]
  exact div_pos hz.1 (lt_of_lt_of_le (by norm_num) (Npos_ge hΓ hu hz.1.le (by linarith [hz.2])))

/-- `Ψ ≥ 0` on its domain, and `Ψ > 0` for `Y ≠ 0`. -/
lemma Psi_pos (c : Ctx) {u Y : ℝ} (hu : -c.Mk < u) (hY : -1 ≤ Y) (hY0 : Y ≠ 0) : 0 < c.Psi u Y := by
  have hM := c.Mk_pos
  rcases le_total u 0 with h1 | h1
  · rcases lt_or_gt_of_ne hY0 with h2 | h2
    · rw [c.Psi_IVa h1 h2.le]; unfold PsiIVa; exact c.PsiA_pos (by linarith) (by linarith)
    · rw [c.Psi_I h1 h2.le]; unfold PsiI
      have : 0 < 1 - u / c.Mk := by
        have : u / c.Mk ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hM.le
        linarith
      positivity
  · rcases lt_or_gt_of_ne hY0 with h2 | h2
    · rw [c.Psi_IVb h1 hY h2.le]; unfold PsiIVb; exact c.PsiB_pos h1 (by linarith) (by linarith)
    · rcases le_total Y (c.Tu u) with h3 | h3
      · rw [c.Psi_III h1 h2.le h3]; unfold PsiIII; have := c.wu_pos h1; positivity
      · rw [c.Psi_II h1 h3]
        have hw := c.wu_pos h1
        have hT := c.Tu_pos h1
        have key : c.PsiII u Y = (Y ^ 2 - c.Tu u ^ 2) / 2 + c.Tu u ^ 2 / (2 * c.wu u ^ 2) := by
          unfold PsiII; field_simp; ring
        rw [key]
        have h4 : 0 ≤ Y ^ 2 - c.Tu u ^ 2 := by nlinarith
        have h5 : 0 < c.Tu u ^ 2 / (2 * c.wu u ^ 2) := div_pos (pow_pos hT 2) (by positivity)
        linarith

lemma Psi_zero (c : Ctx) (u : ℝ) : c.Psi u 0 = 0 := by
  unfold Psi
  by_cases h : u ≤ 0
  · simp [h, c.PsiI_zero]
  · simp [h, c.PsiIVb_zero]

lemma Psi_nonneg (c : Ctx) {u Y : ℝ} (hu : -c.Mk < u) (hY : -1 ≤ Y) : 0 ≤ c.Psi u Y := by
  by_cases h : Y = 0
  · rw [h, c.Psi_zero]
  · exact (c.Psi_pos hu hY h).le

/-! ### `V`: continuity and positivity -/

lemma u_gt_Mk (c : Ctx) {z : State} (hz : z ∈ Dom) : -c.Mk < c.uC z := by
  have := c.u_gt hz; unfold Mk; linarith

lemma continuous_uC (c : Ctx) : Continuous c.uC := by unfold uC sC iC YC; fun_prop
lemma continuous_YC (c : Ctx) : Continuous c.YC := by unfold YC; fun_prop

lemma continuousOn_Vlog (c : Ctx) : ContinuousOn c.Vlog Dom := by
  intro z hz
  have hs := c.sC_pos hz; have hi := c.iC_pos hz; have hv := c.vC_pos hz; have hx := c.xC_pos hz
  apply ContinuousAt.continuousWithinAt
  unfold Vlog ell
  have c1 : ContinuousAt (fun z : State => c.iC z) z := by
    have : Continuous c.iC := by unfold iC; fun_prop
    exact this.continuousAt
  have c2 : ContinuousAt (fun z : State => c.sC z) z := by
    have : Continuous c.sC := by unfold sC; fun_prop
    exact this.continuousAt
  have c3 : ContinuousAt (fun z : State => c.xC z) z := by
    have : Continuous c.xC := by unfold xC; fun_prop
    exact this.continuousAt
  have c4 : ContinuousAt (fun z : State => c.vC z) z := by
    have : Continuous c.vC := by unfold vC; fun_prop
    exact this.continuousAt
  have l1 := c1.log hi.ne'
  have l2 := c2.log hs.ne'
  have l3 := c3.log hx.ne'
  have l4 := c4.log hv.ne'
  exact ((((c1.sub continuousAt_const).sub l1).add
    ((((c2.sub continuousAt_const).sub l2).div_const _))).add
    (continuousAt_const.mul ((continuousAt_const.mul ((c3.sub continuousAt_const).sub l3)).add
      (continuousAt_const.mul ((c4.sub continuousAt_const).sub l4)))))

lemma continuousOn_V (c : Ctx) : ContinuousOn c.V Dom := by
  have h1 := c.continuousOn_Vlog
  have h2 : ContinuousOn (fun z => c.Phi (c.uC z)) Dom :=
    (c.continuous_Phi.comp c.continuous_uC).continuousOn
  have h3 : ContinuousOn (fun z => c.Psi (c.uC z) (c.YC z)) Dom := by
    have := c.continuousOn_Psi.comp (c.continuous_uC.prodMk c.continuous_YC).continuousOn
      (fun z hz => by simp only [mem_ofPred_eq]; exact c.YC_ge hz)
    exact this
  unfold V
  exact h1.add (continuousOn_const.mul ((h2.div_const _).add (continuousOn_const.mul h3)))

lemma V_nonneg (c : Ctx) (hd : 0 < c.d) {z : State} (hz : z ∈ Dom) : 0 ≤ c.V z := by
  unfold V
  have := c.Vlog_nonneg hz
  have := c.Phi_nonneg (c.u_gt_Mk hz)
  have := c.Psi_nonneg (c.u_gt_Mk hz) (c.YC_ge hz)
  have := c.θ_pos; have := c.a_pos; have := c.U_pos hd; have := c.ζ_pos; have := c.h2
  positivity

/-- Each term of `V` is bounded by `V`. -/
lemma Vlog_le_V (c : Ctx) (hd : 0 < c.d) {z : State} (hz : z ∈ Dom) : c.Vlog z ≤ c.V z := by
  unfold V
  have := c.Phi_nonneg (c.u_gt_Mk hz)
  have := c.Psi_nonneg (c.u_gt_Mk hz) (c.YC_ge hz)
  have := c.θ_pos; have := c.a_pos; have := c.U_pos hd; have := c.ζ_pos; have := c.h2
  have : 0 ≤ c.θ * c.a * (c.Phi (c.uC z) / c.U + c.ζ / (1 + c.ρ2) * c.Psi (c.uC z) (c.YC z)) := by
    positivity
  linarith

/-- `V = 0` forces `s = i = v = 1` and `Y = 0`. -/
lemma V_eq_zero (c : Ctx) (hd : 0 < c.d) {z : State} (hz : z ∈ Dom) (h : c.V z = 0) :
    c.sC z = 1 ∧ c.iC z = 1 ∧ c.vC z = 1 ∧ c.YC z = 0 := by
  have hs := c.sC_pos hz; have hi := c.iC_pos hz; have hv := c.vC_pos hz; have hx := c.xC_pos hz
  have e1 := ell_nonneg hi
  have e2 := div_nonneg (ell_nonneg hs) c.ζ_pos.le
  have e3 := mul_nonneg c.Xs_pos.le (ell_nonneg hx)
  have e4 := mul_nonneg c.hZs.le (ell_nonneg hv)
  have hcm := c.cm_pos
  have hP := c.Phi_nonneg (c.u_gt_Mk hz)
  have hΨ := c.Psi_nonneg (c.u_gt_Mk hz) (c.YC_ge hz)
  have hθ := c.θ_pos; have ha := c.a_pos; have hU := c.U_pos hd; have hζ := c.ζ_pos
  have h2 := c.h2
  have t1 : 0 ≤ c.Phi (c.uC z) / c.U := div_nonneg hP hU.le
  have t2 : 0 ≤ c.ζ / (1 + c.ρ2) * c.Psi (c.uC z) (c.YC z) := by positivity
  have hθa : 0 < c.θ * c.a := mul_pos hθ ha
  unfold V Vlog at h
  have hm4 : 0 ≤ c.cm * (c.Xs * ell (c.xC z) + c.Zs * ell (c.vC z)) := by positivity
  have hrest : 0 ≤ c.θ * c.a * (c.Phi (c.uC z) / c.U + c.ζ / (1 + c.ρ2) * c.Psi (c.uC z) (c.YC z)) :=
    by positivity
  have z1 : ell (c.iC z) = 0 := by linarith
  have z2 : ell (c.sC z) / c.ζ = 0 := by linarith
  have z3 : c.cm * (c.Xs * ell (c.xC z) + c.Zs * ell (c.vC z)) = 0 := by linarith
  have z4 : c.θ * c.a * (c.Phi (c.uC z) / c.U + c.ζ / (1 + c.ρ2) * c.Psi (c.uC z) (c.YC z)) = 0 := by
    linarith
  refine ⟨ell_eq_zero hs ?_, ell_eq_zero hi z1, ell_eq_zero hv ?_, ?_⟩
  · rcases div_eq_zero_iff.1 z2 with h | h
    · exact h
    · exact absurd h hζ.ne'
  · have : c.Xs * ell (c.xC z) + c.Zs * ell (c.vC z) = 0 := by
      rcases mul_eq_zero.1 z3 with h | h
      · exact absurd h hcm.ne'
      · exact h
    have : c.Zs * ell (c.vC z) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h c.hZs.ne'
    · exact h
  · by_contra hY
    have := c.Psi_pos (c.u_gt_Mk hz) (c.YC_ge hz) hY
    have : 0 < c.ζ / (1 + c.ρ2) * c.Psi (c.uC z) (c.YC z) := by positivity
    have : 0 < c.θ * c.a * (c.Phi (c.uC z) / c.U + c.ζ / (1 + c.ρ2) * c.Psi (c.uC z) (c.YC z)) := by
      positivity
    linarith

end Ctx

end RossMacdonaldMain

end

/-! ═══════════════ part `Traj` ═══════════════ -/

section

/-!
# Part `Traj`: facts about a forward solution of `c.P`, and the eventual region (proof plan §3)

* `hasDeriv_comp`: right derivatives of the components at every `t ≥ 0`;
* `T_eq`: `T(t) = X + Z - 1 = T(0) e^{-m t}`;
* `region`: from some time on, `S, I, R ≤ Nb := Λ + 1`, `Z ≤ Zp < 1`, `I/Z ≤ Cq`, `|T| ≤ (1 - Zp)/2`.
  The constants depend only on `c` (proof plan §3, with `Nb` in place of `2`; NEW part, checked here).
-/

open Set Filter Topology
open RMTools

namespace RossMacdonaldMain

namespace Ctx

/-- `T = X + Z - 1`. -/
def Tt (x : ℝ → State) (t : ℝ) : ℝ := x t 3 + x t 4 - 1

noncomputable def Nb (c : Ctx) : ℝ := c.Λ + 1
noncomputable def βb (c : Ctx) : ℝ := c.bh * c.Nb
noncomputable def Zp (c : Ctx) : ℝ := (c.βb + 1 / 4) / (1 + c.βb)
noncomputable def cq (c : Ctx) : ℝ := c.m * c.bh * (1 - c.Zp) / 2
noncomputable def Cq (c : Ctx) : ℝ := c.B * c.Nb + (c.m + 1) ^ 2 / (4 * c.cq) + 1

lemma Nb_pos (c : Ctx) : 0 < c.Nb := by unfold Nb; linarith [c.Λ_pos]
lemma βb_pos (c : Ctx) : 0 < c.βb := by unfold βb; exact mul_pos c.bh_pos c.Nb_pos
lemma Zp_lt_one (c : Ctx) : c.Zp < 1 := by
  unfold Zp; have := c.βb_pos; rw [div_lt_one (by linarith)]; linarith
lemma Zp_pos (c : Ctx) : 0 < c.Zp := by unfold Zp; have := c.βb_pos; positivity
lemma cq_pos (c : Ctx) : 0 < c.cq := by
  unfold cq; have := c.hm; have := c.bh_pos; have := c.Zp_lt_one
  have : 0 < 1 - c.Zp := by linarith
  positivity
lemma Cq_pos (c : Ctx) : 0 < c.Cq := by
  unfold Cq; have := c.B_pos; have := c.Nb_pos; have := c.cq_pos; positivity

section traj

lemma hasDeriv_comp {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) (k : Fin 5) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => x t k) (field c.P (x t) k) (Ici t) t := by
  have h : HasDerivWithinAt x (field c.P (x t)) (Ici 0) t := hx.1 t ht
  have h' := h.mono (Ici_subset_Ici.2 ht)
  exact hasDerivWithinAt_pi.1 h' k

lemma continuousOn_x {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) :
    ContinuousOn x (Ici 0) := fun t ht => (hx.1 t ht).continuousWithinAt

lemma continuousOn_comp {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) (k : Fin 5) :
    ContinuousOn (fun t => x t k) (Ici 0) :=
  (continuous_apply k).comp_continuousOn (continuousOn_x hx)

lemma pos_comp {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) (k : Fin 5) {t : ℝ} (ht : 0 ≤ t) :
    0 < x t k := hx.2 t ht k

lemma hasDeriv_T {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (Tt x) (-c.m * Tt x t) (Ici t) t := by
  have h3 := hasDeriv_comp hx 3 ht
  have h4 := hasDeriv_comp hx 4 ht
  obtain ⟨-, -, -, e3, e4⟩ := c.field_P (x t)
  rw [e3] at h3; rw [e4] at h4
  have := (h3.add h4).sub_const 1
  unfold Tt
  exact HasDerivWithinAt.congr_deriv this (by ring)

/-- `T(t) = T(0) e^{-m t}`. -/
lemma T_eq {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) {t : ℝ} (ht : 0 ≤ t) :
    Tt x t = Tt x 0 * Real.exp (-c.m * t) := by
  set g : ℝ → ℝ := fun t => Tt x t * Real.exp (c.m * t) with hg
  have hcont : ContinuousOn g (Icc 0 t) := by
    have h1 : ContinuousOn (Tt x) (Ici 0) :=
      ((continuousOn_comp hx 3).add (continuousOn_comp hx 4)).sub continuousOn_const
    exact (h1.mono Icc_subset_Ici_self).mul (by fun_prop)
  have hder : ∀ s ∈ Ico 0 t, HasDerivWithinAt g 0 (Ici s) s := by
    intro s hs
    have h1 := hasDeriv_T hx hs.1
    have h2 : HasDerivAt (fun t => Real.exp (c.m * t)) (Real.exp (c.m * s) * c.m) s := by
      have := ((hasDerivAt_id s).const_mul c.m).exp
      simpa using this
    have := h1.mul h2.hasDerivWithinAt
    exact HasDerivWithinAt.congr_deriv this (by ring)
  have := constant_of_has_deriv_right_zero hcont hder t ⟨ht, le_rfl⟩
  simp only [hg, mul_zero, Real.exp_zero, mul_one] at this
  have e : Tt x t = Tt x t * Real.exp (c.m * t) * Real.exp (-c.m * t) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  rw [e, this]

lemma abs_T_eq {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) {t : ℝ} (ht : 0 ≤ t) :
    |Tt x t| = |Tt x 0| * Real.exp (-c.m * t) := by
  rw [T_eq hx ht, abs_mul, abs_of_pos (Real.exp_pos _)]

lemma abs_T_le {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) {t : ℝ} (ht : 0 ≤ t) : |Tt x t| ≤ |Tt x 0| := by
  rw [abs_T_eq hx ht]
  have : Real.exp (-c.m * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [c.hm]
  nlinarith [abs_nonneg (Tt x 0)]

lemma T_small {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T0, 0 ≤ T0 ∧ ∀ t, T0 ≤ t → |Tt x t| ≤ δ := by
  have hlim : Tendsto (fun t => |Tt x 0| * Real.exp (-c.m * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -c.m * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith [c.hm])
    have := (Real.tendsto_exp_atBot.comp h1).const_mul |Tt x 0|
    simpa using this
  obtain ⟨T1, hT1⟩ := (hlim.eventually (ge_mem_nhds hδ)).exists_forall_of_atTop
  refine ⟨max 0 T1, le_max_left _ _, fun t ht => ?_⟩
  rw [abs_T_eq hx (le_trans (le_max_left _ _) ht)]
  exact hT1 t (le_trans (le_max_right _ _) ht)

/-- **Eventual region.** -/
theorem region {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) : ∃ t0, 0 ≤ t0 ∧ ∀ t, t0 ≤ t →
    x t 0 ≤ c.Nb ∧ x t 1 ≤ c.Nb ∧ x t 2 ≤ c.Nb ∧ x t 4 ≤ c.Zp ∧ x t 1 / x t 4 ≤ c.Cq ∧
      |Tt x t| ≤ (1 - c.Zp) / 2 := by
  have hNb := c.Nb_pos; have hβ := c.βb_pos; have hZp := c.Zp_lt_one; have hm := c.hm
  have hbh := c.bh_pos; have hcq := c.cq_pos
  -- (a) N = S + I + R ≤ Λ + 1
  obtain ⟨T1, hT1a, hT1⟩ : ∃ T1, 0 ≤ T1 ∧ ∀ t, T1 ≤ t → x t 0 + x t 1 + x t 2 ≤ c.Λ / 1 + 1 := by
    refine comparison_eventually (f := fun t => x t 0 + x t 1 + x t 2)
      (f' := fun t => field c.P (x t) 0 + field c.P (x t) 1 + field c.P (x t) 2) one_pos
      (((continuousOn_comp hx 0).add (continuousOn_comp hx 1)).add (continuousOn_comp hx 2))
      (fun t ht => ((hasDeriv_comp hx 0 ht).add (hasDeriv_comp hx 1 ht)).add (hasDeriv_comp hx 2 ht))
      (fun t ht => ?_) one_pos
    obtain ⟨e0, e1, e2, -, -⟩ := c.field_P (x t)
    rw [e0, e1, e2]
    have := pos_comp hx 1 ht; have := c.hd
    nlinarith
  have hN : ∀ t, T1 ≤ t → x t 0 ≤ c.Nb ∧ x t 1 ≤ c.Nb ∧ x t 2 ≤ c.Nb := by
    intro t ht
    have h := hT1 t ht
    have h0 := pos_comp hx 0 (le_trans hT1a ht)
    have h1 := pos_comp hx 1 (le_trans hT1a ht)
    have h2 := pos_comp hx 2 (le_trans hT1a ht)
    unfold Nb; rw [div_one] at h
    exact ⟨by linarith, by linarith, by linarith⟩
  -- (b) |T| ≤ 1/(8β)
  obtain ⟨T2, hT2a, hT2⟩ := T_small hx (show 0 < 1 / (8 * c.βb) by positivity)
  set T12 := max T1 T2 with hT12
  have hT12a : 0 ≤ T12 := le_trans hT1a (le_max_left _ _)
  -- (c) Z ≤ Zp
  obtain ⟨T3, hT3a, hT3⟩ : ∃ T3, T12 ≤ T3 ∧ ∀ t, T3 ≤ t →
      x t 4 ≤ c.m * (c.βb + 1 / 8) / (c.m * (1 + c.βb)) + 1 / (8 * (1 + c.βb)) := by
    refine comparison_eventually (f := fun t => x t 4) (f' := fun t => field c.P (x t) 4)
      (by positivity) ((continuousOn_comp hx 4).mono (Ici_subset_Ici.2 hT12a))
      (fun t ht => hasDeriv_comp hx 4 (le_trans hT12a ht)) (fun t ht => ?_) (by positivity)
    obtain ⟨-, -, -, -, e4⟩ := c.field_P (x t)
    rw [e4]
    have ht0 : 0 ≤ t := le_trans hT12a ht
    have hI := (hN t (le_trans (le_max_left _ _) ht)).2.1
    have hTs := hT2 t (le_trans (le_max_right _ _) ht)
    have hX := pos_comp hx 3 ht0
    have hT' : x t 3 = 1 + Tt x t - x t 4 := by unfold Tt; ring
    have hTle : Tt x t ≤ 1 / (8 * c.βb) := le_trans (le_abs_self _) hTs
    have h1 : c.bh * x t 3 * x t 1 ≤ c.bh * x t 3 * c.Nb :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    have h2 : c.bh * x t 3 * c.Nb = c.βb * (1 + Tt x t - x t 4) := by unfold βb; rw [hT']; ring
    have h3 : c.βb * Tt x t ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_left hTle hβ.le
      rwa [show c.βb * (1 / (8 * c.βb)) = 1 / 8 by field_simp] at this
    nlinarith
  have hZ : ∀ t, T3 ≤ t → x t 4 ≤ c.Zp := by
    intro t ht
    have := hT3 t ht
    have e : c.m * (c.βb + 1 / 8) / (c.m * (1 + c.βb)) + 1 / (8 * (1 + c.βb)) = c.Zp := by
      unfold Zp; field_simp; ring
    linarith
  -- (d) |T| ≤ (1 - Zp)/2
  obtain ⟨T4, hT4a, hT4⟩ := T_small hx (show 0 < (1 - c.Zp) / 2 by linarith)
  set T34 := max T3 T4 with hT34
  have hT34a : 0 ≤ T34 := le_trans (le_trans hT12a hT3a) (le_max_left _ _)
  have hX : ∀ t, T34 ≤ t → (1 - c.Zp) / 2 ≤ x t 3 := by
    intro t ht
    have h1 := hZ t (le_trans (le_max_left _ _) ht)
    have h2 := hT4 t (le_trans (le_max_right _ _) ht)
    have hT' : x t 3 = 1 + Tt x t - x t 4 := by unfold Tt; ring
    have := neg_abs_le (Tt x t)
    linarith
  -- (e) q = I/Z ≤ Cq
  have hqd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => x t 1 / x t 4)
      ((field c.P (x t) 1 * x t 4 - x t 1 * field c.P (x t) 4) / x t 4 ^ 2) (Ici t) t :=
    fun t ht => (hasDeriv_comp hx 1 ht).div (hasDeriv_comp hx 4 ht) (pos_comp hx 4 ht).ne'
  obtain ⟨T5, hT5a, hT5⟩ : ∃ T5, T34 ≤ T5 ∧ ∀ t, T5 ≤ t →
      x t 1 / x t 4 ≤ (c.B * c.Nb + (c.m + 1) ^ 2 / (4 * c.cq)) / 1 + 1 := by
    refine comparison_eventually (f := fun t => x t 1 / x t 4)
      (f' := fun t => (field c.P (x t) 1 * x t 4 - x t 1 * field c.P (x t) 4) / x t 4 ^ 2) one_pos
      (((continuousOn_comp hx 1).div (continuousOn_comp hx 4)
        (fun t ht => (pos_comp hx 4 ht).ne')).mono (Ici_subset_Ici.2 hT34a))
      (fun t ht => hqd t (le_trans hT34a ht)) (fun t ht => ?_) one_pos
    have ht0 : 0 ≤ t := le_trans hT34a ht
    obtain ⟨-, e1, -, -, e4⟩ := c.field_P (x t)
    rw [e1, e4]
    have hZ0 := pos_comp hx 4 ht0
    have hI0 := pos_comp hx 1 ht0
    have hS := (hN t (le_trans (le_trans (le_max_left _ _) hT3a) (le_trans (le_max_left _ _) ht))).1
    have hXl := hX t ht
    set q := x t 1 / x t 4 with hq
    have hqpos : 0 < q := div_pos hI0 hZ0
    have e : ((c.B * x t 4 * x t 0 - (1 + c.d + c.ρ1) * x t 1) * x t 4
        - x t 1 * (c.m * c.bh * x t 3 * x t 1 - c.m * x t 4)) / x t 4 ^ 2
        = c.B * x t 0 + (c.m - (1 + c.d + c.ρ1)) * q - c.m * c.bh * x t 3 * q ^ 2 := by
      rw [hq]; field_simp; ring
    rw [e]
    have ha : 0 < 1 + c.d + c.ρ1 := by linarith [c.hd, c.h1]
    have h1 : c.B * x t 0 ≤ c.B * c.Nb := mul_le_mul_of_nonneg_left hS c.B_pos.le
    have h2 : c.cq * q ^ 2 ≤ c.m * c.bh * x t 3 * q ^ 2 := by
      unfold cq
      have : c.m * c.bh * (1 - c.Zp) / 2 = c.m * c.bh * ((1 - c.Zp) / 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXl (by positivity))
        (sq_nonneg q)
    have h3 : (c.m + 1) * q - c.cq * q ^ 2 ≤ (c.m + 1) ^ 2 / (4 * c.cq) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (2 * c.cq * q - (c.m + 1))]
    nlinarith
  refine ⟨T5, le_trans (le_trans hT34a hT5a) le_rfl, fun t ht => ?_⟩
  have htN : T1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_trans hT3a (le_max_left _ _)))
    (le_trans hT5a ht)
  have htZ : T3 ≤ t := le_trans (le_max_left _ _) (le_trans hT5a ht)
  have ht4 : T4 ≤ t := le_trans (le_max_right _ _) (le_trans hT5a ht)
  obtain ⟨h0, h1, h2⟩ := hN t htN
  refine ⟨h0, h1, h2, hZ t htZ, ?_, hT4 t ht4⟩
  have := hT5 t ht
  unfold Cq; rw [div_one] at this; exact this

end traj

end Ctx

end RossMacdonaldMain

end

/-! ═══════════════ part `Slope` ═══════════════ -/

section

/-!
# Part `Slope`: the pieces of `V` and the slope bound along a trajectory (`δ > 0`)

* `PS j`: the five closed pieces (I: `u ≤ 0 ≤ Y`; II: `0 ≤ u`, `T(u) ≤ Y`; III: `0 ≤ u`,
  `0 ≤ Y ≤ T(u)`; IVa: `u ≤ 0`, `Y ≤ 0`; IVb: `0 ≤ u`, `Y ≤ 0`), closed, covering the state space;
* `Vj j`: the smooth formula of `V` on piece `j`, `V_eq_Vj`;
* `Fj j`, `W j = a θ Fj j + Wrest`: the bound of the derivative on piece `j`
  (IVa with `J = 0`; IVb with the minimum over `J ∈ {0, J*}`);
* `slope_V`: at every time `t ≥ 0` with `Z(t) < 1` there is a piece `j` containing `x t` such that
  the right lower Dini derivative of `V(x(·))` at `t` is at most `-W j (x t) + pert (x t)`.

Pieces I-III: chain rule. Piece IVa: `u' = -u - U Y ≥ 0` there, so `u` does not decrease (or
`u = Y = 0`), and N2 bounds the change of `Ψ`. Piece IVb: N1 bounds the change of `Ψ`; the term
`max(u_t - u_z, 0)` gives `J = J*` when `u' < 0` and `J = 0` otherwise.
-/

open Set Filter Topology
open RossMacdonaldAllParams RMAnalysis RMTools

namespace RMTools

lemma tendsto_slope_of_hasDerivWithinAt {f : ℝ → ℝ} {f' t : ℝ}
    (h : HasDerivWithinAt f f' (Ici t) t) : Tendsto (slope f t) (𝓝[>] t) (𝓝 f') := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope).1 h
  rwa [show Ici t \ {t} = Ioi t by ext z; simp [lt_iff_le_and_ne]] at h1

/-- A slope bound by a convergent majorant on a frequently visited set of times. -/
lemma RSlopeLE.of_majorant {f k : ℝ → ℝ} {t D : ℝ} {p : ℝ → Prop}
    (hfr : ∃ᶠ z in 𝓝[>] t, p z) (hb : ∀ᶠ z in 𝓝[>] t, p z → slope f t z ≤ k z)
    (hk : Tendsto k (𝓝[>] t) (𝓝 D)) : RSlopeLE f t D := by
  apply RSlopeLE.of_frequently hfr
  intro r hr
  filter_upwards [hb, hk.eventually (eventually_lt_nhds hr)] with z h1 h2 hp
  exact lt_of_le_of_lt (h1 hp) h2

lemma tendsto_right_of_hasDerivWithinAt {f : ℝ → ℝ} {f' t : ℝ}
    (h : HasDerivWithinAt f f' (Ici t) t) : Tendsto f (𝓝[>] t) (𝓝 (f t)) :=
  h.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

end RMTools

namespace RossMacdonaldMain

/-- The five closed pieces. -/
inductive Pc | I | II | III | IVa | IVb
  deriving DecidableEq

instance instFintypePc : Fintype Pc :=
  ⟨{Pc.I, Pc.II, Pc.III, Pc.IVa, Pc.IVb}, fun x => by cases x <;> decide⟩

namespace Ctx

/-! ### the pieces -/

def PS (c : Ctx) : Pc → Set State
  | .I => {z | c.uC z ≤ 0 ∧ 0 ≤ c.YC z}
  | .II => {z | 0 ≤ c.uC z ∧ c.Tu (c.uC z) ≤ c.YC z}
  | .III => {z | 0 ≤ c.uC z ∧ 0 ≤ c.YC z ∧ c.YC z ≤ c.Tu (c.uC z)}
  | .IVa => {z | c.uC z ≤ 0 ∧ c.YC z ≤ 0}
  | .IVb => {z | 0 ≤ c.uC z ∧ c.YC z ≤ 0}

lemma continuous_Tu (c : Ctx) : Continuous c.Tu := by unfold Tu Tf; fun_prop

lemma isClosed_PS (c : Ctx) (j : Pc) : IsClosed (c.PS j) := by
  have hu := c.continuous_uC; have hY := c.continuous_YC
  have hT : Continuous (fun z => c.Tu (c.uC z)) := c.continuous_Tu.comp hu
  cases j
  · exact (isClosed_le hu continuous_const).inter (isClosed_le continuous_const hY)
  · exact (isClosed_le continuous_const hu).inter (isClosed_le hT hY)
  · exact (isClosed_le continuous_const hu).inter
      ((isClosed_le continuous_const hY).inter (isClosed_le hY hT))
  · exact (isClosed_le hu continuous_const).inter (isClosed_le hY continuous_const)
  · exact (isClosed_le continuous_const hu).inter (isClosed_le hY continuous_const)

lemma cover (c : Ctx) (z : State) : ∃ j, z ∈ c.PS j := by
  rcases le_total (c.uC z) 0 with hu | hu
  · rcases le_total (c.YC z) 0 with hY | hY
    · exact ⟨.IVa, show c.uC z ≤ 0 ∧ c.YC z ≤ 0 from ⟨hu, hY⟩⟩
    · exact ⟨.I, show c.uC z ≤ 0 ∧ 0 ≤ c.YC z from ⟨hu, hY⟩⟩
  · rcases le_total (c.YC z) 0 with hY | hY
    · exact ⟨.IVb, show 0 ≤ c.uC z ∧ c.YC z ≤ 0 from ⟨hu, hY⟩⟩
    · rcases le_total (c.YC z) (c.Tu (c.uC z)) with hT | hT
      · exact ⟨.III, show 0 ≤ c.uC z ∧ 0 ≤ c.YC z ∧ c.YC z ≤ c.Tu (c.uC z) from ⟨hu, hY, hT⟩⟩
      · exact ⟨.II, show 0 ≤ c.uC z ∧ c.Tu (c.uC z) ≤ c.YC z from ⟨hu, hT⟩⟩

/-! ### the formula of `V` on each piece -/

noncomputable def Vj (c : Ctx) : Pc → State → ℝ
  | .I => fun z => c.Vlog z + c.θ * c.a * (c.Phineg (c.uC z) / c.U
      + c.ζ / (1 + c.ρ2) * c.PsiI (c.uC z) (c.YC z))
  | .II => fun z => c.Vlog z + c.θ * c.a * (c.Phipos (c.uC z) / c.U
      + c.ζ / (1 + c.ρ2) * c.PsiII (c.uC z) (c.YC z))
  | .III => fun z => c.Vlog z + c.θ * c.a * (c.Phipos (c.uC z) / c.U
      + c.ζ / (1 + c.ρ2) * c.PsiIII (c.uC z) (c.YC z))
  | .IVa => fun z => c.Vlog z + c.θ * c.a * (c.Phineg (c.uC z) / c.U
      + c.ζ / (1 + c.ρ2) * c.PsiIVa (c.uC z) (c.YC z))
  | .IVb => fun z => c.Vlog z + c.θ * c.a * (c.Phipos (c.uC z) / c.U
      + c.ζ / (1 + c.ρ2) * c.PsiIVb (c.uC z) (c.YC z))

lemma V_eq_Vj (c : Ctx) {j : Pc} {z : State} (hz : z ∈ c.PS j) (hY : -1 ≤ c.YC z) : c.V z = c.Vj j z := by
  cases j
  · have h : c.uC z ≤ 0 ∧ 0 ≤ c.YC z := hz
    simp only [V, Vj]; rw [c.Phi_eq_neg h.1, c.Psi_I h.1 h.2]
  · have h : 0 ≤ c.uC z ∧ c.Tu (c.uC z) ≤ c.YC z := hz
    simp only [V, Vj]; rw [c.Phi_eq_pos h.1, c.Psi_II h.1 h.2]
  · have h : 0 ≤ c.uC z ∧ 0 ≤ c.YC z ∧ c.YC z ≤ c.Tu (c.uC z) := hz
    simp only [V, Vj]; rw [c.Phi_eq_pos h.1, c.Psi_III h.1 h.2.1 h.2.2]
  · have h : c.uC z ≤ 0 ∧ c.YC z ≤ 0 := hz
    simp only [V, Vj]; rw [c.Phi_eq_neg h.1, c.Psi_IVa h.1 h.2]
  · have h : 0 ≤ c.uC z ∧ c.YC z ≤ 0 := hz
    simp only [V, Vj]; rw [c.Phi_eq_pos h.1, c.Psi_IVb h.1 hY h.2]

/-! ### the bounds `W j` -/

/-- `J* = y (y / N₊(u, y)) / ((1 + √Γ) w(u))` with `y = -Y` (the bound for `J` in piece IVb). -/
noncomputable def Jst (c : Ctx) (z : State) : ℝ :=
  (-c.YC z) * ((-c.YC z) / Npos c.Γ (c.uC z) (-c.YC z)) / ((1 + Real.sqrt c.Γ) * wf c.Γ (c.uC z))

noncomputable def Fj (c : Ctx) : Pc → State → ℝ
  | .I => fun z => F_I c.d c.ρ1 c.ρ2 c.ζ (c.sC z) (c.uC z) (c.YC z)
  | .II => fun z => F_II c.d c.ρ1 c.ρ2 c.ζ (c.sC z) (c.uC z) (c.YC z)
  | .III => fun z => F_III c.d c.ρ1 c.ρ2 c.ζ (c.sC z) (c.uC z) (c.YC z)
  | .IVa => fun z => F_IVa c.d c.ρ1 c.ρ2 c.ζ (c.sC z) (c.uC z) (c.YC z) 0
  | .IVb => fun z => min (F_IVb c.d c.ρ1 c.ρ2 c.ζ (c.sC z) (c.uC z) (c.YC z) 0)
      (F_IVb c.d c.ρ1 c.ρ2 c.ζ (c.sC z) (c.uC z) (c.YC z) (c.Jst z))

noncomputable def W (c : Ctx) (j : Pc) (z : State) : ℝ := c.a * c.θ * c.Fj j z + c.Wrest z

/-! ### the derivative identity in the form used here -/

noncomputable def c0 (c : Ctx) : ℝ := c.θ * c.a * (c.ζ / (1 + c.ρ2))

noncomputable def duf (c : Ctx) (z : State) : ℝ :=
  field c.P z 0 / c.Ss + c.ζ * (field c.P z 1 / c.Is) + c.ζ * c.χ * (field c.P z 2 / c.Rs)

noncomputable def dYf (c : Ctx) (z : State) : ℝ := field c.P z 2 / c.Rs

/-- Derivative of `Vlog + θ a Φ(u)/U` when `Φ' = α`. -/
noncomputable def dG (c : Ctx) (α : ℝ) (z : State) : ℝ :=
  (1 - 1 / c.sC z) / (c.ζ * c.Ss) * field c.P z 0 + (1 - 1 / c.iC z) / c.Is * field c.P z 1
    + c.cm * (c.Xs / (1 - z 4) - c.Zs / z 4) * field c.P z 4 + c.θ * c.a * (α / c.U * c.duf z)

lemma c0_pos (c : Ctx) : 0 < c.c0 := by
  unfold c0; have := c.θ_pos; have := c.a_pos; have := c.ζ_pos; have := c.h2; positivity

lemma total_id (c : Ctx) (hd : 0 < c.d) {z : State} (hz : z ∈ Dom) (α Bu b : ℝ) :
    c.dG α z + c.c0 * (Bu * c.duf z + b * c.dYf z)
      = -(c.a * c.θ * Fred c.θ c.η c.U c.Γ α Bu b (c.sC z) (c.uC z) (c.YC z) + c.Wrest z)
        + c.pert z := by
  rw [← c.deriv_total hd hz α Bu b]; unfold dG duf dYf c0; ring

lemma duf_eq (c : Ctx) (z : State) : c.duf z = -c.uC z - c.U * c.YC z := c.du_eq z

/-! ### derivatives of `Φ` -/

lemma hasDerivAt_Phineg (c : Ctx) {u : ℝ} (hu : -c.Mk < u) : HasDerivAt c.Phineg (alphaneg c.Γ u) u := by
  have hM := c.Mk_pos
  have hr : 0 < 1 + u / c.Mk := by
    have : 1 + u / c.Mk = (c.Mk + u) / c.Mk := by field_simp
    rw [this]; exact div_pos (by linarith) hM
  exact (hasDerivAt_Aneg c.Mk u hM hr).congr_deriv (by unfold alphaneg rf Mk; ring)

lemma hasDerivAt_Phipos (c : Ctx) {u : ℝ} (hu : 0 ≤ u) : HasDerivAt c.Phipos (alphapos c.Γ u) u := by
  have hL := c.L_pos
  have hw : 0 < 1 + u / c.L := by have : 0 ≤ u / c.L := div_nonneg hu hL.le; linarith
  exact (hasDerivAt_Apos c.L u hL hw).congr_deriv (by unfold alphapos wf L; ring)

/-! ### derivatives of `Ψ` in pieces I-III along a curve `(u(s), Y(s))` -/

section curve

lemma hasDeriv_PsiI (c : Ctx) {uf Yf : ℝ → ℝ} {t du dY : ℝ} (hu : HasDerivWithinAt uf du (Ici t) t)
    (hY : HasDerivWithinAt Yf dY (Ici t) t) :
    HasDerivWithinAt (fun s => c.PsiI (uf s) (Yf s))
      ((-Yf t ^ 2 / (2 * (1 + c.Γ))) * du + ((1 - uf t / (1 + c.Γ)) * Yf t) * dY) (Ici t) t := by
  have h := (((hu.div_const c.Mk).const_sub 1).fun_mul (hY.fun_pow 2)).div_const 2
  unfold PsiI
  refine h.congr_deriv ?_
  have hM := c.Mk_pos
  unfold Mk at hM ⊢
  push_cast
  field_simp

lemma hasDeriv_wu (c : Ctx) {uf : ℝ → ℝ} {t du : ℝ} (hu : HasDerivWithinAt uf du (Ici t) t) :
    HasDerivWithinAt (fun s => c.wu (uf s)) (du / c.L) (Ici t) t := by
  unfold wu wf L
  exact (hu.div_const (1 + Real.sqrt c.Γ)).const_add 1

lemma hasDeriv_PsiIII (c : Ctx) {uf Yf : ℝ → ℝ} {t du dY : ℝ} (hu : HasDerivWithinAt uf du (Ici t) t)
    (hY : HasDerivWithinAt Yf dY (Ici t) t)
    (hu0 : 0 ≤ uf t) :
    HasDerivWithinAt (fun s => c.PsiIII (uf s) (Yf s))
      ((-Yf t ^ 2 / ((1 + Real.sqrt c.Γ) * wf c.Γ (uf t) ^ 3)) * du
        + (Yf t / wf c.Γ (uf t) ^ 2) * dY) (Ici t) t := by
  have hw := c.wu_pos hu0
  have hL := c.L_pos
  have h := (hY.fun_pow 2).fun_div ((c.hasDeriv_wu hu).fun_pow 2 |>.const_mul 2) (by positivity)
  unfold PsiIII
  refine h.congr_deriv ?_
  change _ = (-Yf t ^ 2 / (c.L * c.wu (uf t) ^ 3)) * du + (Yf t / c.wu (uf t) ^ 2) * dY
  have hw0 := hw.ne'; have hL0 := hL.ne'
  push_cast
  field_simp
  ring

lemma hasDeriv_Tu (c : Ctx) {uf : ℝ → ℝ} {t du : ℝ} (hu : HasDerivWithinAt uf du (Ici t) t) (hu0 : 0 ≤ uf t) :
    HasDerivWithinAt (fun s => c.Tu (uf s)) (c.Tu (uf t) / (1 + uf t) * du) (Ici t) t := by
  have hG := c.Γ_pos; have hS := c.Sg_gt_one
  have h := (((hu.const_add 1).const_mul 2).mul_const c.Sg).div_const (c.Γ * (c.Sg - 1))
  unfold Tu Tf
  refine h.congr_deriv ?_
  have h1 : (1 + uf t) ≠ 0 := by linarith
  have h2 : c.Sg - 1 ≠ 0 := by linarith
  have h3 : c.Γ ≠ 0 := hG.ne'
  field_simp

lemma hasDeriv_PsiII (c : Ctx) {uf Yf : ℝ → ℝ} {t du dY : ℝ} (hu : HasDerivWithinAt uf du (Ici t) t)
    (hY : HasDerivWithinAt Yf dY (Ici t) t)
    (hu0 : 0 ≤ uf t) :
    HasDerivWithinAt (fun s => c.PsiII (uf s) (Yf s))
      ((-(Tf c.Γ c.Sg (uf t)) * (Tf c.Γ c.Sg (uf t) / (1 + uf t)) * (1 - 1 / wf c.Γ (uf t) ^ 2)
          - Tf c.Γ c.Sg (uf t) ^ 2 / ((1 + Real.sqrt c.Γ) * wf c.Γ (uf t) ^ 3)) * du
        + Yf t * dY) (Ici t) t := by
  have hw := c.wu_pos hu0
  have hL := c.L_pos
  have hT := c.hasDeriv_Tu hu hu0
  have hW := c.hasDeriv_wu hu
  have h := ((hY.fun_pow 2).div_const 2).fun_sub (((hT.fun_pow 2).div_const 2).fun_mul
    ((hasDerivWithinAt_const t (Ici t) (1 : ℝ)).fun_sub
      ((hasDerivWithinAt_const t (Ici t) (1 : ℝ)).fun_div (hW.fun_pow 2) (by positivity))))
  unfold PsiII
  refine h.congr_deriv ?_
  change _ = (-(c.Tu (uf t)) * (c.Tu (uf t) / (1 + uf t)) * (1 - 1 / c.wu (uf t) ^ 2)
          - c.Tu (uf t) ^ 2 / (c.L * c.wu (uf t) ^ 3)) * du + Yf t * dY
  have hw0 := hw.ne'; have hL0 := hL.ne'
  have h1 : (1 + uf t) ≠ 0 := by linarith
  push_cast
  field_simp
  ring

end curve

/-! ### along a trajectory -/

section traj

lemma YC_traj {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) {s : ℝ} (hs : 0 ≤ s) : -1 ≤ c.YC (x s) := by
  have h2 := pos_comp hx 2 hs; have hR := c.Rs_pos
  unfold YC
  have : 0 ≤ x s 2 / c.Rs := div_nonneg h2.le hR.le
  linarith

lemma mem_Dom {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) {t : ℝ} (ht : 0 ≤ t) (h4 : x t 4 < 1) :
    x t ∈ Dom :=
  ⟨pos_comp hx 0 ht, pos_comp hx 1 ht, (pos_comp hx 2 ht).le, pos_comp hx 4 ht, h4⟩

lemma hasDeriv_uC {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => c.uC (x s)) (c.duf (x t)) (Ici t) t := by
  have h0 := hasDeriv_comp hx 0 ht
  have h1 := hasDeriv_comp hx 1 ht
  have h2 := hasDeriv_comp hx 2 ht
  have h := ((h0.div_const c.Ss).sub_const 1).add
    ((((h1.div_const c.Is).sub_const 1).add (((h2.div_const c.Rs).sub_const 1).const_mul c.χ)).const_mul
      c.ζ)
  unfold uC sC iC YC
  refine h.congr_deriv ?_
  unfold duf; ring

lemma hasDeriv_YC {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => c.YC (x s)) (c.dYf (x t)) (Ici t) t := by
  unfold YC dYf
  exact ((hasDeriv_comp hx 2 ht).div_const c.Rs).sub_const 1

lemma hasDeriv_G {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) {t : ℝ} (ht : 0 ≤ t) (hxD : x t ∈ Dom)
    {Ph : ℝ → ℝ} {α : ℝ}
    (hPh : HasDerivAt Ph α (c.uC (x t))) :
    HasDerivWithinAt (fun s => c.Vlog (x s) + c.θ * c.a * (Ph (c.uC (x s)) / c.U))
      (c.dG α (x t)) (Ici t) t := by
  have h1 := c.hasDerivWithinAt_Vlog (hasDeriv_comp hx 0 ht) (hasDeriv_comp hx 1 ht)
    (hasDeriv_comp hx 4 ht) hxD
  have h2 : HasDerivWithinAt (fun s => c.θ * c.a * (Ph (c.uC (x s)) / c.U))
      (c.θ * c.a * (α * c.duf (x t) / c.U)) (Ici t) t :=
    ((hPh.comp_hasDerivWithinAt_of_eq t (hasDeriv_uC hx ht) rfl).div_const c.U).const_mul (c.θ * c.a)
  have h3 := h1.fun_add h2
  have e : c.dG α (x t) = (1 - 1 / c.sC (x t)) / (c.ζ * c.Ss) * field c.P (x t) 0
      + (1 - 1 / c.iC (x t)) / c.Is * field c.P (x t) 1
      + c.cm * (c.Xs / (1 - x t 4) - c.Zs / x t 4) * field c.P (x t) 4
      + c.θ * c.a * (α * c.duf (x t) / c.U) := by
    unfold dG; generalize c.duf (x t) = D; ring
  rw [e]; exact h3

/-- The common form: `Vj = G + c0 Ψ_j`. -/
lemma hasDeriv_Vj_of {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) {t : ℝ} (ht : 0 ≤ t) (hxD : x t ∈ Dom)
    {Ph : ℝ → ℝ} {Ps : ℝ → ℝ → ℝ}
    {α Bu b : ℝ} (hPh : HasDerivAt Ph α (c.uC (x t)))
    (hPs : HasDerivWithinAt (fun s => Ps (c.uC (x s)) (c.YC (x s)))
      (Bu * c.duf (x t) + b * c.dYf (x t)) (Ici t) t) :
    HasDerivWithinAt (fun s => c.Vlog (x s) + c.θ * c.a * (Ph (c.uC (x s)) / c.U
        + c.ζ / (1 + c.ρ2) * Ps (c.uC (x s)) (c.YC (x s))))
      (c.dG α (x t) + c.c0 * (Bu * c.duf (x t) + b * c.dYf (x t))) (Ici t) t := by
  have h := (hasDeriv_G hx ht hxD hPh).fun_add (hPs.const_mul c.c0)
  exact h.congr (fun s _ => by unfold c0; ring) (by unfold c0; ring)

/-- The slope bound on a piece where `V` has a derivative. -/
lemma rslope_of_hasDeriv {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) {j : Pc} {t D : ℝ} (ht : 0 ≤ t)
    (hfr : ∃ᶠ z in 𝓝[>] t, x z ∈ c.PS j) (hxt : x t ∈ c.PS j)
    (hd : HasDerivWithinAt (fun s => c.Vj j (x s)) D (Ici t) t) :
    RSlopeLE (fun s => c.V (x s)) t D := by
  refine RSlopeLE.of_majorant (k := slope (fun s => c.Vj j (x s)) t) hfr ?_
    (tendsto_slope_of_hasDerivWithinAt hd)
  filter_upwards [self_mem_nhdsWithin] with z hz hzP
  have hz0 : 0 ≤ z := le_trans ht (le_of_lt hz)
  apply le_of_eq
  simp only [slope_def_field]
  rw [c.V_eq_Vj hzP (YC_traj hx hz0), c.V_eq_Vj hxt (YC_traj hx ht)]

lemma rslope_I {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) (hd : 0 < c.d) {t : ℝ} (ht : 0 ≤ t)
    (hxD : x t ∈ Dom)
    (hfr : ∃ᶠ z in 𝓝[>] t, x z ∈ c.PS .I) (hxt : x t ∈ c.PS .I) :
    RSlopeLE (fun s => c.V (x s)) t (-(c.W .I (x t)) + c.pert (x t)) := by
  have hP := c.hasDerivAt_Phineg (c.u_gt_Mk hxD)
  have hPs := c.hasDeriv_PsiI (hasDeriv_uC hx ht) (hasDeriv_YC hx ht)
  have h := hasDeriv_Vj_of hx ht hxD hP hPs
  rw [c.total_id hd hxD] at h
  exact rslope_of_hasDeriv hx ht hfr hxt h

lemma rslope_II {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) (hd : 0 < c.d) {t : ℝ} (ht : 0 ≤ t)
    (hxD : x t ∈ Dom)
    (hfr : ∃ᶠ z in 𝓝[>] t, x z ∈ c.PS .II) (hxt : x t ∈ c.PS .II) :
    RSlopeLE (fun s => c.V (x s)) t (-(c.W .II (x t)) + c.pert (x t)) := by
  have hu0 : 0 ≤ c.uC (x t) := hxt.1
  have hP := c.hasDerivAt_Phipos hu0
  have hPs := c.hasDeriv_PsiII (hasDeriv_uC hx ht) (hasDeriv_YC hx ht) hu0
  have h := hasDeriv_Vj_of hx ht hxD hP hPs
  rw [c.total_id hd hxD] at h
  exact rslope_of_hasDeriv hx ht hfr hxt h

lemma rslope_III {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) (hd : 0 < c.d) {t : ℝ} (ht : 0 ≤ t)
    (hxD : x t ∈ Dom)
    (hfr : ∃ᶠ z in 𝓝[>] t, x z ∈ c.PS .III) (hxt : x t ∈ c.PS .III) :
    RSlopeLE (fun s => c.V (x s)) t (-(c.W .III (x t)) + c.pert (x t)) := by
  have hu0 : 0 ≤ c.uC (x t) := hxt.1
  have hP := c.hasDerivAt_Phipos hu0
  have hPs := c.hasDeriv_PsiIII (hasDeriv_uC hx ht) (hasDeriv_YC hx ht) hu0
  have h := hasDeriv_Vj_of hx ht hxD hP hPs
  rw [c.total_id hd hxD] at h
  exact rslope_of_hasDeriv hx ht hfr hxt h

end traj

end Ctx

end RossMacdonaldMain

end

/-! ═══════════════ part `Slope2` ═══════════════ -/

section

/-!
# Part `Slope2`: pieces IVa, IVb and the combined slope bound `slope_V`
-/

open Set Filter Topology
open RossMacdonaldAllParams RMAnalysis RMTools

namespace RossMacdonaldMain

namespace Ctx

section traj

/-- Piece IVa (`u ≤ 0`, `Y ≤ 0`): there `u' = -u - U Y ≥ 0`, so N2 applies (or `u = Y = 0`). -/
lemma rslope_IVa {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) (hd : 0 < c.d) {t : ℝ} (ht : 0 ≤ t)
    (hxD : x t ∈ Dom)
    (hfr : ∃ᶠ z in 𝓝[>] t, x z ∈ c.PS .IVa) (hxt : x t ∈ c.PS .IVa) :
    RSlopeLE (fun s => c.V (x s)) t (-(c.W .IVa (x t)) + c.pert (x t)) := by
  have hΓ := c.Γ_pos
  have hxt' : c.uC (x t) ≤ 0 ∧ c.YC (x t) ≤ 0 := hxt
  have hYt := YC_traj hx ht
  have hu : HasDerivWithinAt (fun s => c.uC (x s)) (c.duf (x t)) (Ici t) t := hasDeriv_uC hx ht
  have hy : HasDerivWithinAt (fun s => -c.YC (x s)) (-c.dYf (x t)) (Ici t) t :=
    (hasDeriv_YC hx ht).neg
  have hG : HasDerivWithinAt (fun s => c.Vlog (x s) + c.θ * c.a * (c.Phineg (c.uC (x s)) / c.U))
      (c.dG (alphaneg c.Γ (c.uC (x t))) (x t)) (Ici t) t :=
    hasDeriv_G hx ht hxD (c.hasDerivAt_Phineg (c.u_gt_Mk hxD))
  have hut : Tendsto (fun s => c.uC (x s)) (𝓝[>] t) (𝓝 (c.uC (x t))) :=
    tendsto_right_of_hasDerivWithinAt hu
  have hyt : Tendsto (fun s => -c.YC (x s)) (𝓝[>] t) (𝓝 (-c.YC (x t))) :=
    tendsto_right_of_hasDerivWithinAt hy
  have hfA : Tendsto (fun z => fA c.Γ (c.uC (x z)) (-c.YC (x z))) (𝓝[>] t)
      (𝓝 (fA c.Γ (c.uC (x t)) (-c.YC (x t)))) :=
    by have h := ((continuous_fA hΓ).tendsto (c.uC (x t), -c.YC (x t))).comp (hut.prodMk_nhds hyt)
       exact h
  have hk := (tendsto_slope_of_hasDerivWithinAt hG).add
    (((tendsto_slope_of_hasDerivWithinAt hy).mul hfA).const_mul c.c0)
  have hy0 : 0 ≤ -c.YC (x t) := by linarith [hxt'.2]
  have hy1 : -c.YC (x t) ≤ 1 := by linarith
  have hval : c.dG (alphaneg c.Γ (c.uC (x t))) (x t)
      + c.c0 * (-c.dYf (x t) * fA c.Γ (c.uC (x t)) (-c.YC (x t)))
      = -(c.W .IVa (x t)) + c.pert (x t) := by
    rw [fA_eq hΓ hy0 hy1]
    have e := c.total_id hd hxD (alphaneg c.Γ (c.uC (x t))) (-0)
      (c.YC (x t) / Nneg c.Γ (c.uC (x t)) (-c.YC (x t)))
    have e2 : c.dG (alphaneg c.Γ (c.uC (x t))) (x t)
        + c.c0 * (-c.dYf (x t) * (-c.YC (x t) / Nneg c.Γ (c.uC (x t)) (-c.YC (x t))))
        = c.dG (alphaneg c.Γ (c.uC (x t))) (x t) + c.c0 * (-0 * c.duf (x t)
          + c.YC (x t) / Nneg c.Γ (c.uC (x t)) (-c.YC (x t)) * c.dYf (x t)) := by ring
    rw [e2, e]; rfl
  rw [← hval]
  -- `u` does not decrease near `t`, or `u = Y = 0` at `t`
  have hev : ∀ᶠ z in 𝓝[>] t, c.uC (x t) ≤ c.uC (x z) ∨ (c.uC (x t) = 0 ∧ c.YC (x t) = 0) := by
    by_cases hpos : 0 < c.duf (x t)
    · filter_upwards [eventually_slope_gt_of_hasDerivWithinAt hu hpos, self_mem_nhdsWithin]
        with z h1 h2
      left
      rw [slope_def_field] at h1
      have h3 : 0 < z - t := sub_pos.2 h2
      have := (div_pos_iff_of_pos_right h3).1 h1
      linarith
    · refine Eventually.of_forall (fun _ => Or.inr ?_)
      have hdu := c.duf_eq (x t)
      have hU := c.U_pos hd
      have h2 : 0 ≤ -(c.U * c.YC (x t)) := by nlinarith [hxt'.2]
      have h3 : c.duf (x t) ≤ 0 := not_lt.1 hpos
      have hu0 : c.uC (x t) = 0 := by linarith [hxt'.1]
      refine ⟨hu0, ?_⟩
      have : c.U * c.YC (x t) = 0 := by linarith [hxt'.1]
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hU.ne'
      · exact h
  refine RSlopeLE.of_majorant hfr ?_ hk
  filter_upwards [hev, self_mem_nhdsWithin] with z hz hzt hzP
  have hz0 : 0 ≤ z := le_trans ht (le_of_lt hzt)
  have hzP' : c.uC (x z) ≤ 0 ∧ c.YC (x z) ≤ 0 := hzP
  have hYz := YC_traj hx hz0
  have hyz0 : 0 ≤ -c.YC (x z) := by linarith [hzP'.2]
  have hyz1 : -c.YC (x z) ≤ 1 := by linarith
  have hb : PsiA c.Γ (c.uC (x z)) (-c.YC (x z)) - PsiA c.Γ (c.uC (x t)) (-c.YC (x t))
      ≤ (-c.YC (x z) - -c.YC (x t)) * fA c.Γ (c.uC (x z)) (-c.YC (x z)) := by
    rcases hz with h | ⟨h1, h2⟩
    · exact PsiA_diff_le hΓ h hy0 hy1 hyz0 hyz1
    · rw [h2]
      have : PsiA c.Γ (c.uC (x t)) (-0) = 0 := by unfold PsiA; simp
      rw [this, neg_zero, sub_zero, sub_zero]
      exact PsiA_le_of_zero hΓ hyz0 hyz1
  have hzt' : 0 < z - t := sub_pos.2 hzt
  have eV : slope (fun s => c.V (x s)) t z
      = slope (fun s => c.Vlog (x s) + c.θ * c.a * (c.Phineg (c.uC (x s)) / c.U)) t z
        + c.c0 * ((PsiA c.Γ (c.uC (x z)) (-c.YC (x z)) - PsiA c.Γ (c.uC (x t)) (-c.YC (x t)))
          / (z - t)) := by
    simp only [slope_def_field]
    rw [c.V_eq_Vj hzP hYz, c.V_eq_Vj hxt hYt]
    simp only [Vj, PsiIVa, c0]
    ring
  rw [eV]
  have h5 : (PsiA c.Γ (c.uC (x z)) (-c.YC (x z)) - PsiA c.Γ (c.uC (x t)) (-c.YC (x t))) / (z - t)
      ≤ slope (fun s => -c.YC (x s)) t z * fA c.Γ (c.uC (x z)) (-c.YC (x z)) := by
    rw [slope_def_field, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hb hzt'.le
  have := mul_le_mul_of_nonneg_left h5 c.c0_pos.le
  linarith

/-- Piece IVb (`u ≥ 0`, `Y ≤ 0`): N1; the term `max(u_t - u_z, 0)` gives `J ∈ {0, J*}`. -/
lemma rslope_IVb {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) (hd : 0 < c.d) {t : ℝ} (ht : 0 ≤ t)
    (hxD : x t ∈ Dom)
    (hfr : ∃ᶠ z in 𝓝[>] t, x z ∈ c.PS .IVb) (hxt : x t ∈ c.PS .IVb) :
    RSlopeLE (fun s => c.V (x s)) t (-(c.W .IVb (x t)) + c.pert (x t)) := by
  have hΓ := c.Γ_pos
  have hxt' : 0 ≤ c.uC (x t) ∧ c.YC (x t) ≤ 0 := hxt
  have hYt := YC_traj hx ht
  have hu : HasDerivWithinAt (fun s => c.uC (x s)) (c.duf (x t)) (Ici t) t := hasDeriv_uC hx ht
  have hy : HasDerivWithinAt (fun s => -c.YC (x s)) (-c.dYf (x t)) (Ici t) t :=
    (hasDeriv_YC hx ht).neg
  have hG : HasDerivWithinAt (fun s => c.Vlog (x s) + c.θ * c.a * (c.Phipos (c.uC (x s)) / c.U))
      (c.dG (alphapos c.Γ (c.uC (x t))) (x t)) (Ici t) t :=
    hasDeriv_G hx ht hxD (c.hasDerivAt_Phipos hxt'.1)
  have hut : Tendsto (fun s => c.uC (x s)) (𝓝[>] t) (𝓝 (c.uC (x t))) :=
    tendsto_right_of_hasDerivWithinAt hu
  have hyt : Tendsto (fun s => -c.YC (x s)) (𝓝[>] t) (𝓝 (-c.YC (x t))) :=
    tendsto_right_of_hasDerivWithinAt hy
  have hfB1 : Tendsto (fun z => fB c.Γ (c.uC (x z)) (-c.YC (x z))) (𝓝[>] t)
      (𝓝 (fB c.Γ (c.uC (x t)) (-c.YC (x t)))) :=
    by have h := ((continuous_fB c.Γ).tendsto (c.uC (x t), -c.YC (x t))).comp (hut.prodMk_nhds hyt)
       exact h
  have hfB2 : Tendsto (fun z => fB c.Γ (c.uC (x z)) (-c.YC (x t))) (𝓝[>] t)
      (𝓝 (fB c.Γ (c.uC (x t)) (-c.YC (x t)))) :=
    by have h := ((continuous_fB c.Γ).tendsto (c.uC (x t), -c.YC (x t))).comp
         (hut.prodMk_nhds (tendsto_const_nhds (x := -c.YC (x t))))
       exact h
  have hmax : Tendsto (fun z => max (-slope (fun s => c.uC (x s)) t z) 0) (𝓝[>] t)
      (𝓝 (max (-c.duf (x t)) 0)) :=
    (tendsto_slope_of_hasDerivWithinAt hu).neg.max tendsto_const_nhds
  set Lw := (1 + Real.sqrt c.Γ) * wf c.Γ (c.uC (x t)) with hLw
  have hk := (tendsto_slope_of_hasDerivWithinAt hG).add
    ((((tendsto_slope_of_hasDerivWithinAt hy).mul hfB1).add
      ((hmax.div_const Lw).mul (hfB2.const_mul (-c.YC (x t))))).const_mul c.c0)
  have hy0 : 0 ≤ -c.YC (x t) := by linarith [hxt'.2]
  have hy1 : -c.YC (x t) ≤ 1 := by linarith
  have hval : c.dG (alphapos c.Γ (c.uC (x t))) (x t)
      + c.c0 * (-c.dYf (x t) * fB c.Γ (c.uC (x t)) (-c.YC (x t))
        + max (-c.duf (x t)) 0 / Lw * (-c.YC (x t) * fB c.Γ (c.uC (x t)) (-c.YC (x t))))
      ≤ -(c.W .IVb (x t)) + c.pert (x t) := by
    rw [fB_eq hΓ hxt'.1 hy0 hy1]
    have haθ : 0 < c.a * c.θ := mul_pos c.a_pos c.θ_pos
    have hW : c.W .IVb (x t) = c.a * c.θ * min
        (F_IVb c.d c.ρ1 c.ρ2 c.ζ (c.sC (x t)) (c.uC (x t)) (c.YC (x t)) 0)
        (F_IVb c.d c.ρ1 c.ρ2 c.ζ (c.sC (x t)) (c.uC (x t)) (c.YC (x t)) (c.Jst (x t)))
        + c.Wrest (x t) := rfl
    rw [hW]
    rcases lt_or_ge (c.duf (x t)) 0 with hneg | hnn
    · rw [max_eq_left (by linarith : (0:ℝ) ≤ -c.duf (x t))]
      have e := c.total_id hd hxD (alphapos c.Γ (c.uC (x t))) (-c.Jst (x t))
        (c.YC (x t) / Npos c.Γ (c.uC (x t)) (-c.YC (x t)))
      have e2 : c.dG (alphapos c.Γ (c.uC (x t))) (x t)
          + c.c0 * (-c.dYf (x t) * (-c.YC (x t) / Npos c.Γ (c.uC (x t)) (-c.YC (x t)))
            + -c.duf (x t) / Lw * (-c.YC (x t) * (-c.YC (x t) / Npos c.Γ (c.uC (x t)) (-c.YC (x t)))))
          = c.dG (alphapos c.Γ (c.uC (x t))) (x t) + c.c0 * (-c.Jst (x t) * c.duf (x t)
            + c.YC (x t) / Npos c.Γ (c.uC (x t)) (-c.YC (x t)) * c.dYf (x t)) := by
        rw [hLw]; unfold Jst; ring
      rw [e2, e]
      have hF : Fred c.θ c.η c.U c.Γ (alphapos c.Γ (c.uC (x t))) (-c.Jst (x t))
          (c.YC (x t) / Npos c.Γ (c.uC (x t)) (-c.YC (x t))) (c.sC (x t)) (c.uC (x t)) (c.YC (x t))
          = F_IVb c.d c.ρ1 c.ρ2 c.ζ (c.sC (x t)) (c.uC (x t)) (c.YC (x t)) (c.Jst (x t)) := rfl
      rw [hF]
      have := mul_le_mul_of_nonneg_left (min_le_right
        (F_IVb c.d c.ρ1 c.ρ2 c.ζ (c.sC (x t)) (c.uC (x t)) (c.YC (x t)) 0)
        (F_IVb c.d c.ρ1 c.ρ2 c.ζ (c.sC (x t)) (c.uC (x t)) (c.YC (x t)) (c.Jst (x t)))) haθ.le
      linarith
    · rw [max_eq_right (by linarith : -c.duf (x t) ≤ 0)]
      have e := c.total_id hd hxD (alphapos c.Γ (c.uC (x t))) (-0)
        (c.YC (x t) / Npos c.Γ (c.uC (x t)) (-c.YC (x t)))
      have e2 : c.dG (alphapos c.Γ (c.uC (x t))) (x t)
          + c.c0 * (-c.dYf (x t) * (-c.YC (x t) / Npos c.Γ (c.uC (x t)) (-c.YC (x t)))
            + 0 / Lw * (-c.YC (x t) * (-c.YC (x t) / Npos c.Γ (c.uC (x t)) (-c.YC (x t)))))
          = c.dG (alphapos c.Γ (c.uC (x t))) (x t) + c.c0 * (-0 * c.duf (x t)
            + c.YC (x t) / Npos c.Γ (c.uC (x t)) (-c.YC (x t)) * c.dYf (x t)) := by ring
      rw [e2, e]
      have hF : Fred c.θ c.η c.U c.Γ (alphapos c.Γ (c.uC (x t))) (-0)
          (c.YC (x t) / Npos c.Γ (c.uC (x t)) (-c.YC (x t))) (c.sC (x t)) (c.uC (x t)) (c.YC (x t))
          = F_IVb c.d c.ρ1 c.ρ2 c.ζ (c.sC (x t)) (c.uC (x t)) (c.YC (x t)) 0 := rfl
      rw [hF]
      have := mul_le_mul_of_nonneg_left (min_le_left
        (F_IVb c.d c.ρ1 c.ρ2 c.ζ (c.sC (x t)) (c.uC (x t)) (c.YC (x t)) 0)
        (F_IVb c.d c.ρ1 c.ρ2 c.ζ (c.sC (x t)) (c.uC (x t)) (c.YC (x t)) (c.Jst (x t)))) haθ.le
      linarith
  refine RSlopeLE.mono (RSlopeLE.of_majorant hfr ?_ hk) hval
  filter_upwards [self_mem_nhdsWithin] with z hzt hzP
  have hz0 : 0 ≤ z := le_trans ht (le_of_lt hzt)
  have hzP' : 0 ≤ c.uC (x z) ∧ c.YC (x z) ≤ 0 := hzP
  have hYz := YC_traj hx hz0
  have hyz0 : 0 ≤ -c.YC (x z) := by linarith [hzP'.2]
  have hyz1 : -c.YC (x z) ≤ 1 := by linarith
  have hb := PsiB_diff_le hΓ hxt'.1 hzP'.1 hy0 hy1 hyz0 hyz1
  have hzt' : 0 < z - t := sub_pos.2 hzt
  have eV : slope (fun s => c.V (x s)) t z
      = slope (fun s => c.Vlog (x s) + c.θ * c.a * (c.Phipos (c.uC (x s)) / c.U)) t z
        + c.c0 * ((PsiB c.Γ (c.uC (x z)) (-c.YC (x z)) - PsiB c.Γ (c.uC (x t)) (-c.YC (x t)))
          / (z - t)) := by
    simp only [slope_def_field]
    rw [c.V_eq_Vj hzP hYz, c.V_eq_Vj hxt hYt]
    simp only [Vj, PsiIVb, c0]
    ring
  rw [eV]
  have hmx : max (-slope (fun s => c.uC (x s)) t z) 0
      = max (c.uC (x t) - c.uC (x z)) 0 / (z - t) := by
    rw [slope_def_field, ← max_div_div_right hzt'.le, zero_div]
    congr 1; ring
  have h5 : (PsiB c.Γ (c.uC (x z)) (-c.YC (x z)) - PsiB c.Γ (c.uC (x t)) (-c.YC (x t))) / (z - t)
      ≤ slope (fun s => -c.YC (x s)) t z * fB c.Γ (c.uC (x z)) (-c.YC (x z))
        + max (-slope (fun s => c.uC (x s)) t z) 0 / Lw
          * (-c.YC (x t) * fB c.Γ (c.uC (x z)) (-c.YC (x t))) := by
    rw [hmx, slope_def_field]
    calc _ ≤ ((-c.YC (x z) - -c.YC (x t)) * fB c.Γ (c.uC (x z)) (-c.YC (x z))
          + max (c.uC (x t) - c.uC (x z)) 0 / Lw
            * (-c.YC (x t) * fB c.Γ (c.uC (x z)) (-c.YC (x t)))) / (z - t) :=
          div_le_div_of_nonneg_right hb hzt'.le
      _ = _ := by ring
  have := mul_le_mul_of_nonneg_left h5 c.c0_pos.le
  linarith

/-- **S4.** The slope bound along a trajectory (`δ > 0`). -/
theorem slope_V {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) (hd : 0 < c.d) {t : ℝ} (ht : 0 ≤ t)
    (h4 : x t 4 < 1) :
    ∃ j, x t ∈ c.PS j ∧ RSlopeLE (fun s => c.V (x s)) t (-(c.W j (x t)) + c.pert (x t)) := by
  have hxD := mem_Dom hx ht h4
  have hy : Tendsto x (𝓝[>] t) (𝓝 (x t)) :=
    ((hx.1 t ht).continuousWithinAt.tendsto).mono_left
      (nhdsWithin_mono _ (fun z hz => le_trans ht (le_of_lt hz)))
  obtain ⟨j, hj, hfr⟩ := exists_good_piece x c.PS t c.isClosed_PS
    (Eventually.of_forall fun z => c.cover (x z)) hy
  refine ⟨j, hj, ?_⟩
  cases j
  · exact rslope_I hx hd ht hxD hfr hj
  · exact rslope_II hx hd ht hxD hfr hj
  · exact rslope_III hx hd ht hxD hfr hj
  · exact rslope_IVa hx hd ht hxD hfr hj
  · exact rslope_IVb hx hd ht hxD hfr hj

end traj

end Ctx

end RossMacdonaldMain

end

/-! ═══════════════ part `WProp` ═══════════════ -/

section

/-!
# Part `WProp`: properties of the bounds `W j` (`δ > 0`)

* `continuousAt_W`: `W j` is continuous at every point of `Dom ∩ PS j`;
* `W_nonneg`: `W j ≥ 0` on `Dom ∩ PS j`;
* `W_pos`: `W j > 0` on `Dom ∩ PS j` except where `s = i = v = 1` and `Y = 0`.

Positivity uses the theorems `F_I_pos`, …, `F_IVb_pos` on the CLOSED pieces.
-/

open Set Filter Topology
open RossMacdonaldAllParams RMAnalysis RMTools

namespace RossMacdonaldMain

namespace Ctx

@[fun_prop] lemma cont_wf (Γ : ℝ) : Continuous (fun u => wf Γ u) := by unfold wf; fun_prop
@[fun_prop] lemma cont_Nneg (Γ : ℝ) : Continuous (fun p : ℝ × ℝ => Nneg Γ p.1 p.2) :=
  continuous_Nneg Γ
@[fun_prop] lemma cont_Npos (Γ : ℝ) : Continuous (fun p : ℝ × ℝ => Npos Γ p.1 p.2) :=
  continuous_Npos Γ
@[fun_prop] lemma cont_sC (c : Ctx) : Continuous (fun z => c.sC z) := by unfold sC; fun_prop
@[fun_prop] lemma cont_iC (c : Ctx) : Continuous (fun z => c.iC z) := by unfold iC; fun_prop
@[fun_prop] lemma cont_vC (c : Ctx) : Continuous (fun z => c.vC z) := by unfold vC; fun_prop
@[fun_prop] lemma cont_xC (c : Ctx) : Continuous (fun z => c.xC z) := by unfold xC; fun_prop
@[fun_prop] lemma cont_uC (c : Ctx) : Continuous (fun z => c.uC z) := c.continuous_uC
@[fun_prop] lemma cont_YC (c : Ctx) : Continuous (fun z => c.YC z) := c.continuous_YC

lemma Sg_def (c : Ctx) : c.Sg = Sigf c.d c.ρ1 c.ρ2 := rfl

@[fun_prop] lemma cont_Tf (Γ S : ℝ) : Continuous (fun u => Tf Γ S u) := by unfold Tf; fun_prop

lemma continuousAt_Fred {θ η U Γ : ℝ} {α Bu b s u Y : State → ℝ} {z : State} (hθ : θ ≠ 0)
    (hU : U ≠ 0) (hα : ContinuousAt α z) (hB : ContinuousAt Bu z) (hb : ContinuousAt b z)
    (hs : ContinuousAt s z) (hu : ContinuousAt u z) (hY : ContinuousAt Y z) (hs0 : s z ≠ 0) :
    ContinuousAt (fun z => Fred θ η U Γ (α z) (Bu z) (b z) (s z) (u z) (Y z)) z := by
  unfold Fred Cfun
  fun_prop (disch := with_reducible assumption)

lemma continuousAt_Wrest (c : Ctx) {z : State} (hz : z ∈ Dom) : ContinuousAt c.Wrest z := by
  have hs : c.sC z ≠ 0 := (c.sC_pos hz).ne'
  have hi : c.iC z ≠ 0 := (c.iC_pos hz).ne'
  have hv : c.vC z ≠ 0 := (c.vC_pos hz).ne'
  have hx : c.xC z ≠ 0 := (c.xC_pos hz).ne'
  unfold Wrest
  fun_prop (disch := with_reducible assumption)

section cont

lemma cF_I (c : Ctx) (hd : 0 < c.d) {z : State} (hz : z ∈ Dom) : ContinuousAt (c.Fj .I) z := by
  have hs : c.sC z ≠ 0 := (c.sC_pos hz).ne'
  have hθ : thetaf c.d c.ρ1 c.ρ2 ≠ 0 := c.θ_pos.ne'
  have hU : Uf c.d c.ρ2 c.ζ ≠ 0 := (c.U_pos hd).ne'
  have hΓ : 0 < Gamf c.d c.ρ1 c.ρ2 c.ζ := c.Γ_pos
  have hM : 1 + Gamf c.d c.ρ1 c.ρ2 c.ζ ≠ 0 := by linarith
  have h2 : (2 * (1 + Gamf c.d c.ρ1 c.ρ2 c.ζ)) ≠ 0 := by positivity
  have cα : ContinuousAt (fun z => alphaneg (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z)) z := by
    unfold alphaneg rf; fun_prop (disch := with_reducible assumption)
  have cB : ContinuousAt (fun z => -c.YC z ^ 2 / (2 * (1 + Gamf c.d c.ρ1 c.ρ2 c.ζ))) z := by
    fun_prop (disch := with_reducible assumption)
  have cb : ContinuousAt (fun z => (1 - c.uC z / (1 + Gamf c.d c.ρ1 c.ρ2 c.ζ)) * c.YC z) z := by
    fun_prop (disch := with_reducible assumption)
  exact continuousAt_Fred hθ hU cα cB cb (cont_sC c).continuousAt (cont_uC c).continuousAt
    (cont_YC c).continuousAt hs

lemma cF_II (c : Ctx) (hd : 0 < c.d) {z : State} (hz : z ∈ Dom) (hu0 : 0 ≤ c.uC z) : ContinuousAt (c.Fj .II) z := by
  have hs : c.sC z ≠ 0 := (c.sC_pos hz).ne'
  have hθ : thetaf c.d c.ρ1 c.ρ2 ≠ 0 := c.θ_pos.ne'
  have hU : Uf c.d c.ρ2 c.ζ ≠ 0 := (c.U_pos hd).ne'
  have hL : 1 + Real.sqrt (Gamf c.d c.ρ1 c.ρ2 c.ζ) ≠ 0 := (L_pos _).ne'
  have hw : wf (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z) ≠ 0 := (c.wu_pos hu0).ne'
  have hw2 : wf (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z) ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hw3 : (1 + Real.sqrt (Gamf c.d c.ρ1 c.ρ2 c.ζ)) * wf (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z) ^ 3 ≠ 0 :=
    mul_ne_zero hL (pow_ne_zero 3 hw)
  have hu1 : 1 + c.uC z ≠ 0 := by linarith
  have cu : ContinuousAt c.uC z := (cont_uC c).continuousAt
  have cα : ContinuousAt (fun z => alphapos (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z)) z := by
    unfold alphapos; fun_prop (disch := with_reducible assumption)
  have cT : ContinuousAt (fun z => Tf (Gamf c.d c.ρ1 c.ρ2 c.ζ) (Sigf c.d c.ρ1 c.ρ2) (c.uC z)) z := by
    fun_prop
  have cw : ContinuousAt (fun z => wf (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z)) z := by fun_prop
  have cden : ContinuousAt (fun z => 1 + c.uC z) z := by fun_prop
  have c1 : ContinuousAt (fun z => Tf (Gamf c.d c.ρ1 c.ρ2 c.ζ) (Sigf c.d c.ρ1 c.ρ2) (c.uC z)
      / (1 + c.uC z)) z := cT.div cden hu1
  have cw2 : ContinuousAt (fun z => 1 / wf (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z) ^ 2) z :=
    (continuousAt_const (y := (1:ℝ))).div (cw.pow 2) hw2
  have cw3 : ContinuousAt (fun z => Tf (Gamf c.d c.ρ1 c.ρ2 c.ζ) (Sigf c.d c.ρ1 c.ρ2) (c.uC z) ^ 2
      / ((1 + Real.sqrt (Gamf c.d c.ρ1 c.ρ2 c.ζ)) * wf (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z) ^ 3)) z :=
    (cT.pow 2).div ((continuousAt_const (y := 1 + Real.sqrt (Gamf c.d c.ρ1 c.ρ2 c.ζ))).mul
      (cw.pow 3)) hw3
  have cB := ((cT.neg.mul c1).mul ((continuousAt_const (y := (1:ℝ))).sub cw2)).sub cw3
  exact continuousAt_Fred hθ hU cα cB (cont_YC c).continuousAt (cont_sC c).continuousAt cu
    (cont_YC c).continuousAt hs

lemma cF_III (c : Ctx) (hd : 0 < c.d) {z : State} (hz : z ∈ Dom) (hu0 : 0 ≤ c.uC z) : ContinuousAt (c.Fj .III) z := by
  have hs : c.sC z ≠ 0 := (c.sC_pos hz).ne'
  have hθ : thetaf c.d c.ρ1 c.ρ2 ≠ 0 := c.θ_pos.ne'
  have hU : Uf c.d c.ρ2 c.ζ ≠ 0 := (c.U_pos hd).ne'
  have hL : 1 + Real.sqrt (Gamf c.d c.ρ1 c.ρ2 c.ζ) ≠ 0 := (L_pos _).ne'
  have hw : wf (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z) ≠ 0 := (c.wu_pos hu0).ne'
  have hw2 : wf (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z) ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hw3 : (1 + Real.sqrt (Gamf c.d c.ρ1 c.ρ2 c.ζ)) * wf (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z) ^ 3 ≠ 0 :=
    mul_ne_zero hL (pow_ne_zero 3 hw)
  have cα : ContinuousAt (fun z => alphapos (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z)) z := by
    unfold alphapos; fun_prop (disch := with_reducible assumption)
  have cw : ContinuousAt (fun z => wf (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z)) z := by fun_prop
  have cY : ContinuousAt c.YC z := (cont_YC c).continuousAt
  have cB : ContinuousAt (fun z => -c.YC z ^ 2
      / ((1 + Real.sqrt (Gamf c.d c.ρ1 c.ρ2 c.ζ)) * wf (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z) ^ 3)) z :=
    (cY.pow 2).neg.div ((continuousAt_const (y := 1 + Real.sqrt (Gamf c.d c.ρ1 c.ρ2 c.ζ))).mul
      (cw.pow 3)) hw3
  have cb : ContinuousAt (fun z => c.YC z / wf (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z) ^ 2) z :=
    cY.div (cw.pow 2) hw2
  exact continuousAt_Fred hθ hU cα cB cb (cont_sC c).continuousAt (cont_uC c).continuousAt cY hs

lemma cF_IVa (c : Ctx) (hd : 0 < c.d) {z : State} (hz : z ∈ Dom) (hj : z ∈ c.PS .IVa) :
    ContinuousAt (c.Fj .IVa) z := by
  have hs : c.sC z ≠ 0 := (c.sC_pos hz).ne'
  have hθ : thetaf c.d c.ρ1 c.ρ2 ≠ 0 := c.θ_pos.ne'
  have hU : Uf c.d c.ρ2 c.ζ ≠ 0 := (c.U_pos hd).ne'
  have hΓ : 0 < Gamf c.d c.ρ1 c.ρ2 c.ζ := c.Γ_pos
  have hM : 1 + Gamf c.d c.ρ1 c.ρ2 c.ζ ≠ 0 := by linarith
  have hj' : c.uC z ≤ 0 ∧ c.YC z ≤ 0 := hj
  have hY1 := c.YC_ge hz
  have hNn : Nneg (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z) (-c.YC z) ≠ 0 :=
    (lt_of_lt_of_le (qA_pos hΓ) (Nneg_ge hΓ (by linarith [hj'.2]) (by linarith))).ne'
  have cα : ContinuousAt (fun z => alphaneg (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z)) z := by
    unfold alphaneg rf; fun_prop (disch := with_reducible assumption)
  have cN : ContinuousAt (fun z => Nneg (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z) (-c.YC z)) z := by fun_prop
  have cY : ContinuousAt c.YC z := (cont_YC c).continuousAt
  have cb : ContinuousAt (fun z => c.YC z / Nneg (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z) (-c.YC z)) z :=
    cY.div cN hNn
  exact continuousAt_Fred (Bu := fun _ => -0) hθ hU cα continuousAt_const cb
    (cont_sC c).continuousAt (cont_uC c).continuousAt cY hs

lemma cF_IVb (c : Ctx) (hd : 0 < c.d) {z : State} (hz : z ∈ Dom) (hj : z ∈ c.PS .IVb) :
    ContinuousAt (c.Fj .IVb) z := by
  have hs : c.sC z ≠ 0 := (c.sC_pos hz).ne'
  have hθ : thetaf c.d c.ρ1 c.ρ2 ≠ 0 := c.θ_pos.ne'
  have hU : Uf c.d c.ρ2 c.ζ ≠ 0 := (c.U_pos hd).ne'
  have hΓ : 0 < Gamf c.d c.ρ1 c.ρ2 c.ζ := c.Γ_pos
  have hL : 1 + Real.sqrt (Gamf c.d c.ρ1 c.ρ2 c.ζ) ≠ 0 := (L_pos _).ne'
  have hj' : 0 ≤ c.uC z ∧ c.YC z ≤ 0 := hj
  have hY1 := c.YC_ge hz
  have hw : wf (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z) ≠ 0 := (c.wu_pos hj'.1).ne'
  have hLw : (1 + Real.sqrt (Gamf c.d c.ρ1 c.ρ2 c.ζ)) * wf (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z) ≠ 0 :=
    mul_ne_zero hL hw
  have hNp : Npos (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z) (-c.YC z) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 3)
      (Npos_ge hΓ hj'.1 (by linarith [hj'.2]) (by linarith))).ne'
  have cα : ContinuousAt (fun z => alphapos (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z)) z := by
    unfold alphapos; fun_prop (disch := with_reducible assumption)
  have cN : ContinuousAt (fun z => Npos (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z) (-c.YC z)) z := by fun_prop
  have cw : ContinuousAt (fun z => wf (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z)) z := by fun_prop
  have cY : ContinuousAt c.YC z := (cont_YC c).continuousAt
  have cb : ContinuousAt (fun z => c.YC z / Npos (Gamf c.d c.ρ1 c.ρ2 c.ζ) (c.uC z) (-c.YC z)) z :=
    cY.div cN hNp
  have cJ : ContinuousAt (fun z => -c.Jst z) z := by
    have h := (cY.neg.mul (cY.neg.div cN hNp)).div
      ((continuousAt_const (y := 1 + Real.sqrt (Gamf c.d c.ρ1 c.ρ2 c.ζ))).mul cw) hLw
    exact h.neg
  have f1 := continuousAt_Fred (η := etaf c.d c.ρ2 c.ζ) (Γ := Gamf c.d c.ρ1 c.ρ2 c.ζ) (Bu := fun _ => -0) hθ hU cα continuousAt_const cb
    (cont_sC c).continuousAt (cont_uC c).continuousAt cY hs
  have f2 := continuousAt_Fred (η := etaf c.d c.ρ2 c.ζ) (Γ := Gamf c.d c.ρ1 c.ρ2 c.ζ) hθ hU cα cJ cb (cont_sC c).continuousAt (cont_uC c).continuousAt cY hs
  exact f1.min f2

lemma continuousAt_Fj (c : Ctx) (hd : 0 < c.d) {z : State} (hz : z ∈ Dom) (j : Pc) (hj : z ∈ c.PS j) :
    ContinuousAt (c.Fj j) z := by
  cases j
  · exact c.cF_I hd hz
  · exact c.cF_II hd hz hj.1
  · exact c.cF_III hd hz hj.1
  · exact c.cF_IVa hd hz hj
  · exact c.cF_IVb hd hz hj

end cont

/-- Continuity of `W j` at the points of `Dom ∩ PS j`. -/
lemma continuousAt_W (c : Ctx) (hd : 0 < c.d) (j : Pc) {z : State} (hz : z ∈ Dom) (hj : z ∈ c.PS j) :
    ContinuousAt (c.W j) z :=
  (continuousAt_const.mul (c.continuousAt_Fj hd hz j hj)).add (c.continuousAt_Wrest hz)

/-- At `s = 1`, `u = 0`, `Y = 0` every `F j` vanishes. -/
lemma Fj_zero (c : Ctx) (j : Pc) {z : State} (h : c.sC z = 1 ∧ c.uC z = 0 ∧ c.YC z = 0) : c.Fj j z = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  cases j <;> simp [Fj, F_I, F_II, F_III, F_IVa, F_IVb, Fred, Cfun, h1, h2, h3] <;> norm_num

/-- On `Dom ∩ PS j`, away from `s = 1, u = 0, Y = 0`, `F j > 0` (closed pieces). -/
lemma Fj_pos (c : Ctx) (hd : 0 < c.d) (j : Pc) {z : State} (hz : z ∈ Dom) (hj : z ∈ c.PS j)
    (hne : ¬(c.sC z = 1 ∧ c.uC z = 0 ∧ c.YC z = 0)) : 0 < c.Fj j z := by
  have hs := c.sC_pos hz
  have hu := c.u_gt hz
  have hcon := c.con hz
  have hY1 := c.YC_ge hz
  have hΓ := c.Γ_pos
  cases j
  · have hj' : c.uC z ≤ 0 ∧ 0 ≤ c.YC z := hj
    exact F_I_pos c.d c.ρ1 c.ρ2 c.ζ hd c.h1 c.h2 c.ζ_pos _ _ _ hs hu hj'.1 hj'.2 hcon hne
  · have hj' : 0 ≤ c.uC z ∧ c.Tu (c.uC z) ≤ c.YC z := hj
    exact F_II_pos c.d c.ρ1 c.ρ2 c.ζ hd c.h1 c.h2 c.ζ_pos _ _ _ hs hj'.1 hj'.2
  · have hj' : 0 ≤ c.uC z ∧ 0 ≤ c.YC z ∧ c.YC z ≤ c.Tu (c.uC z) := hj
    exact F_III_pos c.d c.ρ1 c.ρ2 c.ζ hd c.h1 c.h2 c.ζ_pos _ _ _ hs hj'.1 hj'.2.1 hj'.2.2 hne
  · have hj' : c.uC z ≤ 0 ∧ c.YC z ≤ 0 := hj
    exact F_IVa_pos c.d c.ρ1 c.ρ2 c.ζ hd c.h1 c.h2 c.ζ_pos _ _ _ _ hs hu hj'.1 hY1 hj'.2 le_rfl
      hcon hne
  · have hj' : 0 ≤ c.uC z ∧ c.YC z ≤ 0 := hj
    have hN : 0 < Npos c.Γ (c.uC z) (-c.YC z) :=
      lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 3)
        (Npos_ge hΓ hj'.1 (by linarith [hj'.2]) (by linarith))
    have hw := c.wu_pos hj'.1
    have hJ0 : 0 ≤ c.Jst z := by
      unfold Jst
      have : 0 ≤ -c.YC z := by linarith [hj'.2]
      have : 0 < (1 + Real.sqrt c.Γ) * wf c.Γ (c.uC z) := mul_pos (L_pos _) hw
      positivity
    show 0 < min _ _
    exact lt_min
      (F_IVb_pos c.d c.ρ1 c.ρ2 c.ζ hd c.h1 c.h2 c.ζ_pos _ _ _ _ hs hj'.1 hY1 hj'.2 le_rfl hJ0 hcon hne)
      (F_IVb_pos c.d c.ρ1 c.ρ2 c.ζ hd c.h1 c.h2 c.ζ_pos _ _ _ _ hs hj'.1 hY1 hj'.2 hJ0 le_rfl hcon hne)

lemma W_nonneg (c : Ctx) (hd : 0 < c.d) (j : Pc) {z : State} (hz : z ∈ Dom) (hj : z ∈ c.PS j) :
    0 ≤ c.W j z := by
  unfold W
  have hW := c.Wrest_nonneg hz
  have haθ : 0 < c.a * c.θ := mul_pos c.a_pos c.θ_pos
  by_cases hne : c.sC z = 1 ∧ c.uC z = 0 ∧ c.YC z = 0
  · rw [c.Fj_zero j hne]; linarith
  · have := c.Fj_pos hd j hz hj hne; positivity

lemma W_pos (c : Ctx) (hd : 0 < c.d) (j : Pc) {z : State} (hz : z ∈ Dom) (hj : z ∈ c.PS j)
    (hne : ¬(c.sC z = 1 ∧ c.iC z = 1 ∧ c.YC z = 0 ∧ c.vC z = 1)) : 0 < c.W j z := by
  unfold W
  have hW := c.Wrest_nonneg hz
  have haθ : 0 < c.a * c.θ := mul_pos c.a_pos c.θ_pos
  by_cases h0 : c.sC z = 1 ∧ c.uC z = 0 ∧ c.YC z = 0
  · rw [c.Fj_zero j h0]
    obtain ⟨h1, h2, h3⟩ := h0
    have hi : c.iC z = 1 := by
      have e : c.uC z = (c.sC z - 1) + c.ζ * (c.iC z - 1 + c.χ * c.YC z) := rfl
      rw [h1, h2, h3] at e
      have hζ := c.ζ_pos
      have : c.ζ * (c.iC z - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hζ.ne'
      · linarith
    have hv1 : c.vC z ≠ 1 := fun hv => hne ⟨h1, hi, h3, hv⟩
    have hv := c.vC_pos hz
    have hx := c.xC_pos hz
    have hpos : 0 < c.Wrest z := by
      unfold Wrest
      rw [h1, hi]
      have ha := c.a_pos; have hω := c.ω_pos; have hX := c.Xs_pos; have hZ := c.hZs
      have h4 : 0 < c.vC z * 1 / 1 + 1 / c.vC z - 2 * Real.sqrt 1 := by
        rw [Real.sqrt_one]
        have : c.vC z * 1 / 1 + 1 / c.vC z - 2 * 1 = (c.vC z - 1) ^ 2 / c.vC z := by
          field_simp; ring
        rw [this]
        have : 0 < (c.vC z - 1) ^ 2 := by
          have : c.vC z - 1 ≠ 0 := sub_ne_zero.2 hv1
          positivity
        positivity
      have h5 : 0 ≤ c.a * c.ω * (1 - 1) ^ 2 / 1 := by norm_num
      have h6 : 0 ≤ c.a * (c.Zs / c.Xs) * (c.vC z - 1) ^ 2 / c.xC z := by positivity
      have h7 := mul_pos ha h4
      linarith
    linarith
  · have := c.Fj_pos hd j hz hj h0
    have := mul_pos haθ this
    linarith

end Ctx

end RossMacdonaldMain

end

/-! ═══════════════ part `Conv` ═══════════════ -/

section

/-!
# Part `Conv`: global attraction for `δ > 0`

`φ(t) = V(x t) + (K0/m) |T(t)|` with `K0` such that `pert ≤ K0 |T|` on the eventual region.
Then `φ` has right lower Dini derivative `≤ -W j (x t) ≤ 0` (S4), and `≤ -w < 0` when `x t` is
`ε`-far from `E*` (compactness of a box cut by the five closed pieces; `W j > 0` and continuous there).
C2 (`tendsto_of_rslope`) gives `x t → E*`.
-/

open Set Filter Topology
open RossMacdonaldAllParams RMAnalysis RMTools

namespace RossMacdonaldMain

namespace Ctx

lemma exists_pos_lower {K : Set State} (hK : IsCompact K) {f : State → ℝ} (hf : ContinuousOn f K)
    (hpos : ∀ z ∈ K, 0 < f z) : ∃ w, 0 < w ∧ ∀ z ∈ K, w ≤ f z := by
  rcases K.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun z hz => ?_⟩
    rw [h] at hz; exact absurd hz (Set.notMem_empty z)
  · obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn h hf
    exact ⟨f z0, hpos z0 hz0, fun z hz => (isMinOn_iff.1 hmin) z hz⟩

lemma continuous_field (P : Params) : Continuous (field P) := by unfold field; fun_prop

/-- `pert ≤ a |T| i (X*/(1-Z) + Z*/Z)`. -/
lemma pert_le (c : Ctx) {z : State} (hz : z ∈ Dom) :
    c.pert z ≤ c.a * |z 3 + z 4 - 1| * (c.iC z * (c.Xs / (1 - z 4) + c.Zs / z 4)) := by
  unfold pert
  have hi := c.iC_pos hz
  have h1 : 0 < 1 - z 4 := by linarith [hz.2.2.2.2]
  have h2 : 0 < z 4 := hz.2.2.2.1
  have hX := c.Xs_pos; have hZ := c.hZs; have ha := c.a_pos
  have hD : |c.Xs / (1 - z 4) - c.Zs / z 4| ≤ c.Xs / (1 - z 4) + c.Zs / z 4 := by
    have a1 : 0 < c.Xs / (1 - z 4) := div_pos hX h1
    have a2 : 0 < c.Zs / z 4 := div_pos hZ h2
    rw [abs_le]; constructor <;> linarith
  calc c.a * (z 3 + z 4 - 1) * c.iC z * (c.Xs / (1 - z 4) - c.Zs / z 4)
      ≤ |c.a * (z 3 + z 4 - 1) * c.iC z * (c.Xs / (1 - z 4) - c.Zs / z 4)| := le_abs_self _
    _ = c.a * |z 3 + z 4 - 1| * (c.iC z * |c.Xs / (1 - z 4) - c.Zs / z 4|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hi]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hi.le)
        (mul_nonneg ha.le (abs_nonneg _))

/-- Bounds for `ell` from `Vlog`. -/
lemma ell_le_Vlog (c : Ctx) {z : State} (hz : z ∈ Dom) :
    ell (c.iC z) ≤ c.Vlog z ∧ ell (c.sC z) ≤ c.ζ * c.Vlog z ∧
      ell (c.vC z) ≤ c.Vlog z / (c.cm * c.Zs) := by
  have h1 := ell_nonneg (c.iC_pos hz); have h2 := ell_nonneg (c.sC_pos hz)
  have h3 := ell_nonneg (c.xC_pos hz); have h4 := ell_nonneg (c.vC_pos hz)
  have hζ := c.ζ_pos; have hcm := c.cm_pos; have hX := c.Xs_pos; have hZ := c.hZs
  have a2 : 0 ≤ ell (c.sC z) / c.ζ := div_nonneg h2 hζ.le
  have a3 : 0 ≤ c.cm * (c.Xs * ell (c.xC z)) := by positivity
  have a4 : 0 ≤ c.cm * c.Zs * ell (c.vC z) := by positivity
  have e : c.Vlog z = ell (c.iC z) + ell (c.sC z) / c.ζ + c.cm * (c.Xs * ell (c.xC z))
      + c.cm * c.Zs * ell (c.vC z) := by unfold Vlog; ring
  refine ⟨by linarith, ?_, ?_⟩
  · have : ell (c.sC z) = c.ζ * (ell (c.sC z) / c.ζ) := by field_simp
    rw [this]; apply mul_le_mul_of_nonneg_left _ hζ.le; linarith
  · rw [le_div_iff₀ (mul_pos hcm hZ)]; linarith

/-! ### the compact sets -/

noncomputable def D4 (c : Ctx) (z : State) : ℝ :=
  max (max |z 0 - c.Ss| |z 1 - c.Is|) (max |z 2 - c.Rs| |z 4 - c.Zs|)

lemma continuous_D4 (c : Ctx) : Continuous c.D4 := by unfold D4; fun_prop

noncomputable def lo (c : Ctx) (Vb : ℝ) : State :=
  ![c.Ss * Real.exp (-1 - c.ζ * Vb), c.Is * Real.exp (-1 - Vb), 0, 0,
    c.Zs * Real.exp (-1 - Vb / (c.cm * c.Zs))]

noncomputable def hi (c : Ctx) : State := ![c.Nb + 2, c.Nb + 2, c.Nb + 2, c.Nb + 2, c.Zp]

noncomputable def Kc (c : Ctx) (Vb ε : ℝ) (j : Pc) : Set State := (Icc (c.lo Vb) c.hi ∩ {z | ε / 2 ≤ c.D4 z}) ∩ c.PS j

lemma isCompact_Kc (c : Ctx) (Vb ε : ℝ) (j : Pc) : IsCompact (c.Kc Vb ε j) :=
  (isCompact_Icc.inter_right (isClosed_le continuous_const c.continuous_D4)).inter_right
    (c.isClosed_PS j)

lemma Kc_Dom (c : Ctx) {Vb ε : ℝ} {j : Pc} {z : State} (hz : z ∈ c.Kc Vb ε j) : z ∈ Dom := by
  have hlo : c.lo Vb ≤ z := hz.1.1.1
  have hhi : z ≤ c.hi := hz.1.1.2
  have h0 : c.Ss * Real.exp (-1 - c.ζ * Vb) ≤ z 0 := hlo 0
  have h1 : c.Is * Real.exp (-1 - Vb) ≤ z 1 := hlo 1
  have h2 : (0:ℝ) ≤ z 2 := hlo 2
  have h4 : c.Zs * Real.exp (-1 - Vb / (c.cm * c.Zs)) ≤ z 4 := hlo 4
  have h4' : z 4 ≤ c.Zp := hhi 4
  have := c.hSs; have := c.hIs; have := c.hZs; have := c.Zp_lt_one
  have e0 : 0 < c.Ss * Real.exp (-1 - c.ζ * Vb) := by positivity
  have e1 : 0 < c.Is * Real.exp (-1 - Vb) := by positivity
  have e4 : 0 < c.Zs * Real.exp (-1 - Vb / (c.cm * c.Zs)) := by positivity
  exact ⟨by linarith, by linarith, h2, by linarith, by linarith⟩

lemma W_pos_Kc (c : Ctx) (hd : 0 < c.d) {Vb ε : ℝ} (hε : 0 < ε) {j : Pc} {z : State}
    (hz : z ∈ c.Kc Vb ε j) : 0 < c.W j z := by
  apply c.W_pos hd j (c.Kc_Dom hz) hz.2
  rintro ⟨h0, h1, h2, h4⟩
  have hD : ε / 2 ≤ c.D4 z := hz.1.2
  have := c.hSs; have := c.hIs; have := c.hZs; have := c.Rs_pos
  have e0 : z 0 = c.Ss := by unfold sC at h0; field_simp at h0; linarith
  have e1 : z 1 = c.Is := by unfold iC at h1; field_simp at h1; linarith
  have e2 : z 2 = c.Rs := by unfold YC at h2; field_simp at h2; linarith
  have e4 : z 4 = c.Zs := by unfold vC at h4; field_simp at h4; linarith
  have : c.D4 z = 0 := by unfold D4; rw [e0, e1, e2, e4]; simp
  linarith

lemma exists_w (c : Ctx) (hd : 0 < c.d) (Vb : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w, 0 < w ∧ ∀ j, ∀ z ∈ c.Kc Vb ε j, w ≤ c.W j z := by
  have hex : ∀ j, ∃ w, 0 < w ∧ ∀ z ∈ c.Kc Vb ε j, w ≤ c.W j z := fun j =>
    exists_pos_lower (c.isCompact_Kc Vb ε j)
      (fun z hz => (c.continuousAt_W hd j (c.Kc_Dom hz) hz.2).continuousWithinAt)
      (fun z hz => c.W_pos_Kc hd hε hz)
  choose w hw0 hw using hex
  refine ⟨min (w .I) (min (w .II) (min (w .III) (min (w .IVa) (w .IVb)))), ?_, ?_⟩
  · exact lt_min (hw0 _) (lt_min (hw0 _) (lt_min (hw0 _) (lt_min (hw0 _) (hw0 _))))
  · intro j z hz
    refine le_trans ?_ (hw j z hz)
    cases j <;> simp [min_le_iff]

/-- Far from `E*` in the full distance, and `|T|` small: then `D4 ≥ ε/2`. -/
lemma D4_ge (c : Ctx) {z : State} {ε : ℝ} (hε : 0 < ε) (hdist : ε ≤ dist z c.e)
    (hT : |z 3 + z 4 - 1| ≤ ε / 2) : ε / 2 ≤ c.D4 z := by
  by_contra h
  push Not at h
  unfold D4 at h
  simp only [max_lt_iff] at h
  obtain ⟨⟨h0, h1⟩, h2, h4⟩ := h
  have h3 : |z 3 - c.Xs| < ε := by
    have e : z 3 - c.Xs = (z 3 + z 4 - 1) - (z 4 - c.Zs) := by unfold Xs; ring
    rw [e]
    calc |(z 3 + z 4 - 1) - (z 4 - c.Zs)| ≤ |z 3 + z 4 - 1| + |z 4 - c.Zs| := abs_sub _ _
      _ < ε := by linarith
  have : dist z c.e < ε := by
    rw [dist_pi_lt_iff hε]
    intro k
    fin_cases k <;> simp [Ctx.e, Real.dist_eq] <;> linarith
  linarith

/-! ### along a trajectory -/

section traj

lemma hasDeriv_absT {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => |Tt x s|) (-c.m * |Tt x t|) (Ici t) t := by
  have h := ((((hasDerivAt_id' t).const_mul (-c.m)).exp).const_mul |Tt x 0|).hasDerivWithinAt
    (s := Ici t)
  refine (h.congr_of_mem (fun s hs => abs_T_eq hx (le_trans ht hs)) self_mem_Ici).congr_deriv ?_
  rw [abs_T_eq hx ht]; ring

lemma rslope_phi {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) (hd : 0 < c.d) {K t : ℝ} (ht : 0 ≤ t)
    (h4 : x t 4 < 1)
    (hpert : c.pert (x t) ≤ K * |Tt x t|) :
    ∃ j, x t ∈ c.PS j ∧ RSlopeLE (fun s => c.V (x s) + K / c.m * |Tt x s|) t (-(c.W j (x t))) := by
  obtain ⟨j, hj, hsl⟩ := slope_V hx hd ht h4
  refine ⟨j, hj, ?_⟩
  have h := hsl.add_hasDerivWithinAt ((hasDeriv_absT hx ht).const_mul (K / c.m))
  refine h.mono ?_
  have hm := c.hm
  have : K / c.m * (-c.m * |Tt x t|) = -(K * |Tt x t|) := by field_simp
  linarith

/-- Lipschitz bound from a bounded box. -/
lemma lipschitz_after {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) {t0 M : ℝ} (ht0 : 0 ≤ t0)
    (hM : ∀ t, t0 ≤ t → x t ∈ Icc (0 : State) (fun _ => M)) :
    ∃ K, ∀ t, t0 ≤ t → ∀ t', t0 ≤ t' → dist (x t) (x t') ≤ K * |t - t'| := by
  obtain ⟨Kf, hKf⟩ := (isCompact_Icc (a := (0 : State)) (b := fun _ => M)).exists_bound_of_continuousOn
    (continuous_field c.P).continuousOn
  refine ⟨Kf, ?_⟩
  have key : ∀ t, t0 ≤ t → ∀ t', t ≤ t' → ‖x t' - x t‖ ≤ Kf * (t' - t) := by
    intro t ht t' htt'
    have hcont : ContinuousOn x (Icc t t') :=
      (continuousOn_x hx).mono (fun s hs => le_trans (le_trans ht0 ht) hs.1)
    have hder : ∀ s ∈ Ico t t', HasDerivWithinAt x (field c.P (x s)) (Ici s) s := fun s hs =>
      (hx.1 s (le_trans (le_trans ht0 ht) hs.1)).mono
        (Ici_subset_Ici.2 (le_trans (le_trans ht0 ht) hs.1))
    have hb : ∀ s ∈ Ico t t', ‖field c.P (x s)‖ ≤ Kf := fun s hs =>
      hKf _ (hM s (le_trans ht hs.1))
    exact norm_image_sub_le_of_norm_deriv_right_le_segment hcont hder hb t' ⟨htt', le_rfl⟩
  intro t ht t' ht'
  rcases le_total t t' with h | h
  · rw [dist_comm, dist_eq_norm, abs_of_nonpos (by linarith)]
    have := key t ht t' h; linarith
  · rw [dist_eq_norm, abs_of_nonneg (by linarith)]
    exact key t' ht' t h

/-- **Global attraction for `δ > 0`.** -/
theorem tendsto_pos {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) (hd : 0 < c.d) :
    Tendsto x atTop (𝓝 c.e) := by
  obtain ⟨t0, ht0, hreg⟩ := region hx
  have hm := c.hm; have hZp := c.Zp_lt_one; have hZp0 := c.Zp_pos; have hNb := c.Nb_pos
  have hIs := c.hIs; have hXs := c.Xs_pos; have hZs := c.hZs; have hCq := c.Cq_pos
  have ha := c.a_pos
  set K0 := c.a * (c.Nb * c.Xs / (c.Is * (1 - c.Zp)) + c.Cq * c.Zs / c.Is) with hK0
  have h1Zp : 0 < 1 - c.Zp := by linarith
  have hK0pos : 0 ≤ K0 := by positivity
  have hx4 : ∀ t, t0 ≤ t → x t 4 < 1 := fun t ht => by linarith [(hreg t ht).2.2.2.1]
  have hDom : ∀ t, t0 ≤ t → x t ∈ Dom := fun t ht => mem_Dom hx (le_trans ht0 ht) (hx4 t ht)
  have hpert : ∀ t, t0 ≤ t → c.pert (x t) ≤ K0 * |Tt x t| := by
    intro t ht
    obtain ⟨b0, b1, b2, b4, b5, b6⟩ := hreg t ht
    have hz := hDom t ht
    have hp := c.pert_le hz
    have hx1 := pos_comp hx 1 (le_trans ht0 ht)
    have hx4p := pos_comp hx 4 (le_trans ht0 ht)
    have hq : c.iC (x t) * (c.Xs / (1 - x t 4) + c.Zs / x t 4)
        ≤ c.Nb * c.Xs / (c.Is * (1 - c.Zp)) + c.Cq * c.Zs / c.Is := by
      have e : c.iC (x t) * (c.Xs / (1 - x t 4) + c.Zs / x t 4)
          = x t 1 * c.Xs / (c.Is * (1 - x t 4)) + (x t 1 / x t 4) * c.Zs / c.Is := by
        unfold iC
        have : 1 - x t 4 ≠ 0 := by linarith
        field_simp
      rw [e]
      have q1 : x t 1 * c.Xs / (c.Is * (1 - x t 4)) ≤ c.Nb * c.Xs / (c.Is * (1 - c.Zp)) := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right b1 hXs.le)
          (mul_pos hIs h1Zp) (mul_le_mul_of_nonneg_left (by linarith) hIs.le)
      have q2 : (x t 1 / x t 4) * c.Zs / c.Is ≤ c.Cq * c.Zs / c.Is := by
        apply div_le_div_of_nonneg_right _ hIs.le
        exact mul_le_mul_of_nonneg_right b5 hZs.le
      linarith
    have hT : Tt x t = x t 3 + x t 4 - 1 := rfl
    calc c.pert (x t) ≤ c.a * |x t 3 + x t 4 - 1| * (c.iC (x t) * (c.Xs / (1 - x t 4) + c.Zs / x t 4)) := hp
      _ ≤ c.a * |x t 3 + x t 4 - 1| * (c.Nb * c.Xs / (c.Is * (1 - c.Zp)) + c.Cq * c.Zs / c.Is) :=
        mul_le_mul_of_nonneg_left hq (mul_nonneg ha.le (abs_nonneg _))
      _ = K0 * |Tt x t| := by rw [hT, hK0]; ring
  set φ : ℝ → ℝ := fun s => c.V (x s) + K0 / c.m * |Tt x s| with hφ
  have hslope : ∀ t, t0 ≤ t → ∃ j, x t ∈ c.PS j ∧ RSlopeLE φ t (-(c.W j (x t))) := fun t ht =>
    rslope_phi hx hd (le_trans ht0 ht) (hx4 t ht) (hpert t ht)
  have h0 : ∀ t, t0 ≤ t → RSlopeLE φ t 0 := fun t ht => by
    obtain ⟨j, hj, h⟩ := hslope t ht
    exact h.mono (by linarith [c.W_nonneg hd j (hDom t ht) hj])
  have hφc : ContinuousOn φ (Ici t0) := by
    have hV : ContinuousOn (fun s => c.V (x s)) (Ici t0) :=
      c.continuousOn_V.comp ((continuousOn_x hx).mono (Ici_subset_Ici.2 ht0)) (fun s hs => hDom s hs)
    have hT : ContinuousOn (fun s => |Tt x s|) (Ici t0) := by
      have h3 := continuousOn_comp hx 3
      have h4 := continuousOn_comp hx 4
      have : ContinuousOn (fun s => x s 3 + x s 4 - 1) (Ici 0) := (h3.add h4).sub continuousOn_const
      exact (this.abs).mono (Ici_subset_Ici.2 ht0)
    exact hV.add (continuousOn_const.mul hT)
  have hφb : ∀ t, t0 ≤ t → 0 ≤ φ t := fun t ht => by
    have := c.V_nonneg hd (hDom t ht)
    have : 0 ≤ K0 / c.m * |Tt x t| := by positivity
    simp only [hφ]; linarith
  have hbox : ∀ t, t0 ≤ t → x t ∈ Icc (0 : State) (fun _ => c.Nb + 2) := by
    intro t ht
    obtain ⟨b0, b1, b2, b4, b5, b6⟩ := hreg t ht
    have p := fun k => (pos_comp hx k (le_trans ht0 ht)).le
    have hT : Tt x t = x t 3 + x t 4 - 1 := rfl
    have b3 : x t 3 ≤ c.Nb + 2 := by
      have := (abs_le.1 b6).2; rw [hT] at this; linarith [pos_comp hx 4 (le_trans ht0 ht)]
    refine ⟨fun k => p k, fun k => ?_⟩
    fin_cases k <;> simp <;> linarith
  obtain ⟨Kl, hKl⟩ := lipschitz_after hx ht0 hbox
  refine tendsto_of_rslope x φ t0 c.e Kl hφc hφb hKl h0 ?_
  intro ε hε
  -- bound for V from the decrease of φ
  have hanti := antitoneOn_of_rslope hφc h0
  set Vb := φ t0 with hVb
  have hVle : ∀ t, t0 ≤ t → c.V (x t) ≤ Vb := fun t ht => by
    have h1 : φ t ≤ φ t0 := hanti self_mem_Ici ht ht
    have : 0 ≤ K0 / c.m * |Tt x t| := by positivity
    simp only [hφ] at h1 ⊢; linarith
  obtain ⟨w, hw0, hw⟩ := c.exists_w hd Vb hε
  obtain ⟨T2, hT2a, hT2⟩ := T_small hx (half_pos hε)
  refine ⟨w, hw0, max t0 T2, fun t ht hfar => ?_⟩
  have ht0' : t0 ≤ t := le_trans (le_max_left _ _) ht
  obtain ⟨j, hj, hsl⟩ := hslope t ht0'
  refine hsl.mono (neg_le_neg ?_)
  apply hw j (x t)
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hj⟩
  · -- lower bounds
    have hz := hDom t ht0'
    obtain ⟨l1, l2, l3⟩ := c.ell_le_Vlog hz
    have hVl := c.Vlog_le_V hd hz
    have hV := hVle t ht0'
    have q1 := le_of_ell_le (c.iC_pos hz) (le_trans l1 (le_trans hVl hV))
    have q0 := le_of_ell_le (c.sC_pos hz)
      (le_trans l2 (mul_le_mul_of_nonneg_left (le_trans hVl hV) c.ζ_pos.le))
    have q4 := le_of_ell_le (c.vC_pos hz)
      (le_trans l3 (div_le_div_of_nonneg_right (le_trans hVl hV) (mul_pos c.cm_pos hZs).le))
    have hSs := c.hSs
    have r0 : c.Ss * Real.exp (-1 - c.ζ * Vb) ≤ x t 0 := by
      have := mul_le_mul_of_nonneg_left q0 hSs.le
      unfold sC at this; rwa [mul_div_cancel₀ _ hSs.ne'] at this
    have r1 : c.Is * Real.exp (-1 - Vb) ≤ x t 1 := by
      have := mul_le_mul_of_nonneg_left q1 hIs.le
      unfold iC at this; rwa [mul_div_cancel₀ _ hIs.ne'] at this
    have r4 : c.Zs * Real.exp (-1 - Vb / (c.cm * c.Zs)) ≤ x t 4 := by
      have := mul_le_mul_of_nonneg_left q4 hZs.le
      unfold vC at this; rwa [mul_div_cancel₀ _ hZs.ne'] at this
    have p2 := (pos_comp hx 2 (le_trans ht0 ht0')).le
    have p3 := (pos_comp hx 3 (le_trans ht0 ht0')).le
    intro k
    fin_cases k <;> simp [lo] <;> linarith
  · -- upper bounds
    obtain ⟨b0, b1, b2, b4, b5, b6⟩ := hreg t ht0'
    have hT : Tt x t = x t 3 + x t 4 - 1 := rfl
    have b3 : x t 3 ≤ c.Nb + 2 := by
      have := (abs_le.1 b6).2; rw [hT] at this; linarith [pos_comp hx 4 (le_trans ht0 ht0')]
    intro k
    fin_cases k <;> simp [hi] <;> linarith
  · show ε / 2 ≤ c.D4 (x t)
    have hT := hT2 t (le_trans (le_max_right _ _) ht)
    exact c.D4_ge hε hfar hT

end traj

/-- **Global attraction (`δ > 0`).** -/
theorem attract_pos (c : Ctx) (hd : 0 < c.d) : GloballyAttracting c.P c.e :=
  fun _ hx => tendsto_pos hx hd

end Ctx

end RossMacdonaldMain

end

/-! ═══════════════ part `Stab` ═══════════════ -/

section

/-!
# Part `Stab`: Lyapunov stability for `δ > 0`, and the core theorem for `δ > 0`

In the closed ball of radius `r ≤ min(S*, I*, R*, Z*, X*)/2` around `E*`: the state is in the open
set `Dom'` (so `V` is continuous there) and `pert ≤ 6 a |T|`. With `Φ = V + (6a/m)|T|`:
`Φ ≥ κ > 0` on the sphere (compact; `Φ = 0` only at `E*`), `Φ < κ` near `E*` (continuity,
`Φ(E*) = 0`), and `Φ(x(·))` does not increase while `x` is in the closed ball (S4 and `W ≥ 0`).
C3 (`stable_of_rslope`) gives stability.
-/

open Set Filter Topology Metric
open RossMacdonaldAllParams RMAnalysis RMTools

namespace RossMacdonaldMain

/-- The open set where all of `S, I, R, Z` are positive and `Z < 1`. -/
def Dom' : Set State := {z | 0 < z 0 ∧ 0 < z 1 ∧ 0 < z 2 ∧ 0 < z 4 ∧ z 4 < 1}

lemma isOpen_Dom' : IsOpen Dom' := by
  have h := fun k : Fin 5 => continuous_apply (A := fun _ : Fin 5 => ℝ) k
  show IsOpen ({z : State | 0 < z 0} ∩ ({z | 0 < z 1} ∩ ({z | 0 < z 2} ∩ ({z | 0 < z 4} ∩
    {z | z 4 < 1}))))
  exact (isOpen_lt continuous_const (h 0)).inter ((isOpen_lt continuous_const (h 1)).inter
    ((isOpen_lt continuous_const (h 2)).inter ((isOpen_lt continuous_const (h 4)).inter
      (isOpen_lt (h 4) continuous_const))))

lemma Dom'_sub : Dom' ⊆ Dom := fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.1.le, hz.2.2.2.1, hz.2.2.2.2⟩

namespace Ctx

lemma continuousAt_V (c : Ctx) {z : State} (hz : z ∈ Dom') : ContinuousAt c.V z :=
  c.continuousOn_V.continuousAt (mem_of_superset (isOpen_Dom'.mem_nhds hz) Dom'_sub)

lemma e0 (c : Ctx) : c.e 0 = c.Ss := rfl
lemma e1 (c : Ctx) : c.e 1 = c.Is := rfl
lemma e2 (c : Ctx) : c.e 2 = c.Rs := rfl
lemma e3 (c : Ctx) : c.e 3 = c.Xs := rfl
lemma e4 (c : Ctx) : c.e 4 = c.Zs := rfl

lemma V_e (c : Ctx) : c.V c.e = 0 := by
  have hs : c.sC c.e = 1 := by unfold sC; rw [c.e0]; exact div_self c.hSs.ne'
  have hi : c.iC c.e = 1 := by unfold iC; rw [c.e1]; exact div_self c.hIs.ne'
  have hY : c.YC c.e = 0 := by unfold YC; rw [c.e2, div_self c.Rs_pos.ne']; ring
  have hv : c.vC c.e = 1 := by unfold vC; rw [c.e4]; exact div_self c.hZs.ne'
  have hx : c.xC c.e = 1 := by unfold xC; rw [c.e4]; exact div_self c.Xs_pos.ne'
  have hu : c.uC c.e = 0 := by unfold uC; rw [hs, hi, hY]; ring
  unfold V Vlog
  rw [hs, hi, hx, hv, hu, hY, c.Phi_eq_pos le_rfl, c.Phipos_zero, c.Psi_zero]
  simp [ell]

lemma e_Dom' (c : Ctx) : c.e ∈ Dom' := by
  have := c.Xs_pos
  refine ⟨c.hSs, c.hIs, c.Rs_pos, c.hZs, ?_⟩
  show c.Zs < 1
  exact c.hZs1

/-- **Lyapunov stability (`δ > 0`).** -/
theorem stable_pos (c : Ctx) (hd : 0 < c.d) : LyapunovStable c.P c.e := by
  intro ε hε
  have hSs := c.hSs; have hIs := c.hIs; have hRs := c.Rs_pos; have hZs := c.hZs
  have hXs := c.Xs_pos; have hm := c.hm; have ha := c.a_pos
  have hXZ : c.Xs + c.Zs = 1 := by unfold Xs; ring
  set r := min ε (min (c.Ss / 2) (min (c.Is / 2) (min (c.Rs / 2) (min (c.Zs / 2) (c.Xs / 2)))))
    with hr
  have hr0 : 0 < r := lt_min hε (lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith)
    (lt_min (by linarith) (by linarith)))))
  have hrε : r ≤ ε := min_le_left _ _
  have hrS : r ≤ c.Ss / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hrI : r ≤ c.Is / 2 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hrR : r ≤ c.Rs / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hrZ : r ≤ c.Zs / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hrX : r ≤ c.Xs / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  -- the closed ball
  have ball : ∀ z : State, dist z c.e ≤ r →
      z ∈ Dom' ∧ c.pert z ≤ 6 * c.a * |z 3 + z 4 - 1| := by
    intro z hz
    have hk : ∀ k, |z k - c.e k| ≤ r := fun k => by
      have := dist_le_pi_dist z c.e k; rw [Real.dist_eq] at this; linarith
    have b0 := abs_le.1 (hk 0); have b1 := abs_le.1 (hk 1); have b2 := abs_le.1 (hk 2)
    have b4 := abs_le.1 (hk 4)
    rw [c.e0] at b0; rw [c.e1] at b1; rw [c.e2] at b2; rw [c.e4] at b4
    have hD : z ∈ Dom' := ⟨by linarith [b0.1], by linarith [b1.1], by linarith [b2.1],
      by linarith [b4.1], by linarith [b4.2]⟩
    refine ⟨hD, ?_⟩
    have hp := c.pert_le (Dom'_sub hD)
    have h14 : 0 < 1 - z 4 := by linarith [b4.2]
    have h4 : 0 < z 4 := hD.2.2.2.1
    have q1 : c.iC z ≤ 3 / 2 := by unfold iC; rw [div_le_iff₀ hIs]; linarith [b1.2]
    have q2 : c.Xs / (1 - z 4) ≤ 2 := by rw [div_le_iff₀ h14]; linarith [b4.2]
    have q3 : c.Zs / z 4 ≤ 2 := by rw [div_le_iff₀ h4]; linarith [b4.1]
    have q0 : 0 ≤ c.Xs / (1 - z 4) + c.Zs / z 4 :=
      add_nonneg (div_pos hXs h14).le (div_pos hZs h4).le
    have q4 : c.iC z * (c.Xs / (1 - z 4) + c.Zs / z 4) ≤ 6 := by
      have := mul_le_mul q1 (show c.Xs / (1 - z 4) + c.Zs / z 4 ≤ 4 by linarith) q0 (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_left q4 (mul_nonneg ha.le (abs_nonneg (z 3 + z 4 - 1)))
    linarith
  set K1 := 6 * c.a with hK1
  set Φ : State → ℝ := fun z => c.V z + K1 / c.m * |z 3 + z 4 - 1| with hΦ
  have hTc : Continuous (fun z : State => |z 3 + z 4 - 1|) :=
    (((continuous_apply 3).add (continuous_apply 4)).sub continuous_const).abs
  have hΦc : ∀ z ∈ Dom', ContinuousAt Φ z := fun z hz =>
    (c.continuousAt_V hz).add (continuousAt_const.mul hTc.continuousAt)
  have hsph : ∀ z ∈ sphere c.e r, z ∈ Dom' := fun z hz => (ball z (le_of_eq hz)).1
  have hΦpos : ∀ z ∈ sphere c.e r, 0 < Φ z := by
    intro z hz
    have hz' := hsph z hz
    have hV := c.V_nonneg hd (Dom'_sub hz')
    have hKm : 0 < K1 / c.m := by positivity
    have hT : 0 ≤ K1 / c.m * |z 3 + z 4 - 1| := by positivity
    by_contra hneg
    push Not at hneg
    have hV0 : c.V z = 0 := by simp only [hΦ] at hneg; linarith
    have hT0 : z 3 + z 4 - 1 = 0 := by
      have h1 : K1 / c.m * |z 3 + z 4 - 1| = 0 := by simp only [hΦ] at hneg; linarith
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hKm.ne'
      · exact abs_eq_zero.1 h
    obtain ⟨h0, h1, h4, h2⟩ := c.V_eq_zero hd (Dom'_sub hz') hV0
    have z0 : z 0 = c.Ss := by unfold sC at h0; field_simp at h0; linarith
    have z1 : z 1 = c.Is := by unfold iC at h1; field_simp at h1; linarith
    have z2 : z 2 = c.Rs := by unfold YC at h2; field_simp at h2; linarith
    have z4 : z 4 = c.Zs := by unfold vC at h4; field_simp at h4; linarith
    have z3 : z 3 = c.Xs := by linarith
    have hze : z = c.e := by
      funext k
      fin_cases k
      · exact z0
      · exact z1
      · exact z2
      · exact z3
      · exact z4
    have hzr : dist z c.e = r := hz
    rw [hze, dist_self] at hzr
    linarith
  obtain ⟨κ, hκ0, hκ⟩ := Ctx.exists_pos_lower (isCompact_sphere c.e r)
    (fun z hz => (hΦc z (hsph z hz)).continuousWithinAt) hΦpos
  have hΦe : Φ c.e = 0 := by
    simp only [hΦ, c.V_e, c.e3, c.e4, hXZ]; simp
  obtain ⟨δ0, hδ0, hδ⟩ := Metric.continuousAt_iff.1 (hΦc c.e c.e_Dom') κ hκ0
  refine ⟨min δ0 r, lt_min hδ0 hr0, fun x hx h0 t ht => ?_⟩
  have hres := stable_of_rslope x (fun s => Φ (x s)) c.e r κ (continuousOn_x hx) ?_
    (lt_of_lt_of_le h0 (min_le_right _ _)) ?_ ?_ ?_ t ht
  · exact lt_of_lt_of_le hres hrε
  · intro s hs hds
    exact (hΦc _ (ball _ hds).1).comp_continuousWithinAt ((continuousOn_x hx) s hs)
  · have := hδ (lt_of_lt_of_le h0 (min_le_left _ _))
    rw [hΦe, Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  · intro s hs hds
    obtain ⟨hD', hp⟩ := ball _ hds
    obtain ⟨j, hj, hsl⟩ := rslope_phi hx hd hs hD'.2.2.2.2 (K := K1) hp
    exact hsl.mono (by linarith [c.W_nonneg hd j (Dom'_sub hD') hj])
  · intro s _ hds
    exact hκ _ (show x s ∈ sphere c.e r from hds)

/-- **The core theorem for `δ > 0`.** -/
theorem core_pos (c : Ctx) (hd : 0 < c.d) : GloballyAsymptoticallyStable c.P c.e :=
  ⟨c.stable_pos hd, c.attract_pos hd⟩

end Ctx

end RossMacdonaldMain

end

/-! ═══════════════ part `Zero1` ═══════════════ -/

section

/-!
# Part `Zero1`: the function `V0` for `δ = 0` and its slope bound

`V0 = Vlog + c0 Ψ(0, Y)` (Section 8 of the note; proof plan §8). The identity `deriv_b` holds for every
`δ ≥ 0` (only `log_part` of part `AllParamsNS`, valid for `d ≥ 0`, and `Y' = (1+ρ2)(i - 1 - Y)` are used):
the chain-rule derivative of `Vlog + c0 B(Y)` with `B' = b` equals
`-(a θ (C(s)/θ - Y(1 - 1/s) - b (u - (s - 1) - Γ Y)) + Wrest) + pert`.
Two closed pieces `Y ≥ 0` (`B = Y²/2`, `b = Y`) and `Y ≤ 0` (`B = Ψ_A(0, -Y)`, `b = Y/N₋(0, -Y)`).
-/

open Set Filter Topology Metric
open RossMacdonaldAllParams RMAnalysis RMTools

namespace RossMacdonaldMain

namespace Ctx

/-- `log_part` of part `AllParamsNS` in the names of `Ctx` (valid for `δ ≥ 0`). -/
lemma log_ctx (c : Ctx) {z : State} (hz : z ∈ Dom) :
    (1 - 1 / c.sC z) / (c.ζ * c.Ss) * field c.P z 0 + (1 - 1 / c.iC z) / c.Is * field c.P z 1
      + c.cm * (c.Xs / (1 - z 4) - c.Zs / z 4) * (c.m * (c.bh * (1 - z 4) * z 1 - z 4))
    = -c.a * (1 / c.sC z + c.vC z * c.sC z / c.iC z + c.iC z / c.vC z - 3
        + c.ω * (c.sC z - 1) ^ 2 / c.sC z + (c.Zs / c.Xs) * (c.vC z - 1) ^ 2 / c.xC z)
      + c.θ * c.a * c.YC z * (1 - 1 / c.sC z) := by
  obtain ⟨h0, h1, -, -, -⟩ := c.field_P z
  have key := log_part c.d c.ρ1 c.ρ2 c.m c.Is c.Zs c.Ss (z 0) (z 1) (z 2) (z 4)
    c.hd c.h1 c.h2.le c.hm c.hIs c.hZs c.hZs1 c.hSs hz.1 hz.2.1 hz.2.2.2.1 hz.2.2.2.2
  simp only at key
  rw [h0, h1]
  unfold sC iC vC xC YC cm θ ω ζ Λ B bh Rs a Xs
  unfold thetaf
  linear_combination key

/-- The derivative identity without the `Φ` part, for every `δ ≥ 0`. -/
lemma deriv_b (c : Ctx) {z : State} (hz : z ∈ Dom) (b : ℝ) :
    (1 - 1 / c.sC z) / (c.ζ * c.Ss) * field c.P z 0 + (1 - 1 / c.iC z) / c.Is * field c.P z 1
      + c.cm * (c.Xs / (1 - z 4) - c.Zs / z 4) * field c.P z 4 + c.c0 * (b * c.dYf z)
    = -(c.a * c.θ * (Cfun (c.sC z) / c.θ - c.YC z * (1 - 1 / c.sC z)
        - b * (c.uC z - (c.sC z - 1) - c.Γ * c.YC z)) + c.Wrest z) + c.pert z := by
  have L := c.log_ctx hz
  have C := c.VZ_pert hz
  obtain ⟨hY1, hY2⟩ := c.dY_eq z
  obtain ⟨-, -, -, -, h4⟩ := c.field_P z
  have hθ := c.θ_pos.ne'
  have hs := (c.sC_pos hz).ne'
  have hv := (c.vC_pos hz).ne'
  have hi := (c.iC_pos hz).ne'
  have hx := (c.xC_pos hz).ne'
  have h2 : (1 + c.ρ2) ≠ 0 := by linarith [c.h2]
  have e1 : c.c0 * (b * c.dYf z) = c.θ * c.a * b * (c.uC z - (c.sC z - 1) - c.Γ * c.YC z) := by
    unfold dYf c0; rw [hY1, ← hY2]; field_simp
  have e2 : field c.P z 4 = c.m * (c.bh * (1 - z 4) * z 1 - z 4) + c.m * c.bh * (z 3 + z 4 - 1) * z 1 := by
    rw [h4]; ring
  rw [e1, e2, mul_add, ← C]
  have e3 : -c.a * (1 / c.sC z + c.vC z * c.sC z / c.iC z + c.iC z / c.vC z - 3
        + c.ω * (c.sC z - 1) ^ 2 / c.sC z + (c.Zs / c.Xs) * (c.vC z - 1) ^ 2 / c.xC z)
      = -(c.a * Cfun (c.sC z) + c.Wrest z) := by
    unfold Cfun Wrest; ring
  have e4 : c.a * c.θ * (Cfun (c.sC z) / c.θ) = c.a * Cfun (c.sC z) := by field_simp
  linear_combination L + e3 + e4

/-! ### `V0` and its two pieces -/

noncomputable def V0 (c : Ctx) (z : State) : ℝ := c.Vlog z + c.c0 * c.Psi 0 (c.YC z)

def PY (c : Ctx) : Bool → Set State
  | true => {z | 0 ≤ c.YC z}
  | false => {z | c.YC z ≤ 0}

lemma isClosed_PY (c : Ctx) (j : Bool) : IsClosed (c.PY j) := by
  cases j
  · exact isClosed_le c.continuous_YC continuous_const
  · exact isClosed_le continuous_const c.continuous_YC

/-- `b` on each piece. -/
noncomputable def bj (c : Ctx) : Bool → ℝ → ℝ
  | true => fun Y => Y
  | false => fun Y => Y / Nneg c.Γ 0 (-Y)

noncomputable def V0j (c : Ctx) : Bool → State → ℝ
  | true => fun z => c.Vlog z + c.c0 * c.PsiI 0 (c.YC z)
  | false => fun z => c.Vlog z + c.c0 * c.PsiIVa 0 (c.YC z)

lemma V0_eq (c : Ctx) {j : Bool} {z : State} (hz : z ∈ c.PY j) : c.V0 z = c.V0j j z := by
  cases j
  · have h : c.YC z ≤ 0 := hz
    simp only [V0, V0j]; rw [c.Psi_IVa le_rfl h]
  · have h : 0 ≤ c.YC z := hz
    simp only [V0, V0j]; rw [c.Psi_I le_rfl h]

/-- `F` of `δ = 0` on each piece (`F0` of part `AllParamsNS` there, see `F0j_eq`). -/
noncomputable def F0j (c : Ctx) (j : Bool) (z : State) : ℝ :=
  Cfun (c.sC z) / c.θ - c.YC z * (1 - 1 / c.sC z) + c.bj j (c.YC z) * ((c.sC z - 1) + c.Γ * c.YC z)

noncomputable def W0 (c : Ctx) (j : Bool) (z : State) : ℝ := c.a * c.θ * c.F0j j z + c.Wrest z

lemma hasDerivAt_PsiA {Γ u y : ℝ} (hΓ : 0 < Γ) : HasDerivAt (fun y => PsiA Γ u y) (fA Γ u y) y := by
  have hc0 := (continuous_fA hΓ).comp ((continuous_const (y := u)).prodMk continuous_id)
  have hc : Continuous (fun z => fA Γ u z) := hc0
  have h := (hc.integral_hasStrictDerivAt 0 y).hasDerivAt
  exact h

section traj

lemma hasDeriv_V0j {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) (j : Bool) {t : ℝ} (ht : 0 ≤ t)
    (hxD : x t ∈ Dom) (hj : x t ∈ c.PY j) :
    HasDerivWithinAt (fun s => c.V0j j (x s))
      (-(c.W0 j (x t)) + c.a * c.θ * c.bj j (c.YC (x t)) * c.uC (x t) + c.pert (x t)) (Ici t) t := by
  have h1 := c.hasDerivWithinAt_Vlog (hasDeriv_comp hx 0 ht) (hasDeriv_comp hx 1 ht)
    (hasDeriv_comp hx 4 ht) hxD
  have hY := hasDeriv_YC hx ht
  have hval := c.deriv_b hxD (c.bj j (c.YC (x t)))
  have e : -(c.a * c.θ * (Cfun (c.sC (x t)) / c.θ - c.YC (x t) * (1 - 1 / c.sC (x t))
        - c.bj j (c.YC (x t)) * (c.uC (x t) - (c.sC (x t) - 1) - c.Γ * c.YC (x t)))
        + c.Wrest (x t)) + c.pert (x t)
      = -(c.W0 j (x t)) + c.a * c.θ * c.bj j (c.YC (x t)) * c.uC (x t) + c.pert (x t) := by
    unfold W0 F0j; ring
  rw [e] at hval
  rw [← hval]
  cases j
  · -- `Y ≤ 0`: `B = Ψ_A(0, -Y)`
    have hj' : c.YC (x t) ≤ 0 := hj
    have hY1 := c.YC_ge hxD
    have hP : HasDerivWithinAt (fun s => PsiA c.Γ 0 (-c.YC (x s)))
        (fA c.Γ 0 (-c.YC (x t)) * (-c.dYf (x t))) (Ici t) t :=
      (hasDerivAt_PsiA c.Γ_pos).comp_hasDerivWithinAt_of_eq t hY.neg rfl
    have h := h1.fun_add (hP.const_mul c.c0)
    refine h.congr_deriv ?_
    rw [fA_eq c.Γ_pos (by linarith) (by linarith)]
    simp only [bj]
    ring
  · -- `Y ≥ 0`: `B = Y²/2`
    have hP := c.hasDeriv_PsiI (hasDerivWithinAt_const t (Ici t) (0:ℝ)) hY
    have h := h1.fun_add (hP.const_mul c.c0)
    refine h.congr_deriv ?_
    simp only [bj]
    ring

/-- **Slope bound for `V0`** (every `δ ≥ 0`). -/
theorem slope_V0 {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) {t : ℝ} (ht : 0 ≤ t) (h4 : x t 4 < 1) :
    ∃ j, x t ∈ c.PY j ∧ RSlopeLE (fun s => c.V0 (x s)) t
      (-(c.W0 j (x t)) + c.a * c.θ * c.bj j (c.YC (x t)) * c.uC (x t) + c.pert (x t)) := by
  have hxD := mem_Dom hx ht h4
  have hy : Tendsto x (𝓝[>] t) (𝓝 (x t)) :=
    ((hx.1 t ht).continuousWithinAt.tendsto).mono_left
      (nhdsWithin_mono _ (fun z hz => le_trans ht (le_of_lt hz)))
  have hcov : ∀ᶠ z in 𝓝[>] t, ∃ j, x z ∈ c.PY j := Eventually.of_forall fun z => by
    rcases le_total 0 (c.YC (x z)) with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨j, hj, hfr⟩ := exists_good_piece x c.PY t c.isClosed_PY hcov hy
  refine ⟨j, hj, ?_⟩
  have hd := hasDeriv_V0j hx j ht hxD hj
  refine RSlopeLE.of_majorant (k := slope (fun s => c.V0j j (x s)) t) hfr ?_
    (tendsto_slope_of_hasDerivWithinAt hd)
  filter_upwards [self_mem_nhdsWithin] with z _ hzP
  apply le_of_eq
  simp only [slope_def_field]
  rw [c.V0_eq hzP, c.V0_eq hj]

end traj

end Ctx

end RossMacdonaldMain

end

/-! ═══════════════ part `Zero2` ═══════════════ -/

section

/-!
# Part `Zero2`: `δ = 0`, properties of `W0`, decay of `u`, slope of `φ`

* `F0j_eq`: on its piece `F0j` is `F0` of part `AllParamsNS` (with `d = 0`);
* `W0_pos`, `W0_nonneg`: from N4 (`F0_pos_ext`) when `Y ≥ 0` or `s ≤ 1 + Γ + ε₁`, which holds as soon as
  `u ≤ ε₁` (`con_eps1`);
* `abs_bj_le`: `|b| ≤ max(M, 3)` for `-1 ≤ Y ≤ M`;
* `u_eq`: `u(t) = u(0) e^{-t}` (because `U = 0`);
* `rslope_phi0`: the Dini bound `-W0 j` for `φ = V0 + (K/m)|T| + K2 |u|`.
-/

open Set Filter Topology Metric
open RossMacdonaldAllParams RMAnalysis RMTools

namespace RossMacdonaldMain

namespace Ctx

lemma Wrest_pos_s1 (c : Ctx) {z : State} (hz : z ∈ Dom) (hs : c.sC z = 1)
    (hne : ¬(c.iC z = 1 ∧ c.vC z = 1)) : 0 < c.Wrest z := by
  have hi := c.iC_pos hz; have hv := c.vC_pos hz; have hx := c.xC_pos hz
  have ha := c.a_pos; have hX := c.Xs_pos; have hZ := c.hZs
  unfold Wrest
  rw [hs]
  have k1 : c.vC z * 1 / c.iC z + c.iC z / c.vC z - 2 * Real.sqrt 1
      = (c.vC z - c.iC z) ^ 2 / (c.iC z * c.vC z) := by
    rw [Real.sqrt_one]; field_simp; ring
  rw [k1]
  have t1 : 0 ≤ (c.vC z - c.iC z) ^ 2 / (c.iC z * c.vC z) := by positivity
  have t2 : 0 ≤ c.a * (c.Zs / c.Xs) * (c.vC z - 1) ^ 2 / c.xC z := by positivity
  have t3 : c.a * c.ω * (1 - 1) ^ 2 / 1 = 0 := by ring
  by_cases hv1 : c.vC z = 1
  · have hi1 : c.iC z ≠ 1 := fun h => hne ⟨h, hv1⟩
    have : 0 < (c.vC z - c.iC z) ^ 2 / (c.iC z * c.vC z) := by
      have : c.vC z - c.iC z ≠ 0 := by rw [hv1]; intro h; exact hi1 (by linarith)
      positivity
    have := mul_pos ha this
    linarith
  · have : 0 < c.a * (c.Zs / c.Xs) * (c.vC z - 1) ^ 2 / c.xC z := by
      have : c.vC z - 1 ≠ 0 := sub_ne_zero.2 hv1
      positivity
    have := mul_nonneg ha.le t1
    linarith

lemma F0j_zero (c : Ctx) {j : Bool} {z : State} (h : c.sC z = 1 ∧ c.YC z = 0) : c.F0j j z = 0 := by
  unfold F0j; rw [h.1, h.2]; simp [Cfun]; norm_num

section zero

lemma θ_zero (c : Ctx) (hd0 : c.d = 0) : c.θ = thetaf 0 c.ρ1 c.ρ2 := by unfold θ; rw [hd0]
lemma Γ_zero (c : Ctx) (hd0 : c.d = 0) : c.Γ = Gamf 0 c.ρ1 c.ρ2 c.ζ := by unfold Γ; rw [hd0]
lemma U_zero (c : Ctx) (hd0 : c.d = 0) : c.U = 0 := by unfold U Uf; rw [hd0]; simp

lemma F0j_eq (c : Ctx) (hd0 : c.d = 0) {j : Bool} {z : State} (hj : z ∈ c.PY j) :
    c.F0j j z = F0 c.ρ1 c.ρ2 c.ζ (c.sC z) (c.YC z) := by
  have hθ := c.θ_zero hd0
  have hΓ := c.Γ_zero hd0
  cases j
  · have h : c.YC z ≤ 0 := hj
    unfold F0j F0 b0; simp only [bj]; rw [hθ, hΓ]
    rcases eq_or_lt_of_le h with h0 | hlt
    · rw [h0]; simp
    · simp only [not_le.2 hlt, ↓reduceIte]
  · have h : 0 ≤ c.YC z := hj
    unfold F0j F0 b0; simp only [bj]; rw [hθ, hΓ]; simp only [h, ↓reduceIte]

/-- The N4 constraint holds when `u ≤ ε₁`. -/
lemma con_eps1 (c : Ctx) (hd0 : c.d = 0) {z : State} (hz : z ∈ Dom) (hu : c.uC z ≤ eps1 c.ρ1 c.ρ2 c.ζ) :
    0 ≤ c.YC z ∨ c.sC z ≤ 1 + Gamf 0 c.ρ1 c.ρ2 c.ζ + eps1 c.ρ1 c.ρ2 c.ζ := by
  rcases le_total 0 (c.YC z) with h | h
  · exact Or.inl h
  · right
    have hcon := c.con hz
    have hY1 := c.YC_ge hz
    have hγ := c.γ_nonneg
    have hζγ := c.ζγ_eq
    rw [← c.Γ_zero hd0]
    nlinarith

lemma W0_pos (c : Ctx) (hd0 : c.d = 0) {j : Bool} {z : State} (hz : z ∈ Dom) (hj : z ∈ c.PY j)
    (hcon : 0 ≤ c.YC z ∨ c.sC z ≤ 1 + Gamf 0 c.ρ1 c.ρ2 c.ζ + eps1 c.ρ1 c.ρ2 c.ζ)
    (hne : ¬(c.sC z = 1 ∧ c.iC z = 1 ∧ c.YC z = 0 ∧ c.vC z = 1)) : 0 < c.W0 j z := by
  unfold W0
  have hW := c.Wrest_nonneg hz
  have haθ : 0 < c.a * c.θ := mul_pos c.a_pos c.θ_pos
  by_cases h0 : c.sC z = 1 ∧ c.YC z = 0
  · rw [c.F0j_zero h0]
    have := c.Wrest_pos_s1 hz h0.1 (fun h => hne ⟨h0.1, h.1, h0.2, h.2⟩)
    linarith
  · rw [c.F0j_eq hd0 hj]
    have := F0_pos_ext c.h1 c.h2 c.ζ_pos (c.sC_pos hz) (c.YC_ge hz) hcon h0
    have := mul_pos haθ this
    linarith

lemma W0_nonneg (c : Ctx) (hd0 : c.d = 0) {j : Bool} {z : State} (hz : z ∈ Dom) (hj : z ∈ c.PY j)
    (hcon : 0 ≤ c.YC z ∨ c.sC z ≤ 1 + Gamf 0 c.ρ1 c.ρ2 c.ζ + eps1 c.ρ1 c.ρ2 c.ζ) :
    0 ≤ c.W0 j z := by
  unfold W0
  have hW := c.Wrest_nonneg hz
  have haθ : 0 < c.a * c.θ := mul_pos c.a_pos c.θ_pos
  by_cases h0 : c.sC z = 1 ∧ c.YC z = 0
  · rw [c.F0j_zero h0]; linarith
  · rw [c.F0j_eq hd0 hj]
    have := F0_pos_ext c.h1 c.h2 c.ζ_pos (c.sC_pos hz) (c.YC_ge hz) hcon h0
    have := mul_pos haθ this
    linarith

end zero

lemma Nneg_zero_ge (c : Ctx) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 1 / 3 ≤ Nneg c.Γ 0 y := by
  unfold Nneg rf
  have hΓ := c.Γ_pos
  simp only [zero_div, add_zero, Real.sqrt_one]
  have : 0 ≤ c.Γ / (1 + Real.sqrt c.Γ) * y := by positivity
  nlinarith

lemma abs_bj_le (c : Ctx) {j : Bool} {z : State} {M : ℝ} (hj : z ∈ c.PY j) (hY1 : -1 ≤ c.YC z)
    (hYM : c.YC z ≤ M) : |c.bj j (c.YC z)| ≤ max M 3 := by
  cases j
  · have h : c.YC z ≤ 0 := hj
    simp only [bj]
    have hN := c.Nneg_zero_ge (y := -c.YC z) (by linarith) (by linarith)
    have hN0 : 0 < Nneg c.Γ 0 (-c.YC z) := by linarith
    rw [abs_div, abs_of_pos hN0, div_le_iff₀ hN0, abs_of_nonpos h]
    have : (3:ℝ) ≤ max M 3 := le_max_right _ _
    nlinarith
  · have h : 0 ≤ c.YC z := hj
    simp only [bj]
    rw [abs_of_nonneg h]
    exact le_trans hYM (le_max_left _ _)

lemma continuousAt_W0 (c : Ctx) (j : Bool) {z : State} (hz : z ∈ Dom) (hj : z ∈ c.PY j) :
    ContinuousAt (c.W0 j) z := by
  have hs : c.sC z ≠ 0 := (c.sC_pos hz).ne'
  have hθ : c.θ ≠ 0 := c.θ_pos.ne'
  have hF : ContinuousAt (c.F0j j) z := by
    cases j
    · have h : c.YC z ≤ 0 := hj
      have hY1 := c.YC_ge hz
      have hN : Nneg c.Γ 0 (-c.YC z) ≠ 0 := by
        have := c.Nneg_zero_ge (y := -c.YC z) (by linarith) (by linarith); linarith
      unfold F0j; simp only [bj]; unfold Cfun
      fun_prop (disch := with_reducible assumption)
    · unfold F0j; simp only [bj]; unfold Cfun
      fun_prop (disch := with_reducible assumption)
  exact (continuousAt_const.mul hF).add (c.continuousAt_Wrest hz)

/-! ### `V0`: positivity, zero set, continuity -/

lemma V0_nonneg (c : Ctx) {z : State} (hz : z ∈ Dom) : 0 ≤ c.V0 z := by
  unfold V0
  have := c.Vlog_nonneg hz
  have := c.Psi_nonneg (u := 0) (by linarith [c.Mk_pos]) (c.YC_ge hz)
  have := c.c0_pos
  positivity

lemma Vlog_le_V0 (c : Ctx) {z : State} (hz : z ∈ Dom) : c.Vlog z ≤ c.V0 z := by
  unfold V0
  have := c.Psi_nonneg (u := 0) (by linarith [c.Mk_pos]) (c.YC_ge hz)
  have := c.c0_pos
  have : 0 ≤ c.c0 * c.Psi 0 (c.YC z) := by positivity
  linarith

lemma V0_eq_zero (c : Ctx) {z : State} (hz : z ∈ Dom) (h : c.V0 z = 0) :
    c.sC z = 1 ∧ c.iC z = 1 ∧ c.vC z = 1 ∧ c.YC z = 0 := by
  have hs := c.sC_pos hz; have hi := c.iC_pos hz; have hv := c.vC_pos hz; have hx := c.xC_pos hz
  have e1 := ell_nonneg hi
  have e2 := div_nonneg (ell_nonneg hs) c.ζ_pos.le
  have e3 := mul_nonneg c.Xs_pos.le (ell_nonneg hx)
  have e4 := mul_nonneg c.hZs.le (ell_nonneg hv)
  have hcm := c.cm_pos
  have hc0 := c.c0_pos
  have hΨ := c.Psi_nonneg (u := 0) (by linarith [c.Mk_pos]) (c.YC_ge hz)
  unfold V0 Vlog at h
  have hm4 : 0 ≤ c.cm * (c.Xs * ell (c.xC z) + c.Zs * ell (c.vC z)) := by positivity
  have hrest : 0 ≤ c.c0 * c.Psi 0 (c.YC z) := by positivity
  have z1 : ell (c.iC z) = 0 := by linarith
  have z2 : ell (c.sC z) / c.ζ = 0 := by linarith
  have z3 : c.cm * (c.Xs * ell (c.xC z) + c.Zs * ell (c.vC z)) = 0 := by linarith
  have z4 : c.c0 * c.Psi 0 (c.YC z) = 0 := by linarith
  refine ⟨ell_eq_zero hs ?_, ell_eq_zero hi z1, ell_eq_zero hv ?_, ?_⟩
  · rcases div_eq_zero_iff.1 z2 with h | h
    · exact h
    · exact absurd h c.ζ_pos.ne'
  · have : c.Xs * ell (c.xC z) + c.Zs * ell (c.vC z) = 0 := by
      rcases mul_eq_zero.1 z3 with h | h
      · exact absurd h hcm.ne'
      · exact h
    have : c.Zs * ell (c.vC z) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h c.hZs.ne'
    · exact h
  · by_contra hY
    have := c.Psi_pos (u := 0) (by linarith [c.Mk_pos]) (c.YC_ge hz) hY
    have := mul_pos hc0 this
    linarith

lemma continuousOn_V0 (c : Ctx) : ContinuousOn c.V0 Dom := by
  have h1 := c.continuousOn_Vlog
  have h3 : ContinuousOn (fun z => c.Psi 0 (c.YC z)) Dom := by
    have := c.continuousOn_Psi.comp ((continuous_const (y := (0:ℝ))).prodMk c.continuous_YC).continuousOn
      (fun z hz => by simp only [mem_ofPred_eq]; exact c.YC_ge hz)
    exact this
  unfold V0
  exact h1.add (continuousOn_const.mul h3)

lemma continuousAt_V0 (c : Ctx) {z : State} (hz : z ∈ Dom') : ContinuousAt c.V0 z :=
  c.continuousOn_V0.continuousAt (mem_of_superset (isOpen_Dom'.mem_nhds hz) Dom'_sub)

lemma V0_e (c : Ctx) : c.V0 c.e = 0 := by
  have hs : c.sC c.e = 1 := by unfold sC; rw [c.e0]; exact div_self c.hSs.ne'
  have hi : c.iC c.e = 1 := by unfold iC; rw [c.e1]; exact div_self c.hIs.ne'
  have hY : c.YC c.e = 0 := by unfold YC; rw [c.e2, div_self c.Rs_pos.ne']; ring
  have hv : c.vC c.e = 1 := by unfold vC; rw [c.e4]; exact div_self c.hZs.ne'
  have hx : c.xC c.e = 1 := by unfold xC; rw [c.e4]; exact div_self c.Xs_pos.ne'
  unfold V0 Vlog
  rw [hs, hi, hx, hv, hY, c.Psi_zero]
  simp [ell]

/-! ### along a trajectory -/

section traj

lemma hasDeriv_u0 {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) (hd0 : c.d = 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => c.uC (x s)) (-c.uC (x t)) (Ici t) t := by
  have h := hasDeriv_uC hx ht
  rw [c.duf_eq, c.U_zero hd0, zero_mul, sub_zero] at h
  exact h

lemma u_eq {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) (hd0 : c.d = 0) {t : ℝ} (ht : 0 ≤ t) :
    c.uC (x t) = c.uC (x 0) * Real.exp (-t) := by
  set g : ℝ → ℝ := fun t => c.uC (x t) * Real.exp t with hg
  have hcont : ContinuousOn g (Icc 0 t) := by
    have h1 : ContinuousOn (fun s => c.uC (x s)) (Ici 0) :=
      c.continuous_uC.comp_continuousOn (continuousOn_x hx)
    exact (h1.mono Icc_subset_Ici_self).mul (by fun_prop)
  have hder : ∀ s ∈ Ico 0 t, HasDerivWithinAt g 0 (Ici s) s := by
    intro s hs
    have h1 := hasDeriv_u0 hx hd0 hs.1
    have h2 : HasDerivAt (fun t => Real.exp t) (Real.exp s) s := Real.hasDerivAt_exp s
    have := h1.fun_mul h2.hasDerivWithinAt
    exact HasDerivWithinAt.congr_deriv this (by ring)
  have := constant_of_has_deriv_right_zero hcont hder t ⟨ht, le_rfl⟩
  simp only [hg, Real.exp_zero, mul_one] at this
  have e : c.uC (x t) = c.uC (x t) * Real.exp t * Real.exp (-t) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  rw [e, this]

lemma abs_u_eq {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) (hd0 : c.d = 0) {t : ℝ} (ht : 0 ≤ t) :
    |c.uC (x t)| = |c.uC (x 0)| * Real.exp (-t) := by
  rw [u_eq hx hd0 ht, abs_mul, abs_of_pos (Real.exp_pos _)]

lemma hasDeriv_absu {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) (hd0 : c.d = 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => |c.uC (x s)|) (-|c.uC (x t)|) (Ici t) t := by
  have h := (((hasDerivAt_neg t).exp).const_mul |c.uC (x 0)|).hasDerivWithinAt (s := Ici t)
  refine (h.congr_of_mem (fun s hs => abs_u_eq hx hd0 (le_trans ht hs)) self_mem_Ici).congr_deriv ?_
  rw [abs_u_eq hx hd0 ht]; ring

lemma u_small {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) (hd0 : c.d = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T0, 0 ≤ T0 ∧ ∀ t, T0 ≤ t → |c.uC (x t)| ≤ δ := by
  have hlim : Tendsto (fun t => |c.uC (x 0)| * Real.exp (-t)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul |c.uC (x 0)|
    simpa using this
  obtain ⟨T1, hT1⟩ := (hlim.eventually (ge_mem_nhds hδ)).exists_forall_of_atTop
  refine ⟨max 0 T1, le_max_left _ _, fun t ht => ?_⟩
  rw [abs_u_eq hx hd0 (le_trans (le_max_left _ _) ht)]
  exact hT1 t (le_trans (le_max_right _ _) ht)

lemma rslope_phi0 {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) (hd0 : c.d = 0) {K K2 t : ℝ} (ht : 0 ≤ t)
    (h4 : x t 4 < 1)
    (hpert : c.pert (x t) ≤ K * |Tt x t|)
    (hb : ∀ j, x t ∈ c.PY j → c.a * c.θ * |c.bj j (c.YC (x t))| ≤ K2) :
    ∃ j, x t ∈ c.PY j ∧ RSlopeLE (fun s => c.V0 (x s) + K / c.m * |Tt x s| + K2 * |c.uC (x s)|) t
      (-(c.W0 j (x t))) := by
  obtain ⟨j, hj, hsl⟩ := slope_V0 hx ht h4
  refine ⟨j, hj, ?_⟩
  have h := (hsl.add_hasDerivWithinAt ((hasDeriv_absT hx ht).const_mul (K / c.m))).add_hasDerivWithinAt
    ((hasDeriv_absu hx hd0 ht).const_mul K2)
  refine h.mono ?_
  have hm := c.hm
  have e1 : K / c.m * (-c.m * |Tt x t|) = -(K * |Tt x t|) := by field_simp
  have hbu : c.a * c.θ * c.bj j (c.YC (x t)) * c.uC (x t) ≤ K2 * |c.uC (x t)| := by
    calc c.a * c.θ * c.bj j (c.YC (x t)) * c.uC (x t)
        ≤ |c.a * c.θ * c.bj j (c.YC (x t)) * c.uC (x t)| := le_abs_self _
      _ = c.a * c.θ * |c.bj j (c.YC (x t))| * |c.uC (x t)| := by
          rw [abs_mul, abs_mul, abs_of_pos (mul_pos c.a_pos c.θ_pos)]
      _ ≤ K2 * |c.uC (x t)| := mul_le_mul_of_nonneg_right (hb j hj) (abs_nonneg _)
  linarith

end traj

end Ctx

end RossMacdonaldMain

end

/-! ═══════════════ part `Zero3` ═══════════════ -/

section

/-!
# Part `Zero3`: `δ = 0` (attraction and stability), the core theorem, and **T1**

As for `δ > 0` (files `Conv`, `Stab`), with `V0` in place of `V`, the two pieces `Y ≥ 0`, `Y ≤ 0`, and the
extra term `K2 |u|` in `φ` (`u(t) = u(0) e^{-t}`); the N4 constraint `u ≤ ε₁` holds from some time on
(attraction) or in a small ball (stability).
-/

open Set Filter Topology Metric
open RossMacdonaldAllParams RMAnalysis RMTools

namespace RossMacdonaldMain

namespace Ctx

lemma uC_e (c : Ctx) : c.uC c.e = 0 := by
  have hs : c.sC c.e = 1 := by unfold sC; rw [c.e0]; exact div_self c.hSs.ne'
  have hi : c.iC c.e = 1 := by unfold iC; rw [c.e1]; exact div_self c.hIs.ne'
  have hY : c.YC c.e = 0 := by unfold YC; rw [c.e2, div_self c.Rs_pos.ne']; ring
  unfold uC; rw [hs, hi, hY]; ring

lemma Icc_Dom (c : Ctx) {Vb : ℝ} {z : State} (hz : z ∈ Icc (c.lo Vb) c.hi) : z ∈ Dom := by
  have hlo : c.lo Vb ≤ z := hz.1
  have hhi : z ≤ c.hi := hz.2
  have h0 : c.Ss * Real.exp (-1 - c.ζ * Vb) ≤ z 0 := hlo 0
  have h1 : c.Is * Real.exp (-1 - Vb) ≤ z 1 := hlo 1
  have h2 : (0:ℝ) ≤ z 2 := hlo 2
  have h4 : c.Zs * Real.exp (-1 - Vb / (c.cm * c.Zs)) ≤ z 4 := hlo 4
  have h4' : z 4 ≤ c.Zp := hhi 4
  have := c.hSs; have := c.hIs; have := c.hZs; have := c.Zp_lt_one
  have e0 : 0 < c.Ss * Real.exp (-1 - c.ζ * Vb) := by positivity
  have e1 : 0 < c.Is * Real.exp (-1 - Vb) := by positivity
  have e4 : 0 < c.Zs * Real.exp (-1 - Vb / (c.cm * c.Zs)) := by positivity
  exact ⟨by linarith, by linarith, h2, by linarith, by linarith⟩

noncomputable def Kc0 (c : Ctx) (Vb ε : ℝ) (j : Bool) : Set State :=
  (Icc (c.lo Vb) c.hi ∩ {z | ε / 2 ≤ c.D4 z}) ∩ (c.PY j ∩ {z | c.uC z ≤ eps1 c.ρ1 c.ρ2 c.ζ})

lemma isCompact_Kc0 (c : Ctx) (Vb ε : ℝ) (j : Bool) : IsCompact (c.Kc0 Vb ε j) :=
  (isCompact_Icc.inter_right (isClosed_le continuous_const c.continuous_D4)).inter_right
    ((c.isClosed_PY j).inter (isClosed_le c.continuous_uC continuous_const))

lemma W0_pos_Kc0 (c : Ctx) (hd0 : c.d = 0) {Vb ε : ℝ} (hε : 0 < ε) {j : Bool} {z : State}
    (hz : z ∈ c.Kc0 Vb ε j) : 0 < c.W0 j z := by
  have hD := c.Icc_Dom hz.1.1
  apply c.W0_pos hd0 hD hz.2.1 (c.con_eps1 hd0 hD hz.2.2)
  rintro ⟨h0, h1, h2, h4⟩
  have hD4 : ε / 2 ≤ c.D4 z := hz.1.2
  have := c.hSs; have := c.hIs; have := c.hZs; have := c.Rs_pos
  have e0 : z 0 = c.Ss := by unfold sC at h0; field_simp at h0; linarith
  have e1 : z 1 = c.Is := by unfold iC at h1; field_simp at h1; linarith
  have e2 : z 2 = c.Rs := by unfold YC at h2; field_simp at h2; linarith
  have e4 : z 4 = c.Zs := by unfold vC at h4; field_simp at h4; linarith
  have : c.D4 z = 0 := by unfold D4; rw [e0, e1, e2, e4]; simp
  linarith

lemma exists_w0 (c : Ctx) (hd0 : c.d = 0) (Vb : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w, 0 < w ∧ ∀ j, ∀ z ∈ c.Kc0 Vb ε j, w ≤ c.W0 j z := by
  have hex : ∀ j, ∃ w, 0 < w ∧ ∀ z ∈ c.Kc0 Vb ε j, w ≤ c.W0 j z := fun j =>
    exists_pos_lower (c.isCompact_Kc0 Vb ε j)
      (fun z hz => (c.continuousAt_W0 j (c.Icc_Dom hz.1.1) hz.2.1).continuousWithinAt)
      (fun z hz => c.W0_pos_Kc0 hd0 hε hz)
  choose w hw0 hw using hex
  refine ⟨min (w true) (w false), lt_min (hw0 _) (hw0 _), ?_⟩
  intro j z hz
  refine le_trans ?_ (hw j z hz)
  cases j <;> simp

section traj

/-- `pert ≤ K0 |T|` on the eventual region. -/
lemma pert_region {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) {t : ℝ} (ht : 0 ≤ t) (b1 : x t 1 ≤ c.Nb)
    (b4 : x t 4 ≤ c.Zp)
    (b5 : x t 1 / x t 4 ≤ c.Cq) :
    c.pert (x t) ≤ c.a * (c.Nb * c.Xs / (c.Is * (1 - c.Zp)) + c.Cq * c.Zs / c.Is) * |Tt x t| := by
  have hZp := c.Zp_lt_one; have hIs := c.hIs; have hXs := c.Xs_pos; have hZs := c.hZs
  have ha := c.a_pos
  have h1Zp : 0 < 1 - c.Zp := by linarith
  have hz := mem_Dom hx ht (by linarith)
  have hp := c.pert_le hz
  have hx1 := pos_comp hx 1 ht
  have hx4p := pos_comp hx 4 ht
  have hq : c.iC (x t) * (c.Xs / (1 - x t 4) + c.Zs / x t 4)
      ≤ c.Nb * c.Xs / (c.Is * (1 - c.Zp)) + c.Cq * c.Zs / c.Is := by
    have e : c.iC (x t) * (c.Xs / (1 - x t 4) + c.Zs / x t 4)
        = x t 1 * c.Xs / (c.Is * (1 - x t 4)) + (x t 1 / x t 4) * c.Zs / c.Is := by
      unfold iC
      have : 1 - x t 4 ≠ 0 := by linarith
      field_simp
    rw [e]
    have q1 : x t 1 * c.Xs / (c.Is * (1 - x t 4)) ≤ c.Nb * c.Xs / (c.Is * (1 - c.Zp)) := by
      apply div_le_div₀ (by have := c.Nb_pos; positivity) (mul_le_mul_of_nonneg_right b1 hXs.le)
        (mul_pos hIs h1Zp) (mul_le_mul_of_nonneg_left (by linarith) hIs.le)
    have q2 : (x t 1 / x t 4) * c.Zs / c.Is ≤ c.Cq * c.Zs / c.Is := by
      apply div_le_div_of_nonneg_right _ hIs.le
      exact mul_le_mul_of_nonneg_right b5 hZs.le
    linarith
  have hT : Tt x t = x t 3 + x t 4 - 1 := rfl
  calc c.pert (x t)
      ≤ c.a * |x t 3 + x t 4 - 1| * (c.iC (x t) * (c.Xs / (1 - x t 4) + c.Zs / x t 4)) := hp
    _ ≤ c.a * |x t 3 + x t 4 - 1| * (c.Nb * c.Xs / (c.Is * (1 - c.Zp)) + c.Cq * c.Zs / c.Is) :=
      mul_le_mul_of_nonneg_left hq (mul_nonneg ha.le (abs_nonneg _))
    _ = _ := by rw [hT]; ring

/-- **Global attraction for `δ = 0`.** -/
theorem tendsto_zero {c : Ctx} {x : ℝ → State} (hx : ForwardSolution c.P x) (hd0 : c.d = 0) :
    Tendsto x atTop (𝓝 c.e) := by
  obtain ⟨t0, ht0, hreg⟩ := region hx
  have hm := c.hm; have hZp := c.Zp_lt_one; have hNb := c.Nb_pos; have hRs := c.Rs_pos
  have hIs := c.hIs; have hXs := c.Xs_pos; have hZs := c.hZs; have hCq := c.Cq_pos
  have ha := c.a_pos; have hθ := c.θ_pos
  have heps := eps1_pos c.h1 c.h2 c.ζ_pos
  set K0 := c.a * (c.Nb * c.Xs / (c.Is * (1 - c.Zp)) + c.Cq * c.Zs / c.Is) with hK0
  have h1Zp : 0 < 1 - c.Zp := by linarith
  have hK0pos : 0 ≤ K0 := by positivity
  set K2 := c.a * c.θ * max (c.Nb / c.Rs) 3 with hK2
  have hK2pos : 0 ≤ K2 := by positivity
  obtain ⟨t2, ht2a, ht2⟩ := u_small hx hd0 heps
  set t3 := max t0 t2 with ht3
  have ht03 : t0 ≤ t3 := le_max_left _ _
  have ht3a : 0 ≤ t3 := le_trans ht0 ht03
  have hx4 : ∀ t, t0 ≤ t → x t 4 < 1 := fun t ht => by linarith [(hreg t ht).2.2.2.1]
  have hDom : ∀ t, t0 ≤ t → x t ∈ Dom := fun t ht => mem_Dom hx (le_trans ht0 ht) (hx4 t ht)
  have hpert : ∀ t, t0 ≤ t → c.pert (x t) ≤ K0 * |Tt x t| := fun t ht => by
    obtain ⟨b0, b1, b2, b4, b5, b6⟩ := hreg t ht
    exact pert_region hx (le_trans ht0 ht) b1 b4 b5
  have hb : ∀ t, t0 ≤ t → ∀ j, x t ∈ c.PY j → c.a * c.θ * |c.bj j (c.YC (x t))| ≤ K2 := by
    intro t ht j hj
    have hz := hDom t ht
    have hYM : c.YC (x t) ≤ c.Nb / c.Rs := by
      have b2 := (hreg t ht).2.2.1
      unfold YC
      have : x t 2 / c.Rs ≤ c.Nb / c.Rs := div_le_div_of_nonneg_right b2 hRs.le
      linarith
    exact mul_le_mul_of_nonneg_left (c.abs_bj_le hj (c.YC_ge hz) hYM) (mul_pos ha hθ).le
  set φ : ℝ → ℝ := fun s => c.V0 (x s) + K0 / c.m * |Tt x s| + K2 * |c.uC (x s)| with hφ
  have hslope : ∀ t, t0 ≤ t → ∃ j, x t ∈ c.PY j ∧ RSlopeLE φ t (-(c.W0 j (x t))) := fun t ht =>
    rslope_phi0 hx hd0 (le_trans ht0 ht) (hx4 t ht) (hpert t ht) (hb t ht)
  have hcon : ∀ t, t3 ≤ t → 0 ≤ c.YC (x t) ∨
      c.sC (x t) ≤ 1 + Gamf 0 c.ρ1 c.ρ2 c.ζ + eps1 c.ρ1 c.ρ2 c.ζ := fun t ht =>
    c.con_eps1 hd0 (hDom t (le_trans ht03 ht))
      (le_trans (le_abs_self _) (ht2 t (le_trans (le_max_right _ _) ht)))
  have h0 : ∀ t, t3 ≤ t → RSlopeLE φ t 0 := fun t ht => by
    obtain ⟨j, hj, h⟩ := hslope t (le_trans ht03 ht)
    exact h.mono (by linarith [c.W0_nonneg hd0 (hDom t (le_trans ht03 ht)) hj (hcon t ht)])
  have hφc : ContinuousOn φ (Ici t3) := by
    have hV : ContinuousOn (fun s => c.V0 (x s)) (Ici t3) :=
      c.continuousOn_V0.comp ((continuousOn_x hx).mono (Ici_subset_Ici.2 ht3a))
        (fun s hs => hDom s (le_trans ht03 hs))
    have hT : ContinuousOn (fun s => |Tt x s|) (Ici t3) := by
      have h3 := continuousOn_comp hx 3
      have h4 := continuousOn_comp hx 4
      have : ContinuousOn (fun s => x s 3 + x s 4 - 1) (Ici 0) := (h3.add h4).sub continuousOn_const
      exact (this.abs).mono (Ici_subset_Ici.2 ht3a)
    have hu : ContinuousOn (fun s => |c.uC (x s)|) (Ici t3) :=
      ((c.continuous_uC.comp_continuousOn (continuousOn_x hx)).abs).mono (Ici_subset_Ici.2 ht3a)
    exact (hV.add (continuousOn_const.mul hT)).add (continuousOn_const.mul hu)
  have hφb : ∀ t, t3 ≤ t → 0 ≤ φ t := fun t ht => by
    have := c.V0_nonneg (hDom t (le_trans ht03 ht))
    have : 0 ≤ K0 / c.m * |Tt x t| := by positivity
    have : 0 ≤ K2 * |c.uC (x t)| := by positivity
    simp only [hφ]; linarith
  have hbox : ∀ t, t3 ≤ t → x t ∈ Icc (0 : State) (fun _ => c.Nb + 2) := by
    intro t ht
    obtain ⟨b0, b1, b2, b4, b5, b6⟩ := hreg t (le_trans ht03 ht)
    have p := fun k => (pos_comp hx k (le_trans ht3a ht)).le
    have hT : Tt x t = x t 3 + x t 4 - 1 := rfl
    have b3 : x t 3 ≤ c.Nb + 2 := by
      have := (abs_le.1 b6).2; rw [hT] at this; linarith [pos_comp hx 4 (le_trans ht3a ht)]
    refine ⟨fun k => p k, fun k => ?_⟩
    fin_cases k <;> simp <;> linarith
  obtain ⟨Kl, hKl⟩ := lipschitz_after hx ht3a hbox
  refine tendsto_of_rslope x φ t3 c.e Kl hφc hφb hKl h0 ?_
  intro ε hε
  have hanti := antitoneOn_of_rslope hφc h0
  set Vb := φ t3 with hVb
  have hVle : ∀ t, t3 ≤ t → c.V0 (x t) ≤ Vb := fun t ht => by
    have h1 : φ t ≤ φ t3 := hanti self_mem_Ici ht ht
    have : 0 ≤ K0 / c.m * |Tt x t| := by positivity
    have : 0 ≤ K2 * |c.uC (x t)| := by positivity
    simp only [hφ] at h1 ⊢; linarith
  obtain ⟨w, hw0, hw⟩ := c.exists_w0 hd0 Vb hε
  obtain ⟨T2, hT2a, hT2⟩ := T_small hx (half_pos hε)
  refine ⟨w, hw0, max t3 T2, fun t ht hfar => ?_⟩
  have ht3' : t3 ≤ t := le_trans (le_max_left _ _) ht
  have ht0' : t0 ≤ t := le_trans ht03 ht3'
  obtain ⟨j, hj, hsl⟩ := hslope t ht0'
  refine hsl.mono (neg_le_neg ?_)
  apply hw j (x t)
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hj, ?_⟩
  · have hz := hDom t ht0'
    obtain ⟨l1, l2, l3⟩ := c.ell_le_Vlog hz
    have hVl := c.Vlog_le_V0 hz
    have hV := hVle t ht3'
    have q1 := le_of_ell_le (c.iC_pos hz) (le_trans l1 (le_trans hVl hV))
    have q0 := le_of_ell_le (c.sC_pos hz)
      (le_trans l2 (mul_le_mul_of_nonneg_left (le_trans hVl hV) c.ζ_pos.le))
    have q4 := le_of_ell_le (c.vC_pos hz)
      (le_trans l3 (div_le_div_of_nonneg_right (le_trans hVl hV) (mul_pos c.cm_pos hZs).le))
    have hSs := c.hSs
    have r0 : c.Ss * Real.exp (-1 - c.ζ * Vb) ≤ x t 0 := by
      have := mul_le_mul_of_nonneg_left q0 hSs.le
      unfold sC at this; rwa [mul_div_cancel₀ _ hSs.ne'] at this
    have r1 : c.Is * Real.exp (-1 - Vb) ≤ x t 1 := by
      have := mul_le_mul_of_nonneg_left q1 hIs.le
      unfold iC at this; rwa [mul_div_cancel₀ _ hIs.ne'] at this
    have r4 : c.Zs * Real.exp (-1 - Vb / (c.cm * c.Zs)) ≤ x t 4 := by
      have := mul_le_mul_of_nonneg_left q4 hZs.le
      unfold vC at this; rwa [mul_div_cancel₀ _ hZs.ne'] at this
    have p2 := (pos_comp hx 2 (le_trans ht0 ht0')).le
    have p3 := (pos_comp hx 3 (le_trans ht0 ht0')).le
    intro k
    fin_cases k <;> simp [lo] <;> linarith
  · obtain ⟨b0, b1, b2, b4, b5, b6⟩ := hreg t ht0'
    have hT : Tt x t = x t 3 + x t 4 - 1 := rfl
    have b3 : x t 3 ≤ c.Nb + 2 := by
      have := (abs_le.1 b6).2; rw [hT] at this; linarith [pos_comp hx 4 (le_trans ht0 ht0')]
    intro k
    fin_cases k <;> simp [hi] <;> linarith
  · show ε / 2 ≤ c.D4 (x t)
    have hT := hT2 t (le_trans (le_max_right _ _) ht)
    exact c.D4_ge hε hfar hT
  · show c.uC (x t) ≤ eps1 c.ρ1 c.ρ2 c.ζ
    exact le_trans (le_abs_self _) (ht2 t (le_trans (le_max_right _ _) ht3'))

end traj

/-- **Lyapunov stability (`δ = 0`).** -/
theorem stable_zero (c : Ctx) (hd0 : c.d = 0) : LyapunovStable c.P c.e := by
  intro ε hε
  have hSs := c.hSs; have hIs := c.hIs; have hRs := c.Rs_pos; have hZs := c.hZs
  have hXs := c.Xs_pos; have hm := c.hm; have ha := c.a_pos; have hθ := c.θ_pos
  have hXZ : c.Xs + c.Zs = 1 := by unfold Xs; ring
  have heps := eps1_pos c.h1 c.h2 c.ζ_pos
  obtain ⟨ru, hru, hu⟩ := Metric.continuousAt_iff.1 c.continuous_uC.continuousAt _ heps
  set r := min ε (min (c.Ss / 2) (min (c.Is / 2) (min (c.Rs / 2) (min (c.Zs / 2)
    (min (c.Xs / 2) (ru / 2)))))) with hr
  have hr0 : 0 < r := lt_min hε (lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith)
    (lt_min (by linarith) (lt_min (by linarith) (by linarith))))))
  have hrε : r ≤ ε := min_le_left _ _
  have hrS : r ≤ c.Ss / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hrI : r ≤ c.Is / 2 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hrR : r ≤ c.Rs / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hrZ : r ≤ c.Zs / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hrX : r ≤ c.Xs / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (min_le_left _ _)))))
  have hrU : r ≤ ru / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (min_le_right _ _)))))
  set K2 := c.a * c.θ * 3 with hK2
  -- the closed ball
  have ball : ∀ z : State, dist z c.e ≤ r →
      z ∈ Dom' ∧ c.pert z ≤ 6 * c.a * |z 3 + z 4 - 1| ∧ |c.uC z| ≤ eps1 c.ρ1 c.ρ2 c.ζ ∧
        c.YC z ≤ 1 := by
    intro z hz
    have hk : ∀ k, |z k - c.e k| ≤ r := fun k => by
      have := dist_le_pi_dist z c.e k; rw [Real.dist_eq] at this; linarith
    have b0 := abs_le.1 (hk 0); have b1 := abs_le.1 (hk 1); have b2 := abs_le.1 (hk 2)
    have b4 := abs_le.1 (hk 4)
    rw [c.e0] at b0; rw [c.e1] at b1; rw [c.e2] at b2; rw [c.e4] at b4
    have hD : z ∈ Dom' := ⟨by linarith [b0.1], by linarith [b1.1], by linarith [b2.1],
      by linarith [b4.1], by linarith [b4.2]⟩
    refine ⟨hD, ?_, ?_, ?_⟩
    · have hp := c.pert_le (Dom'_sub hD)
      have h14 : 0 < 1 - z 4 := by linarith [b4.2]
      have h4 : 0 < z 4 := hD.2.2.2.1
      have q1 : c.iC z ≤ 3 / 2 := by unfold iC; rw [div_le_iff₀ hIs]; linarith [b1.2]
      have q2 : c.Xs / (1 - z 4) ≤ 2 := by rw [div_le_iff₀ h14]; linarith [b4.2]
      have q3 : c.Zs / z 4 ≤ 2 := by rw [div_le_iff₀ h4]; linarith [b4.1]
      have q0 : 0 ≤ c.Xs / (1 - z 4) + c.Zs / z 4 :=
        add_nonneg (div_pos hXs h14).le (div_pos hZs h4).le
      have q4 : c.iC z * (c.Xs / (1 - z 4) + c.Zs / z 4) ≤ 6 := by
        have := mul_le_mul q1 (show c.Xs / (1 - z 4) + c.Zs / z 4 ≤ 4 by linarith) q0 (by norm_num)
        linarith
      have := mul_le_mul_of_nonneg_left q4 (mul_nonneg ha.le (abs_nonneg (z 3 + z 4 - 1)))
      linarith
    · have := hu (show dist z c.e < ru by linarith)
      rw [Real.dist_eq, c.uC_e, sub_zero] at this
      exact this.le
    · unfold YC
      have : z 2 / c.Rs ≤ 2 := by rw [div_le_iff₀ hRs]; linarith [b2.2]
      linarith
  set K1 := 6 * c.a with hK1
  set Φ : State → ℝ := fun z => c.V0 z + K1 / c.m * |z 3 + z 4 - 1| + K2 * |c.uC z| with hΦ
  have hTc : Continuous (fun z : State => |z 3 + z 4 - 1|) :=
    (((continuous_apply 3).add (continuous_apply 4)).sub continuous_const).abs
  have hΦc : ∀ z ∈ Dom', ContinuousAt Φ z := fun z hz =>
    ((c.continuousAt_V0 hz).add (continuousAt_const.mul hTc.continuousAt)).add
      (continuousAt_const.mul (c.continuous_uC.abs.continuousAt))
  have hsph : ∀ z ∈ sphere c.e r, z ∈ Dom' := fun z hz => (ball z (le_of_eq hz)).1
  have hΦpos : ∀ z ∈ sphere c.e r, 0 < Φ z := by
    intro z hz
    have hz' := hsph z hz
    have hV := c.V0_nonneg (Dom'_sub hz')
    have hKm : 0 < K1 / c.m := by positivity
    have hT : 0 ≤ K1 / c.m * |z 3 + z 4 - 1| := by positivity
    have hU : 0 ≤ K2 * |c.uC z| := by positivity
    by_contra hneg
    push Not at hneg
    have hV0 : c.V0 z = 0 := by simp only [hΦ] at hneg; linarith
    have hT0 : z 3 + z 4 - 1 = 0 := by
      have h1 : K1 / c.m * |z 3 + z 4 - 1| = 0 := by simp only [hΦ] at hneg; linarith
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hKm.ne'
      · exact abs_eq_zero.1 h
    obtain ⟨h0, h1, h4, h2⟩ := c.V0_eq_zero (Dom'_sub hz') hV0
    have z0 : z 0 = c.Ss := by unfold sC at h0; field_simp at h0; linarith
    have z1 : z 1 = c.Is := by unfold iC at h1; field_simp at h1; linarith
    have z2 : z 2 = c.Rs := by unfold YC at h2; field_simp at h2; linarith
    have z4 : z 4 = c.Zs := by unfold vC at h4; field_simp at h4; linarith
    have z3 : z 3 = c.Xs := by linarith
    have hze : z = c.e := by
      funext k
      fin_cases k
      · exact z0
      · exact z1
      · exact z2
      · exact z3
      · exact z4
    have hzr : dist z c.e = r := hz
    rw [hze, dist_self] at hzr
    linarith
  obtain ⟨κ, hκ0, hκ⟩ := Ctx.exists_pos_lower (isCompact_sphere c.e r)
    (fun z hz => (hΦc z (hsph z hz)).continuousWithinAt) hΦpos
  have hΦe : Φ c.e = 0 := by
    simp only [hΦ, c.V0_e, c.uC_e, c.e3, c.e4, hXZ]; simp
  obtain ⟨δ0, hδ0, hδ⟩ := Metric.continuousAt_iff.1 (hΦc c.e c.e_Dom') κ hκ0
  refine ⟨min δ0 r, lt_min hδ0 hr0, fun x hx h0 t ht => ?_⟩
  have hres := stable_of_rslope x (fun s => Φ (x s)) c.e r κ (continuousOn_x hx) ?_
    (lt_of_lt_of_le h0 (min_le_right _ _)) ?_ ?_ ?_ t ht
  · exact lt_of_lt_of_le hres hrε
  · intro s hs hds
    exact (hΦc _ (ball _ hds).1).comp_continuousWithinAt ((continuousOn_x hx) s hs)
  · have := hδ (lt_of_lt_of_le h0 (min_le_left _ _))
    rw [hΦe, Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  · intro s hs hds
    obtain ⟨hD', hp, hus, hY⟩ := ball _ hds
    have hDs := Dom'_sub hD'
    have hb : ∀ j, x s ∈ c.PY j → c.a * c.θ * |c.bj j (c.YC (x s))| ≤ K2 := by
      intro j hj
      have := c.abs_bj_le hj (c.YC_ge hDs) hY
      have h3 : max (1:ℝ) 3 = 3 := by norm_num
      rw [h3] at this
      exact mul_le_mul_of_nonneg_left this (mul_pos ha hθ).le
    obtain ⟨j, hj, hsl⟩ := rslope_phi0 hx hd0 hs hD'.2.2.2.2 (K := K1) hp hb
    have hcon := c.con_eps1 hd0 hDs (le_trans (le_abs_self _) hus)
    exact hsl.mono (by linarith [c.W0_nonneg hd0 hDs hj hcon])
  · intro s _ hds
    exact hκ _ (show x s ∈ sphere c.e r from hds)

/-- **The core theorem for `δ = 0`.** -/
theorem core_zero (c : Ctx) (hd0 : c.d = 0) : GloballyAsymptoticallyStable c.P c.e :=
  ⟨c.stable_zero hd0, fun _ hx => tendsto_zero hx hd0⟩

/-- **The core theorem** for every normalised system. -/
theorem core_all (c : Ctx) : GloballyAsymptoticallyStable c.P c.e := by
  rcases eq_or_lt_of_le c.hd with h | h
  · exact c.core_zero h.symm
  · exact c.core_pos h

end Ctx

end RossMacdonaldMain

end

/-! ═══════════════ part `T1` ═══════════════ -/

section

/-!
# Part `T1`: the statement T1 of the statement file

`T1_of_core` (file `Transfer`) reduces T1 to the core statement for normalised systems, which is
`Ctx.core_all` (files `Stab` for `δ > 0`, `Zero3` for `δ = 0`).
-/

namespace RossMacdonaldMain

theorem statement_T1 : ∀ P : Params, P.Legal → 1 < R0 P →
    (∃! e : State, EndemicEq P e) ∧ ∀ e : State, EndemicEq P e → GloballyAsymptoticallyStable P e :=
  T1_of_core Ctx.core_all

end RossMacdonaldMain

end

/-! ═══════════════ part `Sol` ═══════════════ -/

section

/-!
# Part `Sol`: solutions of `field P` for `P.Pos` (`δ, r1, r2 ≥ 0`)

* components, derivatives (right derivatives at `t ≥ 0`, two-sided at `t > 0`), continuity;
* `nonneg`: a solution with nonnegative initial value stays nonnegative (proof plan §9(a):
  `n = Σ min(x_k, 0)²`, `n' ≤ C n` on `[0, T]`, Grönwall);
* bounds on the totals `S + I + R`, `X + Z`;
* `pos_after`: if `I(0) + Z(0) > 0` then `S, I, X, Z > 0` for `t > 0` (and `R > 0` if `r1 > 0`);
  `interior_all`: an interior initial value stays interior (proof plan §9(b)).
-/

open Set Filter Topology
open RMTools

namespace RossMacdonaldMain

lemma field0 (P : Params) (z : State) :
    field P z 0 = P.Lamh - P.betav * z 4 * z 0 - P.muh * z 0 + P.r2 * z 2 := by simp [field]
lemma field1 (P : Params) (z : State) :
    field P z 1 = P.betav * z 4 * z 0 - (P.muh + P.delt + P.r1) * z 1 := by simp [field]
lemma field2 (P : Params) (z : State) :
    field P z 2 = P.r1 * z 1 - (P.r2 + P.muh) * z 2 := by simp [field]
lemma field3 (P : Params) (z : State) :
    field P z 3 = P.Lamv - P.betah * z 3 * z 1 - P.muv * z 3 := by simp [field]
lemma field4 (P : Params) (z : State) :
    field P z 4 = P.betah * z 3 * z 1 - P.muv * z 4 := by simp [field]

/-- The derivative of `min(y, 0)²` is `2 min(y, 0)`. -/
lemma hasDerivAt_negsq (y : ℝ) : HasDerivAt (fun w => (min w 0) ^ 2) (2 * min y 0) y := by
  rcases lt_trichotomy y 0 with h | h | h
  · have e : (fun w => (min w 0) ^ 2) =ᶠ[𝓝 y] fun w => w ^ 2 := by
      filter_upwards [Iio_mem_nhds h] with w hw
      rw [min_eq_left (le_of_lt hw)]
    rw [min_eq_left h.le]
    have := (hasDerivAt_pow 2 y).congr_of_eventuallyEq e
    simpa using this
  · subst h
    simp only [min_self, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, smul_eq_mul, mul_zero, sub_zero, min_self]
    refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with w hw
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hw
    simp only [Real.norm_eq_abs]
    have h1 : |min w 0| ≤ |w| := by
      rcases le_total w 0 with hw0 | hw0
      · rw [min_eq_left hw0]
      · rw [min_eq_right hw0, abs_zero]; exact abs_nonneg _
    have h2 : |(min w 0) ^ 2 - 0 ^ 2| ≤ |w| * |w| := by
      rw [show ((0:ℝ) ^ 2) = 0 by ring, sub_zero, abs_pow, sq]
      exact mul_le_mul h1 h1 (abs_nonneg _) (abs_nonneg _)
    have h3 : |w| * |w| ≤ ε * |w| := mul_le_mul_of_nonneg_right hw.le (abs_nonneg _)
    simpa using le_trans h2 h3
  · have e : (fun w => (min w 0) ^ 2) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with w hw
      rw [min_eq_right (le_of_lt hw)]; ring
    rw [min_eq_right h.le, mul_zero]
    exact (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq e

section sol

lemma sol_deriv {P : Params} {x : ℝ → State} (hx : IsSolution P x) (k : Fin 5) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => x s k) (field P (x t) k) (Ici t) t :=
  hasDerivWithinAt_pi.1 ((hx t ht).mono (Ici_subset_Ici.2 ht)) k

lemma sol_deriv0 {P : Params} {x : ℝ → State} (hx : IsSolution P x) (k : Fin 5) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => x s k) (field P (x t) k) (Ici 0) t :=
  hasDerivWithinAt_pi.1 (hx t ht) k

lemma sol_derivAt {P : Params} {x : ℝ → State} (hx : IsSolution P x) (k : Fin 5) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => x s k) (field P (x t) k) t :=
  (sol_deriv0 hx k ht.le).hasDerivAt (Ici_mem_nhds ht)

lemma sol_cont {P : Params} {x : ℝ → State} (hx : IsSolution P x) :
    ContinuousOn x (Ici 0) := fun t ht => (hx t ht).continuousWithinAt

lemma sol_cont_k {P : Params} {x : ℝ → State} (hx : IsSolution P x) (k : Fin 5) : ContinuousOn (fun t => x t k)
    (Ici 0) :=
  (continuous_apply k).comp_continuousOn (sol_cont hx)

/-- A component that is `≥ 0` on `[0, t]`, vanishes at `t > 0` and has positive derivative there:
impossible. -/
lemma not_zero_of_deriv_pos {P : Params} {x : ℝ → State} (hx : IsSolution P x) (k : Fin 5) {t : ℝ} (ht : 0 < t)
    (hnn : ∀ s, 0 ≤ s → s ≤ t → 0 ≤ x s k)
    (h0 : x t k = 0) (hd : 0 < field P (x t) k) : False := by
  have h := (sol_derivAt hx k ht).tendsto_slope_zero_left
  have hev : ∀ᶠ u in 𝓝[<] (0:ℝ), 0 < u⁻¹ • (x (t + u) k - x t k) :=
    h.eventually (lt_mem_nhds hd)
  have hev2 : ∀ᶠ u in 𝓝[<] (0:ℝ), -t < u := by
    have : Ioi (-t) ∈ 𝓝 (0:ℝ) := Ioi_mem_nhds (by linarith)
    exact mem_nhdsWithin_of_mem_nhds this
  obtain ⟨u, hu1, hu2, hu3⟩ := (hev.and (hev2.and self_mem_nhdsWithin)).exists
  have hu3 : u < 0 := hu3
  rw [h0, sub_zero, smul_eq_mul] at hu1
  have hpos := hnn (t + u) (by linarith) (by linarith)
  have : u⁻¹ * x (t + u) k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 hu3.le) hpos
  linarith

/-! ### Nonnegativity -/

lemma negsq_bound0 {Λ β μ r M S R Z : ℝ} (hΛ : 0 ≤ Λ) (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hr : 0 ≤ r)
    (hZ : |Z| ≤ M) :
    2 * min S 0 * (Λ - β * Z * S - μ * S + r * R) ≤ (2 * β * M + r) * (min S 0 ^ 2 + min R 0 ^ 2) := by
  have hZ' := abs_le.1 hZ
  have hM : 0 ≤ M := le_trans (abs_nonneg _) hZ
  rcases le_total 0 S with hS | hS
  · rw [min_eq_right hS]
    have : 0 ≤ (2 * β * M + r) * (0 ^ 2 + min R 0 ^ 2) := by positivity
    simpa using this
  · rw [min_eq_left hS]
    rcases le_total 0 R with hR | hR
    · rw [min_eq_right hR]
      have a1 : 2 * S * Λ ≤ 0 := by nlinarith
      have a2 : -(2 * S * β * Z * S) ≤ 2 * β * M * S ^ 2 := by
        have : -Z ≤ M := by linarith
        nlinarith [mul_nonneg hβ (sq_nonneg S)]
      have a3 : -(2 * S * μ * S) ≤ 0 := by nlinarith [mul_nonneg hμ (sq_nonneg S)]
      have a4 : 2 * S * r * R ≤ 0 := by
        have : S * R ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hS hR
        nlinarith
      have : 0 ≤ r * S ^ 2 := by positivity
      nlinarith
    · rw [min_eq_left hR]
      have a1 : 2 * S * Λ ≤ 0 := by nlinarith
      have a2 : -(2 * S * β * Z * S) ≤ 2 * β * M * S ^ 2 := by
        have : -Z ≤ M := by linarith
        nlinarith [mul_nonneg hβ (sq_nonneg S)]
      have a3 : -(2 * S * μ * S) ≤ 0 := by nlinarith [mul_nonneg hμ (sq_nonneg S)]
      have a4 : 2 * S * r * R ≤ r * (S ^ 2 + R ^ 2) := by nlinarith [sq_nonneg (S - R)]
      have : 0 ≤ 2 * β * M * R ^ 2 := by positivity
      nlinarith

lemma negsq_bound1 {β a M I S Z : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a)
    (hZ : |Z| ≤ M) (hS : |S| ≤ M) :
    2 * min I 0 * (β * Z * S - a * I) ≤ (2 * β * M) * (min I 0 ^ 2 + min Z 0 ^ 2 + min S 0 ^ 2) := by
  have hZ' := abs_le.1 hZ
  have hS' := abs_le.1 hS
  have hM : 0 ≤ M := le_trans (abs_nonneg _) hZ
  rcases le_total 0 I with hI | hI
  · rw [min_eq_right hI]
    have : 0 ≤ (2 * β * M) * (0 ^ 2 + min Z 0 ^ 2 + min S 0 ^ 2) := by positivity
    simpa using this
  · rw [min_eq_left hI]
    have aI : -(2 * I * a * I) ≤ 0 := by nlinarith [mul_nonneg ha (sq_nonneg I)]
    -- `Z S ≥ -M (|min Z 0| + |min S 0|)`
    rcases le_total 0 Z with hZ0 | hZ0 <;> rcases le_total 0 S with hS0 | hS0
    · rw [min_eq_right hZ0, min_eq_right hS0]
      have : 0 ≤ Z * S := mul_nonneg hZ0 hS0
      have : 2 * I * (β * Z * S) ≤ 0 := by
        have := mul_nonneg hβ this
        nlinarith
      have : 0 ≤ 2 * β * M * I ^ 2 := by positivity
      nlinarith
    · rw [min_eq_right hZ0, min_eq_left hS0]
      -- `Z S ≥ M S`, so `I Z S ≤ M I S ≤ M (I² + S²)/2`
      have h1 : M * S ≤ Z * S := by nlinarith
      have h2 : 2 * I * (β * Z * S) ≤ 2 * β * M * (I * S) := by
        have : I * (Z * S) ≤ I * (M * S) := by nlinarith
        nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ I * (M * S) - I * (Z * S))]
      have h3 : 2 * β * M * (I * S) ≤ β * M * (I ^ 2 + S ^ 2) := by
        have := sq_nonneg (I - S)
        have := mul_nonneg hβ hM
        nlinarith
      have : 0 ≤ β * M * (I ^ 2 + S ^ 2) := by positivity
      nlinarith
    · rw [min_eq_left hZ0, min_eq_right hS0]
      have h1 : M * Z ≤ Z * S := by nlinarith
      have h2 : 2 * I * (β * Z * S) ≤ 2 * β * M * (I * Z) := by
        have : I * (Z * S) ≤ I * (M * Z) := by nlinarith
        nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ I * (M * Z) - I * (Z * S))]
      have h3 : 2 * β * M * (I * Z) ≤ β * M * (I ^ 2 + Z ^ 2) := by
        have := sq_nonneg (I - Z)
        have := mul_nonneg hβ hM
        nlinarith
      have : 0 ≤ β * M * (I ^ 2 + Z ^ 2) := by positivity
      nlinarith
    · rw [min_eq_left hZ0, min_eq_left hS0]
      have : 0 ≤ Z * S := mul_nonneg_of_nonpos_of_nonpos hZ0 hS0
      have : 2 * I * (β * Z * S) ≤ 0 := by
        have := mul_nonneg hβ this
        nlinarith
      have : 0 ≤ 2 * β * M * (I ^ 2 + Z ^ 2 + S ^ 2) := by positivity
      nlinarith

lemma negsq_bound2 {r q R I : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) :
    2 * min R 0 * (r * I - q * R) ≤ r * (min R 0 ^ 2 + min I 0 ^ 2) := by
  rcases le_total 0 R with hR | hR
  · rw [min_eq_right hR]
    have : 0 ≤ r * (0 ^ 2 + min I 0 ^ 2) := by positivity
    simpa using this
  · rw [min_eq_left hR]
    have aR : -(2 * R * q * R) ≤ 0 := by nlinarith [mul_nonneg hq (sq_nonneg R)]
    rcases le_total 0 I with hI | hI
    · rw [min_eq_right hI]
      have : R * I ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hR hI
      have : 2 * R * (r * I) ≤ 0 := by nlinarith
      have : 0 ≤ r * R ^ 2 := by positivity
      nlinarith
    · rw [min_eq_left hI]
      have : 2 * R * (r * I) ≤ r * (R ^ 2 + I ^ 2) := by nlinarith [sq_nonneg (R - I)]
      nlinarith

/-- **Nonnegativity** (proof plan §9(a)). -/
theorem nonneg {P : Params} {x : ℝ → State} (hx : IsSolution P x) (hP : P.Pos) (h0 : InOrthant (x 0)) :
    ∀ t, 0 ≤ t → InOrthant (x t) := by
  obtain ⟨hLh, hLv, hbh, hbv, hmh, hmv, hd, hr1, hr2⟩ := hP
  intro T hT
  -- a bound on `[0, T]`
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    ((sol_cont hx).mono Icc_subset_Ici_self)
  have hb : ∀ s ∈ Icc 0 T, ∀ k, |x s k| ≤ M := fun s hs k =>
    le_trans (by simpa using norm_le_pi_norm (x s) k) (hM s hs)
  set n : ℝ → ℝ := fun s => ∑ k : Fin 5, (min (x s k) 0) ^ 2 with hn
  set n' : ℝ → ℝ := fun s => ∑ k : Fin 5, 2 * min (x s k) 0 * field P (x s) k with hn'
  set C := 2 * P.betav * M + P.r2 + 2 * P.betav * M + P.r1 + 2 * P.betah * M + 2 * P.betah * M
    with hC
  have hderiv : ∀ s, 0 ≤ s → HasDerivWithinAt n (n' s) (Ici s) s := by
    intro s hs
    have := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun k _ =>
      (hasDerivAt_negsq (x s k)).comp_hasDerivWithinAt s (sol_deriv hx k hs))
    exact this
  have hbound : ∀ s ∈ Ico 0 T, n' s ≤ C * n s := by
    intro s hs
    have hsI : s ∈ Icc 0 T := Ico_subset_Icc_self hs
    have b := hb s hsI
    have e0 := negsq_bound0 (Λ := P.Lamh) (β := P.betav) (μ := P.muh) (r := P.r2) (S := x s 0)
      (R := x s 2) hLh.le hbv.le hmh.le hr2 (b 4)
    have e1 := negsq_bound1 (β := P.betav) (a := P.muh + P.delt + P.r1) (I := x s 1)
      hbv.le (by linarith) (b 4) (b 0)
    have e2 := negsq_bound2 (r := P.r1) (q := P.r2 + P.muh) (R := x s 2) (I := x s 1) hr1
      (by linarith)
    have e3 := negsq_bound0 (Λ := P.Lamv) (β := P.betah) (μ := P.muv) (r := 0) (S := x s 3)
      (R := 0) (Z := x s 1) hLv.le hbh.le hmv.le le_rfl (b 1)
    have e4 := negsq_bound1 (β := P.betah) (a := P.muv) (I := x s 4) (Z := x s 3) (S := x s 1)
      hbh.le hmv.le (b 3) (b 1)
    rw [← field0] at e0; rw [← field1] at e1; rw [← field2] at e2
    have e3' : 2 * min (x s 3) 0 * field P (x s) 3
        ≤ (2 * P.betah * M + 0) * (min (x s 3) 0 ^ 2 + min 0 0 ^ 2) := by
      rw [field3]; convert e3 using 2; ring
    rw [← field4] at e4
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (b 0)
    simp only [hn, hn', Fin.sum_univ_five]
    simp only [min_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at e3'
    have p0 := sq_nonneg (min (x s 0) 0); have p1 := sq_nonneg (min (x s 1) 0)
    have p2 := sq_nonneg (min (x s 2) 0); have p3 := sq_nonneg (min (x s 3) 0)
    have p4 := sq_nonneg (min (x s 4) 0)
    have c0 : 0 ≤ 2 * P.betav * M := by positivity
    have c1 : 0 ≤ 2 * P.betah * M := by positivity
    nlinarith [mul_nonneg c0 p0, mul_nonneg c0 p1, mul_nonneg c0 p2, mul_nonneg c0 p3,
      mul_nonneg c0 p4, mul_nonneg c1 p0, mul_nonneg c1 p1, mul_nonneg c1 p2, mul_nonneg c1 p3,
      mul_nonneg c1 p4, mul_nonneg hr1 p0, mul_nonneg hr1 p1, mul_nonneg hr1 p2, mul_nonneg hr1 p3,
      mul_nonneg hr1 p4, mul_nonneg hr2 p0, mul_nonneg hr2 p1, mul_nonneg hr2 p2,
      mul_nonneg hr2 p3, mul_nonneg hr2 p4]
  have hncont : ContinuousOn n (Icc 0 T) := by
    have : ∀ k : Fin 5, ContinuousOn (fun s => (min (x s k) 0) ^ 2) (Icc 0 T) := fun k => by
      have hg : Continuous (fun y : ℝ => (min y 0) ^ 2) := (continuous_id.min continuous_const).pow 2
      exact hg.comp_continuousOn ((sol_cont_k hx k).mono (fun s (hs : s ∈ Icc (0:ℝ) T) => (hs.1 : s ∈ Ici (0:ℝ))))
    simp only [hn]
    exact continuousOn_finsetSum _ (fun k _ => this k)
  have hn0 : n 0 ≤ 0 := by
    simp only [hn]
    apply Finset.sum_nonpos
    intro k _
    rw [min_eq_right (h0 k)]; norm_num
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := n) (f' := n') (δ := 0) (K := C)
    (ε := 0) (a := 0) (b := T) hncont
    (fun s hs r hr => by
      have := (eventually_slope_lt_of_hasDerivWithinAt (hderiv s hs.1) hr).frequently
      refine this.mono fun z hz => ?_
      rwa [slope_def_field, div_eq_inv_mul] at hz)
    hn0 (fun s hs => by have := hbound s hs; linarith) T ⟨hT, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hgr
  intro k
  have hsum : ∀ j : Fin 5, (min (x T j) 0) ^ 2 = 0 := by
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ (min (x T j) 0) ^ 2 := fun j _ => sq_nonneg _
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hgr
      (Finset.sum_nonneg hnn))
    exact fun j => this j (Finset.mem_univ j)
  have := hsum k
  have hm : min (x T k) 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  by_contra hneg
  push Not at hneg
  rw [min_eq_left hneg.le] at hm
  linarith

end sol

end RossMacdonaldMain

end

/-! ═══════════════ part `Sol2` ═══════════════ -/

section

/-!
# Part `Sol2`: bounds and positivity of solutions with nonnegative start

* `tot_h`, `tot_v`: `S + I + R ≤ Mh`, `X + Z ≤ Mv` for `t ≥ 0` (C1 on the totals);
* `lower_exp`: `x_k' ≥ -c x_k` gives `x_k(t) ≥ x_k(a) e^{-c(t-a)}` (C1 on `-x_k`);
* `pos_S`, `pos_X`: `S, X > 0` for `t > 0`;
* `pos_IZ`: `I, Z > 0` for `t > 0` if `I(0) + Z(0) > 0`; `pos_R`: `R > 0` for `t > 0` if moreover `r1 > 0`;
* `interior_all`: an interior start stays interior; `shift`: `x(· + τ)` is again a solution.
-/

open Set Filter Topology
open RMTools

namespace RossMacdonaldMain

/-- A time-shifted solution is a solution. -/
lemma IsSolution.shift {P : Params} {x : ℝ → State} (hx : IsSolution P x) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsSolution P (fun s => x (s + τ)) := by
  intro s hs
  have hs' : (0:ℝ) ≤ s := hs
  have h := (hx (s + τ) (show (0:ℝ) ≤ s + τ by linarith)).mono (Ici_subset_Ici.2 hτ)
  have hh : HasDerivWithinAt (fun u : ℝ => u + τ) 1 (Ici 0) s := (hasDerivWithinAt_id _ _).add_const τ
  have hmaps : MapsTo (fun u : ℝ => u + τ) (Ici 0) (Ici τ) := fun u hu => by
    simp only [mem_Ici] at hu ⊢; linarith
  have := h.scomp s hh hmaps
  simp only [one_smul] at this
  exact this

section sol2

lemma nn {P : Params} (hP : P.Pos) {x : ℝ → State} (hx : IsSolution P x) (h0 : InOrthant (x 0)) (k : Fin 5) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ x t k := nonneg hx hP h0 t ht k

/-- The host total. -/
noncomputable def Mh (P : Params) (x : ℝ → State) : ℝ := x 0 0 + x 0 1 + x 0 2 + P.Lamh / P.muh
/-- The mosquito total. -/
noncomputable def Mv (P : Params) (x : ℝ → State) : ℝ := x 0 3 + x 0 4 + P.Lamv / P.muv

lemma total_aux {A c f0 E : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hf0 : 0 ≤ f0) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) :
    A / c + (f0 - A / c) * E ≤ f0 + A / c := by
  have hAc : 0 ≤ A / c := div_nonneg hA hc.le
  rcases le_total 0 (f0 - A / c) with h | h
  · nlinarith
  · nlinarith

lemma tot_h {P : Params} (hP : P.Pos) {x : ℝ → State} (hx : IsSolution P x) (h0 : InOrthant (x 0)) {t : ℝ}
    (ht : 0 ≤ t) : x t 0 + x t 1 + x t 2 ≤ Mh P x := by
  obtain ⟨hLh, hLv, hbh, hbv, hmh, hmv, hd, hr1, hr2⟩ := hP
  have hc : ContinuousOn (fun s => x s 0 + x s 1 + x s 2) (Ici 0) :=
    ((sol_cont_k hx 0).add (sol_cont_k hx 1)).add (sol_cont_k hx 2)
  have hder : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => x s 0 + x s 1 + x s 2)
      (field P (x s) 0 + field P (x s) 1 + field P (x s) 2) (Ici s) s := fun s hs =>
    ((sol_deriv hx 0 hs).add (sol_deriv hx 1 hs)).add (sol_deriv hx 2 hs)
  have hbd : ∀ s, 0 ≤ s → field P (x s) 0 + field P (x s) 1 + field P (x s) 2
      ≤ P.Lamh - P.muh * (x s 0 + x s 1 + x s 2) := fun s hs => by
    rw [field0, field1, field2]
    have := nn ⟨hLh, hLv, hbh, hbv, hmh, hmv, hd, hr1, hr2⟩ hx h0 1 hs
    nlinarith
  have := comparison hmh hc hder hbd t ht
  have hE0 : 0 ≤ Real.exp (-P.muh * (t - 0)) := (Real.exp_pos _).le
  have hE1 : Real.exp (-P.muh * (t - 0)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hf0 : 0 ≤ x 0 0 + x 0 1 + x 0 2 := by
    have := h0 0; have := h0 1; have := h0 2; linarith
  have := total_aux hLh.le hmh hf0 hE0 hE1
  unfold Mh; linarith

lemma tot_v {P : Params} (hP : P.Pos) {x : ℝ → State} (hx : IsSolution P x) (h0 : InOrthant (x 0)) {t : ℝ}
    (ht : 0 ≤ t) : x t 3 + x t 4 ≤ Mv P x := by
  obtain ⟨hLh, hLv, hbh, hbv, hmh, hmv, hd, hr1, hr2⟩ := hP
  have hc : ContinuousOn (fun s => x s 3 + x s 4) (Ici 0) :=
    (sol_cont_k hx 3).add (sol_cont_k hx 4)
  have hder : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => x s 3 + x s 4)
      (field P (x s) 3 + field P (x s) 4) (Ici s) s := fun s hs =>
    (sol_deriv hx 3 hs).add (sol_deriv hx 4 hs)
  have hbd : ∀ s, 0 ≤ s → field P (x s) 3 + field P (x s) 4
      ≤ P.Lamv - P.muv * (x s 3 + x s 4) := fun s hs => by
    rw [field3, field4]; linarith
  have := comparison hmv hc hder hbd t ht
  have hE0 : 0 ≤ Real.exp (-P.muv * (t - 0)) := (Real.exp_pos _).le
  have hE1 : Real.exp (-P.muv * (t - 0)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hf0 : 0 ≤ x 0 3 + x 0 4 := by have := h0 3; have := h0 4; linarith
  have := total_aux hLv.le hmv hf0 hE0 hE1
  unfold Mv; linarith

lemma le_Mh {P : Params} (hP : P.Pos) {x : ℝ → State} (hx : IsSolution P x) (h0 : InOrthant (x 0)) (k : Fin 5)
    (hk : k = 0 ∨ k = 1 ∨ k = 2) {t : ℝ} (ht : 0 ≤ t) : x t k ≤ Mh P x := by
  have := tot_h hP hx h0 ht
  have n0 := nn hP hx h0 0 ht; have n1 := nn hP hx h0 1 ht; have n2 := nn hP hx h0 2 ht
  rcases hk with rfl | rfl | rfl <;> linarith

lemma le_Mv {P : Params} (hP : P.Pos) {x : ℝ → State} (hx : IsSolution P x) (h0 : InOrthant (x 0)) (k : Fin 5)
    (hk : k = 3 ∨ k = 4) {t : ℝ} (ht : 0 ≤ t) : x t k ≤ Mv P x := by
  have := tot_v hP hx h0 ht
  have n3 := nn hP hx h0 3 ht; have n4 := nn hP hx h0 4 ht
  rcases hk with rfl | rfl <;> linarith

lemma Mh_nonneg {P : Params} (hP : P.Pos) {x : ℝ → State} (hx : IsSolution P x) (h0 : InOrthant (x 0)) :
    0 ≤ Mh P x := le_trans (nn hP hx h0 0 le_rfl) (le_Mh hP hx h0 0 (Or.inl rfl) le_rfl)
lemma Mv_nonneg {P : Params} (hP : P.Pos) {x : ℝ → State} (hx : IsSolution P x) (h0 : InOrthant (x 0)) :
    0 ≤ Mv P x := le_trans (nn hP hx h0 3 le_rfl) (le_Mv hP hx h0 3 (Or.inl rfl) le_rfl)

/-- `x_k' ≥ -c x_k` gives exponential lower bounds. -/
lemma lower_exp {P : Params} {x : ℝ → State} (hx : IsSolution P x) (k : Fin 5) {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hb : ∀ t, a ≤ t → -c * x t k ≤ field P (x t) k) :
    ∀ t, a ≤ t → x a k * Real.exp (-c * (t - a)) ≤ x t k := by
  have hcont : ContinuousOn (fun s => -x s k) (Ici a) :=
    ((sol_cont_k hx k).mono (Ici_subset_Ici.2 ha)).neg
  have hder : ∀ s, a ≤ s → HasDerivWithinAt (fun s => -x s k) (-field P (x s) k) (Ici s) s :=
    fun s hs => (sol_deriv hx k (le_trans ha hs)).neg
  have hbd : ∀ s, a ≤ s → -field P (x s) k ≤ 0 - c * (-x s k) := fun s hs => by
    have := hb s hs; linarith
  intro t ht
  have := comparison hc hcont hder hbd t ht
  simp only [zero_div, sub_zero] at this
  linarith

lemma pos_S {P : Params} (hP : P.Pos) {x : ℝ → State} (hx : IsSolution P x) (h0 : InOrthant (x 0)) {t : ℝ}
    (ht : 0 < t) : 0 < x t 0 := by
  have hP' := hP
  obtain ⟨hLh, hLv, hbh, hbv, hmh, hmv, hd, hr1, hr2⟩ := hP
  rcases (nn hP' hx h0 0 ht.le).lt_or_eq with h | h
  · exact h
  · exfalso
    refine not_zero_of_deriv_pos hx 0 ht (fun s hs _ => nn hP' hx h0 0 hs) h.symm ?_
    rw [field0, ← h]
    have := nn hP' hx h0 2 ht.le
    nlinarith [mul_nonneg hr2 this]

lemma pos_X {P : Params} (hP : P.Pos) {x : ℝ → State} (hx : IsSolution P x) (h0 : InOrthant (x 0)) {t : ℝ}
    (ht : 0 < t) : 0 < x t 3 := by
  have hP' := hP
  obtain ⟨hLh, hLv, hbh, hbv, hmh, hmv, hd, hr1, hr2⟩ := hP
  rcases (nn hP' hx h0 3 ht.le).lt_or_eq with h | h
  · exact h
  · exfalso
    refine not_zero_of_deriv_pos hx 3 ht (fun s hs _ => nn hP' hx h0 3 hs) h.symm ?_
    rw [field3, ← h]
    linarith

lemma lower_I {P : Params} (hP : P.Pos) {x : ℝ → State} (hx : IsSolution P x) (h0 : InOrthant (x 0)) {t : ℝ}
    (ht : 0 ≤ t) :
    x 0 1 * Real.exp (-(P.muh + P.delt + P.r1) * (t - 0)) ≤ x t 1 := by
  have hP' := hP
  obtain ⟨hLh, hLv, hbh, hbv, hmh, hmv, hd, hr1, hr2⟩ := hP
  refine lower_exp hx 1 (by linarith) le_rfl (fun s hs => ?_) t ht
  rw [field1]
  have := mul_nonneg (mul_nonneg hbv.le (nn hP' hx h0 4 hs)) (nn hP' hx h0 0 hs)
  linarith

lemma lower_Z {P : Params} (hP : P.Pos) {x : ℝ → State} (hx : IsSolution P x) (h0 : InOrthant (x 0)) {t : ℝ}
    (ht : 0 ≤ t) : x 0 4 * Real.exp (-P.muv * (t - 0)) ≤ x t 4 := by
  have hP' := hP
  obtain ⟨hLh, hLv, hbh, hbv, hmh, hmv, hd, hr1, hr2⟩ := hP
  refine lower_exp hx 4 hmv le_rfl (fun s hs => ?_) t ht
  rw [field4]
  have := mul_nonneg (mul_nonneg hbh.le (nn hP' hx h0 3 hs)) (nn hP' hx h0 1 hs)
  linarith

lemma lower_R {P : Params} (hP : P.Pos) {x : ℝ → State} (hx : IsSolution P x) (h0 : InOrthant (x 0)) {t : ℝ}
    (ht : 0 ≤ t) : x 0 2 * Real.exp (-(P.r2 + P.muh) * (t - 0)) ≤ x t 2 := by
  have hP' := hP
  obtain ⟨hLh, hLv, hbh, hbv, hmh, hmv, hd, hr1, hr2⟩ := hP
  refine lower_exp hx 2 (by linarith) le_rfl (fun s hs => ?_) t ht
  rw [field2]
  have := mul_nonneg hr1 (nn hP' hx h0 1 hs)
  linarith

lemma lower_S {P : Params} (hP : P.Pos) {x : ℝ → State} (hx : IsSolution P x) (h0 : InOrthant (x 0)) {t : ℝ}
    (ht : 0 ≤ t) :
    x 0 0 * Real.exp (-(P.betav * Mv P x + P.muh) * (t - 0)) ≤ x t 0 := by
  have hP' := hP
  obtain ⟨hLh, hLv, hbh, hbv, hmh, hmv, hd, hr1, hr2⟩ := hP
  have hMv := Mv_nonneg hP' hx h0
  refine lower_exp hx 0 (by positivity) le_rfl (fun s hs => ?_) t ht
  rw [field0]
  have hS := nn hP' hx h0 0 hs
  have hZ := le_Mv hP' hx h0 4 (Or.inr rfl) hs
  have := mul_nonneg hr2 (nn hP' hx h0 2 hs)
  have : P.betav * x s 4 * x s 0 ≤ P.betav * Mv P x * x s 0 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ hbv.le) hS
  nlinarith

lemma lower_X {P : Params} (hP : P.Pos) {x : ℝ → State} (hx : IsSolution P x) (h0 : InOrthant (x 0)) {t : ℝ}
    (ht : 0 ≤ t) :
    x 0 3 * Real.exp (-(P.betah * Mh P x + P.muv) * (t - 0)) ≤ x t 3 := by
  have hP' := hP
  obtain ⟨hLh, hLv, hbh, hbv, hmh, hmv, hd, hr1, hr2⟩ := hP
  have hMh := Mh_nonneg hP' hx h0
  refine lower_exp hx 3 (by positivity) le_rfl (fun s hs => ?_) t ht
  rw [field3]
  have hX := nn hP' hx h0 3 hs
  have hI := le_Mh hP' hx h0 1 (Or.inr (Or.inl rfl)) hs
  have : P.betah * x s 3 * x s 1 ≤ P.betah * Mh P x * x s 3 := by
    have := mul_le_mul_of_nonneg_left hI (mul_nonneg hbh.le hX)
    nlinarith
  nlinarith

/-- **Positivity of `I` and `Z` for `t > 0`** (proof plan §9(b)). -/
lemma pos_IZ {P : Params} (hP : P.Pos) {x : ℝ → State} (hx : IsSolution P x) (h0 : InOrthant (x 0))
    (hIZ : 0 < x 0 1 + x 0 4) {t : ℝ} (ht : 0 < t) : 0 < x t 1 ∧ 0 < x t 4 := by
  have hP' := hP
  obtain ⟨hLh, hLv, hbh, hbv, hmh, hmv, hd, hr1, hr2⟩ := hP
  rcases (h0 1).lt_or_eq with hI0 | hI0
  · -- `I(0) > 0`
    have hI : ∀ s, 0 ≤ s → 0 < x s 1 := fun s hs =>
      lt_of_lt_of_le (mul_pos hI0 (Real.exp_pos _)) (lower_I hP' hx h0 hs)
    refine ⟨hI t ht.le, ?_⟩
    rcases (nn hP' hx h0 4 ht.le).lt_or_eq with h | h
    · exact h
    · exfalso
      refine not_zero_of_deriv_pos hx 4 ht (fun s hs _ => nn hP' hx h0 4 hs) h.symm ?_
      rw [field4, ← h]
      have := mul_pos (mul_pos hbh (pos_X hP' hx h0 ht)) (hI t ht.le)
      linarith
  · have hZ0 : 0 < x 0 4 := by rw [← hI0] at hIZ; linarith
    have hZ : ∀ s, 0 ≤ s → 0 < x s 4 := fun s hs =>
      lt_of_lt_of_le (mul_pos hZ0 (Real.exp_pos _)) (lower_Z hP' hx h0 hs)
    refine ⟨?_, hZ t ht.le⟩
    rcases (nn hP' hx h0 1 ht.le).lt_or_eq with h | h
    · exact h
    · exfalso
      refine not_zero_of_deriv_pos hx 1 ht (fun s hs _ => nn hP' hx h0 1 hs) h.symm ?_
      rw [field1, ← h]
      have := mul_pos (mul_pos hbv (hZ t ht.le)) (pos_S hP' hx h0 ht)
      linarith

lemma pos_R {P : Params} (hP : P.Pos) {x : ℝ → State} (hx : IsSolution P x) (h0 : InOrthant (x 0)) (hr1 : 0 < P.r1)
    (hIZ : 0 < x 0 1 + x 0 4) {t : ℝ} (ht : 0 < t) : 0 < x t 2 := by
  have hP' := hP
  rcases (nn hP' hx h0 2 ht.le).lt_or_eq with h | h
  · exact h
  · exfalso
    refine not_zero_of_deriv_pos hx 2 ht (fun s hs _ => nn hP' hx h0 2 hs) h.symm ?_
    rw [field2, ← h]
    have := mul_pos hr1 (pos_IZ hP' hx h0 hIZ ht).1
    linarith

/-- An interior start stays interior. -/
lemma interior_all {P : Params} (hP : P.Pos) {x : ℝ → State} (hx : IsSolution P x) (h0 : InOrthant (x 0))
    (hi : InInterior (x 0)) : ∀ t, 0 ≤ t → InInterior (x t) := by
  intro t ht k
  fin_cases k
  · exact lt_of_lt_of_le (mul_pos (hi 0) (Real.exp_pos _)) (lower_S hP hx h0 ht)
  · exact lt_of_lt_of_le (mul_pos (hi 1) (Real.exp_pos _)) (lower_I hP hx h0 ht)
  · exact lt_of_lt_of_le (mul_pos (hi 2) (Real.exp_pos _)) (lower_R hP hx h0 ht)
  · exact lt_of_lt_of_le (mul_pos (hi 3) (Real.exp_pos _)) (lower_X hP hx h0 ht)
  · exact lt_of_lt_of_le (mul_pos (hi 4) (Real.exp_pos _)) (lower_Z hP hx h0 ht)

end sol2

end RossMacdonaldMain

end

/-! ═══════════════ part `T2main` ═══════════════ -/

section

/-!
# Part `T2main`: T2, the equilibrium and the case `r1, r2 > 0`

* `existsUnique_endemic'`: exactly one `EndemicEq'` (field zero, nonnegative, `I > 0`), namely `estar P`;
* `stable_main`, `attract_main`: for `r1, r2 > 0` the parameters are `Legal`, and T1 gives stability
  (a start near `E*` is interior, so the solution is a `ForwardSolution`) and attraction (after the time
  shift by `1` the solution is interior, proof plan §9(b)).
-/

open Set Filter Topology Metric

namespace RossMacdonaldMain

lemma estar_orthant {P : Params} (hP : P.Pos) (hR : 1 < R0 P) :
    InOrthant (estar P) ∧ 0 < estar P 1 := by
  have hI := Istar_pos hP hR
  have hb := bP_pos hP; have hM := MP_pos hP; have hK := KP_pos hP; have ha := aP_pos hP
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hP
  have hZ : 0 < Zstar P := by unfold Zstar; positivity
  have hXZ : Zstar P < MP P := by
    unfold Zstar
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hb hI, mul_pos (mul_pos hb hI) hM]
  refine ⟨fun k => ?_, hI⟩
  fin_cases k
  · simp only [estar, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; positivity
  · simp only [estar, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact hI.le
  · simp only [estar, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    have : 0 < P.muh + P.r2 := by linarith
    positivity
  · simp only [estar, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; linarith
  · simp only [estar, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; exact hZ.le

/-- T2, first part: exactly one equilibrium `EndemicEq'`. -/
theorem existsUnique_endemic' {P : Params} (hP : P.LegalNonneg) (hR : 1 < R0 P) :
    ∃! e : State, EndemicEq' P e := by
  have hP' := hP.pos
  have hI := Istar_pos hP' hR
  obtain ⟨ho, h1⟩ := estar_orthant hP' hR
  exact ⟨estar P, ⟨field_estar hP' hI, ho, h1⟩, fun e he => eq_estar hP' he.1 he.2.2⟩

/-- The smallest coordinate of a state. -/
noncomputable def minc (e : State) : ℝ := min (e 0) (min (e 1) (min (e 2) (min (e 3) (e 4))))

lemma minc_le (e : State) (k : Fin 5) : minc e ≤ e k := by
  unfold minc
  fin_cases k <;> simp

lemma minc_pos {e : State} (he : InInterior e) : 0 < minc e := by
  unfold minc
  exact lt_min (he 0) (lt_min (he 1) (lt_min (he 2) (lt_min (he 3) (he 4))))

lemma interior_of_near {e z : State} (h : dist z e < minc e) : InInterior z := by
  intro k
  have h1 := dist_le_pi_dist z e k
  rw [Real.dist_eq] at h1
  have h2 := minc_le e k
  have := (abs_lt.1 (lt_of_le_of_lt h1 h)).1
  linarith

section main

lemma legal_of_pos {P : Params} (hP : P.LegalNonneg) (hR : 1 < R0 P) (hr1 : 0 < P.r1) (hr2 : 0 < P.r2) : P.Legal :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1, hr1, hr2⟩

lemma endemic_of_endemic' {P : Params} (hP : P.LegalNonneg) (hR : 1 < R0 P) (hr1 : 0 < P.r1) (hr2 : 0 < P.r2)
    {e : State} (he : EndemicEq' P e) : EndemicEq P e := by
  have hL := legal_of_pos hP hR hr1 hr2
  obtain ⟨e', he', _⟩ := existsUnique_endemic hL hR
  have h1 : e' = estar P := eq_estar hP.pos he'.1 (he'.2 1)
  have h2 : e = estar P := eq_estar hP.pos he.1 he.2.2
  rw [h2, ← h1]; exact he'

theorem stable_main {P : Params} (hP : P.LegalNonneg) (hR : 1 < R0 P) (hr1 : 0 < P.r1) (hr2 : 0 < P.r2) {e : State}
    (he : EndemicEq' P e) :
    ∀ eps : ℝ, 0 < eps → ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ → State, IsSolution P x → InOrthant (x 0) →
      dist (x 0) e < d → ∀ t ∈ Set.Ici (0 : ℝ), dist (x t) e < eps := by
  have hL := legal_of_pos hP hR hr1 hr2
  have he' := endemic_of_endemic' hP hR hr1 hr2 he
  have hgas := (statement_T1 P hL hR).2 e he'
  intro ε hε
  obtain ⟨d1, hd1, hst⟩ := hgas.1 ε hε
  have hm := minc_pos he'.2
  refine ⟨min d1 (minc e), lt_min hd1 hm, fun x hx h0 hd t ht => ?_⟩
  have hi : InInterior (x 0) := interior_of_near (lt_of_lt_of_le hd (min_le_right _ _))
  have hfw : ForwardSolution P x := ⟨hx, fun s hs => interior_all hP.pos hx h0 hi s hs⟩
  exact hst x hfw (lt_of_lt_of_le hd (min_le_left _ _)) t ht

theorem attract_main {P : Params} (hP : P.LegalNonneg) (hR : 1 < R0 P) (hr1 : 0 < P.r1) (hr2 : 0 < P.r2) {e : State}
    (he : EndemicEq' P e) (x : ℝ → State) (hx : IsSolution P x)
    (h0 : InOrthant (x 0)) (hIZ : 0 < x 0 1 + x 0 4) : Tendsto x atTop (𝓝 e) := by
  have hL := legal_of_pos hP hR hr1 hr2
  have he' := endemic_of_endemic' hP hR hr1 hr2 he
  have hgas := (statement_T1 P hL hR).2 e he'
  set y : ℝ → State := fun s => x (s + 1) with hy
  have hys : IsSolution P y := hx.shift zero_le_one
  have hyi : ∀ s ∈ Ici (0:ℝ), InInterior (y s) := by
    intro s hs
    have hs1 : 0 < s + 1 := by have : (0:ℝ) ≤ s := hs; linarith
    have hIZ' := pos_IZ hP.pos hx h0 hIZ hs1
    intro k
    fin_cases k
    · exact pos_S hP.pos hx h0 hs1
    · exact hIZ'.1
    · exact pos_R hP.pos hx h0 hr1 hIZ hs1
    · exact pos_X hP.pos hx h0 hs1
    · exact hIZ'.2
  have hlim := hgas.2 y ⟨hys, hyi⟩
  have h2 : Tendsto (fun t : ℝ => t - 1) atTop atTop := tendsto_atTop_add_const_right _ (-1) tendsto_id
  have := hlim.comp h2
  refine this.congr fun t => ?_
  simp only [Function.comp, hy, sub_add_cancel]

end main

end RossMacdonaldMain

end

/-! ═══════════════ part `Deg1` ═══════════════ -/

section

/-!
# Part `Deg1`: `r1 = 0` or `r2 = 0`, the Lyapunov function with the true `X`

`DCtx`: parameters with `Pos`, `R0 > 1` and `r1 = 0 ∨ r2 = 0`; `e = estar P`, `r2 R* = 0`.
`L = S*ℓ(S/S*) + I*ℓ(I/I*) + k(X*ℓ(X/X*) + Z*ℓ(Z/Z*))`, `k = aI*/(μv Z*)`, and the exact identity
(`ident`): along the field, `dL = -W + (1 - S*/S) r2 R`, with
`W = μh(S-S*)²/S + kμv(X-X*)²/X + aI*(S*/S + vs/i + X*/X + xi/v - 4)` (`s = S/S*`, `i = I/I*`,
`x = X/X*`, `v = Z/Z*`). `W_eq`: the last bracket is `ℓ(1/s) + ℓ(vs/i) + ℓ(1/x) + ℓ(xi/v)` (the logarithms
add up to `0`), so `W ≥ 0`, and `W = 0` only if `S = S*`, `X = X*`, `Z/Z* = I/I*`.
-/

open Set Filter Topology Metric

namespace RossMacdonaldMain

structure DCtx where
  P : Params
  hP : P.Pos
  hR : 1 < R0 P
  hdeg : P.r1 = 0 ∨ P.r2 = 0

namespace DCtx

noncomputable def e (D : DCtx) : State := estar D.P
noncomputable def Ss (D : DCtx) : ℝ := D.e 0
noncomputable def Is (D : DCtx) : ℝ := D.e 1
noncomputable def Rs (D : DCtx) : ℝ := D.e 2
noncomputable def Xs (D : DCtx) : ℝ := D.e 3
noncomputable def Zs (D : DCtx) : ℝ := D.e 4
noncomputable def a (D : DCtx) : ℝ := D.P.muh + D.P.delt + D.P.r1
noncomputable def k (D : DCtx) : ℝ := D.a * D.Is / (D.P.muv * D.Zs)
noncomputable def κ (D : DCtx) : ℝ := D.P.r2 / (D.P.r2 + D.P.muh)

lemma field_e (D : DCtx) : field D.P D.e = 0 := field_estar D.hP (Istar_pos D.hP D.hR)

lemma eq0 (D : DCtx) : D.P.Lamh - D.P.betav * D.Zs * D.Ss - D.P.muh * D.Ss + D.P.r2 * D.Rs = 0 := by
  have h := congrFun D.field_e 0; rw [field0, Pi.zero_apply] at h; exact h
lemma eq1 (D : DCtx) : D.P.betav * D.Zs * D.Ss - (D.P.muh + D.P.delt + D.P.r1) * D.Is = 0 := by
  have h := congrFun D.field_e 1; rw [field1, Pi.zero_apply] at h; exact h
lemma eq2 (D : DCtx) : D.P.r1 * D.Is - (D.P.r2 + D.P.muh) * D.Rs = 0 := by
  have h := congrFun D.field_e 2; rw [field2, Pi.zero_apply] at h; exact h
lemma eq3 (D : DCtx) : D.P.Lamv - D.P.betah * D.Xs * D.Is - D.P.muv * D.Xs = 0 := by
  have h := congrFun D.field_e 3; rw [field3, Pi.zero_apply] at h; exact h
lemma eq4 (D : DCtx) : D.P.betah * D.Xs * D.Is - D.P.muv * D.Zs = 0 := by
  have h := congrFun D.field_e 4; rw [field4, Pi.zero_apply] at h; exact h

lemma Lamh_pos (D : DCtx) : 0 < D.P.Lamh := D.hP.1
lemma Lamv_pos (D : DCtx) : 0 < D.P.Lamv := D.hP.2.1
lemma betah_pos (D : DCtx) : 0 < D.P.betah := D.hP.2.2.1
lemma betav_pos (D : DCtx) : 0 < D.P.betav := D.hP.2.2.2.1
lemma muh_pos (D : DCtx) : 0 < D.P.muh := D.hP.2.2.2.2.1
lemma muv_pos (D : DCtx) : 0 < D.P.muv := D.hP.2.2.2.2.2.1
lemma delt_nonneg (D : DCtx) : 0 ≤ D.P.delt := D.hP.2.2.2.2.2.2.1
lemma r1_nonneg (D : DCtx) : 0 ≤ D.P.r1 := D.hP.2.2.2.2.2.2.2.1
lemma r2_nonneg (D : DCtx) : 0 ≤ D.P.r2 := D.hP.2.2.2.2.2.2.2.2

lemma a_pos (D : DCtx) : 0 < D.a := by unfold a; linarith [D.muh_pos, D.delt_nonneg, D.r1_nonneg]

lemma orth (D : DCtx) : InOrthant D.e := (estar_orthant D.hP D.hR).1
lemma Is_pos (D : DCtx) : 0 < D.Is := (estar_orthant D.hP D.hR).2
lemma Rs_nonneg (D : DCtx) : 0 ≤ D.Rs := D.orth 2
lemma Ss_pos (D : DCtx) : 0 < D.Ss := by
  rcases (D.orth 0).lt_or_eq with h | h
  · exact h
  · exfalso
    have h0 := D.eq0
    have : D.Ss = 0 := h.symm
    rw [this] at h0
    have := mul_nonneg D.r2_nonneg D.Rs_nonneg
    have := D.Lamh_pos
    nlinarith
lemma Xs_pos (D : DCtx) : 0 < D.Xs := by
  rcases (D.orth 3).lt_or_eq with h | h
  · exact h
  · exfalso
    have h0 := D.eq3
    have : D.Xs = 0 := h.symm
    rw [this] at h0
    have := D.Lamv_pos
    nlinarith
lemma Zs_pos (D : DCtx) : 0 < D.Zs := by
  have h := D.eq4
  have := mul_pos (mul_pos D.betah_pos D.Xs_pos) D.Is_pos
  have := D.muv_pos
  have : D.P.muv * D.Zs > 0 := by linarith
  exact pos_of_mul_pos_right this D.muv_pos.le

lemma r2Rs (D : DCtx) : D.P.r2 * D.Rs = 0 := by
  rcases D.hdeg with h | h
  · have h2 := D.eq2
    rw [h, zero_mul, zero_sub, neg_eq_zero] at h2
    have : D.P.r2 + D.P.muh ≠ 0 := by linarith [D.r2_nonneg, D.muh_pos]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 this
    · rw [h3, mul_zero]
  · rw [h, zero_mul]

lemma κ_nonneg (D : DCtx) : 0 ≤ D.κ := by
  unfold κ; have := D.r2_nonneg; have := D.muh_pos; positivity

lemma κRs (D : DCtx) : D.κ * D.Rs = 0 := by
  unfold κ
  rw [div_mul_eq_mul_div, D.r2Rs, zero_div]

lemma k_pos (D : DCtx) : 0 < D.k := by
  unfold k; have := D.a_pos; have := D.Is_pos; have := D.muv_pos; have := D.Zs_pos; positivity

/-! ### substitutions -/

lemma betav_eq (D : DCtx) : D.P.betav = D.a * D.Is / (D.Zs * D.Ss) := by
  have h := D.eq1; have := D.Zs_pos; have := D.Ss_pos
  unfold a; field_simp; linarith
lemma betah_eq (D : DCtx) : D.P.betah = D.P.muv * D.Zs / (D.Xs * D.Is) := by
  have h := D.eq4; have := D.Xs_pos; have := D.Is_pos
  field_simp; linarith
lemma Lamh_eq (D : DCtx) : D.P.Lamh = D.a * D.Is + D.P.muh * D.Ss := by
  have h0 := D.eq0; have h1 := D.eq1; have h := D.r2Rs
  unfold a; linarith
lemma Lamv_eq (D : DCtx) : D.P.Lamv = D.P.muv * D.Xs + D.P.muv * D.Zs := by
  have h3 := D.eq3; have h4 := D.eq4; linarith

/-! ### `L`, `W` and the identity -/

noncomputable def L (D : DCtx) (z : State) : ℝ :=
  D.Ss * ell (z 0 / D.Ss) + D.Is * ell (z 1 / D.Is) + D.k * (D.Xs * ell (z 3 / D.Xs) + D.Zs * ell (z 4 / D.Zs))

/-- The bracket of `W`, before the logarithms are added. -/
noncomputable def Br (D : DCtx) (z : State) : ℝ :=
  D.Ss / z 0 + (z 4 / D.Zs) * (z 0 / D.Ss) / (z 1 / D.Is) + D.Xs / z 3 +
    (z 3 / D.Xs) * (z 1 / D.Is) / (z 4 / D.Zs) - 4

noncomputable def W (D : DCtx) (z : State) : ℝ :=
  D.P.muh * (z 0 - D.Ss) ^ 2 / z 0 + D.k * D.P.muv * (z 3 - D.Xs) ^ 2 / z 3 + D.a * D.Is * D.Br z

/-- The derivative of `L` along the field (with `S, I, X, Z ≠ 0`). -/
noncomputable def dL (D : DCtx) (z : State) : ℝ :=
  (1 - D.Ss / z 0) * field D.P z 0 + (1 - D.Is / z 1) * field D.P z 1 +
    D.k * ((1 - D.Xs / z 3) * field D.P z 3 + (1 - D.Zs / z 4) * field D.P z 4)

/-- **The identity** `dL = -W + (1 - S*/S) r2 R`. -/
lemma ident (D : DCtx) {z : State} (h0 : z 0 ≠ 0) (h1 : z 1 ≠ 0) (h3 : z 3 ≠ 0) (h4 : z 4 ≠ 0) :
    D.dL z = -D.W z + (1 - D.Ss / z 0) * (D.P.r2 * z 2) := by
  have hS := D.Ss_pos.ne'; have hI := D.Is_pos.ne'; have hX := D.Xs_pos.ne'; have hZ := D.Zs_pos.ne'
  have hm := D.muv_pos.ne'
  unfold dL W Br k
  rw [field0, field1, field3, field4, D.betav_eq, D.betah_eq, D.Lamh_eq, D.Lamv_eq]
  have ha : D.P.muh + D.P.delt + D.P.r1 = D.a := rfl
  rw [ha]
  field_simp
  ring

lemma Br_eq (D : DCtx) {z : State} (h0 : 0 < z 0) (h1 : 0 < z 1) (h3 : 0 < z 3) (h4 : 0 < z 4) :
    D.Br z = ell (D.Ss / z 0) + ell ((z 4 / D.Zs) * (z 0 / D.Ss) / (z 1 / D.Is)) + ell (D.Xs / z 3)
      + ell ((z 3 / D.Xs) * (z 1 / D.Is) / (z 4 / D.Zs)) := by
  have hS := D.Ss_pos; have hI := D.Is_pos; have hX := D.Xs_pos; have hZ := D.Zs_pos
  have p1 : 0 < D.Ss / z 0 := by positivity
  have p2 : 0 < (z 4 / D.Zs) * (z 0 / D.Ss) / (z 1 / D.Is) := by positivity
  have p3 : 0 < D.Xs / z 3 := by positivity
  have p4 : 0 < (z 3 / D.Xs) * (z 1 / D.Is) / (z 4 / D.Zs) := by positivity
  have hlog : Real.log (D.Ss / z 0) + Real.log ((z 4 / D.Zs) * (z 0 / D.Ss) / (z 1 / D.Is))
      + Real.log (D.Xs / z 3) + Real.log ((z 3 / D.Xs) * (z 1 / D.Is) / (z 4 / D.Zs)) = 0 := by
    rw [← Real.log_mul p1.ne' p2.ne', ← Real.log_mul (by positivity) p3.ne',
      ← Real.log_mul (by positivity) p4.ne']
    have : D.Ss / z 0 * ((z 4 / D.Zs) * (z 0 / D.Ss) / (z 1 / D.Is)) * (D.Xs / z 3)
        * ((z 3 / D.Xs) * (z 1 / D.Is) / (z 4 / D.Zs)) = 1 := by
      field_simp
    rw [this, Real.log_one]
  unfold Br ell
  linarith

lemma W_nonneg (D : DCtx) {z : State} (h0 : 0 < z 0) (h1 : 0 < z 1) (h3 : 0 < z 3) (h4 : 0 < z 4) :
    0 ≤ D.W z := by
  have hS := D.Ss_pos; have hI := D.Is_pos; have hX := D.Xs_pos; have hZ := D.Zs_pos
  have hk := D.k_pos; have hm := D.muv_pos; have hmh := D.muh_pos; have ha := D.a_pos
  unfold W
  rw [D.Br_eq h0 h1 h3 h4]
  have e1 := ell_nonneg (show 0 < D.Ss / z 0 by positivity)
  have e2 := ell_nonneg (show 0 < (z 4 / D.Zs) * (z 0 / D.Ss) / (z 1 / D.Is) by positivity)
  have e3 := ell_nonneg (show 0 < D.Xs / z 3 by positivity)
  have e4 := ell_nonneg (show 0 < (z 3 / D.Xs) * (z 1 / D.Is) / (z 4 / D.Zs) by positivity)
  have t1 : 0 ≤ D.P.muh * (z 0 - D.Ss) ^ 2 / z 0 := by positivity
  have t2 : 0 ≤ D.k * D.P.muv * (z 3 - D.Xs) ^ 2 / z 3 := by positivity
  have t3 : 0 ≤ D.a * D.Is * (ell (D.Ss / z 0) + ell ((z 4 / D.Zs) * (z 0 / D.Ss) / (z 1 / D.Is))
      + ell (D.Xs / z 3) + ell ((z 3 / D.Xs) * (z 1 / D.Is) / (z 4 / D.Zs))) := by positivity
  linarith

lemma W_zero (D : DCtx) {z : State} (h0 : 0 < z 0) (h1 : 0 < z 1) (h3 : 0 < z 3) (h4 : 0 < z 4)
    (hW : D.W z = 0) : z 0 = D.Ss ∧ z 3 = D.Xs ∧ z 4 / D.Zs = z 1 / D.Is := by
  have hS := D.Ss_pos; have hI := D.Is_pos; have hX := D.Xs_pos; have hZ := D.Zs_pos
  have hk := D.k_pos; have hm := D.muv_pos; have hmh := D.muh_pos; have ha := D.a_pos
  unfold W at hW
  rw [D.Br_eq h0 h1 h3 h4] at hW
  have e1 := ell_nonneg (show 0 < D.Ss / z 0 by positivity)
  have e2 := ell_nonneg (show 0 < (z 4 / D.Zs) * (z 0 / D.Ss) / (z 1 / D.Is) by positivity)
  have e3 := ell_nonneg (show 0 < D.Xs / z 3 by positivity)
  have e4 := ell_nonneg (show 0 < (z 3 / D.Xs) * (z 1 / D.Is) / (z 4 / D.Zs) by positivity)
  have t1 : 0 ≤ D.P.muh * (z 0 - D.Ss) ^ 2 / z 0 := by positivity
  have t2 : 0 ≤ D.k * D.P.muv * (z 3 - D.Xs) ^ 2 / z 3 := by positivity
  have hab : 0 < D.a * D.Is := mul_pos ha hI
  have t3 : 0 ≤ D.a * D.Is * (ell (D.Ss / z 0) + ell ((z 4 / D.Zs) * (z 0 / D.Ss) / (z 1 / D.Is))
      + ell (D.Xs / z 3) + ell ((z 3 / D.Xs) * (z 1 / D.Is) / (z 4 / D.Zs))) := by positivity
  have z1 : D.P.muh * (z 0 - D.Ss) ^ 2 / z 0 = 0 := by linarith
  have z2 : D.k * D.P.muv * (z 3 - D.Xs) ^ 2 / z 3 = 0 := by linarith
  have z3 : D.a * D.Is * (ell (D.Ss / z 0) + ell ((z 4 / D.Zs) * (z 0 / D.Ss) / (z 1 / D.Is))
      + ell (D.Xs / z 3) + ell ((z 3 / D.Xs) * (z 1 / D.Is) / (z 4 / D.Zs))) = 0 := by linarith
  have hS0 : z 0 = D.Ss := by
    rw [div_eq_zero_iff] at z1
    rcases z1 with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' hmh.ne'
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h'; linarith
    · exact absurd h h0.ne'
  have hX0 : z 3 = D.Xs := by
    rw [div_eq_zero_iff] at z2
    rcases z2 with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' (mul_pos hk hm).ne'
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h'; linarith
    · exact absurd h h3.ne'
  have hsum : ell ((z 4 / D.Zs) * (z 0 / D.Ss) / (z 1 / D.Is)) = 0 := by
    rcases mul_eq_zero.1 z3 with h | h
    · exact absurd h hab.ne'
    · linarith
  have := ell_eq_zero (by positivity) hsum
  refine ⟨hS0, hX0, ?_⟩
  rw [hS0, div_self hS.ne', mul_one] at this
  have hi : 0 < z 1 / D.Is := by positivity
  field_simp at this
  field_simp
  linarith

lemma L_nonneg (D : DCtx) {z : State} (h0 : 0 < z 0) (h1 : 0 < z 1) (h3 : 0 < z 3) (h4 : 0 < z 4) :
    0 ≤ D.L z := by
  have hS := D.Ss_pos; have hI := D.Is_pos; have hX := D.Xs_pos; have hZ := D.Zs_pos
  have hk := D.k_pos
  have e1 := ell_nonneg (show 0 < z 0 / D.Ss by positivity)
  have e2 := ell_nonneg (show 0 < z 1 / D.Is by positivity)
  have e3 := ell_nonneg (show 0 < z 3 / D.Xs by positivity)
  have e4 := ell_nonneg (show 0 < z 4 / D.Zs by positivity)
  unfold L; positivity

/-- Each term of `L` is bounded by `L`. -/
lemma ell_le_L (D : DCtx) {z : State} (h0 : 0 < z 0) (h1 : 0 < z 1) (h3 : 0 < z 3) (h4 : 0 < z 4) :
    ell (z 0 / D.Ss) ≤ D.L z / D.Ss ∧ ell (z 1 / D.Is) ≤ D.L z / D.Is ∧
      ell (z 3 / D.Xs) ≤ D.L z / (D.k * D.Xs) ∧ ell (z 4 / D.Zs) ≤ D.L z / (D.k * D.Zs) := by
  have hS := D.Ss_pos; have hI := D.Is_pos; have hX := D.Xs_pos; have hZ := D.Zs_pos
  have hk := D.k_pos
  have e1 := ell_nonneg (show 0 < z 0 / D.Ss by positivity)
  have e2 := ell_nonneg (show 0 < z 1 / D.Is by positivity)
  have e3 := ell_nonneg (show 0 < z 3 / D.Xs by positivity)
  have e4 := ell_nonneg (show 0 < z 4 / D.Zs by positivity)
  have q1 : 0 ≤ D.Ss * ell (z 0 / D.Ss) := by positivity
  have q2 : 0 ≤ D.Is * ell (z 1 / D.Is) := by positivity
  have q3 : 0 ≤ D.k * (D.Xs * ell (z 3 / D.Xs)) := by positivity
  have q4 : 0 ≤ D.k * (D.Zs * ell (z 4 / D.Zs)) := by positivity
  unfold L
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hS]; nlinarith
  · rw [le_div_iff₀ hI]; nlinarith
  · rw [le_div_iff₀ (mul_pos hk hX)]; nlinarith
  · rw [le_div_iff₀ (mul_pos hk hZ)]; nlinarith

lemma L_zero (D : DCtx) {z : State} (h0 : 0 < z 0) (h1 : 0 < z 1) (h3 : 0 < z 3) (h4 : 0 < z 4)
    (hL : D.L z = 0) : z 0 = D.Ss ∧ z 1 = D.Is ∧ z 3 = D.Xs ∧ z 4 = D.Zs := by
  have hS := D.Ss_pos; have hI := D.Is_pos; have hX := D.Xs_pos; have hZ := D.Zs_pos
  have hk := D.k_pos
  obtain ⟨l1, l2, l3, l4⟩ := D.ell_le_L h0 h1 h3 h4
  rw [hL, zero_div] at l1 l2 l3 l4
  have r1 := ell_eq_zero (show 0 < z 0 / D.Ss by positivity)
    (le_antisymm l1 (ell_nonneg (by positivity)))
  have r2 := ell_eq_zero (show 0 < z 1 / D.Is by positivity)
    (le_antisymm l2 (ell_nonneg (by positivity)))
  have r3 := ell_eq_zero (show 0 < z 3 / D.Xs by positivity)
    (le_antisymm l3 (ell_nonneg (by positivity)))
  have r4 := ell_eq_zero (show 0 < z 4 / D.Zs by positivity)
    (le_antisymm l4 (ell_nonneg (by positivity)))
  rw [div_eq_one_iff_eq hS.ne'] at r1
  rw [div_eq_one_iff_eq hI.ne'] at r2
  rw [div_eq_one_iff_eq hX.ne'] at r3
  rw [div_eq_one_iff_eq hZ.ne'] at r4
  exact ⟨r1, r2, r3, r4⟩

lemma L_e (D : DCtx) : D.L D.e = 0 := by
  have hS := D.Ss_pos; have hI := D.Is_pos; have hX := D.Xs_pos; have hZ := D.Zs_pos
  unfold L
  have a0 : D.e 0 / D.Ss = 1 := div_self hS.ne'
  have a1 : D.e 1 / D.Is = 1 := div_self hI.ne'
  have a3 : D.e 3 / D.Xs = 1 := div_self hX.ne'
  have a4 : D.e 4 / D.Zs = 1 := div_self hZ.ne'
  rw [a0, a1, a3, a4]
  simp [ell]

/-! ### continuity (explicit terms: `fun_prop` does not handle the coordinates of `State` well here) -/

lemma cA (k : Fin 5) (z : State) : ContinuousAt (fun z : State => z k) z :=
  (continuous_apply k).continuousAt

lemma cont_ell_term (k : Fin 5) (c0 c : ℝ) (hc : 0 < c) {z : State} (hz : 0 < z k) :
    ContinuousAt (fun z : State => c0 * ell (z k / c)) z := by
  have hf : ContinuousAt (fun z : State => z k / c) z := (cA k z).div_const c
  have h := (hf.sub (continuousAt_const (y := (1:ℝ)))).sub (hf.log (div_pos hz hc).ne')
  have h2 := (continuousAt_const (y := c0)).mul h
  unfold ell
  exact h2

lemma continuousAt_L (D : DCtx) {z : State} (h0 : 0 < z 0) (h1 : 0 < z 1) (h3 : 0 < z 3) (h4 : 0 < z 4) :
    ContinuousAt D.L z := by
  have t0 := cont_ell_term 0 D.Ss D.Ss D.Ss_pos h0
  have t1 := cont_ell_term 1 D.Is D.Is D.Is_pos h1
  have t3 := cont_ell_term 3 D.Xs D.Xs D.Xs_pos h3
  have t4 := cont_ell_term 4 D.Zs D.Zs D.Zs_pos h4
  have h := (t0.add t1).add ((continuousAt_const (y := D.k)).mul (t3.add t4))
  unfold L
  exact h

lemma continuousAt_Br (D : DCtx) {z : State} (h0 : 0 < z 0) (h1 : 0 < z 1) (h3 : 0 < z 3) (h4 : 0 < z 4) :
    ContinuousAt D.Br z := by
  have n1 : z 1 / D.Is ≠ 0 := (div_pos h1 D.Is_pos).ne'
  have n4 : z 4 / D.Zs ≠ 0 := (div_pos h4 D.Zs_pos).ne'
  have a1 : ContinuousAt (fun z : State => D.Ss / z 0) z :=
    (continuousAt_const (y := D.Ss)).div (cA 0 z) h0.ne'
  have a2 : ContinuousAt (fun z : State => (z 4 / D.Zs) * (z 0 / D.Ss) / (z 1 / D.Is)) z :=
    (((cA 4 z).div_const D.Zs).mul ((cA 0 z).div_const D.Ss)).div ((cA 1 z).div_const D.Is) n1
  have a3 : ContinuousAt (fun z : State => D.Xs / z 3) z :=
    (continuousAt_const (y := D.Xs)).div (cA 3 z) h3.ne'
  have a4 : ContinuousAt (fun z : State => (z 3 / D.Xs) * (z 1 / D.Is) / (z 4 / D.Zs)) z :=
    (((cA 3 z).div_const D.Xs).mul ((cA 1 z).div_const D.Is)).div ((cA 4 z).div_const D.Zs) n4
  have h := (((a1.add a2).add a3).add a4).sub (continuousAt_const (y := (4:ℝ)))
  unfold Br
  exact h

lemma continuousAt_W (D : DCtx) {z : State} (h0 : 0 < z 0) (h1 : 0 < z 1) (h3 : 0 < z 3) (h4 : 0 < z 4) :
    ContinuousAt D.W z := by
  have c1 : ContinuousAt (fun z : State => D.P.muh * (z 0 - D.Ss) ^ 2 / z 0) z :=
    ((continuousAt_const (y := D.P.muh)).mul (((cA 0 z).sub (continuousAt_const (y := D.Ss))).pow 2)).div
      (cA 0 z) h0.ne'
  have c2 : ContinuousAt (fun z : State => D.k * D.P.muv * (z 3 - D.Xs) ^ 2 / z 3) z :=
    ((continuousAt_const (y := D.k * D.P.muv)).mul (((cA 3 z).sub (continuousAt_const (y := D.Xs))).pow 2)).div
      (cA 3 z) h3.ne'
  have c3 := (continuousAt_const (y := D.a * D.Is)).mul (D.continuousAt_Br h0 h1 h3 h4)
  have h := (c1.add c2).add c3
  unfold W
  exact h

end DCtx

end RossMacdonaldMain

end

/-! ═══════════════ part `Deg2` ═══════════════ -/

section

/-!
# Part `Deg2`: `r1 = 0` or `r2 = 0`, along a solution

* `exp_decay`: `f' = -c f` on `[0, ∞)` gives `f(t) = f(0) e^{-ct}`;
* `proj z = (S, I, R*, X, Z)` (the `R`-coordinate is set to `R*`), `L_proj`, `W_proj`, distance bounds;
* `sol_lipschitz`: a solution that stays in a box is Lipschitz;
* along a solution with `S, I, X, Z > 0` at time `0`: `posD` (positive for all `t ≥ 0`), `hasDeriv_L`,
  `rslope_φ` (`φ = L + κR` has right Dini derivative `≤ -W`), `Tv_eq` (`X + Z - X* - Z*` decays like
  `e^{-μv t}`), `R_eq` (`r1 = 0`: `R = R(0) e^{-(r2+μh)t}`).
-/

open Set Filter Topology Metric
open RMTools

namespace RossMacdonaldMain

lemma exp_decay {f : ℝ → ℝ} {c : ℝ} (hf : ContinuousOn f (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (-c * f t) (Ici t) t) :
    ∀ t, 0 ≤ t → f t = f 0 * Real.exp (-c * t) := by
  intro t ht
  set g : ℝ → ℝ := fun t => f t * Real.exp (c * t) with hg
  have hcont : ContinuousOn g (Icc 0 t) :=
    (hf.mono Icc_subset_Ici_self).mul (by fun_prop)
  have hder : ∀ s ∈ Ico 0 t, HasDerivWithinAt g 0 (Ici s) s := by
    intro s hs
    have h1 := hd s hs.1
    have h2 : HasDerivAt (fun t => Real.exp (c * t)) (Real.exp (c * s) * c) s := by
      have := ((hasDerivAt_id s).const_mul c).exp
      simpa using this
    have := h1.fun_mul h2.hasDerivWithinAt
    exact HasDerivWithinAt.congr_deriv this (by ring)
  have := constant_of_has_deriv_right_zero hcont hder t ⟨ht, le_rfl⟩
  simp only [hg, mul_zero, Real.exp_zero, mul_one] at this
  have e : f t = f t * Real.exp (c * t) * Real.exp (-c * t) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  rw [e, this]

/-- A solution that stays in a box is Lipschitz. -/
lemma sol_lipschitz {P : Params} {x : ℝ → State} (hx : IsSolution P x) {M : ℝ}
    (hM : ∀ t, 0 ≤ t → x t ∈ Icc (0 : State) (fun _ => M)) :
    ∃ K, ∀ t, 0 ≤ t → ∀ t', 0 ≤ t' → dist (x t) (x t') ≤ K * |t - t'| := by
  obtain ⟨Kf, hKf⟩ := (isCompact_Icc (a := (0 : State)) (b := fun _ => M)).exists_bound_of_continuousOn
    (Ctx.continuous_field P).continuousOn
  refine ⟨Kf, ?_⟩
  have key : ∀ t, 0 ≤ t → ∀ t', t ≤ t' → ‖x t' - x t‖ ≤ Kf * (t' - t) := by
    intro t ht t' htt'
    have hcont : ContinuousOn x (Icc t t') :=
      (sol_cont hx).mono (fun s hs => le_trans ht hs.1)
    have hder : ∀ s ∈ Ico t t', HasDerivWithinAt x (field P (x s)) (Ici s) s := fun s hs =>
      (hx s (le_trans ht hs.1)).mono (Ici_subset_Ici.2 (le_trans ht hs.1))
    have hb : ∀ s ∈ Ico t t', ‖field P (x s)‖ ≤ Kf := fun s hs =>
      hKf _ (hM s (le_trans ht hs.1))
    exact norm_image_sub_le_of_norm_deriv_right_le_segment hcont hder hb t' ⟨htt', le_rfl⟩
  intro t ht t' ht'
  rcases le_total t t' with h | h
  · rw [dist_comm, dist_eq_norm, abs_of_nonpos (by linarith)]
    have := key t ht t' h; linarith
  · rw [dist_eq_norm, abs_of_nonneg (by linarith)]
    exact key t' ht' t h

namespace DCtx

/-- The point with the `R`-coordinate replaced by `R*`. -/
noncomputable def proj (D : DCtx) (z : State) : State := ![z 0, z 1, D.Rs, z 3, z 4]

@[simp] lemma proj0 (D : DCtx) (z : State) : D.proj z 0 = z 0 := rfl
@[simp] lemma proj1 (D : DCtx) (z : State) : D.proj z 1 = z 1 := rfl
@[simp] lemma proj2 (D : DCtx) (z : State) : D.proj z 2 = D.Rs := rfl
@[simp] lemma proj3 (D : DCtx) (z : State) : D.proj z 3 = z 3 := rfl
@[simp] lemma proj4 (D : DCtx) (z : State) : D.proj z 4 = z 4 := rfl

lemma L_proj (D : DCtx) (z : State) : D.L (D.proj z) = D.L z := by simp [L]
lemma W_proj (D : DCtx) (z : State) : D.W (D.proj z) = D.W z := by simp [W, Br]

lemma e2 (D : DCtx) : D.e 2 = D.Rs := rfl

lemma dist_proj_le (D : DCtx) (z z' : State) : dist (D.proj z) (D.proj z') ≤ dist z z' := by
  rw [dist_pi_le_iff dist_nonneg]
  intro k
  fin_cases k
  · exact dist_le_pi_dist z z' 0
  · exact dist_le_pi_dist z z' 1
  · simp
  · exact dist_le_pi_dist z z' 3
  · exact dist_le_pi_dist z z' 4

lemma proj_e (D : DCtx) : D.proj D.e = D.e := by
  funext k; fin_cases k <;> rfl

lemma dist_proj_e_le (D : DCtx) (z : State) : dist (D.proj z) D.e ≤ dist z D.e := by
  have := D.dist_proj_le z D.e
  rwa [D.proj_e] at this

lemma continuous_proj (D : DCtx) : Continuous D.proj := by
  unfold proj
  refine continuous_pi fun k => ?_
  fin_cases k
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_const
  · exact continuous_apply 3
  · exact continuous_apply 4

section traj

lemma posD {D : DCtx} {x : ℝ → State} (hx : IsSolution D.P x) (h0 : InOrthant (x 0))
    (hp : 0 < x 0 0 ∧ 0 < x 0 1 ∧ 0 < x 0 3 ∧ 0 < x 0 4) {t : ℝ} (ht : 0 ≤ t) :
    0 < x t 0 ∧ 0 < x t 1 ∧ 0 < x t 3 ∧ 0 < x t 4 :=
  ⟨lt_of_lt_of_le (mul_pos hp.1 (Real.exp_pos _)) (lower_S D.hP hx h0 ht),
   lt_of_lt_of_le (mul_pos hp.2.1 (Real.exp_pos _)) (lower_I D.hP hx h0 ht),
   lt_of_lt_of_le (mul_pos hp.2.2.1 (Real.exp_pos _)) (lower_X D.hP hx h0 ht),
   lt_of_lt_of_le (mul_pos hp.2.2.2 (Real.exp_pos _)) (lower_Z D.hP hx h0 ht)⟩

lemma hasDeriv_ellk {D : DCtx} {x : ℝ → State} (hx : IsSolution D.P x) (k : Fin 5) (c : ℝ) (hc : 0 < c) {t : ℝ}
    (ht : 0 ≤ t) (hz : 0 < x t k) :
    HasDerivWithinAt (fun s => c * ell (x s k / c)) ((1 - c / x t k) * field D.P (x t) k) (Ici t) t := by
  have h1 := (sol_deriv hx k ht).div_const c
  have h2 := (hasDerivAt_ell (div_pos hz hc).ne').comp_hasDerivWithinAt t h1
  have h3 := h2.const_mul c
  have := hz.ne'; have := hc.ne'
  refine HasDerivWithinAt.congr_deriv h3 ?_
  field_simp

lemma hasDeriv_L {D : DCtx} {x : ℝ → State} (hx : IsSolution D.P x) (h0 : InOrthant (x 0))
    (hp : 0 < x 0 0 ∧ 0 < x 0 1 ∧ 0 < x 0 3 ∧ 0 < x 0 4) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => D.L (x s)) (D.dL (x t)) (Ici t) t := by
  obtain ⟨p0, p1, p3, p4⟩ := posD hx h0 hp ht
  have t0 := hasDeriv_ellk hx 0 D.Ss D.Ss_pos ht p0
  have t1 := hasDeriv_ellk hx 1 D.Is D.Is_pos ht p1
  have t3 := hasDeriv_ellk hx 3 D.Xs D.Xs_pos ht p3
  have t4 := hasDeriv_ellk hx 4 D.Zs D.Zs_pos ht p4
  have h := (t0.fun_add t1).fun_add ((t3.fun_add t4).const_mul D.k)
  exact h

/-- `φ = L + κ R`. -/
noncomputable def φ (D : DCtx) (x : ℝ → State) (s : ℝ) : ℝ := D.L (x s) + D.κ * x s 2

lemma hasDeriv_φ {D : DCtx} {x : ℝ → State} (hx : IsSolution D.P x) (h0 : InOrthant (x 0))
    (hp : 0 < x 0 0 ∧ 0 < x 0 1 ∧ 0 < x 0 3 ∧ 0 < x 0 4) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (D.φ x) (D.dL (x t) + D.κ * field D.P (x t) 2) (Ici t) t :=
  (hasDeriv_L hx h0 hp ht).fun_add ((sol_deriv hx 2 ht).const_mul D.κ)

lemma slope_le {D : DCtx} {x : ℝ → State} (hx : IsSolution D.P x) (h0 : InOrthant (x 0))
    (hp : 0 < x 0 0 ∧ 0 < x 0 1 ∧ 0 < x 0 3 ∧ 0 < x 0 4) {t : ℝ} (ht : 0 ≤ t) :
    D.dL (x t) + D.κ * field D.P (x t) 2 ≤ -D.W (x t) := by
  obtain ⟨p0, p1, p3, p4⟩ := posD hx h0 hp ht
  have hR := nn D.hP hx h0 2 ht
  rw [D.ident p0.ne' p1.ne' p3.ne' p4.ne', field2]
  have hr2 := D.r2_nonneg; have hmh := D.muh_pos
  rcases D.hdeg with h | h
  · have hκ : D.κ * (D.P.r2 + D.P.muh) = D.P.r2 := by
      unfold κ; field_simp
    rw [h]
    have q : 0 ≤ D.Ss / x t 0 * (D.P.r2 * x t 2) :=
      mul_nonneg (div_nonneg D.Ss_pos.le p0.le) (mul_nonneg hr2 hR)
    have e : D.κ * (0 * x t 1 - (D.P.r2 + D.P.muh) * x t 2) = -(D.P.r2 * x t 2) := by
      linear_combination (-(x t 2)) * hκ
    rw [e]
    nlinarith
  · have hκ : D.κ = 0 := by unfold κ; rw [h]; simp
    rw [hκ, h]
    simp

lemma rslope_φ {D : DCtx} {x : ℝ → State} (hx : IsSolution D.P x) (h0 : InOrthant (x 0))
    (hp : 0 < x 0 0 ∧ 0 < x 0 1 ∧ 0 < x 0 3 ∧ 0 < x 0 4) {t : ℝ} (ht : 0 ≤ t) : RSlopeLE (D.φ x) t (-D.W (x t)) :=
  (RSlopeLE.of_hasDerivWithinAt (hasDeriv_φ hx h0 hp ht)).mono (slope_le hx h0 hp ht)

lemma rslope_φ0 {D : DCtx} {x : ℝ → State} (hx : IsSolution D.P x) (h0 : InOrthant (x 0))
    (hp : 0 < x 0 0 ∧ 0 < x 0 1 ∧ 0 < x 0 3 ∧ 0 < x 0 4) {t : ℝ} (ht : 0 ≤ t) : RSlopeLE (D.φ x) t 0 := by
  obtain ⟨p0, p1, p3, p4⟩ := posD hx h0 hp ht
  exact (rslope_φ hx h0 hp ht).mono (by linarith [D.W_nonneg p0 p1 p3 p4])

lemma φ_cont {D : DCtx} {x : ℝ → State} (hx : IsSolution D.P x) (h0 : InOrthant (x 0))
    (hp : 0 < x 0 0 ∧ 0 < x 0 1 ∧ 0 < x 0 3 ∧ 0 < x 0 4) : ContinuousOn (D.φ x) (Ici 0) := fun t ht => by
  obtain ⟨p0, p1, p3, p4⟩ := posD hx h0 hp ht
  exact ((D.continuousAt_L p0 p1 p3 p4).comp_continuousWithinAt ((sol_cont hx) t ht)).add
    ((continuousWithinAt_const (b := D.κ)).mul ((sol_cont_k hx 2) t ht))

lemma φ_nonneg {D : DCtx} {x : ℝ → State} (hx : IsSolution D.P x) (h0 : InOrthant (x 0))
    (hp : 0 < x 0 0 ∧ 0 < x 0 1 ∧ 0 < x 0 3 ∧ 0 < x 0 4) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ D.φ x t := by
  obtain ⟨p0, p1, p3, p4⟩ := posD hx h0 hp ht
  have := D.L_nonneg p0 p1 p3 p4
  have := mul_nonneg D.κ_nonneg (nn D.hP hx h0 2 ht)
  unfold φ; linarith

lemma L_le_φ {D : DCtx} {x : ℝ → State} (hx : IsSolution D.P x) (h0 : InOrthant (x 0)) {t : ℝ} (ht : 0 ≤ t) :
    D.L (x t) ≤ D.φ x t := by
  have := mul_nonneg D.κ_nonneg (nn D.hP hx h0 2 ht)
  unfold φ; linarith

end traj

section traj2

/-- `T = X + Z - X* - Z*`. -/
noncomputable def Tv (D : DCtx) (x : ℝ → State) (s : ℝ) : ℝ := x s 3 + x s 4 - (D.Xs + D.Zs)

lemma Tv_eq {D : DCtx} {x : ℝ → State} (hx : IsSolution D.P x) {t : ℝ} (ht : 0 ≤ t) :
    D.Tv x t = D.Tv x 0 * Real.exp (-D.P.muv * t) := by
  refine exp_decay (f := D.Tv x) ?_ (fun s hs => ?_) t ht
  · exact ((sol_cont_k hx 3).add (sol_cont_k hx 4)).sub continuousOn_const
  · have h := ((sol_deriv hx 3 hs).fun_add (sol_deriv hx 4 hs)).sub_const (D.Xs + D.Zs)
    refine h.congr_deriv ?_
    rw [field3, field4, D.Lamv_eq]
    unfold Tv; ring

lemma Tv_small {D : DCtx} {x : ℝ → State} (hx : IsSolution D.P x) {η : ℝ} (hη : 0 < η) :
    ∃ T0, 0 ≤ T0 ∧ ∀ t, T0 ≤ t → |D.Tv x t| ≤ η := by
  have hlim : Tendsto (fun t => |D.Tv x 0| * Real.exp (-D.P.muv * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -D.P.muv * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith [D.muv_pos])
    have := (Real.tendsto_exp_atBot.comp h1).const_mul |D.Tv x 0|
    simpa using this
  obtain ⟨T1, hT1⟩ := (hlim.eventually (ge_mem_nhds hη)).exists_forall_of_atTop
  refine ⟨max 0 T1, le_max_left _ _, fun t ht => ?_⟩
  rw [Tv_eq hx (le_trans (le_max_left _ _) ht), abs_mul, abs_of_pos (Real.exp_pos _)]
  exact hT1 t (le_trans (le_max_right _ _) ht)

lemma R_eq {D : DCtx} {x : ℝ → State} (hx : IsSolution D.P x) (hr1 : D.P.r1 = 0) {t : ℝ} (ht : 0 ≤ t) :
    x t 2 = x 0 2 * Real.exp (-(D.P.r2 + D.P.muh) * t) := by
  refine exp_decay (f := fun s => x s 2) (sol_cont_k hx 2) (fun s hs => ?_) t ht
  refine (sol_deriv hx 2 hs).congr_deriv ?_
  rw [field2, hr1]; ring

end traj2

lemma Rs_zero (D : DCtx) (hr1 : D.P.r1 = 0) : D.Rs = 0 := by
  have h2 := D.eq2
  rw [hr1, zero_mul, zero_sub, neg_eq_zero] at h2
  have : D.P.r2 + D.P.muh ≠ 0 := by linarith [D.r2_nonneg, D.muh_pos]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 this
  · exact h3

lemma Rs_rel (D : DCtx) (hr2 : D.P.r2 = 0) : D.P.r1 * D.Is = D.P.muh * D.Rs := by
  have h2 := D.eq2
  rw [hr2, zero_add] at h2
  linarith


end DCtx

end RossMacdonaldMain

end

/-! ═══════════════ part `Deg3` ═══════════════ -/

section

/-!
# Part `Deg3`: `r1 = 0` or `r2 = 0`, attraction

* `KD Vb M ε η`: compact set `[lo(Vb), hi(M)] ∩ {dist ≥ ε} ∩ {|X + Z - X* - Z*| ≤ η}` (the `R`-coordinate fixed
  to `R*`); `W_pos_KD`: `W > 0` there when `η = ε Z*/(2(Z* + I*))` (`W = 0` forces `S = S*`, `X = X*`,
  `I/I* = Z/Z*`, and then `|Z - Z*| ≤ η`, `|I - I*| ≤ ε/2`);
* C2 applied to the projected curve `proj ∘ x` gives `S, I, X, Z → E*`;
* `R_tendsto`: `R → R*` (`r1 = 0`: exponential decay; `r2 = 0`: C1 twice with `I → I*`);
* **`attract`**: a solution with nonnegative start and `S, I, X, Z > 0` at time `0` tends to `E*`.
-/

open Set Filter Topology Metric
open RMTools

namespace RossMacdonaldMain

namespace DCtx

noncomputable def loD (D : DCtx) (Vb : ℝ) : State :=
  ![D.Ss * Real.exp (-1 - Vb / D.Ss), D.Is * Real.exp (-1 - Vb / D.Is), D.Rs,
    D.Xs * Real.exp (-1 - Vb / (D.k * D.Xs)), D.Zs * Real.exp (-1 - Vb / (D.k * D.Zs))]

noncomputable def hiD (D : DCtx) (M : ℝ) : State := ![M, M, D.Rs, M, M]

noncomputable def KD (D : DCtx) (Vb M ε η : ℝ) : Set State :=
  (Icc (D.loD Vb) (D.hiD M) ∩ {z | ε ≤ dist z D.e}) ∩ {z | |z 3 + z 4 - (D.Xs + D.Zs)| ≤ η}

lemma isCompact_KD (D : DCtx) (Vb M ε η : ℝ) : IsCompact (D.KD Vb M ε η) := by
  have h1 : Continuous (fun z : State => dist z D.e) := continuous_id.dist continuous_const
  have h2 : Continuous (fun z : State => |z 3 + z 4 - (D.Xs + D.Zs)|) :=
    (((continuous_apply 3).add (continuous_apply 4)).sub continuous_const).abs
  exact (isCompact_Icc.inter_right (isClosed_le continuous_const h1)).inter_right
    (isClosed_le h2 continuous_const)

lemma KD_pos (D : DCtx) {Vb M ε η : ℝ} {z : State} (hz : z ∈ D.KD Vb M ε η) :
    0 < z 0 ∧ 0 < z 1 ∧ 0 < z 3 ∧ 0 < z 4 := by
  have hlo : D.loD Vb ≤ z := hz.1.1.1
  have a0 : D.Ss * Real.exp (-1 - Vb / D.Ss) ≤ z 0 := hlo 0
  have a1 : D.Is * Real.exp (-1 - Vb / D.Is) ≤ z 1 := hlo 1
  have a3 : D.Xs * Real.exp (-1 - Vb / (D.k * D.Xs)) ≤ z 3 := hlo 3
  have a4 : D.Zs * Real.exp (-1 - Vb / (D.k * D.Zs)) ≤ z 4 := hlo 4
  have := D.Ss_pos; have := D.Is_pos; have := D.Xs_pos; have := D.Zs_pos
  have b0 : 0 < D.Ss * Real.exp (-1 - Vb / D.Ss) := by positivity
  have b1 : 0 < D.Is * Real.exp (-1 - Vb / D.Is) := by positivity
  have b3 : 0 < D.Xs * Real.exp (-1 - Vb / (D.k * D.Xs)) := by positivity
  have b4 : 0 < D.Zs * Real.exp (-1 - Vb / (D.k * D.Zs)) := by positivity
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma W_pos_KD (D : DCtx) {Vb M ε η : ℝ} (hε : 0 < ε) (hη : η = ε * D.Zs / (2 * (D.Zs + D.Is))) {z : State}
    (hz : z ∈ D.KD Vb M ε η) : 0 < D.W z := by
  obtain ⟨p0, p1, p3, p4⟩ := D.KD_pos hz
  rcases (D.W_nonneg p0 p1 p3 p4).lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨h0, h3, h4⟩ := D.W_zero p0 p1 p3 p4 h.symm
    have hS := D.Ss_pos; have hI := D.Is_pos; have hX := D.Xs_pos; have hZ := D.Zs_pos
    have hfar : ε ≤ dist z D.e := hz.1.2
    have hT : |z 3 + z 4 - (D.Xs + D.Zs)| ≤ η := hz.2
    have hz2 : z 2 = D.Rs := le_antisymm (hz.1.1.2 2) (hz.1.1.1 2)
    have hηε : η ≤ ε / 2 := by
      rw [hη, div_le_iff₀ (by positivity)]; nlinarith
    have hZd : |z 4 - D.Zs| ≤ η := by rw [h3] at hT; convert hT using 2; ring
    have e1 : z 1 - D.Is = D.Is / D.Zs * (z 4 - D.Zs) := by
      field_simp at h4 ⊢; linarith
    have hId : |z 1 - D.Is| ≤ ε / 2 := by
      rw [e1, abs_mul, abs_of_pos (div_pos hI hZ)]
      have : D.Is / D.Zs * η ≤ ε / 2 := by
        rw [hη]
        have : D.Is / D.Zs * (ε * D.Zs / (2 * (D.Zs + D.Is))) = ε * D.Is / (2 * (D.Zs + D.Is)) := by
          field_simp
        rw [this, div_le_iff₀ (by positivity)]; nlinarith
      calc D.Is / D.Zs * |z 4 - D.Zs| ≤ D.Is / D.Zs * η :=
            mul_le_mul_of_nonneg_left hZd (div_pos hI hZ).le
        _ ≤ ε / 2 := this
    have hlt : dist z D.e < ε := by
      rw [dist_pi_lt_iff hε]
      intro k
      rw [Real.dist_eq]
      fin_cases k
      · show |z 0 - D.Ss| < ε; rw [h0]; simp [hε]
      · show |z 1 - D.Is| < ε; linarith
      · show |z 2 - D.Rs| < ε; rw [hz2]; simp [hε]
      · show |z 3 - D.Xs| < ε; rw [h3]; simp [hε]
      · show |z 4 - D.Zs| < ε; linarith
    linarith

section traj

/-- `R → R*`. -/
lemma R_tendsto {D : DCtx} {x : ℝ → State} (hx : IsSolution D.P x) (h0 : InOrthant (x 0))
    (hI : Tendsto (fun t => x t 1) atTop (𝓝 D.Is)) :
    Tendsto (fun t => x t 2) atTop (𝓝 D.Rs) := by
  rcases D.hdeg with hr1 | hr2
  · rw [D.Rs_zero hr1]
    have hlim : Tendsto (fun t => x 0 2 * Real.exp (-(D.P.r2 + D.P.muh) * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -(D.P.r2 + D.P.muh) * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith [D.r2_nonneg, D.muh_pos])
      have := (Real.tendsto_exp_atBot.comp h1).const_mul (x 0 2)
      simpa using this
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (R_eq hx hr1 ht).symm
  · have hmh := D.muh_pos; have hr1 := D.r1_nonneg; have hIs := D.Is_pos
    have hrel := D.Rs_rel hr2
    rw [Metric.tendsto_atTop]
    intro ε hε
    set ε' := ε * D.P.muh / (2 * (D.P.r1 + D.P.muh)) with hε'
    have hε'0 : 0 < ε' := by positivity
    have hkey : D.P.r1 * ε' / D.P.muh ≤ ε / 2 := by
      rw [hε', div_le_iff₀ hmh]
      have : D.P.r1 * (ε * D.P.muh / (2 * (D.P.r1 + D.P.muh)))
          = ε * D.P.muh * D.P.r1 / (2 * (D.P.r1 + D.P.muh)) := by ring
      rw [this, div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hε hmh]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hI ε' hε'0
    set N' := max N 0 with hN'
    have hN0 : 0 ≤ N' := le_max_right _ _
    have hIb : ∀ t, N' ≤ t → |x t 1 - D.Is| < ε' := fun t ht => by
      have := hN t (le_trans (le_max_left _ _) ht); rwa [Real.dist_eq] at this
    have hcont : ContinuousOn (fun s => x s 2) (Ici N') :=
      (sol_cont_k hx 2).mono (Ici_subset_Ici.2 hN0)
    obtain ⟨T1, -, hT1⟩ := comparison_eventually (f := fun s => x s 2)
      (f' := fun s => field D.P (x s) 2) (a := N') (A := D.P.r1 * (D.Is + ε')) hmh hcont
      (fun s hs => sol_deriv hx 2 (le_trans hN0 hs))
      (fun s hs => by
        rw [field2, hr2, zero_add]
        have := (abs_lt.1 (hIb s hs)).2
        nlinarith [mul_le_mul_of_nonneg_left (show x s 1 ≤ D.Is + ε' by linarith) hr1])
      (ε := ε / 4) (by positivity)
    obtain ⟨T2, -, hT2⟩ := comparison_eventually (f := fun s => -x s 2)
      (f' := fun s => -field D.P (x s) 2) (a := N') (A := -(D.P.r1 * (D.Is - ε'))) hmh hcont.neg
      (fun s hs => (sol_deriv hx 2 (le_trans hN0 hs)).neg)
      (fun s hs => by
        rw [field2, hr2, zero_add]
        have := (abs_lt.1 (hIb s hs)).1
        nlinarith [mul_le_mul_of_nonneg_left (show D.Is - ε' ≤ x s 1 by linarith) hr1])
      (ε := ε / 4) (by positivity)
    refine ⟨max T1 T2, fun t ht => ?_⟩
    have u := hT1 t (le_trans (le_max_left _ _) ht)
    have l := hT2 t (le_trans (le_max_right _ _) ht)
    have hRs : D.Rs = D.P.r1 * D.Is / D.P.muh := by
      rw [hrel]; field_simp
    have e1 : D.P.r1 * (D.Is + ε') / D.P.muh = D.Rs + D.P.r1 * ε' / D.P.muh := by
      rw [hRs]; field_simp
    have e2 : -(D.P.r1 * (D.Is - ε')) / D.P.muh = -D.Rs + D.P.r1 * ε' / D.P.muh := by
      rw [hRs]; field_simp; ring
    -- (u, l already in beta-reduced form)
    rw [e1] at u; rw [e2] at l
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- **Attraction** (`r1 = 0` or `r2 = 0`). -/
theorem attract {D : DCtx} {x : ℝ → State} (hx : IsSolution D.P x) (h0 : InOrthant (x 0))
    (hp : 0 < x 0 0 ∧ 0 < x 0 1 ∧ 0 < x 0 3 ∧ 0 < x 0 4) : Tendsto x atTop (𝓝 D.e) := by
  have hφc := φ_cont hx h0 hp
  have hφ0 : ∀ t, 0 ≤ t → RSlopeLE (D.φ x) t 0 := fun t ht => rslope_φ0 hx h0 hp ht
  have hanti := antitoneOn_of_rslope hφc hφ0
  set M := max (Mh D.P x) (Mv D.P x) with hM
  have hbox : ∀ t, 0 ≤ t → x t ∈ Icc (0 : State) (fun _ => M) := by
    intro t ht
    refine ⟨fun k => nn D.hP hx h0 k ht, fun k => ?_⟩
    have a0 := le_Mh D.hP hx h0 0 (Or.inl rfl) ht
    have a1 := le_Mh D.hP hx h0 1 (Or.inr (Or.inl rfl)) ht
    have a2 := le_Mh D.hP hx h0 2 (Or.inr (Or.inr rfl)) ht
    have a3 := le_Mv D.hP hx h0 3 (Or.inl rfl) ht
    have a4 := le_Mv D.hP hx h0 4 (Or.inr rfl) ht
    have m1 : Mh D.P x ≤ M := le_max_left _ _
    have m2 : Mv D.P x ≤ M := le_max_right _ _
    fin_cases k
    · show x t 0 ≤ M; linarith
    · show x t 1 ≤ M; linarith
    · show x t 2 ≤ M; linarith
    · show x t 3 ≤ M; linarith
    · show x t 4 ≤ M; linarith
  obtain ⟨Kl, hKl⟩ := sol_lipschitz hx hbox
  set y : ℝ → State := fun t => D.proj (x t) with hy
  have hyL : ∀ t, 0 ≤ t → ∀ t', 0 ≤ t' → dist (y t) (y t') ≤ Kl * |t - t'| := fun t ht t' ht' =>
    le_trans (D.dist_proj_le _ _) (hKl t ht t' ht')
  have hylim : Tendsto y atTop (𝓝 D.e) := by
    refine tendsto_of_rslope y (D.φ x) 0 D.e Kl hφc (fun t ht => φ_nonneg hx h0 hp ht) hyL hφ0 ?_
    intro ε hε
    set Vb := D.φ x 0 with hVb
    set η := ε * D.Zs / (2 * (D.Zs + D.Is)) with hη
    have hη0 : 0 < η := by have := D.Zs_pos; have := D.Is_pos; positivity
    obtain ⟨w, hw0, hw⟩ := Ctx.exists_pos_lower (D.isCompact_KD Vb M ε η)
      (fun z hz => by
        obtain ⟨p0, p1, p3, p4⟩ := D.KD_pos hz
        exact (D.continuousAt_W p0 p1 p3 p4).continuousWithinAt)
      (fun z hz => D.W_pos_KD hε hη hz)
    obtain ⟨T1, hT1a, hT1⟩ := Tv_small hx hη0
    refine ⟨w, hw0, T1, fun t ht hfar => ?_⟩
    have ht0 : 0 ≤ t := le_trans hT1a ht
    refine (rslope_φ hx h0 hp ht0).mono (neg_le_neg ?_)
    rw [← D.W_proj]
    apply hw
    obtain ⟨p0, p1, p3, p4⟩ := posD hx h0 hp ht0
    have hLV : D.L (x t) ≤ Vb :=
      le_trans (L_le_φ hx h0 ht0) (hanti self_mem_Ici (mem_Ici.2 ht0) ht0)
    obtain ⟨l0, l1, l3, l4⟩ := D.ell_le_L p0 p1 p3 p4
    have hS := D.Ss_pos; have hI := D.Is_pos; have hX := D.Xs_pos; have hZ := D.Zs_pos
    have hk := D.k_pos
    have q0 := le_of_ell_le (div_pos p0 hS) (le_trans l0 (div_le_div_of_nonneg_right hLV hS.le))
    have q1 := le_of_ell_le (div_pos p1 hI) (le_trans l1 (div_le_div_of_nonneg_right hLV hI.le))
    have q3 := le_of_ell_le (div_pos p3 hX)
      (le_trans l3 (div_le_div_of_nonneg_right hLV (mul_pos hk hX).le))
    have q4 := le_of_ell_le (div_pos p4 hZ)
      (le_trans l4 (div_le_div_of_nonneg_right hLV (mul_pos hk hZ).le))
    have r0 : D.Ss * Real.exp (-1 - Vb / D.Ss) ≤ x t 0 := by
      have := mul_le_mul_of_nonneg_left q0 hS.le; rwa [mul_div_cancel₀ _ hS.ne'] at this
    have r1 : D.Is * Real.exp (-1 - Vb / D.Is) ≤ x t 1 := by
      have := mul_le_mul_of_nonneg_left q1 hI.le; rwa [mul_div_cancel₀ _ hI.ne'] at this
    have r3 : D.Xs * Real.exp (-1 - Vb / (D.k * D.Xs)) ≤ x t 3 := by
      have := mul_le_mul_of_nonneg_left q3 hX.le; rwa [mul_div_cancel₀ _ hX.ne'] at this
    have r4 : D.Zs * Real.exp (-1 - Vb / (D.k * D.Zs)) ≤ x t 4 := by
      have := mul_le_mul_of_nonneg_left q4 hZ.le; rwa [mul_div_cancel₀ _ hZ.ne'] at this
    have hb := hbox t ht0
    refine ⟨⟨⟨fun k => ?_, fun k => ?_⟩, hfar⟩, ?_⟩
    · fin_cases k
      · exact r0
      · exact r1
      · exact le_rfl
      · exact r3
      · exact r4
    · fin_cases k
      · exact hb.2 0
      · exact hb.2 1
      · exact le_rfl
      · exact hb.2 3
      · exact hb.2 4
    · show |x t 3 + x t 4 - (D.Xs + D.Zs)| ≤ η
      exact hT1 t ht
  have hcomp : ∀ k : Fin 5, Tendsto (fun t => y t k) atTop (𝓝 (D.e k)) := fun k =>
    ((continuous_apply k).tendsto D.e).comp hylim
  rw [tendsto_pi_nhds]
  intro k
  fin_cases k
  · exact hcomp 0
  · exact hcomp 1
  · exact R_tendsto hx h0 (hcomp 1)
  · exact hcomp 3
  · exact hcomp 4

end traj

end DCtx

end RossMacdonaldMain

end

/-! ═══════════════ part `Deg4` ═══════════════ -/

section

/-!
# Part `Deg4`: `r1 = 0` or `r2 = 0`, Lyapunov stability

C3 for the projected curve `proj ∘ x` with `φ = L + κR` (radius `r ≤ min(ε μh/(2(r1+μh)), S*/2, I*/2,
X*/2, Z*/2)`, `κ0 = min L` on the sphere `∩ {R = R*}`), then `R`: `r1 = 0` gives `R(t) ≤ R(0)`, `r2 = 0`
gives `|R - R*| ≤ r1 r/μh + |R(0) - R*|` by C1.
-/

open Set Filter Topology Metric
open RMTools

namespace RossMacdonaldMain

namespace DCtx

lemma aux_bound {A c f0 E : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) :
    A / c + (f0 - A / c) * E ≤ A / c + |f0| := by
  have hAc : 0 ≤ A / c := div_nonneg hA hc.le
  have := le_abs_self f0
  have := abs_nonneg f0
  rcases le_total 0 (f0 - A / c) with h | h
  · nlinarith
  · nlinarith

/-- **Lyapunov stability** (`r1 = 0` or `r2 = 0`), for solutions with nonnegative start. -/
theorem stable (D : DCtx) : ∀ eps : ℝ, 0 < eps → ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ → State, IsSolution D.P x →
    InOrthant (x 0) → dist (x 0) D.e < d → ∀ t ∈ Set.Ici (0 : ℝ), dist (x t) D.e < eps := by
  intro ε hε
  have hS := D.Ss_pos; have hI := D.Is_pos; have hX := D.Xs_pos; have hZ := D.Zs_pos
  have hmh := D.muh_pos; have hr1 := D.r1_nonneg; have hκ0 := D.κ_nonneg
  set r := min (ε * D.P.muh / (2 * (D.P.r1 + D.P.muh)))
    (min (D.Ss / 2) (min (D.Is / 2) (min (D.Xs / 2) (D.Zs / 2)))) with hr
  have hr0 : 0 < r := lt_min (by positivity)
    (lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith))))
  have hrA : r ≤ ε * D.P.muh / (2 * (D.P.r1 + D.P.muh)) := min_le_left _ _
  have hrS : r ≤ D.Ss / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hrI : r ≤ D.Is / 2 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hrX : r ≤ D.Xs / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hrZ : r ≤ D.Zs / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hrε : r ≤ ε / 2 := by
    refine le_trans hrA ?_
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hε.le hr1]
  have hrR : D.P.r1 * r / D.P.muh ≤ ε / 2 := by
    rw [div_le_iff₀ hmh]
    have h1 := mul_le_mul_of_nonneg_left hrA hr1
    have : D.P.r1 * (ε * D.P.muh / (2 * (D.P.r1 + D.P.muh))) ≤ ε / 2 * D.P.muh := by
      rw [show D.P.r1 * (ε * D.P.muh / (2 * (D.P.r1 + D.P.muh)))
          = ε * D.P.muh * D.P.r1 / (2 * (D.P.r1 + D.P.muh)) by ring, div_le_iff₀ (by positivity)]
      linarith only [mul_pos (mul_pos hε hmh) hmh]
    linarith
  -- points within `r` have positive `S, I, X, Z`
  have near : ∀ z : State, dist z D.e ≤ r → 0 < z 0 ∧ 0 < z 1 ∧ 0 < z 3 ∧ 0 < z 4 := by
    intro z hz
    have hk : ∀ k, |z k - D.e k| ≤ r := fun k => by
      have := dist_le_pi_dist z D.e k; rw [Real.dist_eq] at this; linarith
    have b0 := (abs_le.1 (hk 0)).1; have b1 := (abs_le.1 (hk 1)).1
    have b3 := (abs_le.1 (hk 3)).1; have b4 := (abs_le.1 (hk 4)).1
    have e0 : D.e 0 = D.Ss := rfl; have e1 : D.e 1 = D.Is := rfl
    have e3 : D.e 3 = D.Xs := rfl; have e4 : D.e 4 = D.Zs := rfl
    rw [e0] at b0; rw [e1] at b1; rw [e3] at b3; rw [e4] at b4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- the sphere in the hyperplane `R = R*`
  set Sp := sphere D.e r ∩ {z : State | z 2 = D.Rs} with hSp
  have hSpc : IsCompact Sp :=
    (isCompact_sphere D.e r).inter_right (isClosed_eq (continuous_apply 2) continuous_const)
  have hSpd : ∀ z ∈ Sp, dist z D.e ≤ r := fun z hz => le_of_eq hz.1
  have hLpos : ∀ z ∈ Sp, 0 < D.L z := by
    intro z hz
    obtain ⟨p0, p1, p3, p4⟩ := near z (hSpd z hz)
    rcases (D.L_nonneg p0 p1 p3 p4).lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨z0, z1, z3, z4⟩ := D.L_zero p0 p1 p3 p4 h.symm
      have z2 : z 2 = D.Rs := hz.2
      have hze : z = D.e := by
        funext k
        fin_cases k
        · exact z0
        · exact z1
        · exact z2
        · exact z3
        · exact z4
      have hzr : dist z D.e = r := hz.1
      rw [hze, dist_self] at hzr
      linarith
  obtain ⟨κ0, hκ00, hκ0le⟩ := Ctx.exists_pos_lower hSpc
    (fun z hz => by
      obtain ⟨p0, p1, p3, p4⟩ := near z (hSpd z hz)
      exact (D.continuousAt_L p0 p1 p3 p4).continuousWithinAt) hLpos
  have he4 : 0 < D.e 0 ∧ 0 < D.e 1 ∧ 0 < D.e 3 ∧ 0 < D.e 4 := ⟨hS, hI, hX, hZ⟩
  obtain ⟨d1, hd1, hLd⟩ := Metric.continuousAt_iff.1
    (D.continuousAt_L he4.1 he4.2.1 he4.2.2.1 he4.2.2.2) (κ0 / 2) (by linarith)
  set d := min (min r d1) (min (κ0 / (2 * (D.κ + 1))) (ε / 2)) with hd
  have hd0 : 0 < d := lt_min (lt_min hr0 hd1) (lt_min (by positivity) (by linarith))
  refine ⟨d, hd0, fun x hx h0 hdx t ht => ?_⟩
  have hdr : dist (x 0) D.e < r := lt_of_lt_of_le hdx (le_trans (min_le_left _ _) (min_le_left _ _))
  have hdd1 : dist (x 0) D.e < d1 :=
    lt_of_lt_of_le hdx (le_trans (min_le_left _ _) (min_le_right _ _))
  have hdκ : dist (x 0) D.e < κ0 / (2 * (D.κ + 1)) :=
    lt_of_lt_of_le hdx (le_trans (min_le_right _ _) (min_le_left _ _))
  have hdε : dist (x 0) D.e < ε / 2 :=
    lt_of_lt_of_le hdx (le_trans (min_le_right _ _) (min_le_right _ _))
  have hp := near (x 0) hdr.le
  set y : ℝ → State := fun s => D.proj (x s) with hy
  have hyc : ContinuousOn y (Ici 0) := D.continuous_proj.comp_continuousOn (sol_cont hx)
  have hR0 : |x 0 2 - D.Rs| ≤ dist (x 0) D.e := by
    have := dist_le_pi_dist (x 0) D.e 2; rwa [Real.dist_eq] at this
  have hφ0 : D.φ x 0 < κ0 := by
    have hL0 : D.L (x 0) < κ0 / 2 := by
      have := hLd hdd1
      rw [D.L_e, Real.dist_eq, sub_zero] at this
      exact lt_of_le_of_lt (le_abs_self _) this
    have hκR : D.κ * x 0 2 ≤ D.κ * dist (x 0) D.e := by
      have e : D.κ * x 0 2 = D.κ * (x 0 2 - D.Rs) := by rw [mul_sub, D.κRs, sub_zero]
      rw [e]
      exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hR0) hκ0
    have h2 : D.κ * dist (x 0) D.e ≤ D.κ * (κ0 / (2 * (D.κ + 1))) :=
      mul_le_mul_of_nonneg_left hdκ.le hκ0
    have h3 : D.κ * (κ0 / (2 * (D.κ + 1))) < κ0 / 2 := by
      rw [show D.κ * (κ0 / (2 * (D.κ + 1))) = κ0 / 2 * (D.κ / (D.κ + 1)) by field_simp]
      have : D.κ / (D.κ + 1) < 1 := by
        rw [div_lt_one (by linarith only [hκ0])]; linarith only
      exact mul_lt_of_lt_one_right (by linarith only [hκ00]) this
    unfold φ; linarith
  have hyr := stable_of_rslope y (D.φ x) D.e r κ0 hyc
    (fun s hs _ => φ_cont hx h0 hp s hs)
    (lt_of_le_of_lt (D.dist_proj_e_le (x 0)) hdr) hφ0
    (fun s hs _ => rslope_φ0 hx h0 hp hs)
    (fun s hs hds => by
      have hmem : y s ∈ Sp := ⟨hds, D.proj2 (x s)⟩
      have := hκ0le (y s) hmem
      rw [hy, D.L_proj] at this
      exact le_trans this (L_le_φ hx h0 hs))
  have ht0 : (0:ℝ) ≤ t := ht
  have hyt := hyr t ht0
  -- the `R`-coordinate
  have hRt : |x t 2 - D.Rs| < ε := by
    rcases D.hdeg with h1 | h2
    · rw [D.Rs_zero h1, sub_zero]
      have hRe := R_eq hx h1 ht0
      have hRnn := nn D.hP hx h0 2 ht0
      have hE : Real.exp (-(D.P.r2 + D.P.muh) * t) ≤ 1 :=
        Real.exp_le_one_iff.2 (by
          have := mul_nonneg (add_nonneg D.r2_nonneg hmh.le) ht0
          linarith)
      have hR0' : |x 0 2| ≤ dist (x 0) D.e := by
        have := hR0; rwa [D.Rs_zero h1, sub_zero] at this
      have hR00 : x 0 2 < ε / 2 := by linarith [le_abs_self (x 0 2)]
      rw [abs_of_nonneg hRnn, hRe]
      calc x 0 2 * Real.exp (-(D.P.r2 + D.P.muh) * t) ≤ x 0 2 * 1 :=
            mul_le_mul_of_nonneg_left hE (h0 2)
        _ < ε := by linarith
    · have hrel := D.Rs_rel h2
      have hIb : ∀ s, 0 ≤ s → |x s 1 - D.Is| < r := fun s hs => by
        have := dist_le_pi_dist (y s) D.e 1
        rw [Real.dist_eq] at this
        exact lt_of_le_of_lt this (hyr s hs)
      have hcont : ContinuousOn (fun s => x s 2 - D.Rs) (Ici 0) :=
        (sol_cont_k hx 2).sub continuousOn_const
      have u := comparison (f := fun s => x s 2 - D.Rs) (f' := fun s => field D.P (x s) 2)
        (a := 0) (A := D.P.r1 * r) hmh hcont (fun s hs => (sol_deriv hx 2 hs).sub_const D.Rs)
        (fun s hs => by
          rw [field2, h2, zero_add]
          have := (abs_lt.1 (hIb s hs)).2
          linarith only [mul_le_mul_of_nonneg_left (show x s 1 - D.Is ≤ r from this.le) hr1, hrel]) t ht0
      have l := comparison (f := fun s => -(x s 2 - D.Rs)) (f' := fun s => -field D.P (x s) 2)
        (a := 0) (A := D.P.r1 * r) hmh hcont.neg (fun s hs => ((sol_deriv hx 2 hs).sub_const D.Rs).neg)
        (fun s hs => by
          rw [field2, h2, zero_add]
          have := (abs_lt.1 (hIb s hs)).1
          linarith only [mul_le_mul_of_nonneg_left (show -r ≤ x s 1 - D.Is from this.le) hr1, hrel]) t ht0
      have hE0 : 0 ≤ Real.exp (-D.P.muh * (t - 0)) := (Real.exp_pos _).le
      have hE1 : Real.exp (-D.P.muh * (t - 0)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have := mul_nonneg hmh.le ht0
        linarith)
      have hA : 0 ≤ D.P.r1 * r := mul_nonneg hr1 hr0.le
      have u2 := aux_bound (f0 := x 0 2 - D.Rs) hA hmh hE0 hE1
      have l2 := aux_bound (f0 := -(x 0 2 - D.Rs)) hA hmh hE0 hE1
      -- u, l: bounds for R - R* and its negative
      rw [abs_neg] at l2
      rw [abs_lt]
      constructor <;> linarith only [u, u2, l, l2, hR0, hdε, hrR]
  rw [dist_pi_lt_iff hε]
  intro k
  have hyk : ∀ k, dist (y t k) (D.e k) < r := fun k => lt_of_le_of_lt (dist_le_pi_dist _ _ k) hyt
  fin_cases k
  · have := hyk 0; simp only [hy, proj0] at this; show dist (x t 0) (D.e 0) < ε; linarith
  · have := hyk 1; simp only [hy, proj1] at this; show dist (x t 1) (D.e 1) < ε; linarith
  · show dist (x t 2) (D.e 2) < ε; rw [Real.dist_eq]; exact hRt
  · have := hyk 3; simp only [hy, proj3] at this; show dist (x t 3) (D.e 3) < ε; linarith
  · have := hyk 4; simp only [hy, proj4] at this; show dist (x t 4) (D.e 4) < ε; linarith

end DCtx

end RossMacdonaldMain

end

/-! ═══════════════ part `T2` ═══════════════ -/

section

/-!
# Part `T2`: the statement T2 of the statement file

* unique equilibrium: `existsUnique_endemic'` (file `T2main`);
* `r1 > 0` and `r2 > 0`: `stable_main`, `attract_main` (via T1, file `T2main`);
* `r1 = 0` or `r2 = 0`: `DCtx.stable`, `DCtx.attract` (files `Deg1`–`Deg4`), the latter after the time shift
  by `1`, which makes `S, I, X, Z` positive (file `Sol2`).
-/

open Set Filter Topology

namespace RossMacdonaldMain

theorem statement_T2 : ∀ P : Params, P.LegalNonneg → 1 < R0 P →
    (∃! e : State, EndemicEq' P e) ∧ ∀ e : State, EndemicEq' P e →
      (∀ eps : ℝ, 0 < eps → ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ → State, IsSolution P x → InOrthant (x 0) →
        dist (x 0) e < d → ∀ t ∈ Set.Ici (0 : ℝ), dist (x t) e < eps) ∧
      (∀ x : ℝ → State, IsSolution P x → InOrthant (x 0) → 0 < x 0 1 + x 0 4 →
        Filter.Tendsto x Filter.atTop (nhds e)) := by
  intro P hP hR
  refine ⟨existsUnique_endemic' hP hR, fun e he => ?_⟩
  by_cases h : 0 < P.r1 ∧ 0 < P.r2
  · exact ⟨stable_main hP hR h.1 h.2 he, fun x hx h0 hIZ => attract_main hP hR h.1 h.2 he x hx h0 hIZ⟩
  · have hdeg : P.r1 = 0 ∨ P.r2 = 0 := by
      have h1 : 0 ≤ P.r1 := hP.2.2.2.2.2.2.2.1
      have h2 : 0 ≤ P.r2 := hP.2.2.2.2.2.2.2.2
      by_contra hc
      push Not at hc
      exact h ⟨lt_of_le_of_ne h1 (Ne.symm hc.1), lt_of_le_of_ne h2 (Ne.symm hc.2)⟩
    let D : DCtx := ⟨P, hP.pos, hR, hdeg⟩
    have heD : e = D.e := eq_estar hP.pos he.1 he.2.2
    rw [heD]
    refine ⟨D.stable, fun x hx h0 hIZ => ?_⟩
    set y : ℝ → State := fun s => x (s + 1) with hy
    have h01 : (0:ℝ) < 0 + 1 := by norm_num
    have hys : IsSolution D.P y := hx.shift zero_le_one
    have hy0 : InOrthant (y 0) := nonneg hx hP.pos h0 (0 + 1) h01.le
    have hIZ' := pos_IZ hP.pos hx h0 hIZ h01
    have hyp : 0 < y 0 0 ∧ 0 < y 0 1 ∧ 0 < y 0 3 ∧ 0 < y 0 4 :=
      ⟨pos_S hP.pos hx h0 h01, hIZ'.1, pos_X hP.pos hx h0 h01, hIZ'.2⟩
    have hlim := DCtx.attract hys hy0 hyp
    have h2 : Tendsto (fun t : ℝ => t - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ (-1) tendsto_id
    refine (hlim.comp h2).congr fun t => ?_
    simp only [Function.comp, hy, sub_add_cancel]

end RossMacdonaldMain

end

/-! ═══════════════ part `T3a` ═══════════════ -/

section

/-!
# Part `T3a`: local solutions through the cut-off field (proof plan §10)

* `clampS M z`: each coordinate projected to `[0, M]` (1-Lipschitz, the identity on the box);
* `field_lip`: `field P` is Lipschitz on the box (`C¹` on a compact convex set);
* `gcut M = field P ∘ clampS M`: bounded and globally Lipschitz;
* `local_sol`: for `T ≥ 0` and a nonnegative start `x0`, Picard–Lindelöf gives a solution of
  `y' = gcut(y)` on `[0, T]`; it stays nonnegative (`min(y_k,0)²` decreases: the cut field points inward)
  and below the totals (`max(h - H, 0)²` decreases), so it never leaves the box `[0, M0]⁵` and solves
  `y' = field P y` there.
-/

open Set Filter Topology Metric
open scoped NNReal

namespace RossMacdonaldMain

noncomputable def clampS (M : ℝ) (z : State) : State := fun k => max 0 (min (z k) M)

lemma clamp_mem {M : ℝ} (hM : 0 ≤ M) (z : State) : clampS M z ∈ Icc (0 : State) (fun _ => M) :=
  ⟨fun _ => le_max_left _ _, fun _ => max_le hM (min_le_right _ _)⟩

lemma clamp_of_mem {M : ℝ} {z : State} (hz : z ∈ Icc (0 : State) (fun _ => M)) : clampS M z = z := by
  funext k
  simp only [clampS]
  rw [min_eq_left (show z k ≤ M from hz.2 k), max_eq_right (show (0:ℝ) ≤ z k from hz.1 k)]

lemma dist_clamp_le (M : ℝ) (z w : State) : dist (clampS M z) (clampS M w) ≤ dist z w := by
  rw [dist_pi_le_iff dist_nonneg]
  intro k
  simp only [clampS, Real.dist_eq]
  rw [max_comm 0 (min (z k) M), max_comm 0 (min (w k) M)]
  refine le_trans (abs_max_sub_max_le_abs _ _ _) ?_
  refine le_trans (abs_min_sub_min_le_max _ _ _ _) ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  have := dist_le_pi_dist z w k
  rwa [Real.dist_eq] at this

lemma clamp_neg {M : ℝ} {z : State} {k : Fin 5} (hk : z k < 0) : clampS M z k = 0 := by
  simp only [clampS]
  exact max_eq_left (le_trans (min_le_left _ _) hk.le)

lemma clamp_of_nonneg {M : ℝ} (hM : 0 ≤ M) {z : State} {k : Fin 5} (hk : 0 ≤ z k) :
    clampS M z k = min (z k) M := by
  simp only [clampS]
  rcases le_total (z k) M with h | h
  · rw [min_eq_left h]; exact max_eq_right hk
  · rw [min_eq_right h]
    exact max_eq_right hM

lemma contDiff_field (P : Params) : ContDiff ℝ 1 (field P) := by
  rw [contDiff_pi]
  intro k
  have a : ∀ i : Fin 5, ContDiff ℝ 1 (fun z : State => z i) := fun i => contDiff_pi.1 contDiff_id i
  fin_cases k
  · show ContDiff ℝ 1 (fun z => field P z 0)
    simp only [field0]
    exact ((contDiff_const.sub ((contDiff_const.mul (a 4)).mul (a 0))).sub
      (contDiff_const.mul (a 0))).add (contDiff_const.mul (a 2))
  · show ContDiff ℝ 1 (fun z => field P z 1)
    simp only [field1]
    exact ((contDiff_const.mul (a 4)).mul (a 0)).sub (contDiff_const.mul (a 1))
  · show ContDiff ℝ 1 (fun z => field P z 2)
    simp only [field2]
    exact (contDiff_const.mul (a 1)).sub (contDiff_const.mul (a 2))
  · show ContDiff ℝ 1 (fun z => field P z 3)
    simp only [field3]
    exact (contDiff_const.sub ((contDiff_const.mul (a 3)).mul (a 1))).sub (contDiff_const.mul (a 3))
  · show ContDiff ℝ 1 (fun z => field P z 4)
    simp only [field4]
    exact ((contDiff_const.mul (a 3)).mul (a 1)).sub (contDiff_const.mul (a 4))

lemma field_lip (P : Params) (M : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (field P) (Icc (0 : State) (fun _ => M)) :=
  (contDiff_field P).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc

noncomputable def gcut (P : Params) (M : ℝ) (z : State) : State := field P (clampS M z)

lemma gcut_lip (P : Params) {M : ℝ} (hM : 0 ≤ M) : ∃ K : ℝ≥0, LipschitzWith K (gcut P M) := by
  obtain ⟨K, hK⟩ := field_lip P M
  refine ⟨K, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  have := hK.dist_le_mul _ (clamp_mem hM z) _ (clamp_mem hM w)
  exact le_trans this (mul_le_mul_of_nonneg_left (dist_clamp_le M z w) K.2)

lemma gcut_bound (P : Params) {M : ℝ} (hM : 0 ≤ M) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖gcut P M z‖ ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : State)) (b := fun _ => M)).exists_bound_of_continuousOn
    (Ctx.continuous_field P).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun z => le_trans (hC _ (clamp_mem hM z)) (le_max_left _ _)⟩

/-- The cut field points inward at the faces `z_k = 0`. -/
lemma gcut_sign (P : Params) (hP : P.Pos) {M : ℝ} (z : State) (k : Fin 5) (hk : z k < 0) :
    0 ≤ gcut P M z k := by
  obtain ⟨hLh, hLv, hbh, hbv, hmh, hmv, hd, hr1, hr2⟩ := hP
  have c0 : ∀ j, 0 ≤ clampS M z j := fun j => le_max_left _ _
  have ck := clamp_neg (M := M) hk
  unfold gcut
  fin_cases k
  · show 0 ≤ field P (clampS M z) 0
    have ck0 : clampS M z 0 = 0 := ck
    rw [field0, ck0]
    have := mul_nonneg hr2 (c0 2); nlinarith
  · show 0 ≤ field P (clampS M z) 1
    have ck0 : clampS M z 1 = 0 := ck
    rw [field1, ck0]
    have := mul_nonneg (mul_nonneg hbv.le (c0 4)) (c0 0); nlinarith
  · show 0 ≤ field P (clampS M z) 2
    have ck0 : clampS M z 2 = 0 := ck
    rw [field2, ck0]
    have := mul_nonneg hr1 (c0 1); nlinarith
  · show 0 ≤ field P (clampS M z) 3
    have ck0 : clampS M z 3 = 0 := ck
    rw [field3, ck0]
    nlinarith
  · show 0 ≤ field P (clampS M z) 4
    have ck0 : clampS M z 4 = 0 := ck
    rw [field4, ck0]
    have := mul_nonneg (mul_nonneg hbh.le (c0 3)) (c0 1); nlinarith

lemma min3_le {a b c M : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    min (a + b + c) M ≤ min a M + min b M + min c M := by
  rcases le_total a M with h1 | h1 <;> rcases le_total b M with h2 | h2 <;>
    rcases le_total c M with h3 | h3 <;>
    simp only [min_eq_left, min_eq_right, h1, h2, h3] <;>
    first
    | exact min_le_left _ _
    | (have := min_le_right (a + b + c) M; linarith)

lemma min2_le {a b M : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b) : min (a + b) M ≤ min a M + min b M := by
  rcases le_total a M with h1 | h1 <;> rcases le_total b M with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2] <;>
    first
    | exact min_le_left _ _
    | (have := min_le_right (a + b) M; linarith)

/-- Host total: the cut field does not increase `S + I + R` above `max(h0, Λh/μh)`. -/
lemma gcut_tot_h (P : Params) (hP : P.Pos) {M H : ℝ} (z : State) (hz : InOrthant z)
    (hH : P.Lamh / P.muh ≤ H) (hMH : P.Lamh / P.muh ≤ M) (hh : H < z 0 + z 1 + z 2) :
    gcut P M z 0 + gcut P M z 1 + gcut P M z 2 ≤ 0 := by
  obtain ⟨hLh, hLv, hbh, hbv, hmh, hmv, hd, hr1, hr2⟩ := hP
  unfold gcut
  rw [field0, field1, field2]
  have hM0 : 0 ≤ M := le_trans (div_nonneg hLh.le hmh.le) hMH
  rw [clamp_of_nonneg hM0 (hz 0), clamp_of_nonneg hM0 (hz 1), clamp_of_nonneg hM0 (hz 2)]
  have hs := min3_le hM0 (hz 0) (hz 1) (hz 2)
  have hm : P.Lamh / P.muh ≤ min (z 0 + z 1 + z 2) M := le_min (by linarith) hMH
  have h1 : 0 ≤ min (z 1) M := le_min (hz 1) (le_trans (div_nonneg hLh.le hmh.le) hMH)
  have hk : P.Lamh = P.muh * (P.Lamh / P.muh) := by field_simp
  have := mul_le_mul_of_nonneg_left (le_trans hm hs) hmh.le
  nlinarith [mul_nonneg hd h1]

/-- Mosquito total. -/
lemma gcut_tot_v (P : Params) (hP : P.Pos) {M V : ℝ} (z : State) (hz : InOrthant z)
    (hV : P.Lamv / P.muv ≤ V) (hMV : P.Lamv / P.muv ≤ M) (hv : V < z 3 + z 4) :
    gcut P M z 3 + gcut P M z 4 ≤ 0 := by
  obtain ⟨hLh, hLv, hbh, hbv, hmh, hmv, hd, hr1, hr2⟩ := hP
  unfold gcut
  rw [field3, field4]
  have hM0 : 0 ≤ M := le_trans (div_nonneg hLv.le hmv.le) hMV
  rw [clamp_of_nonneg hM0 (hz 3), clamp_of_nonneg hM0 (hz 4)]
  have hs := min2_le hM0 (hz 3) (hz 4)
  have hm : P.Lamv / P.muv ≤ min (z 3 + z 4) M := le_min (by linarith) hMV
  have hk : P.Lamv = P.muv * (P.Lamv / P.muv) := by field_simp
  have := mul_le_mul_of_nonneg_left (le_trans hm hs) hmv.le
  nlinarith

/-- `f(0) ≤ 0` and `f' ≤ 0` on `[0, T)` give `f ≤ 0` on `[0, T]`. -/
lemma nonpos_of_rderiv {f f' : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn f (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ici t) t) (hle : ∀ t ∈ Ico 0 T, f' t ≤ 0)
    (h0 : f 0 ≤ 0) : ∀ t ∈ Icc 0 T, f t ≤ 0 := fun t ht => by
  have := le_gronwallBound_of_liminf_deriv_right_le (f := f) (f' := f') (δ := 0) (K := 0) (ε := 0)
    (a := 0) (b := T) hc
    (fun s hs r hr => by
      have := (RMTools.eventually_slope_lt_of_hasDerivWithinAt (hd s hs) hr).frequently
      refine this.mono fun z hz => ?_
      rwa [slope_def_field, div_eq_inv_mul] at hz)
    h0 (fun s hs => by rw [zero_mul, add_zero]; exact hle s hs) t ht
  rwa [gronwallBound_ε0_δ0] at this

lemma hasDerivAt_possq (y : ℝ) : HasDerivAt (fun w : ℝ => (max w 0) ^ 2) (2 * max y 0) y := by
  have h := (hasDerivAt_negsq (-y)).comp y (hasDerivAt_neg y)
  have key : ∀ w : ℝ, max w 0 = -min (-w) 0 := fun w => by
    rcases le_total w 0 with hw | hw
    · rw [max_eq_right hw, min_eq_right (by linarith : (0:ℝ) ≤ -w)]; ring
    · rw [max_eq_left hw, min_eq_left (by linarith : -w ≤ 0)]; ring
  have e : (fun w : ℝ => (max w 0) ^ 2) = (fun w : ℝ => (min w 0) ^ 2) ∘ fun w : ℝ => -w := by
    funext w
    simp only [Function.comp]
    rw [key w]
    ring
  rw [e, key y]
  exact h.congr_deriv (by ring)

section cutsol

/-- Nonnegativity for the cut field. -/
lemma cut_nonneg {P : Params} {M T : ℝ} {α : ℝ → State}
    (hαk : ∀ k, ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => α s k) (gcut P M (α t) k) (Ici t) t)
    (hαck : ∀ k, ContinuousOn (fun s => α s k) (Icc 0 T)) (hP : P.Pos) (h0 : InOrthant (α 0)) :
    ∀ t ∈ Icc 0 T, InOrthant (α t) := by
  set n : ℝ → ℝ := fun s => ∑ k : Fin 5, (min (α s k) 0) ^ 2 with hn
  have hnd : ∀ t ∈ Ico 0 T, HasDerivWithinAt n (∑ k : Fin 5, 2 * min (α t k) 0 * gcut P M (α t) k)
      (Ici t) t := by
    intro t ht
    have := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun k _ =>
      (hasDerivAt_negsq (α t k)).comp_hasDerivWithinAt t (hαk k t ht))
    exact this
  have hnc : ContinuousOn n (Icc 0 T) := by
    have : ∀ k : Fin 5, ContinuousOn (fun s => (min (α s k) 0) ^ 2) (Icc 0 T) := fun k =>
      ((continuous_id.min continuous_const).pow 2).comp_continuousOn (hαck k)
    exact continuousOn_finsetSum _ (fun k _ => this k)
  have hle := nonpos_of_rderiv hnc hnd
    (fun t ht => by
      apply Finset.sum_nonpos
      intro k _
      rcases le_or_gt 0 (α t k) with h | h
      · rw [min_eq_right h]; simp
      · rw [min_eq_left h.le]
        have := gcut_sign P hP (M := M) (α t) k h
        nlinarith)
    (by
      simp only [hn]
      apply Finset.sum_nonpos
      intro k _
      rw [min_eq_right (h0 k)]; norm_num)
  intro t ht k
  have hs : ∀ j ∈ Finset.univ, 0 ≤ (min (α t j) 0) ^ 2 := fun j _ => sq_nonneg _
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hs).1 (le_antisymm (hle t ht) (Finset.sum_nonneg hs))
    k (Finset.mem_univ k)
  have hm : min (α t k) 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hz
  by_contra hneg
  push Not at hneg
  rw [min_eq_left hneg.le] at hm
  linarith

/-- Host total for the cut field. -/
lemma cut_tot_h {P : Params} {M T : ℝ} {α : ℝ → State}
    (hαk : ∀ k, ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => α s k) (gcut P M (α t) k) (Ici t) t)
    (hαck : ∀ k, ContinuousOn (fun s => α s k) (Icc 0 T)) (hP : P.Pos) {H : ℝ} (hH : P.Lamh / P.muh ≤ H)
    (hMH : P.Lamh / P.muh ≤ M)
    (hnn : ∀ t ∈ Icc 0 T, InOrthant (α t)) (h0 : α 0 0 + α 0 1 + α 0 2 ≤ H) :
    ∀ t ∈ Icc 0 T, α t 0 + α t 1 + α t 2 ≤ H := by
  set q : ℝ → ℝ := fun s => (max (α s 0 + α s 1 + α s 2 - H) 0) ^ 2 with hq
  have hqd : ∀ t ∈ Ico 0 T, HasDerivWithinAt q
      (2 * max (α t 0 + α t 1 + α t 2 - H) 0 * (gcut P M (α t) 0 + gcut P M (α t) 1 + gcut P M (α t) 2))
      (Ici t) t := by
    intro t ht
    have hs : HasDerivWithinAt (fun s => α s 0 + α s 1 + α s 2 - H)
        (gcut P M (α t) 0 + gcut P M (α t) 1 + gcut P M (α t) 2) (Ici t) t :=
      (((hαk 0 t ht).fun_add (hαk 1 t ht)).fun_add (hαk 2 t ht)).sub_const H
    exact (hasDerivAt_possq (α t 0 + α t 1 + α t 2 - H)).comp_hasDerivWithinAt t hs
  have hqc : ContinuousOn q (Icc 0 T) :=
    ((continuous_id.max continuous_const).pow 2).comp_continuousOn
      ((((hαck 0).add (hαck 1)).add (hαck 2)).sub continuousOn_const)
  have hle := nonpos_of_rderiv hqc hqd
    (fun t ht => by
      rcases le_or_gt (α t 0 + α t 1 + α t 2 - H) 0 with h | h
      · rw [max_eq_right h]; simp
      · rw [max_eq_left h.le]
        have := gcut_tot_h P hP (α t) (hnn t ⟨ht.1, ht.2.le⟩) hH hMH (by linarith)
        nlinarith)
    (by
      simp only [hq]
      rw [max_eq_right (by linarith)]
      norm_num)
  intro t ht
  have := hle t ht
  simp only [hq] at this
  have h2 : max (α t 0 + α t 1 + α t 2 - H) 0 = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _))
  have := le_max_left (α t 0 + α t 1 + α t 2 - H) 0
  linarith

/-- Mosquito total for the cut field. -/
lemma cut_tot_v {P : Params} {M T : ℝ} {α : ℝ → State}
    (hαk : ∀ k, ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => α s k) (gcut P M (α t) k) (Ici t) t)
    (hαck : ∀ k, ContinuousOn (fun s => α s k) (Icc 0 T)) (hP : P.Pos) {V : ℝ} (hV : P.Lamv / P.muv ≤ V)
    (hMV : P.Lamv / P.muv ≤ M)
    (hnn : ∀ t ∈ Icc 0 T, InOrthant (α t)) (h0 : α 0 3 + α 0 4 ≤ V) :
    ∀ t ∈ Icc 0 T, α t 3 + α t 4 ≤ V := by
  set q : ℝ → ℝ := fun s => (max (α s 3 + α s 4 - V) 0) ^ 2 with hq
  have hqd : ∀ t ∈ Ico 0 T, HasDerivWithinAt q
      (2 * max (α t 3 + α t 4 - V) 0 * (gcut P M (α t) 3 + gcut P M (α t) 4)) (Ici t) t := by
    intro t ht
    have hs : HasDerivWithinAt (fun s => α s 3 + α s 4 - V)
        (gcut P M (α t) 3 + gcut P M (α t) 4) (Ici t) t :=
      ((hαk 3 t ht).fun_add (hαk 4 t ht)).sub_const V
    exact (hasDerivAt_possq (α t 3 + α t 4 - V)).comp_hasDerivWithinAt t hs
  have hqc : ContinuousOn q (Icc 0 T) :=
    ((continuous_id.max continuous_const).pow 2).comp_continuousOn
      (((hαck 3).add (hαck 4)).sub continuousOn_const)
  have hle := nonpos_of_rderiv hqc hqd
    (fun t ht => by
      rcases le_or_gt (α t 3 + α t 4 - V) 0 with h | h
      · rw [max_eq_right h]; simp
      · rw [max_eq_left h.le]
        have := gcut_tot_v P hP (α t) (hnn t ⟨ht.1, ht.2.le⟩) hV hMV (by linarith)
        nlinarith)
    (by
      simp only [hq]
      rw [max_eq_right (by linarith)]
      norm_num)
  intro t ht
  have := hle t ht
  simp only [hq] at this
  have h2 : max (α t 3 + α t 4 - V) 0 = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _))
  have := le_max_left (α t 3 + α t 4 - V) 0
  linarith

end cutsol

/-- The box bound of a start `x0`. -/
noncomputable def M0 (P : Params) (x0 : State) : ℝ :=
  (x0 0 + x0 1 + x0 2 + P.Lamh / P.muh) + (x0 3 + x0 4 + P.Lamv / P.muv)

/-- **Local solution in the box.** -/
theorem local_sol (P : Params) (hP : P.Pos) (x0 : State) (h0 : InOrthant x0) {T : ℝ} (hT : 0 ≤ T) :
    ∃ α : ℝ → State, α 0 = x0 ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt α (field P (α t)) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, α t ∈ Icc (0 : State) (fun _ => M0 P x0) := by
  have hP' := hP
  obtain ⟨hLh, hLv, hbh, hbv, hmh, hmv, hd, hr1, hr2⟩ := hP
  set M := M0 P x0 with hMdef
  have hLhm : 0 ≤ P.Lamh / P.muh := div_nonneg hLh.le hmh.le
  have hLvm : 0 ≤ P.Lamv / P.muv := div_nonneg hLv.le hmv.le
  have x00 := h0 0; have x01 := h0 1; have x02 := h0 2; have x03 := h0 3; have x04 := h0 4
  have hM : 0 ≤ M := by rw [hMdef]; unfold M0; positivity
  obtain ⟨K, hK⟩ := gcut_lip P hM
  obtain ⟨B, hB, hBd⟩ := gcut_bound P hM
  have hPL : IsPicardLindelof (fun _ => gcut P M) (tmin := 0) (tmax := T) ⟨0, ⟨le_rfl, hT⟩⟩ x0
      ⟨B * T, mul_nonneg hB hT⟩ 0 ⟨B, hB⟩ K :=
    IsPicardLindelof.of_time_independent (fun z _ => hBd z) (hK.lipschitzOnWith)
      (by
        show B * max (T - 0) (0 - 0) ≤ B * T - 0
        rw [sub_zero, sub_self, max_eq_left hT, sub_zero])
  obtain ⟨α, hα0, hα⟩ := IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ hPL
  have hα0' : α 0 = x0 := hα0
  have hαd : ∀ t ∈ Icc 0 T, HasDerivWithinAt α (gcut P M (α t)) (Icc 0 T) t := hα
  have hαc : ContinuousOn α (Icc 0 T) := fun t ht => (hαd t ht).continuousWithinAt
  have hαr : ∀ t ∈ Ico 0 T, HasDerivWithinAt α (gcut P M (α t)) (Ici t) t := fun t ht =>
    (hαd t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  have hαk : ∀ k, ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => α s k) (gcut P M (α t) k) (Ici t) t :=
    fun k t ht => hasDerivWithinAt_pi.1 (hαr t ht) k
  have hαck : ∀ k, ContinuousOn (fun s => α s k) (Icc 0 T) := fun k =>
    (continuous_apply k).comp_continuousOn hαc
  have hα00 : InOrthant (α 0) := by rw [hα0']; exact h0
  have hnn := cut_nonneg hαk hαck hP' hα00
  have hHM : x0 0 + x0 1 + x0 2 + P.Lamh / P.muh ≤ M := by rw [hMdef]; unfold M0; linarith
  have hVM : x0 3 + x0 4 + P.Lamv / P.muv ≤ M := by rw [hMdef]; unfold M0; linarith
  have hh := cut_tot_h hαk hαck hP' (H := x0 0 + x0 1 + x0 2 + P.Lamh / P.muh) (by linarith)
    (by linarith) hnn (by rw [hα0']; linarith)
  have hv := cut_tot_v hαk hαck hP' (V := x0 3 + x0 4 + P.Lamv / P.muv) (by linarith)
    (by linarith) hnn (by rw [hα0']; linarith)
  have hbox : ∀ t ∈ Icc 0 T, α t ∈ Icc (0 : State) (fun _ => M) := by
    intro t ht
    have hn := hnn t ht
    have h1 := hh t ht
    have h2 := hv t ht
    refine ⟨fun k => hn k, fun k => ?_⟩
    have n0 := hn 0; have n1 := hn 1; have n2 := hn 2; have n3 := hn 3; have n4 := hn 4
    fin_cases k
    · show α t 0 ≤ M; linarith
    · show α t 1 ≤ M; linarith
    · show α t 2 ≤ M; linarith
    · show α t 3 ≤ M; linarith
    · show α t 4 ≤ M; linarith
  refine ⟨α, hα0', fun t ht => ?_, hbox⟩
  have := hαd t ht
  unfold gcut at this
  rwa [clamp_of_mem (hbox t ht)] at this

end RossMacdonaldMain

end

/-! ═══════════════ part `T3` ═══════════════ -/

section

/-!
# Part `T3`: the statement T3 of the statement file

* `uniq_box`: two right-solutions of `field P` that stay in a box `[0, M]⁵` and start together agree
  (`field P` is Lipschitz on the box; `ODE_solution_unique_of_mem_Icc_right`);
* global solution: local solutions `α n` on `[0, n]` (file `T3a`) agree on common intervals, and
  `x t = α (⌈t⌉₊ + 1) t` is a solution on `[0, ∞)`;
* uniqueness among ALL solutions with the same start: any solution with a nonnegative start stays in the
  box (`nonneg`, `tot_h`, `tot_v`), so `uniq_box` applies.
-/

open Set Filter Topology Metric

namespace RossMacdonaldMain

lemma uniq_box (P : Params) {M T : ℝ} {u w : ℝ → State} (hu : ContinuousOn u (Icc 0 T))
    (hu' : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (field P (u t)) (Ici t) t)
    (hub : ∀ t ∈ Ico 0 T, u t ∈ Icc (0 : State) (fun _ => M))
    (hw : ContinuousOn w (Icc 0 T))
    (hw' : ∀ t ∈ Ico 0 T, HasDerivWithinAt w (field P (w t)) (Ici t) t)
    (hwb : ∀ t ∈ Ico 0 T, w t ∈ Icc (0 : State) (fun _ => M)) (h0 : u 0 = w 0) :
    EqOn u w (Icc 0 T) := by
  obtain ⟨K, hK⟩ := field_lip P M
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => field P)
    (s := fun _ => Icc (0 : State) (fun _ => M)) (K := K) (fun _ _ => hK) hu hu' hub hw hw' hwb h0

lemma of_Icc {P : Params} {T : ℝ} {α : ℝ → State}
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt α (field P (α t)) (Icc 0 T) t) :
    ContinuousOn α (Icc 0 T) ∧ ∀ t ∈ Ico 0 T, HasDerivWithinAt α (field P (α t)) (Ici t) t :=
  ⟨fun t ht => (hd t ht).continuousWithinAt, fun t ht =>
    (hd t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))⟩

/-- **T3** (statement of the statement file). -/
theorem statement_T3 : ∀ P : Params, P.LegalNonneg → ∀ x0 : State, InOrthant x0 →
    ∃ x : ℝ → State, IsSolution P x ∧ x 0 = x0 ∧ (∀ t ∈ Set.Ici (0 : ℝ), InOrthant (x t)) ∧
      ∀ y : ℝ → State, IsSolution P y → y 0 = x0 → Set.EqOn x y (Set.Ici 0) := by
  intro P hP x0 h0
  have hP' := hP.pos
  set M := M0 P x0 with hM
  choose α hα0 hαd hαb using fun n : ℕ => local_sol P hP' x0 h0 (T := (n : ℝ)) (Nat.cast_nonneg n)
  -- consistency
  have cons : ∀ n m : ℕ, n ≤ m → EqOn (α n) (α m) (Icc 0 (n : ℝ)) := by
    intro n m hnm
    have hnm' : (n : ℝ) ≤ m := Nat.cast_le.2 hnm
    obtain ⟨hcn, hdn⟩ := of_Icc (hαd n)
    obtain ⟨hcm, hdm⟩ := of_Icc (hαd m)
    refine uniq_box P (M := M) hcn hdn (fun t ht => hαb n t ⟨ht.1, ht.2.le⟩)
      (hcm.mono (Icc_subset_Icc_right hnm')) (fun t ht => hdm t ⟨ht.1, lt_of_lt_of_le ht.2 hnm'⟩)
      (fun t ht => hαb m t ⟨ht.1, le_trans ht.2.le hnm'⟩) ((hα0 n).trans (hα0 m).symm)
  have cons' : ∀ n m : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ (n : ℝ) → s ≤ (m : ℝ) → α n s = α m s := by
    intro n m s hs hn hm
    rcases le_total n m with h | h
    · exact cons n m h ⟨hs, hn⟩
    · exact (cons m n h ⟨hs, hm⟩).symm
  have hceil : ∀ s : ℝ, s < ((⌈s⌉₊ + 1 : ℕ) : ℝ) := fun s => by
    push_cast
    linarith [Nat.le_ceil s]
  set x : ℝ → State := fun t => α (⌈t⌉₊ + 1) t with hx
  -- `x` is a solution
  have hsol : IsSolution P x := by
    intro t ht
    have ht0 : (0:ℝ) ≤ t := ht
    set N : ℕ := ⌈t⌉₊ + 1 with hN
    have hNt : t < (N : ℝ) := hceil t
    have hd := hαd N t ⟨ht0, hNt.le⟩
    have hnhd : Ici (0:ℝ) ∩ Iio (N : ℝ) ∈ 𝓝[Ici 0] t :=
      inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hNt)
    have hd' := hd.mono_of_mem_nhdsWithin (mem_of_superset hnhd (fun s hs => ⟨hs.1, hs.2.le⟩))
    have heq : x =ᶠ[𝓝[Ici 0] t] α N := by
      filter_upwards [hnhd] with s hs
      exact cons' (⌈s⌉₊ + 1) N s hs.1 (hceil s).le hs.2.le
    exact hd'.congr_of_eventuallyEq heq rfl
  refine ⟨x, hsol, ?_, ?_, ?_⟩
  · show α (⌈(0:ℝ)⌉₊ + 1) 0 = x0
    rw [Nat.ceil_zero]
    exact hα0 _
  · intro t ht k
    exact (hαb (⌈t⌉₊ + 1) t ⟨ht, (hceil t).le⟩).1 k
  · intro y hy hy0 t ht
    have ht0 : (0:ℝ) ≤ t := ht
    set N : ℕ := ⌈t⌉₊ + 1 with hN
    have hNt : t < (N : ℝ) := hceil t
    have hy0' : InOrthant (y 0) := by rw [hy0]; exact h0
    have hyb : ∀ s, 0 ≤ s → y s ∈ Icc (0 : State) (fun _ => M) := by
      intro s hs
      have hn := nonneg hy hP' hy0' s hs
      have h1 := tot_h hP' hy hy0' hs
      have h2 := tot_v hP' hy hy0' hs
      have e1 : Mh P y = x0 0 + x0 1 + x0 2 + P.Lamh / P.muh := by unfold Mh; rw [hy0]
      have e2 : Mv P y = x0 3 + x0 4 + P.Lamv / P.muv := by unfold Mv; rw [hy0]
      rw [e1] at h1; rw [e2] at h2
      have hLhm : 0 ≤ P.Lamh / P.muh := div_nonneg hP'.1.le hP'.2.2.2.2.1.le
      have hLvm : 0 ≤ P.Lamv / P.muv := div_nonneg hP'.2.1.le hP'.2.2.2.2.2.1.le
      have x00 := h0 0; have x01 := h0 1; have x02 := h0 2; have x03 := h0 3; have x04 := h0 4
      refine ⟨fun k => hn k, fun k => ?_⟩
      have n0 := hn 0; have n1 := hn 1; have n2 := hn 2; have n3 := hn 3; have n4 := hn 4
      have hMv : M = (x0 0 + x0 1 + x0 2 + P.Lamh / P.muh) + (x0 3 + x0 4 + P.Lamv / P.muv) := rfl
      fin_cases k
      · show y s 0 ≤ M; linarith
      · show y s 1 ≤ M; linarith
      · show y s 2 ≤ M; linarith
      · show y s 3 ≤ M; linarith
      · show y s 4 ≤ M; linarith
    obtain ⟨hcN, hdN⟩ := of_Icc (hαd N)
    have huniq := uniq_box P (M := M) hcN hdN (fun s hs => hαb N s ⟨hs.1, hs.2.le⟩)
      ((sol_cont hy).mono (fun s hs => hs.1))
      (fun s hs => (hy s hs.1).mono (Ici_subset_Ici.2 hs.1))
      (fun s hs => hyb s hs.1) ((hα0 N).trans hy0.symm)
    exact huniq ⟨ht0, hNt.le⟩

end RossMacdonaldMain

end

/-! ═══════════════ part `Control` ═══════════════ -/

section

/-!
# Part `Control`: the hypotheses can be satisfied

`Pex`: `Λh = Λv = 1`, `βh = βv = 2`, `μh = μv = 1`, `δ = 0`, `r1 = r2 = 1`; `R0 = √2 > 1`.
With T3 a forward solution exists (from an interior start), so the hypotheses of T1 and T2 are not empty.
-/

namespace RossMacdonaldMain

/-- A control parameter set. -/
noncomputable def Pex : Params := ⟨1, 1, 2, 2, 1, 1, 0, 1, 1⟩

theorem control_legal : Pex.Legal := by
  unfold Params.Legal Pex; norm_num

theorem control_R0 : 1 < R0 Pex := by
  unfold R0 Pex
  simp only
  rw [show (2:ℝ) * 2 * 1 * 1 / (1 * 1 ^ 2 * (1 + 0 + 1)) = 2 by norm_num]
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-- T1 applies to `Pex`. -/
theorem control_T1 : (∃! e : State, EndemicEq Pex e) ∧
    ∀ e : State, EndemicEq Pex e → GloballyAsymptoticallyStable Pex e :=
  statement_T1 Pex control_legal control_R0

/-- Solutions as in T1 (and T2) exist: from the interior start `(1, 1, 1, 1, 1)`. -/
theorem control_forward : ∃ x : ℝ → State, ForwardSolution Pex x ∧ x 0 = fun _ => 1 := by
  have hP : Pex.LegalNonneg := control_legal.pos
  have h0 : InOrthant (fun _ : Fin 5 => (1:ℝ)) := fun _ => zero_le_one
  obtain ⟨x, hx, hx0, -, -⟩ := statement_T3 Pex hP (fun _ => 1) h0
  have hi : InInterior (x 0) := by rw [hx0]; intro _; exact one_pos
  have hx0' : InOrthant (x 0) := by rw [hx0]; exact h0
  exact ⟨x, ⟨hx, fun t ht => interior_all hP.pos hx hx0' hi t ht⟩, hx0⟩

end RossMacdonaldMain

end

/-! ═══════════════ bridge to the statement ═══════════════ -/

/-! This statement uses the state space `ℝ × ℝ × ℝ × ℝ × ℝ`, the bounded feasible region and solutions that are not
assumed to stay positive. It is proved from `RossMacdonaldMain.statement_T2` (stability and attraction from nonnegative
starts) and `RossMacdonaldMain.statement_T3` (existence). The left side of the disjunction is proved. -/

namespace RMBridge

open Set Filter Topology

/-- The nine numbers of the statement in our order (`betaH` before `betaV`). -/
def prm (p : Bio.ross_macdonald_waning_immunity_global_stability.Params) : RossMacdonaldMain.Params :=
  ⟨p.lamH, p.lamV, p.betaH, p.betaV, p.muH, p.muV, p.delta, p.r1, p.r2⟩

/-- A state of the statement (nested pairs) as a vector. -/
def toV (x : ℝ × ℝ × ℝ × ℝ × ℝ) : RossMacdonaldMain.State :=
  ![x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2]

/-- A vector as a state of the statement. -/
def ofV (y : RossMacdonaldMain.State) : ℝ × ℝ × ℝ × ℝ × ℝ := (y 0, y 1, y 2, y 3, y 4)

lemma ofV_toV (x : ℝ × ℝ × ℝ × ℝ × ℝ) : ofV (toV x) = x := rfl

lemma toV_ofV (y : RossMacdonaldMain.State) : toV (ofV y) = y := by
  funext i
  fin_cases i <;> rfl

/-- `toV` carries the vector field of the statement to ours. -/
lemma field_toV (p : Bio.ross_macdonald_waning_immunity_global_stability.Params) (x : ℝ × ℝ × ℝ × ℝ × ℝ) :
    RossMacdonaldMain.field (prm p) (toV x) =
      toV (Bio.ross_macdonald_waning_immunity_global_stability.field p x) := by
  funext i
  fin_cases i <;> rfl

/-- Both distances are the largest of the five coordinate distances. -/
lemma dist_toV (x y : ℝ × ℝ × ℝ × ℝ × ℝ) : dist (toV x) (toV y) = dist x y := by
  apply le_antisymm
  · rw [dist_pi_le_iff dist_nonneg]
    have h1 : dist x.1 y.1 ≤ dist x y := le_max_left _ _
    have h2 : dist x.2 y.2 ≤ dist x y := le_max_right _ _
    have h3 : dist x.2.1 y.2.1 ≤ dist x.2 y.2 := le_max_left _ _
    have h4 : dist x.2.2 y.2.2 ≤ dist x.2 y.2 := le_max_right _ _
    have h5 : dist x.2.2.1 y.2.2.1 ≤ dist x.2.2 y.2.2 := le_max_left _ _
    have h6 : dist x.2.2.2 y.2.2.2 ≤ dist x.2.2 y.2.2 := le_max_right _ _
    have h7 : dist x.2.2.2.1 y.2.2.2.1 ≤ dist x.2.2.2 y.2.2.2 := le_max_left _ _
    have h8 : dist x.2.2.2.2 y.2.2.2.2 ≤ dist x.2.2.2 y.2.2.2 := le_max_right _ _
    intro i
    fin_cases i
    · exact h1
    · exact h3.trans h2
    · exact h5.trans (h4.trans h2)
    · exact h7.trans (h6.trans (h4.trans h2))
    · exact h8.trans (h6.trans (h4.trans h2))
  · exact max_le (dist_le_pi_dist (toV x) (toV y) 0) (max_le (dist_le_pi_dist (toV x) (toV y) 1)
      (max_le (dist_le_pi_dist (toV x) (toV y) 2) (max_le (dist_le_pi_dist (toV x) (toV y) 3)
        (dist_le_pi_dist (toV x) (toV y) 4))))

lemma hasDeriv_fst {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E × F} {v : E × F} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt f v s t) :
    HasDerivWithinAt (fun τ => (f τ).1) v.1 s t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t h

lemma hasDeriv_snd {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E × F} {v : E × F} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt f v s t) :
    HasDerivWithinAt (fun τ => (f τ).2) v.2 s t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t h

/-- A solution of the statement is a solution of ours. -/
lemma sol_toV {p : Bio.ross_macdonald_waning_immunity_global_stability.Params} {x : ℝ → ℝ × ℝ × ℝ × ℝ × ℝ}
    (hx : Bio.ross_macdonald_waning_immunity_global_stability.IsForwardSolution p x) :
    RossMacdonaldMain.IsSolution (prm p) (fun t => toV (x t)) := by
  intro t ht
  have h := hx t ht
  show HasDerivWithinAt (fun t => toV (x t)) (RossMacdonaldMain.field (prm p) (toV (x t))) (Ici 0) t
  rw [field_toV, hasDerivWithinAt_pi]
  intro i
  fin_cases i
  · exact hasDeriv_fst h
  · exact hasDeriv_fst (hasDeriv_snd h)
  · exact hasDeriv_fst (hasDeriv_snd (hasDeriv_snd h))
  · exact hasDeriv_fst (hasDeriv_snd (hasDeriv_snd (hasDeriv_snd h)))
  · exact hasDeriv_snd (hasDeriv_snd (hasDeriv_snd (hasDeriv_snd h)))

/-- One of our solutions is a solution of the statement. -/
lemma sol_ofV {p : Bio.ross_macdonald_waning_immunity_global_stability.Params} {y : ℝ → RossMacdonaldMain.State}
    (hy : RossMacdonaldMain.IsSolution (prm p) y) :
    Bio.ross_macdonald_waning_immunity_global_stability.IsForwardSolution p (fun t => ofV (y t)) := by
  intro t ht
  have h : HasDerivWithinAt y (RossMacdonaldMain.field (prm p) (y t)) (Ici 0) t := hy t ht
  rw [← toV_ofV (y t), field_toV, hasDerivWithinAt_pi] at h
  exact (h 0).prodMk ((h 1).prodMk ((h 2).prodMk ((h 3).prodMk (h 4))))

/-- `R0` is the same number; the factors under the root stand in another order. -/
lemma R0_prm (p : Bio.ross_macdonald_waning_immunity_global_stability.Params) :
    RossMacdonaldMain.R0 (prm p) = Bio.ross_macdonald_waning_immunity_global_stability.R0 p := by
  unfold RossMacdonaldMain.R0 Bio.ross_macdonald_waning_immunity_global_stability.R0 prm
  simp only []
  rw [mul_comm p.betaH p.betaV]

lemma continuous_ofV : Continuous ofV := by
  unfold ofV
  fun_prop

/-- A start in the interior of the feasible region has infected hosts. -/
lemma pos_of_interior {p : Bio.ross_macdonald_waning_immunity_global_stability.Params} {x : ℝ × ℝ × ℝ × ℝ × ℝ}
    (hx : x ∈ interior (Bio.ross_macdonald_waning_immunity_global_stability.feasibleRegion p)) : 0 < x.2.1 := by
  have hsub : Bio.ross_macdonald_waning_immunity_global_stability.feasibleRegion p ⊆
      (fun x : ℝ × ℝ × ℝ × ℝ × ℝ => x.2.1) ⁻¹' Ici 0 := fun z hz => hz.2.1
  have hopen : IsOpenMap (fun x : ℝ × ℝ × ℝ × ℝ × ℝ => x.2.1) := isOpenMap_fst.comp isOpenMap_snd
  have h := hopen.interior_preimage_subset_preimage_interior (interior_mono hsub hx)
  rw [interior_Ici] at h
  exact h

lemma orth_of_interior {p : Bio.ross_macdonald_waning_immunity_global_stability.Params} {x : ℝ × ℝ × ℝ × ℝ × ℝ}
    (hx : x ∈ interior (Bio.ross_macdonald_waning_immunity_global_stability.feasibleRegion p)) :
    RossMacdonaldMain.InOrthant (toV x) := by
  obtain ⟨h0, h1, h2, h3, h4, -, -⟩ := interior_subset hx
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

lemma start_pos {p : Bio.ross_macdonald_waning_immunity_global_stability.Params} {x : ℝ × ℝ × ℝ × ℝ × ℝ}
    (hx : x ∈ interior (Bio.ross_macdonald_waning_immunity_global_stability.feasibleRegion p)) :
    0 < toV x 1 + toV x 4 :=
  add_pos_of_pos_of_nonneg (pos_of_interior hx) (orth_of_interior hx 4)

/-- Our equilibrium is a feasible endemic equilibrium of the statement. -/
lemma endemic_ofV {p : Bio.ross_macdonald_waning_immunity_global_stability.Params}
    (hp : Bio.ross_macdonald_waning_immunity_global_stability.Admissible p) {e : RossMacdonaldMain.State}
    (he : RossMacdonaldMain.EndemicEq' (prm p) e) :
    Bio.ross_macdonald_waning_immunity_global_stability.IsEndemicEquilibrium p (ofV e) := by
  obtain ⟨hlH, hlV, -, hbH, hmH, hmV, hd, -, -, -⟩ := hp
  obtain ⟨hf, ho, hI⟩ := he
  have e0 : p.lamH - p.betaV * e 4 * e 0 - p.muH * e 0 + p.r2 * e 2 = 0 := congrFun hf 0
  have e1 : p.betaV * e 4 * e 0 - (p.muH + p.delta + p.r1) * e 1 = 0 := congrFun hf 1
  have e2 : p.r1 * e 1 - (p.r2 + p.muH) * e 2 = 0 := congrFun hf 2
  have e3 : p.lamV - p.betaH * e 3 * e 1 - p.muV * e 3 = 0 := congrFun hf 3
  have e4 : p.betaH * e 3 * e 1 - p.muV * e 4 = 0 := congrFun hf 4
  have h3 : 0 < e 3 := by
    rcases (ho 3).lt_or_eq with h | h
    · exact h
    · rw [← h] at e3
      simp at e3
      exact absurd e3 hlV.ne'
  have h4 : 0 < e 4 := by
    have h : 0 < p.muV * e 4 := by
      have := mul_pos (mul_pos hbH h3) hI
      linarith
    exact pos_of_mul_pos_right h hmV.le
  have hfield : Bio.ross_macdonald_waning_immunity_global_stability.field p (ofV e) = 0 := by
    have h := field_toV p (ofV e)
    rw [toV_ofV, hf] at h
    rw [← ofV_toV (Bio.ross_macdonald_waning_immunity_global_stability.field p (ofV e)), ← h]
    rfl
  refine ⟨⟨ho 0, ho 1, ho 2, ho 3, ho 4, ?_, ?_⟩, hI, h4, hfield⟩
  · show e 0 + e 1 + e 2 ≤ p.lamH / p.muH
    rw [le_div_iff₀ hmH]
    nlinarith [mul_nonneg hd hI.le]
  · show e 3 + e 4 ≤ p.lamV / p.muV
    rw [le_div_iff₀ hmV]
    nlinarith

end RMBridge

theorem Bio.ross_macdonald_waning_immunity_global_stability.proof :
    type_of% @Bio.ross_macdonald_waning_immunity_global_stability.statement := by
  refine Or.inl (fun p hp => ?_)
  have hL : (RMBridge.prm p).LegalNonneg :=
    ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.1.le, hp.2.2.2.2.2.2.2.2.1.le⟩
  have hR : 1 < RossMacdonaldMain.R0 (RMBridge.prm p) := by
    rw [RMBridge.R0_prm]
    exact hp.2.2.2.2.2.2.2.2.2
  obtain ⟨⟨e, he, -⟩, hall⟩ := RossMacdonaldMain.statement_T2 (RMBridge.prm p) hL hR
  obtain ⟨hstab, hattr⟩ := hall e he
  refine ⟨RMBridge.ofV e, RMBridge.endemic_ofV hp he, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨d, hd, h⟩ := hstab ε hε
    refine ⟨d, hd, fun x hx h0 hdist t ht => ?_⟩
    have h1 := h (fun s => RMBridge.toV (x s)) (RMBridge.sol_toV hx) (RMBridge.orth_of_interior h0)
    rw [← RMBridge.toV_ofV e] at h1
    rw [← RMBridge.dist_toV]
    exact h1 (by rw [RMBridge.dist_toV]; exact hdist) t ht
  · intro x0 hx0
    obtain ⟨y, hy, hy0, -, -⟩ := RossMacdonaldMain.statement_T3 (RMBridge.prm p) hL (RMBridge.toV x0)
      (RMBridge.orth_of_interior hx0)
    refine ⟨fun t => RMBridge.ofV (y t), ?_, RMBridge.sol_ofV hy⟩
    show RMBridge.ofV (y 0) = x0
    rw [hy0, RMBridge.ofV_toV]
  · intro x hx h0
    have h1 := hattr (fun s => RMBridge.toV (x s)) (RMBridge.sol_toV hx) (RMBridge.orth_of_interior h0)
      (RMBridge.start_pos h0)
    exact (RMBridge.continuous_ofV.tendsto e).comp h1
