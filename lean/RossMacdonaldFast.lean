/-
# Ross–Macdonald SIRS–SI model with waning immunity: algebraic core of a global-stability
# theorem for fast mosquitoes

Informal context. Model (hosts S, I, R; mosquitoes X susceptible, Z infected):
  S' = Λh − β Z S − μ S + r2 R,   I' = β Z S − a I,   R' = r1 I − g R,
  X' = Λv − βh X I − μv X,        Z' = βh X I − μv Z,
with a = μ + δ + r1, g = μ + r2, N = Λh/μ, M = Λv/μv, b = βh/μv, K = β b M, D = K + a b,
Rq = K N / a (the square of R0), u = 1 + b I, ρ = Z/I, φ = ρ − bM/u, h = ρ − b² M I/u².
Paper: V. Bakeas, "Global stability of the endemic equilibrium of the Ross–Macdonald model with
waning immunity when mosquitoes are fast" (draft, 2026). Problem page:
https://lefttosolve.com/biology/p/ross-macdonald-waning-immunity-global-stability

What this file proves (only algebra and real inequalities, no ODE theory):
* `identity3`, `identity4`, `identity5`: identities (3), (4), (5') of the paper, as field identities
  (time derivatives are written out by the chain rule along the vector field);
* `bracket_hasDerivAt`: the derivative of I − I* − I* ln(I/I*) + (b/2)(I − I*)²;
* `Q_sos`, `Q_pos`: the quadratic form Q of −V' (case δ > 0) is a sum of squares plus Φ φ², hence
  positive definite when Φ > 0;
* `schur_eq`: the closed form of Φ;
* `uS2_le`: (1 + b I) S² ≤ N² ψ(bN) when S, I ≥ 0 and S + I ≤ N;
* `Phi_ge`: Φ ≥ u κ on the bounds of the trapping region;
* `kappa_pos_of_star`, `star_sq`: condition (★) gives c > 0 with κ(c) > 0;
* `main_pd`: (★) and the bounds of the trapping region (with e = 0) imply that Q is positive
  definite, for one fixed c > 0 (case δ > 0).
Not formalised: the ODE part (invariance, absorption, convergence, Lyapunov stability), the passage
from the bounds with e = 0 to e > 0 by continuity, the uniform constant η, and the case δ = 0.

Proof idea: completing squares in z, W, Y leaves the coefficient Φ of φ²; each term of Φ − u κ is
nonnegative on the trapping region; κ > 0 for c at the vertex of the quadratic κ(c) by (★).
-/
import Mathlib

namespace RossMacdonaldFast

/-! ## Identities (3), (4), (5') -/

/-- Identity (3): `q = I'/I = β S Z/I − a` in the deviation variables
`W = S + I + R − (S*+I*+R*)`, `Y = R − R*`, `z = I − I*`, using only `K S* = a (1 + b I*)`. -/
theorem identity3 (β b M a S I R Ss Is Rs Z : ℝ) (hI : I ≠ 0) (hu : 1 + b * I ≠ 0)
    (hSs : β * b * M * Ss = a * (1 + b * Is)) :
    β * S * (Z / I) - a =
      β * S * (Z / I - b * M / (1 + b * I)) +
        (β * b * M * ((S + I + R - (Ss + Is + Rs)) - (R - Rs)) - (β * b * M + a * b) * (I - Is))
          / (1 + b * I) := by
  have hu' : 1 + I * b ≠ 0 := by rwa [mul_comm I b]
  have key : β * S * (Z / I) - a -
      (β * S * (Z / I - b * M / (1 + b * I)) +
        (β * b * M * ((S + I + R - (Ss + Is + Rs)) - (R - Rs)) - (β * b * M + a * b) * (I - Is))
          / (1 + b * I)) = (β * b * M * Ss - a * (1 + b * Is)) / (1 + b * I) := by
    field_simp
    ring
  rw [hSs, sub_self, zero_div] at key
  linarith

/-- Identity (4): with `φ = Z/I − bM/(1 + bI)` and `φ' = Z'/I − Z I'/I² + b² M I'/(1 + bI)²`
(chain rule), `φ' = −μv u φ − h q + βh τ`, where `τ = X + Z − M` and `βh = b μv`. -/
theorem identity4 (β βh μv a b M S I X Z : ℝ) (hI : I ≠ 0) (hu : 1 + b * I ≠ 0)
    (hb : βh = b * μv) :
    (βh * X * I - μv * Z) / I - Z * (β * Z * S - a * I) / I ^ 2
        + b ^ 2 * M * (β * Z * S - a * I) / (1 + b * I) ^ 2 =
      -μv * (1 + b * I) * (Z / I - b * M / (1 + b * I))
        - (Z / I - b ^ 2 * M * I / (1 + b * I) ^ 2) * ((β * Z * S - a * I) / I)
        + βh * (X + Z - M) := by
  subst hb
  field_simp
  ring

set_option maxRecDepth 100000 in
/-- Identity (5'): the derivative of
`V0 = (A/2) W² + (K/(2 r1)) Y² + [I − I* − I* ln(I/I*) + (b/2)(I − I*)²]` along the model, written
by the chain rule with `d/dI [bracket] = 1 − I*/I + b(I − I*)`, equals
`−A μ W² − (K g/r1) Y² − D z² + (K − A δ) W z + u β S z φ`. The equilibrium is parametrised by `I*`:
`S* = a(1 + b I*)/K`, `R* = r1 I*/g`, `Λh = μ(S* + I* + R*) + δ I*`. Valid for every `δ`, `r2`, `A`. -/
theorem identity5 (A β b M μ δ r1 r2 S I R Z Is a g K D Ss Rs Lh : ℝ)
    (ha : a = μ + δ + r1) (hg : g = μ + r2) (hK : K = β * b * M) (hD : D = K + a * b)
    (hSs : Ss = a * (1 + b * Is) / K) (hRs : Rs = r1 * Is / g)
    (hLh : Lh = μ * (Ss + Is + Rs) + δ * Is)
    (hI : I ≠ 0) (hu : 1 + b * I ≠ 0) (hK0 : K ≠ 0) (hg0 : g ≠ 0) (hr1 : r1 ≠ 0) :
    A * (S + I + R - (Ss + Is + Rs)) *
        ((Lh - β * Z * S - μ * S + r2 * R) + (β * Z * S - a * I) + (r1 * I - g * R))
      + K / r1 * (R - Rs) * (r1 * I - g * R) + (1 - Is / I + b * (I - Is)) * (β * Z * S - a * I) =
    -A * μ * (S + I + R - (Ss + Is + Rs)) ^ 2 - K * g / r1 * (R - Rs) ^ 2 - D * (I - Is) ^ 2
      + (K - A * δ) * (S + I + R - (Ss + Is + Rs)) * (I - Is)
      + (1 + b * I) * β * S * (I - Is) * (Z / I - b * M / (1 + b * I)) := by
  subst hLh hSs hRs hD
  have hK' : β * b * M ≠ 0 := by rw [← hK]; exact hK0
  subst hK ha hg
  have hβ0 : β ≠ 0 := by intro h; apply hK'; rw [h]; ring
  have hb0 : b ≠ 0 := by intro h; apply hK'; rw [h]; ring
  have hM0 : M ≠ 0 := by intro h; apply hK'; rw [h]; ring
  have hu' : 1 + I * b ≠ 0 := by rwa [mul_comm I b]
  field_simp
  ring

/-- Derivative of the bracket `I − I* − I* ln(I/I*) + (b/2)(I − I*)²` (for `I, I* > 0`). -/
theorem bracket_hasDerivAt (Is b I : ℝ) (hIs : 0 < Is) (hI : 0 < I) :
    HasDerivAt (fun x => x - Is - Is * Real.log (x / Is) + b / 2 * (x - Is) ^ 2)
      (1 - Is / I + b * (I - Is)) I := by
  have h1 : HasDerivAt (fun x : ℝ => x / Is) (1 / Is) I := (hasDerivAt_id' I).div_const Is
  have h2 : HasDerivAt (fun x : ℝ => Real.log (x / Is)) ((1 / Is) / (I / Is)) I :=
    h1.log (ne_of_gt (div_pos hI hIs))
  have h3 := ((hasDerivAt_id' I).sub_const Is).pow 2
  have h4 := (((hasDerivAt_id' I).sub_const Is).sub (h2.const_mul Is)).add (h3.const_mul (b / 2))
  convert h4 using 1
  field_simp
  ring

/-! ## The quadratic form (case δ > 0) -/

/-- The quadratic form of `−V'` (the `τ` term removed), in the variables `(z, W, Y, φ)`, with
coefficients `dd = c μv u + c h β S`, `α = c h K/u`, `B = c h D/u + u β S`, `P = K μ/δ`, `G = K g/r1`. -/
def Q (D P G dd α B z W Y φ : ℝ) : ℝ :=
  D * z ^ 2 + P * W ^ 2 + G * Y ^ 2 + dd * φ ^ 2 + α * φ * (W - Y) - B * z * φ

/-- Completing the squares in `z`, `W`, `Y`. -/
theorem Q_sos (D P G dd α B z W Y φ : ℝ) (hD : D ≠ 0) (hP : P ≠ 0) (hG : G ≠ 0) :
    Q D P G dd α B z W Y φ =
      D * (z - B * φ / (2 * D)) ^ 2 + P * (W + α * φ / (2 * P)) ^ 2 + G * (Y - α * φ / (2 * G)) ^ 2
        + (dd - B ^ 2 / (4 * D) - α ^ 2 / (4 * P) - α ^ 2 / (4 * G)) * φ ^ 2 := by
  unfold Q
  field_simp
  ring

/-- If the Schur complement `Φ` of the `φ²` entry is positive, `Q` is positive definite. -/
theorem Q_pos (D P G dd α B z W Y φ : ℝ) (hD : 0 < D) (hP : 0 < P) (hG : 0 < G)
    (hΦ : 0 < dd - B ^ 2 / (4 * D) - α ^ 2 / (4 * P) - α ^ 2 / (4 * G))
    (hne : ¬ (z = 0 ∧ W = 0 ∧ Y = 0 ∧ φ = 0)) :
    0 < Q D P G dd α B z W Y φ := by
  have sq_pos' : ∀ t : ℝ, t ≠ 0 → 0 < t ^ 2 := fun t ht =>
    lt_of_le_of_ne (sq_nonneg t) (Ne.symm (pow_ne_zero 2 ht))
  by_cases hφ : φ = 0
  · subst hφ
    have hne' : ¬ (z = 0 ∧ W = 0 ∧ Y = 0) := fun h => hne ⟨h.1, h.2.1, h.2.2, rfl⟩
    have e : Q D P G dd α B z W Y 0 = D * z ^ 2 + P * W ^ 2 + G * Y ^ 2 := by unfold Q; ring
    rw [e]
    have hDz : 0 ≤ D * z ^ 2 := by positivity
    have hPW : 0 ≤ P * W ^ 2 := by positivity
    have hGY : 0 ≤ G * Y ^ 2 := by positivity
    by_cases hz : z = 0
    · by_cases hW : W = 0
      · have hY : Y ≠ 0 := fun hY => hne' ⟨hz, hW, hY⟩
        have : 0 < G * Y ^ 2 := mul_pos hG (sq_pos' Y hY)
        linarith
      · have : 0 < P * W ^ 2 := mul_pos hP (sq_pos' W hW)
        linarith
    · have : 0 < D * z ^ 2 := mul_pos hD (sq_pos' z hz)
      linarith
  · rw [Q_sos D P G dd α B z W Y φ hD.ne' hP.ne' hG.ne']
    have h1 : 0 < (dd - B ^ 2 / (4 * D) - α ^ 2 / (4 * P) - α ^ 2 / (4 * G)) * φ ^ 2 :=
      mul_pos hΦ (sq_pos' φ hφ)
    have h2 : 0 ≤ D * (z - B * φ / (2 * D)) ^ 2 := by positivity
    have h3 : 0 ≤ P * (W + α * φ / (2 * P)) ^ 2 := by positivity
    have h4 : 0 ≤ G * (Y - α * φ / (2 * G)) ^ 2 := by positivity
    linarith

/-- Closed form of the Schur complement, using `1/P + 1/G = (δ/μ + r1/g)/K` (`P = Kμ/δ`, `G = Kg/r1`):
`Φ = c μv u + c h β S/2 − c² h² F/(4u²) − u² β² S²/(4D)` with `F = D + K(δ/μ + r1/g)`. -/
theorem schur_eq (c μv u h β S D K μ δ g r1 : ℝ) (hu : u ≠ 0) (hD : D ≠ 0) (_hK : K ≠ 0)
    (hμ : μ ≠ 0) (_hδ : δ ≠ 0) (hg : g ≠ 0) (_hr1 : r1 ≠ 0) :
    (c * μv * u + c * h * β * S) - (c * h * D / u + u * β * S) ^ 2 / (4 * D)
        - (c * h * K / u) ^ 2 / (4 * (K * μ / δ)) - (c * h * K / u) ^ 2 / (4 * (K * g / r1)) =
      c * μv * u + c * h * β * S / 2 - c ^ 2 * h ^ 2 * (D + K * (δ / μ + r1 / g)) / (4 * u ^ 2)
        - u ^ 2 * β ^ 2 * S ^ 2 / (4 * D) := by
  field_simp
  ring

/-! ## Bounds on the trapping region -/

/-- `ψ(x) = 1` for `x ≤ 2` and `ψ(x) = 4(1+x)³/(27x²)` for `x > 2`. -/
noncomputable def psi (x : ℝ) : ℝ := if x ≤ 2 then 1 else 4 * (1 + x) ^ 3 / (27 * x ^ 2)

/-- If `S, I ≥ 0` and `S + I ≤ N`, then `(1 + b I) S² ≤ N² ψ(b N)`. -/
theorem uS2_le (b N S I : ℝ) (hb : 0 < b) (hS : 0 ≤ S) (hI : 0 ≤ I) (hSI : S + I ≤ N) :
    (1 + b * I) * S ^ 2 ≤ N ^ 2 * psi (b * N) := by
  have hN : 0 ≤ N := by linarith
  -- first replace I by its largest value N − S
  have step : (1 + b * I) * S ^ 2 ≤ (1 + b * (N - S)) * S ^ 2 := by
    have : b * I ≤ b * (N - S) := mul_le_mul_of_nonneg_left (by linarith) hb.le
    nlinarith [sq_nonneg S]
  unfold psi
  split_ifs with h2
  · -- b N ≤ 2: N² − (1 + bN − bS) S² = (N − S)(N + S − b S²) ≥ 0
    have hbS : b * S ^ 2 ≤ 2 * S := by
      have h1 : b * S ≤ b * N := mul_le_mul_of_nonneg_left (by linarith) hb.le
      have h3 : b * S * S ≤ 2 * S := mul_le_mul_of_nonneg_right (le_trans h1 h2) hS
      nlinarith
    nlinarith [mul_nonneg (show (0:ℝ) ≤ N - S by linarith) (show (0:ℝ) ≤ N + S - b * S ^ 2 by linarith)]
  · -- b N > 2: 4w³ − 27 b² (w − bS) S² = (3bS − 2w)² (3bS + w), w = 1 + bN
    have hbN : 0 < b * N := by linarith
    have key : (1 + b * (N - S)) * S ^ 2 ≤ 4 * (1 + b * N) ^ 3 / (27 * b ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg (3 * b * S - 2 * (1 + b * N)))
        (show (0:ℝ) ≤ 3 * b * S + (1 + b * N) by positivity)]
    have : N ^ 2 * (4 * (1 + b * N) ^ 3 / (27 * (b * N) ^ 2)) = 4 * (1 + b * N) ^ 3 / (27 * b ^ 2) := by
      have hN' : N ≠ 0 := by
        intro h; rw [h, mul_zero] at hbN; exact lt_irrefl 0 hbN
      field_simp
    rw [this]
    linarith

/-- Main inequality: on the trapping-region bounds (`u ≥ 1`, `0 ≤ S ≤ N̄`, `u S² ≤ Ψ`,
`−bM(u−1)/u² ≤ h ≤ H̄`, `bM/4 ≤ H̄`), `Φ ≥ u κ` with
`κ = c μv − (2/27) c b M β N̄ − c² H̄² F/4 − β² Ψ/(4D)`. Each of the three terms of `Φ − u κ` is ≥ 0. -/
theorem Phi_ge (c μv β D F b M u S h Nb Hb Ψ : ℝ) (hc : 0 < c) (hβ : 0 < β) (hD : 0 < D)
    (hF : 0 ≤ F) (hb : 0 < b) (hM : 0 < M) (hu : 1 ≤ u) (hS : 0 ≤ S) (hSN : S ≤ Nb)
    (hΨ : u * S ^ 2 ≤ Ψ) (hlo : -(b * M * (u - 1) / u ^ 2) ≤ h) (hhi : h ≤ Hb)
    (hHb : b * M / 4 ≤ Hb) :
    u * (c * μv - 2 / 27 * c * b * M * β * Nb - c ^ 2 * Hb ^ 2 * F / 4 - β ^ 2 * Ψ / (4 * D)) ≤
      c * μv * u + c * h * β * S / 2 - c ^ 2 * h ^ 2 * F / (4 * u ^ 2)
        - u ^ 2 * β ^ 2 * S ^ 2 / (4 * D) := by
  have hu0 : 0 < u := by linarith
  have hbM : 0 < b * M := mul_pos hb hM
  -- the lower bound of h is at least −bM/4, since (u − 2)² ≥ 0
  have hm : b * M * (u - 1) / u ^ 2 ≤ b * M / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (u - 2)]
  have habs : h ^ 2 ≤ Hb ^ 2 := by
    apply sq_le_sq'
    · linarith
    · exact hhi
  -- term 2: c² F/4 · (u H̄² − h²/u²) ≥ 0
  have t2 : 0 ≤ c ^ 2 * F / 4 * (u * Hb ^ 2 - h ^ 2 / u ^ 2) := by
    apply mul_nonneg (by positivity)
    have a1 : h ^ 2 / u ^ 2 ≤ h ^ 2 := div_le_self (sq_nonneg h) (one_le_pow₀ hu)
    have a2 : Hb ^ 2 ≤ u * Hb ^ 2 := le_mul_of_one_le_left (sq_nonneg Hb) hu
    linarith
  -- term 3: u β² (Ψ − u S²)/(4D) ≥ 0
  have t3 : 0 ≤ u * β ^ 2 * (Ψ - u * S ^ 2) / (4 * D) := by
    apply div_nonneg _ (by positivity)
    exact mul_nonneg (by positivity) (by linarith)
  -- term 1: c β (h S/2 + (2/27) u b M N̄) ≥ 0; uses 27(u − 1) ≤ 4u³, i.e. (2u−3)²(u+3) ≥ 0
  have t1 : 0 ≤ c * β * (h * S / 2 + 2 / 27 * u * b * M * Nb) := by
    apply mul_nonneg (by positivity)
    have hcube : 27 * (u - 1) ≤ 4 * u ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (2 * u - 3)) (show (0:ℝ) ≤ u + 3 by linarith)]
    have hhS : -(b * M * (u - 1) / u ^ 2) * S ≤ h * S := mul_le_mul_of_nonneg_right hlo hS
    have hq : b * M * (u - 1) / u ^ 2 * S ≤ 4 / 27 * u * b * M * Nb := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have e1 : b * M * (u - 1) * S ≤ b * M * (u - 1) * Nb :=
        mul_le_mul_of_nonneg_left hSN (mul_nonneg hbM.le (by linarith))
      have e2 : b * M * (u - 1) * Nb ≤ 4 / 27 * u * b * M * Nb * u ^ 2 := by
        have hNb : 0 ≤ Nb := le_trans hS hSN
        have : 27 * (u - 1) * (b * M * Nb) ≤ 4 * u ^ 3 * (b * M * Nb) :=
          mul_le_mul_of_nonneg_right hcube (mul_nonneg hbM.le hNb)
        nlinarith
      linarith
    nlinarith
  have key : c * μv * u + c * h * β * S / 2 - c ^ 2 * h ^ 2 * F / (4 * u ^ 2)
        - u ^ 2 * β ^ 2 * S ^ 2 / (4 * D)
      - u * (c * μv - 2 / 27 * c * b * M * β * Nb - c ^ 2 * Hb ^ 2 * F / 4 - β ^ 2 * Ψ / (4 * D)) =
      c * β * (h * S / 2 + 2 / 27 * u * b * M * Nb) + c ^ 2 * F / 4 * (u * Hb ^ 2 - h ^ 2 / u ^ 2)
        + u * β ^ 2 * (Ψ - u * S ^ 2) / (4 * D) := by
    field_simp
    ring
  linarith

/-! ## Condition (★) -/

/-- Algebraic heart of the choice of `c`: with `x = μv/a`, `y = x − 1 − 2Rq/27 ≥ 0` and
`y² ≥ Rq² Λ²` (this is (★) squared), `((x − 2Rq/27)(x − 1))² > x² Rq² Λ²`.
Key identity: `(x − 2Rq/27)(x − 1) = x y + 2Rq/27`. -/
theorem kappa_pos_of_star (x Rq L2 : ℝ) (hx : 1 < x) (hRq : 0 < Rq) (_hL2 : 0 ≤ L2)
    (hy : 0 ≤ x - 1 - 2 * Rq / 27) (hy2 : Rq ^ 2 * L2 ≤ (x - 1 - 2 * Rq / 27) ^ 2) :
    x ^ 2 * Rq ^ 2 * L2 < ((x - 2 * Rq / 27) * (x - 1)) ^ 2 := by
  have hid : (x - 2 * Rq / 27) * (x - 1) = x * (x - 1 - 2 * Rq / 27) + 2 * Rq / 27 := by ring
  have hxy : 0 ≤ x * (x - 1 - 2 * Rq / 27) := mul_nonneg (by linarith) hy
  have h1 : x ^ 2 * Rq ^ 2 * L2 ≤ (x * (x - 1 - 2 * Rq / 27)) ^ 2 := by
    have : x ^ 2 * (Rq ^ 2 * L2) ≤ x ^ 2 * (x - 1 - 2 * Rq / 27) ^ 2 :=
      mul_le_mul_of_nonneg_left hy2 (sq_nonneg x)
    nlinarith
  have h2 : (x * (x - 1 - 2 * Rq / 27)) ^ 2 < (x * (x - 1 - 2 * Rq / 27) + 2 * Rq / 27) ^ 2 := by
    have : 0 < 2 * Rq / 27 := by positivity
    nlinarith
  rw [hid]
  linarith

/-- (★) in the form of the paper, `x ≥ 1 + Rq(2/27 + (1/2)√L)`, implies its squared form. -/
theorem star_sq (x Rq L : ℝ) (hRq : 0 < Rq) (hL : 0 ≤ L)
    (hstar : 1 + Rq * (2 / 27 + Real.sqrt L / 2) ≤ x) :
    0 ≤ x - 1 - 2 * Rq / 27 ∧ Rq ^ 2 * (L / 4) ≤ (x - 1 - 2 * Rq / 27) ^ 2 := by
  have hs : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL
  have h0 : Rq * (Real.sqrt L / 2) ≤ x - 1 - 2 * Rq / 27 := by nlinarith
  have hpos : 0 ≤ Rq * (Real.sqrt L / 2) := by positivity
  refine ⟨le_trans hpos h0, ?_⟩
  have : (Rq * (Real.sqrt L / 2)) ^ 2 ≤ (x - 1 - 2 * Rq / 27) ^ 2 := pow_le_pow_left₀ hpos h0 2
  calc Rq ^ 2 * (L / 4) = (Rq * (Real.sqrt L / 2)) ^ 2 := by rw [mul_pow, div_pow, hsq]; ring
    _ ≤ _ := this

/-! ## Main algebraic theorem (case δ > 0) -/

/-- **Main theorem (algebraic core, δ > 0).** Notation of the paper: `K = β b M`, `D = K + a b`,
`F = D + K(δ/μ + r1/g)`, `Rq = K N/a`, `H = b μv M/(μv − a)` (`= βh M/(μv − a)` as `βh = b μv`).
Assume `Rq > 1` and condition (★): `1 + Rq (2/27 + √(ψ(bN) F/D)/2) ≤ μv/a`. Then there is `c > 0`
such that, for all `I ≥ 0`, `S ≥ 0` with `S + I ≤ N` and all `h` with
`−bM(u−1)/u² ≤ h ≤ H` (`u = 1 + bI`): the quadratic form `Q` of `−V'` is positive definite in
`(z, W, Y, φ)`. These are the bounds of the trapping region with `e = 0`. -/
theorem main_pd (β b M N a μ δ r1 g μv : ℝ) (hβ : 0 < β) (hb : 0 < b) (hM : 0 < M) (hN : 0 < N)
    (ha : 0 < a) (hμ : 0 < μ) (hδ : 0 < δ) (hr1 : 0 < r1) (hg : 0 < g)
    (hRq : 1 < β * b * M * N / a)
    (hstar : 1 + β * b * M * N / a * (2 / 27 + Real.sqrt (psi (b * N) *
        ((β * b * M + a * b + β * b * M * (δ / μ + r1 / g)) / (β * b * M + a * b))) / 2) ≤ μv / a) :
    ∃ c > 0, ∀ I S h z W Y φ : ℝ, 0 ≤ I → 0 ≤ S → S + I ≤ N →
      -(b * M * ((1 + b * I) - 1) / (1 + b * I) ^ 2) ≤ h → h ≤ b * μv * M / (μv - a) →
      ¬ (z = 0 ∧ W = 0 ∧ Y = 0 ∧ φ = 0) →
      0 < Q (β * b * M + a * b) (β * b * M * μ / δ) (β * b * M * g / r1)
          (c * μv * (1 + b * I) + c * h * β * S)
          (c * h * (β * b * M) / (1 + b * I))
          (c * h * (β * b * M + a * b) / (1 + b * I) + (1 + b * I) * β * S) z W Y φ := by
  set K := β * b * M with hK
  set D := K + a * b with hD
  set F := D + K * (δ / μ + r1 / g) with hF
  set Rq := K * N / a with hRqdef
  set L := psi (b * N) * (F / D) with hL
  have hK0 : 0 < K := by positivity
  have hD0 : 0 < D := by positivity
  have hF0 : 0 < F := by positivity
  have hRq0 : 0 < Rq := by linarith
  have hψ : 0 ≤ psi (b * N) := by unfold psi; split_ifs <;> positivity
  have hL0 : 0 ≤ L := by positivity
  obtain ⟨hy, hy2⟩ := star_sq (μv / a) Rq L hRq0 hL0 hstar
  set x := μv / a with hx
  have hxa : μv = a * x := by rw [hx]; field_simp
  have hx1 : 1 < x := by
    have := mul_nonneg hRq0.le (Real.sqrt_nonneg L)
    nlinarith
  have hμva' : 0 < μv - a := by rw [hxa]; nlinarith
  set H := b * μv * M / (μv - a) with hH
  have hH0 : 0 < H := by
    have : 0 < μv := by linarith
    positivity
  have hHbM : b * M / 4 ≤ H := by
    rw [hH, le_div_iff₀ hμva']
    nlinarith [mul_pos hb hM]
  set B1 := μv - 2 / 27 * a * Rq with hB1
  have hB1x : B1 = a * (x - 2 * Rq / 27) := by rw [hB1, hxa]; ring
  have hB1pos : 0 < B1 := by rw [hB1x]; exact mul_pos ha (by linarith)
  set Ψ := N ^ 2 * psi (b * N) with hΨ
  refine ⟨2 * B1 / (H ^ 2 * F), by positivity, ?_⟩
  intro I S h z W Y φ hI hS hSI hlo hhi hne
  set c := 2 * B1 / (H ^ 2 * F) with hc
  have hc0 : 0 < c := by positivity
  set u := 1 + b * I with hu
  have hu1 : 1 ≤ u := by have := mul_nonneg hb.le hI; linarith
  -- κ(c) > 0
  have hkappa : 0 < c * μv - 2 / 27 * c * b * M * β * N - c ^ 2 * H ^ 2 * F / 4
      - β ^ 2 * Ψ / (4 * D) := by
    have hbMβN : b * M * β * N = a * Rq := by
      rw [hRqdef, hK]; field_simp
    have e1 : c * μv - 2 / 27 * c * b * M * β * N - c ^ 2 * H ^ 2 * F / 4 - β ^ 2 * Ψ / (4 * D)
        = B1 ^ 2 / (H ^ 2 * F) - β ^ 2 * Ψ / (4 * D) := by
      have h1 : 2 / 27 * c * b * M * β * N = c * (2 / 27 * a * Rq) := by
        rw [show 2 / 27 * c * b * M * β * N = c * (2 / 27) * (b * M * β * N) by ring, hbMβN]; ring
      have h2 : c * μv - c * (2 / 27 * a * Rq) = c * B1 := by rw [hB1]; ring
      rw [h1, h2, hc]
      field_simp
      ring
    rw [e1, sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hst := kappa_pos_of_star x Rq (L / 4) hx1 hRq0 (by positivity) hy hy2
    have hx1' : 0 < x - 1 := by linarith
    have key := mul_lt_mul_of_pos_right hst (show (0:ℝ) < 4 * D * a ^ 2 / (x - 1) ^ 2 by positivity)
    have hHx : H = b * M * x / (x - 1) := by
      rw [hH, hxa]
      have : a * x - a = a * (x - 1) := by ring
      rw [this]
      field_simp
    have lhs : β ^ 2 * Ψ * (H ^ 2 * F)
        = x ^ 2 * Rq ^ 2 * (L / 4) * (4 * D * a ^ 2 / (x - 1) ^ 2) := by
      rw [hHx, hΨ, hL, hRqdef, hK]
      field_simp
    have rhs : B1 ^ 2 * (4 * D)
        = ((x - 2 * Rq / 27) * (x - 1)) ^ 2 * (4 * D * a ^ 2 / (x - 1) ^ 2) := by
      rw [hB1x]
      field_simp
    rw [lhs, rhs]
    exact key
  -- Φ ≥ u κ > 0
  have hΦ := Phi_ge c μv β D F b M u S h N H Ψ hc0 hβ hD0 hF0.le hb hM hu1 hS (by linarith)
    (uS2_le b N S I hb hS hI hSI) (by simpa [hu] using hlo) hhi hHbM
  have hpos : 0 < c * μv * u + c * h * β * S / 2 - c ^ 2 * h ^ 2 * F / (4 * u ^ 2)
      - u ^ 2 * β ^ 2 * S ^ 2 / (4 * D) := by
    have : 0 < u * (c * μv - 2 / 27 * c * b * M * β * N - c ^ 2 * H ^ 2 * F / 4
        - β ^ 2 * Ψ / (4 * D)) := mul_pos (by linarith) hkappa
    linarith
  apply Q_pos _ _ _ _ _ _ z W Y φ hD0 (by positivity) (by positivity) _ hne
  rw [schur_eq c μv u h β S D K μ δ g r1 (by positivity) hD0.ne' hK0.ne' hμ.ne' hδ.ne'
    hg.ne' hr1.ne']
  exact hpos

end RossMacdonaldFast

#print axioms RossMacdonaldFast.identity3
#print axioms RossMacdonaldFast.identity4
#print axioms RossMacdonaldFast.identity5
#print axioms RossMacdonaldFast.bracket_hasDerivAt
#print axioms RossMacdonaldFast.Q_pos
#print axioms RossMacdonaldFast.schur_eq
#print axioms RossMacdonaldFast.uS2_le
#print axioms RossMacdonaldFast.Phi_ge
#print axioms RossMacdonaldFast.kappa_pos_of_star
#print axioms RossMacdonaldFast.star_sq
#print axioms RossMacdonaldFast.main_pd
