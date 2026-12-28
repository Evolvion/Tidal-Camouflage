import TidalCamouflage.Interface
import TidalCamouflage.Transfer
import TidalCamouflage.Rate

/-!
# Exact cancellation and the two growth thresholds

The clamped surface gap is the only input beyond the two mantle columns
and the exterior estimates. A lower bound against every exponential
places the unique cancelling Robin slope exponentially close to the
true pole. Both endpoint interfaces then realize this very same slope.
-/

noncomputable section
namespace TidalCamouflage.Cancellation

open Filter Real Transfer Interface
open scoped Topology

variable {l : ℕ → ℕ} {K : ℝ → ℝ} {b k R e : ℝ}
  {X₁ V₁ X₂ V₂ : ℕ → ℝ → ℝ} {P H Q : ℕ → ℝ}

def gap (l : ℕ → ℕ) (b : ℝ) (H : ℕ → ℝ) (X₂ V₂ : ℕ → ℝ → ℝ) (i : ℕ) : ℝ :=
  H i - nu (l i) * V₂ i b / X₂ i b

def pole (l : ℕ → ℕ) (b : ℝ) (X₁ X₂ : ℕ → ℝ → ℝ) (i : ℕ) : ℝ :=
  -nu (l i) * X₁ i b / X₂ i b

/-- In order, the inputs are the free column, then the clamped column. -/
def target (l : ℕ → ℕ) (b : ℝ) (H : ℕ → ℝ) (X₁ V₁ X₂ V₂ : ℕ → ℝ → ℝ)
    (i : ℕ) : ℝ :=
  tuned (nu (l i)) (X₁ i b) (X₂ i b) (X₁ i b * V₂ i b - X₂ i b * V₁ i b)
    (gap l b H X₂ V₂ i)

/-- Both denominators must be nonzero for the measured response to vanish. -/
def Vanishes (ν A B C D P H Q y : ℝ) : Prop :=
  ν * A + B * y ≠ 0 ∧ robin ν A B C D y ≠ Q ∧
    love P H Q (robin ν A B C D y) = 0

def Dominates (l : ℕ → ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ E : ℝ, 0 < E →
    ∀ᶠ i in atTop, E * exp (-d * rate (l i)) ≤ δ i

variable (D : Degrees l) (L : Layer K b k)
  (hf : ∀ᶠ i in atTop, Solution K (nu (l i)) b 1 (X₁ i) (V₁ i))
  (hc : ∀ᶠ i in atTop, Solution K (nu (l i)) b 0 (X₂ i) (V₂ i))
  (hg : Dominates l (gap l b H X₂ V₂))

include D L hf hc hg

/-- The clamped gap need not be bounded below by a power. -/
theorem displacement (d : ℝ) (hd : d < b) :
    ∀ᶠ i in atTop, 0 < pole l b X₁ X₂ i - target l b H X₁ V₁ X₂ V₂ i ∧
      pole l b X₁ X₂ i - target l b H X₁ V₁ X₂ V₂ i ≤ exp (-d * rate (l i)) := by
  have hp := sub_pos.mpr hd
  have ht : Tendsto (fun i => (nu (l i))^2 * exp (-(b-d) * nu (l i))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_two] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 _ hp).comp D.nu_tendsto
  filter_upwards [hf, hc, hg _ (half_pos hp) 8 (by norm_num),
    ht.eventually (gt_mem_nhds zero_lt_one),
    D.nu_tendsto.eventually (eventually_ge_atTop (error b k 1)),
    D.nu_tendsto.eventually (eventually_ge_atTop (3 * error b k 1))]
    with i h₁ h₂ hδ hsmall hν hν'
  have hn := nu_pos (D.valid i)
  obtain ⟨_, _, f, hpos, hbound, heq⟩ := tuned_estimate L hn h₁ h₂ hν
  have hδ' : 0 < gap l b H X₂ V₂ i := lt_of_lt_of_le (by positivity) hδ
  have h₂f : f ≤ 2 := by linarith only [(abs_le.mp hbound).2, (div_le_one hn).mpr hν']
  rw [target, heq, pole, sub_sub_cancel]
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ']
  calc
    _ ≤ 4 * (nu (l i))^2 * exp (-(2 * nu (l i) * b)) * 2 :=
      mul_le_mul_of_nonneg_left h₂f (by positivity)
    _ = ((nu (l i))^2 * exp (-(b-d)*nu (l i))) *
        (exp (-d * rate (l i)) * (8 * exp (-((b-d)/2)*rate (l i)))) := by
      rw [show -(2 * nu (l i) * b) =
        -(b-d)*nu (l i) + (-d*rate (l i) + -((b-d)/2)*rate (l i)) by unfold rate; ring,
        Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := (mul_le_of_le_one_left (by positivity) hsmall.le).trans
      (mul_le_mul_of_nonneg_left hδ (exp_pos _).le)

/-- The normalized target is asymptotic to −1, with no transfer estimate at
a resonant Robin boundary required. -/
theorem target_ratio :
    Tendsto (fun i => target l b H X₁ V₁ X₂ V₂ i / nu (l i)) atTop (𝓝 (-1)) := by
  have ht : Tendsto (fun i => (2 * error b k 1 + 1) / nu (l i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop D.nu_tendsto
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hf, hc, displacement D L hf hc hg 0 L.depth,
    D.nu_tendsto.eventually (eventually_ge_atTop (error b k 1)),
    ht.eventually (gt_mem_nhds hε)] with i h₁ h₂ hdis hn hε'
  have hp := nu_pos (D.valid i)
  have he := (tuned_estimate L hp h₁ h₂ hn).2.1
  simp only [pole, neg_zero, zero_mul, exp_zero, neg_mul, neg_div] at hdis
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ hε'
  rw [show target l b H X₁ V₁ X₂ V₂ i / nu (l i) - -1 =
    (target l b H X₁ V₁ X₂ V₂ i + nu (l i)) / nu (l i) by field_simp; ring,
    abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (abs_le.mpr (by
    constructor <;> linarith only [hdis.1, hdis.2, (abs_le.mp he).1, (abs_le.mp he).2])) hp.le


/-- Denominator safeguards, unique cancellation, and pointwise realization
by both positive laws, all at the same physical degree. -/
def Exact (ν A B C D P H Q y : ℝ) : Prop :=
  Vanishes ν A B C D P H Q y ∧
  (∀ z, Vanishes ν A B C D P H Q z ↔ z = y) ∧
  0 < ν^2+y ∧ 0 < 1-1/y ∧
  (∀ a ξ, (Allowed (stiffness (-(ν^2))) (coupling 1) (scalar (ν^2+y)) a ξ ↔ ξ = y*a) ∧
    (Allowed cross auxiliary (scalar (1-1/y)) a ξ ↔ ξ = y*a))

/-- The clamped gap is the input supplied by the one-sign density theorem. -/
theorem realization
    (he : ∀ᶠ i in atTop, Exterior (nu (l i)) (power (l i)) R (P i) (H i) (Q i) e) :
    let y := target l b H X₁ V₁ X₂ V₂
    Tendsto (fun i => y i / nu (l i)) atTop (𝓝 (-1)) ∧
    Tendsto (fun i => ((nu (l i))^2 + y i)/(nu (l i))^2) atTop (𝓝 1) ∧
    Tendsto (fun i => 1-1/y i) atTop (𝓝 1) ∧
    ∀ᶠ i in atTop, Exact (nu (l i)) (X₁ i b) (X₂ i b) (V₁ i b) (V₂ i b)
      (P i) (H i) (Q i) (y i) := by
  intro y
  have ht := target_ratio D L hf hc hg
  obtain ⟨hl, hu, hx⟩ := tuned_counterexamples D.nu_tendsto ht
  refine ⟨ht, hl, hu, ?_⟩
  filter_upwards [hf, hc, he, hx, hg b L.depth 1 one_pos,
    D.nu_tendsto.eventually (eventually_ge_atTop (error b k 1)),
    D.nu_tendsto.eventually (eventually_gt_atTop e)]
    with i h₁ h₂ h₃ h₄ h₅ hn he'
  have hp := nu_pos (D.valid i)
  have hB := (tuned_estimate L hp h₁ h₂ hn).1.ne'
  have hdet : X₁ i b * V₂ i b - X₂ i b * V₁ i b ≠ 0 := by
    rw [wronskian L.integrable h₁ h₂, sub_zero, mul_one]
    exact (exp_pos _).ne'
  have hgap : H i - nu (l i) * V₂ i b / X₂ i b ≠ 0 :=
    (lt_of_lt_of_le (by positivity) h₅).ne'
  have hP : P i ≠ 0 := by
    intro hz
    have hm := h₃.modes
    rw [hz, zero_div, zero_sub, abs_neg, abs_one] at hm
    exact (not_le_of_gt ((div_lt_one hp).mpr he')) hm
  have hQ : H i ≠ Q i := by
    linarith only [he', (abs_le.mp h₃.horizon).1, (abs_le.mp h₃.decaying).2]
  have hiff (z : ℝ) :
      Vanishes (nu (l i)) (X₁ i b) (X₂ i b) (V₁ i b) (V₂ i b) (P i) (H i) (Q i) z ↔
        z = y i :=
    cancellation_iff hp hB hdet hgap hP hQ z
  exact ⟨(hiff _).mpr rfl, hiff, h₄⟩

end TidalCamouflage.Cancellation
