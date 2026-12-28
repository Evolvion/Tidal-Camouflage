import TidalCamouflage.TransferBounds

/-!
# From a signed determinant to a relative Love-number contrast

The two subtractions are exact. No estimate divides by a difference of two data.
Consequently the multiplicative error statement applies even to identical states.
-/

noncomputable section
namespace TidalCamouflage.Transfer

/-- Mass-normalized electric Love number. `P` is the exterior quotient P̂/Q̂,
`H` the horizon slope and `Q` the decaying slope. -/
def love (P H Q y : ℝ) : ℝ := P / 2 * ((H - y) / (y - Q))

variable {K X₁ X₂ V₁ V₂ : ℝ → ℝ}
variable {ν b c₁ c₂ R P H Q y₁ y₂ U₁ U₂ D : ℝ} {n : ℕ}

theorem love_difference (P H : ℝ) (h₁ : y₁ ≠ Q) (h₂ : y₂ ≠ Q) :
    love P H Q y₁ - love P H Q y₂ =
      P / 2 * ((H - Q) * (y₂ - y₁) / ((y₁ - Q) * (y₂ - Q))) := by
  have hn := sub_ne_zero.mpr h₁
  have hm := sub_ne_zero.mpr h₂
  unfold love
  field_simp
  ring

/-- Exact slope contrast in transfer coordinates. The normalized endpoint data
stay of order one even for arbitrarily deep mantles. -/
theorem slope_difference (hi : IntervalIntegrable K MeasureTheory.volume 0 b)
    (h₁ : Solution K ν b c₁ X₁ V₁) (h₂ : Solution K ν b c₂ X₂ V₂)
    (hx : X₁ b ≠ 0) (hy : X₂ b ≠ 0) :
    ν * V₂ b / X₂ b - ν * V₁ b / X₁ b =
      4 * ν * Real.exp (-(2 * ν * b)) * (c₁ - c₂) /
        (scaled K ν b X₁ * scaled K ν b X₂) := by
  have hw := weight_pos K ν b
  rw [← weight_sq K ν b]
  unfold scaled
  field_simp
  linear_combination 4 * ν * wronskian hi h₁ h₂

/-- Pointwise exterior inputs to the transfer theorem. The ratio `R` is s_R/M.
These are the three asymptotic estimates of Section 2 with a common constant. -/
structure Exterior (ν : ℝ) (n : ℕ) (R P H Q e : ℝ) : Prop where
  radius : 0 < R
  modes : |P / R ^ n - 1| ≤ e / ν
  horizon : |H - ν| ≤ e
  decaying : |Q + ν| ≤ e

/-- The nonasymptotic multiplier in the exterior contrast. -/
def factor (ν b : ℝ) (n : ℕ) (R P H Q y₁ y₂ U₁ U₂ : ℝ) : ℝ :=
  P / R ^ n * Real.exp (((n : ℝ) - 2 * ν) * b) * ((H - Q) / (2 * ν)) *
    U₁⁻¹ * U₂⁻¹ * ((y₁ - Q) / (2 * ν))⁻¹ * ((y₂ - Q) / (2 * ν))⁻¹

/-- Algebraic passage from exact slope contrast to exact exterior contrast. -/
theorem factor_identity (hν : 0 < ν) (hr : 0 < R)
    (h₁ : y₁ ≠ Q) (h₂ : y₂ ≠ Q)
    (hs : y₂ - y₁ = 4 * ν * Real.exp (-(2 * ν * b)) * (c₁ - c₂) / (U₁ * U₂))
    (n : ℕ) :
    love P H Q y₁ - love P H Q y₂ =
      (R * Real.exp (-b)) ^ n * (c₁ - c₂) * factor ν b n R P H Q y₁ y₂ U₁ U₂ := by
  have hn := sub_ne_zero.mpr h₁
  have hm := sub_ne_zero.mpr h₂
  have he : Real.exp (-b) ^ n * Real.exp (((n : ℝ) - 2 * ν) * b) =
      Real.exp (-(2 * ν * b)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [love_difference P H h₁ h₂, hs, mul_pow, factor, ← he]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp
  ring

private theorem close_inv {x δ : ℝ} (hd : 2 * δ ≤ 1) (hx : |x - 1| ≤ δ) :
    |x⁻¹ - 1| ≤ 2 * δ := by
  have hp : 1 / 2 ≤ x := by linarith [(abs_le.mp hx).1]
  have hx' : 0 < x := by linarith
  rw [show x⁻¹ - 1 = (1 - x) / x by field_simp, abs_div, abs_of_pos hx',
    abs_sub_comm, div_le_iff₀ hx']
  linarith [mul_le_mul_of_nonneg_left hp ((abs_nonneg _).trans hx)]

private theorem close_mul {x y δ α : ℝ} (hd : 2 * δ ≤ 1)
    (hx : |x - 1| ≤ α) (hy : |y - 1| ≤ 2 * δ) :
    |x * y - 1| ≤ 2 * α + 2 * δ := by
  have hu : |y| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hy).1, (abs_le.mp hy).2]
  rw [show x * y - 1 = (x - 1) * y + (y - 1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, mul_comm 2 α]
  exact add_le_add (mul_le_mul hx hu (abs_nonneg _) ((abs_nonneg _).trans hx)) hy

private theorem geometric_factor (hν : 0 < ν) (hb : 0 ≤ b) (hbD : 9 * b ≤ D)
    (hl : 2 * D ≤ ν) (hn : (n : ℝ)^2 = 4 * ν^2 + 9) :
    |Real.exp (((n : ℝ) - 2 * ν) * b) - 1| ≤ D / ν := by
  have h₀ : 0 ≤ (n : ℝ) - 2 * ν := by
    by_contra! h
    nlinarith [show 0 ≤ (n : ℝ) by positivity]
  let x := ((n : ℝ) - 2 * ν) * b
  have hx : 0 ≤ x := mul_nonneg h₀ hb
  have hu : 2 * x * ν ≤ D := by
    have hu' : 2 * ((n : ℝ) - 2 * ν) * ν ≤ 9 := by
      nlinarith [mul_nonneg h₀ (Nat.cast_nonneg (α := ℝ) n)]
    unfold x
    linarith [mul_le_mul_of_nonneg_right hu' hb]
  have hl' : 2 * x ≤ 1 := by
    apply le_of_mul_le_mul_right _ hν
    linarith
  have he := Real.add_one_le_exp (-x)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at he
  have hv : Real.exp x ≤ 2 := by
    linarith [mul_le_mul_of_nonneg_right hl' (Real.exp_pos x).le]
  change |Real.exp x - 1| ≤ D / ν
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx)), le_div_iff₀ hν]
  have hw : Real.exp x - 1 ≤ 2 * x := by
    linarith [mul_le_mul_of_nonneg_left hv hx]
  exact (mul_le_mul_of_nonneg_right hw hν.le).trans hu

private theorem gap_close {z : ℝ} (hν : 0 < ν) (hz : |z - ν| ≤ D)
    (hq : |Q + ν| ≤ D) : |(z - Q) / (2 * ν) - 1| ≤ D / ν := by
  rw [show (z - Q) / (2 * ν) - 1 = ((z - ν) - (Q + ν)) / (2 * ν) by field_simp; ring,
    abs_div, abs_of_pos (by positivity : 0 < 2 * ν), div_le_div_iff₀ (by positivity) hν]
  have ht := (abs_sub (z - ν) (Q + ν)).trans (add_le_add hz hq)
  linarith [mul_le_mul_of_nonneg_right ht hν.le]

/-- Uniform error in the multiplier. Its seven factors stay regular even
when `c₁-c₂` vanishes. -/
theorem factor_estimate (hν : 0 < ν) (hb : 0 ≤ b) (hbD : 9 * b ≤ D)
    (hl : 2 * D ≤ ν) (hn : (n : ℝ)^2 = 4 * ν^2 + 9) (he : Exterior ν n R P H Q D)
    (hy₁ : |y₁ - ν| ≤ D) (hy₂ : |y₂ - ν| ≤ D)
    (hu₁ : |U₁ - 1| ≤ D / ν) (hu₂ : |U₂ - 1| ≤ D / ν) :
    |factor ν b n R P H Q y₁ y₂ U₁ U₂ - 1| ≤ 254 * D / ν := by
  have hd : 2 * (D / ν) ≤ 1 := by rw [← mul_div_assoc, div_le_iff₀ hν]; linarith
  have hD : 0 ≤ D := by linarith
  have hδ : D / ν ≤ 2 * (D / ν) := by linarith [div_nonneg hD hν.le]
  have h₁ := he.modes.trans hδ
  have h₂ := (geometric_factor hν hb hbD hl hn).trans hδ
  have h₃ := (gap_close hν he.horizon he.decaying).trans hδ
  have h₄ := close_inv hd hu₁
  have h₅ := close_inv hd hu₂
  have h₆ := close_inv hd (gap_close hν hy₁ he.decaying)
  have h₇ := close_inv hd (gap_close hν hy₂ he.decaying)
  have h₁₂ := close_mul hd h₁ h₂
  have h₁₄ := close_mul hd (close_mul hd h₁₂ h₃) h₄
  have h₁₆ := close_mul hd (close_mul hd h₁₄ h₅) h₆
  exact (close_mul hd h₁₆ h₇).trans (le_of_eq (by ring))

/-- The factor is bounded uniformly in both inner data. All growth assumptions
are inequalities at one multipole. -/
theorem contrast (hν : 0 < ν) (hb : 0 ≤ b) (hbD : 9 * b ≤ D)
    (hl : 2 * D ≤ ν) (hn : (n : ℝ)^2 = 4 * ν^2 + 9) (he : Exterior ν n R P H Q D)
    (hy₁ : |y₁ - ν| ≤ D) (hy₂ : |y₂ - ν| ≤ D)
    (hu₁ : |U₁ - 1| ≤ D / ν) (hu₂ : |U₂ - 1| ≤ D / ν)
    (hs : y₂ - y₁ = 4 * ν * Real.exp (-(2 * ν * b)) * (c₁ - c₂) / (U₁ * U₂)) :
    ∃ f : ℝ, |f - 1| ≤ 254 * D / ν ∧
      love P H Q y₁ - love P H Q y₂ = (R * Real.exp (-b)) ^ n * (c₁ - c₂) * f := by
  have h₁ : y₁ ≠ Q := by linarith [(abs_le.mp hy₁).1, (abs_le.mp he.decaying).2]
  have h₂ : y₂ ≠ Q := by linarith [(abs_le.mp hy₂).1, (abs_le.mp he.decaying).2]
  exact ⟨_, factor_estimate hν hb hbD hl hn he hy₁ hy₂ hu₁ hu₂,
    factor_identity hν he.radius h₁ h₂ hs n⟩

private theorem close_boundary {y : ℝ} (hν : 0 < ν) (hl : 2 * D ≤ ν)
    (hy : |y - ν| ≤ D) : |2 * (ν / (ν + y)) - 1| ≤ D / ν := by
  have hp : 0 < y := by linarith [(abs_le.mp hy).1]
  rw [show 2 * (ν / (ν + y)) - 1 = (ν - y) / (ν + y) by field_simp; ring,
    abs_div, abs_of_pos (add_pos hν hp), abs_sub_comm]
  exact div_le_div₀ ((abs_nonneg _).trans hy) hy hν (le_add_of_nonneg_right hp.le)

/-- Coincident edge and surface, including two distinct regular stars
whose outer densities differ arbitrarily close to their common surface. -/
theorem zero_depth (hν : 0 < ν) (hl : 2 * D ≤ ν) (hn : (n : ℝ)^2 = 4 * ν^2 + 9)
    (he : Exterior ν n R P H Q D) (hy₁ : |y₁ - ν| ≤ D) (hy₂ : |y₂ - ν| ≤ D) :
    ∃ f : ℝ, |f - 1| ≤ 254 * D / ν ∧
      love P H Q y₁ - love P H Q y₂ = R ^ n * (ν / (ν + y₁) - ν / (ν + y₂)) * f := by
  have hp : 0 < y₁ := by linarith [(abs_le.mp hy₁).1]
  have hq : 0 < y₂ := by linarith [(abs_le.mp hy₂).1]
  have hd := (abs_nonneg _).trans hy₁
  have hs : y₂ - y₁ =
      4 * ν * Real.exp (-(2 * ν * 0)) * (ν / (ν + y₁) - ν / (ν + y₂)) /
        (2 * (ν / (ν + y₁)) * (2 * (ν / (ν + y₂)))) := by
    rw [mul_zero, neg_zero, Real.exp_zero]
    field_simp
    ring
  simpa only [neg_zero, Real.exp_zero, mul_one] using contrast hν le_rfl (by simpa using hd)
    hl hn he hy₁ hy₂ (close_boundary hν hl hy₁) (close_boundary hν hl hy₂) hs

end TidalCamouflage.Transfer
