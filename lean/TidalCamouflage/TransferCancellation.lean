import TidalCamouflage.TransferContrast

/-!
# The exceptional Robin condition

In contrast to the bounded-reflection theorem, this calculation includes arbitrary real
inner slopes, even the one at which the normalized inner variable `c` is undefined.
The field operations in Lean are total, so both physical denominators are tested explicitly.
-/

noncomputable section
namespace TidalCamouflage.Transfer

variable {ν A B C D H Q P y : ℝ}

/-- The transfer matrix applied to the vector `(ν,y)` in scaled coordinates. -/
def robin (ν A B C D y : ℝ) : ℝ := ν * (ν * C + D * y) / (ν * A + B * y)

/-- The exact tuned inner slope for a nonzero clamped gap `δ`. -/
def tuned (ν A B Δ δ : ℝ) : ℝ := -ν * A / B - ν ^ 2 * Δ / (B ^ 2 * δ)

/-- The image of a finite Robin slope relative to the clamped slope. -/
theorem robin_difference (hB : B ≠ 0) (hy : ν * A + B * y ≠ 0) (C D : ℝ) :
    robin ν A B C D y - ν * D / B =
      -(ν ^ 2 * (A * D - B * C)) / (B * (ν * A + B * y)) := by
  unfold robin
  generalize ha : ν * A + B * y = z at hy ⊢
  field_simp
  rw [← ha]
  ring

/-- Scalar cancellation, with the pole excluded on the left and automatically
avoided by the tuned slope on the right. -/
theorem match_iff (hν : 0 < ν) (hB : B ≠ 0) (hΔ : A * D - B * C ≠ 0)
    (hδ : H - ν * D / B ≠ 0) (y : ℝ) :
    (ν * A + B * y ≠ 0 ∧ robin ν A B C D y = H) ↔
      y = tuned ν A B (A * D - B * C) (H - ν * D / B) := by
  have he : B * (ν * A + B * y) * (H - ν * D / B) = -(ν ^ 2 * (A * D - B * C)) ↔
      y = tuned ν A B (A * D - B * C) (H - ν * D / B) := by
    unfold tuned
    generalize hd : H - ν * D / B = δ at hδ ⊢
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff (mul_ne_zero (pow_ne_zero _ hB) hδ)]
    constructor <;> intro h
    · field_simp
      linarith
    · field_simp at h
      linarith
  rw [← he]
  constructor
  · rintro ⟨hy, hm⟩
    rw [← hm, robin_difference hB hy, mul_div_cancel₀ _ (mul_ne_zero hB hy)]
  · intro hm
    have hy : ν * A + B * y ≠ 0 := by
      intro hz
      rw [hz, mul_zero, zero_mul] at hm
      exact (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hν.ne') hΔ)) hm.symm
    have hr := robin_difference hB hy C D
    rw [← hm, mul_comm (B * _), mul_div_cancel_right₀ _ (mul_ne_zero hB hy)] at hr
    exact ⟨hy, by linarith⟩

/-- At a regular exterior matching with nonzero mode quotient,
vanishing Love number is equivalent to the tuned Robin law. -/
theorem cancellation_iff (hν : 0 < ν) (hB : B ≠ 0) (hΔ : A * D - B * C ≠ 0)
    (hδ : H - ν * D / B ≠ 0) (hP : P ≠ 0) (hQ : H ≠ Q) (y : ℝ) :
    (ν * A + B * y ≠ 0 ∧ robin ν A B C D y ≠ Q ∧
      love P H Q (robin ν A B C D y) = 0) ↔
      y = tuned ν A B (A * D - B * C) (H - ν * D / B) := by
  rw [← match_iff hν hB hΔ hδ]
  constructor
  · rintro ⟨hy,hr,hz⟩
    unfold love at hz
    have hv := (mul_eq_zero.mp hz).resolve_left (div_ne_zero hP two_ne_zero)
    have hw := (div_eq_zero_iff.mp hv).resolve_right (sub_ne_zero.mpr hr)
    exact ⟨hy, (sub_eq_zero.mp hw).symm⟩
  · rintro ⟨hy,he⟩
    rw [he]
    exact ⟨hy, hQ, by simp [love]⟩

private theorem scaled_ratios {x z δ : ℝ} (hd : 2 * δ ≤ 1) (hx : |x - 1| ≤ δ)
    (hz : |z - 1| ≤ δ) : |x / z - 1| ≤ 4 * δ ∧ |z⁻¹ ^ 2 - 1| ≤ 6 * δ := by
  have hp : 1 / 2 ≤ z := by linarith [(abs_le.mp hz).1]
  have hzp : 0 < z := by linarith
  have he := (abs_nonneg _).trans hz
  have hi : |z⁻¹ - 1| ≤ 2 * δ := by
    rw [show z⁻¹ - 1 = (1 - z) / z by field_simp, abs_div, abs_of_pos hzp,
      abs_sub_comm, div_le_iff₀ hzp]
    linarith [mul_le_mul_of_nonneg_left hp he]
  constructor
  · rw [show x / z - 1 = (x - z) / z by field_simp, abs_div, abs_of_pos hzp, div_le_iff₀ hzp]
    have ht := abs_sub_le x 1 z
    rw [abs_sub_comm 1] at ht
    linarith [mul_le_mul_of_nonneg_left hp he]
  · have hu : |z⁻¹ + 1| ≤ 3 := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hi).1, (abs_le.mp hi).2]
    rw [show z⁻¹ ^ 2 - 1 = (z⁻¹ - 1) * (z⁻¹ + 1) by ring, abs_mul]
    linarith [mul_le_mul hi hu (abs_nonneg _) (by positivity)]

variable {K X₁ V₁ X₂ V₂ : ℝ → ℝ} {b k : ℝ}

/-- The exact pole and the exponentially small displacement. The multiplicative
error stays independent of the clamped gap, even if the gap is tiny. -/
theorem tuned_estimate (L : Layer K b k) (hν : 0 < ν)
    (h₁ : Solution K ν b 1 X₁ V₁) (h₂ : Solution K ν b 0 X₂ V₂)
    (hl : error b k 1 ≤ ν) :
    0 < X₂ b ∧ |ν * X₁ b / X₂ b - ν| ≤ 2 * error b k 1 ∧
    ∃ f : ℝ, 0 < f ∧ |f - 1| ≤ 3 * error b k 1 / ν ∧
      ∀ δ : ℝ, tuned ν (X₁ b) (X₂ b) (X₁ b * V₂ b - X₂ b * V₁ b) δ =
        -ν * X₁ b / X₂ b - (4 * ν ^ 2 * Real.exp (-(2 * ν * b)) / δ) * f := by
  have hc : |(2 : ℝ) * 0 - 1| ≤ 1 := by norm_num
  have hx := (h₁.endpoints L hν (by norm_num : |(2 : ℝ) * 1 - 1| ≤ 1) hl).1
  have hz := (h₂.endpoints L hν hc hl).1
  have hp := (h₂.slope L hν hc hl).1
  have hw := weight_pos K ν b
  have hu : 0 < scaled K ν b X₂ := by unfold scaled; positivity
  obtain ⟨hr,hi⟩ := scaled_ratios (by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith)
    hx hz
  refine ⟨hp, ?_, (scaled K ν b X₂)⁻¹ ^ 2, by positivity, ?_, ?_⟩
  · have he : ν * X₁ b / X₂ b - ν = ν * (scaled K ν b X₁ / scaled K ν b X₂ - 1) := by
      unfold scaled
      field_simp
    rw [he, abs_mul, abs_of_pos hν]
    refine (mul_le_mul_of_nonneg_left hr hν.le).trans (le_of_eq ?_)
    field_simp
    ring
  · exact hi.trans (le_of_eq (by ring))
  · intro δ
    rw [tuned, wronskian L.integrable h₁ h₂, sub_zero, mul_one, ← weight_sq K ν b, scaled]
    simp only [div_eq_mul_inv, mul_inv]
    field_simp
    ring

end TidalCamouflage.Transfer
