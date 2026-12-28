import TidalCamouflage.Energy

/-!
Sharp interval for a specified fluid mantle and a profile-independent
upper bound on its width. No large-degree threshold, bound on the drift
size or information on the deeper solution occurs in the final estimate.
-/

noncomputable section
namespace TidalCamouflage.Transfer

open MeasureTheory Set Real Filter

variable {b k ν c c₁ c₂ P H Q : ℝ} {K X V X₁ X₂ V₁ V₂ : ℝ → ℝ}

/-- The datum obtained at a single angular degree. -/
def Layer.datum (A : Layer K b k) (ν P H Q c : ℝ) :=
  love P H Q (A.surfaceSlope ν c)

def Layer.den (A : Layer K b k) (ν Q c : ℝ) :=
  ν * (A.output ν c).2 - Q * (A.output ν c).1

theorem Layer.den_pos (A : Layer K b k) (hν : 0 < ν)
    (hq : Q < 0) (hc : c ∈ Icc (0:ℝ) 1) : 0 < A.den ν Q c := by
  obtain ⟨X,V,h⟩ := A.exists_solution ν c
  obtain ⟨hx,hv⟩ := h.positive A hν hc
  rw [den,h.output_eq A]
  exact sub_pos.mpr ((mul_neg_of_neg_of_pos hq hx).trans (mul_pos hν hv))

/-- Determinant formula for two arbitrary passive inner data. -/
theorem Layer.exact_contrast (A : Layer K b k) (hν : 0 < ν)
    (hq : Q < 0) (hc₁ : c₁ ∈ Icc (0:ℝ) 1) (hc₂ : c₂ ∈ Icc (0:ℝ) 1) :
    A.datum ν P H Q c₁ - A.datum ν P H Q c₂ =
      (P/2*(H-Q)) * ν * exp (∫ x in (0:ℝ)..b, K x) * (c₁-c₂) /
        (A.den ν Q c₁ * A.den ν Q c₂) := by
  obtain ⟨X₁,V₁,h₁⟩ := A.exists_solution ν c₁
  obtain ⟨X₂,V₂,h₂⟩ := A.exists_solution ν c₂
  obtain ⟨hx,hv⟩ := h₁.positive A hν hc₁
  obtain ⟨hu,hw⟩ := h₂.positive A hν hc₂
  have he : ν*V₁ b-Q*X₁ b ≠ 0 :=
    (sub_pos.mpr ((mul_neg_of_neg_of_pos hq hx).trans (mul_pos hν hv))).ne'
  have hf : ν*V₂ b-Q*X₂ b ≠ 0 :=
    (sub_pos.mpr ((mul_neg_of_neg_of_pos hq hu).trans (mul_pos hν hw))).ne'
  have hd : ν*V₁ b/X₁ b ≠ Q := (hq.trans (by positivity)).ne'
  have hg : ν*V₂ b/X₂ b ≠ Q := (hq.trans (by positivity)).ne'
  simp only [datum,den,h₁.output_eq A,h₂.output_eq A,h₁.surfaceSlope_eq A,h₂.surfaceSlope_eq A]
  rw [love_difference P H hd hg, div_sub' (b:=Q) hx.ne', div_sub' (b:=Q) hu.ne',
    mul_comm (X₁ b) Q, mul_comm (X₂ b) Q]
  field_simp
  linear_combination P*(H-Q) * wronskian A.integrable h₁ h₂

/-- The clamped and free matching denominators are the two components of
one adjoint solution with known positive initial data. -/
theorem Layer.den_product (A : Layer K b k) (hν : 0 < ν) (hq : Q < 0) :
    ν * (-Q) * exp (∫ x in (0:ℝ)..b, K x) * exp (2*ν*b) ≤
      A.den ν Q 1 * A.den ν Q 0 := by
  let d := -Q / (ν-Q)
  have hn : 0 < ν-Q := sub_pos.mpr (hq.trans hν)
  obtain ⟨U,W,g⟩ := A.reverse.exists_solution ν d
  have he (c : ℝ) : A.den ν Q c = (ν-Q)*(c*U b+(1-c)*W b) := by
    obtain ⟨X,V,h⟩ := A.exists_solution ν c
    rw [den,h.output_eq A,← adjoint A h g]
    dsimp only [d]
    field_simp
    ring
  have hp := g.product A.reverse hν
  rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero] at hp
  rw [he 1,he 0]
  simp only [one_mul,sub_self,zero_mul,sub_zero,add_zero,zero_add]
  have hid : ν * (-Q) = (ν-Q)^2 * (d*(1-d)) := by
    unfold d
    field_simp
    ring
  rw [hid]
  convert mul_le_mul_of_nonneg_left hp (sq_nonneg (ν-Q)) using 1 <;> ring

/-- The clamped and free data delimit the exact attainable interval. -/
theorem Layer.monotone (A : Layer K b k) (hν : 0 < ν)
    (hq : Q < 0) (hw : 0 < P/2*(H-Q)) : StrictMonoOn (A.datum ν P H Q) (Icc 0 1) := by
  intro u hu v hv h
  apply sub_pos.mp
  rw [A.exact_contrast hν hq hv hu]
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr h))
    (mul_pos (A.den_pos hν hq hv) (A.den_pos hν hq hu))

/-- The largest possible absolute difference is achieved by the endpoints. -/
theorem Layer.range_bound (A : Layer K b k) (hν : 0 < ν)
    (hq : Q < 0) (hw : 0 < P/2*(H-Q)) (hc₁ : c₁ ∈ Icc (0:ℝ) 1) (hc₂ : c₂ ∈ Icc (0:ℝ) 1) :
    |A.datum ν P H Q c₁ - A.datum ν P H Q c₂| ≤
      A.datum ν P H Q 1 - A.datum ν P H Q 0 := by
  have hm := (A.monotone hν hq hw).monotoneOn
  have hb (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :=
    And.intro (hm (left_mem_Icc.mpr zero_le_one) hx hx.1)
              (hm hx (right_mem_Icc.mpr zero_le_one) hx.2)
  rw [abs_le]
  constructor <;> linarith [(hb _ hc₁).1,(hb _ hc₁).2,(hb _ hc₂).1,(hb _ hc₂).2]

/-- The width of the full passive range at zero depth. -/
def vacuumWidth (P H Q : ℝ) : ℝ := P/2*(H-Q)/(-Q)

/-- At every positive degree, the contraction factor is at most
exp(−2νb), with no dependence on the profile or its drift bound. -/
theorem Layer.width (A : Layer K b k) (hν : 0 < ν)
    (hq : Q < 0) (hw : 0 < P/2*(H-Q)) :
    A.datum ν P H Q 1 - A.datum ν P H Q 0 ≤ vacuumWidth P H Q * exp (-(2*ν*b)) := by
  rw [A.exact_contrast hν hq (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one),
    sub_zero,mul_one]
  have hn := neg_pos.mpr hq
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (A.den_product hν hq)).trans ?_
  unfold vacuumWidth
  rw [exp_neg]
  exact le_of_eq (by field_simp)

/-- Direct bound on the signed observed contrast, including an absolute
measurement error. It uses no estimate for how large the degree is. -/
theorem Layer.noisy (A : Layer K b k) (hν : 0 < ν)
    (hq : Q < 0) (hw : 0 < P/2*(H-Q)) (hc₁ : c₁ ∈ Icc (0:ℝ) 1) (hc₂ : c₂ ∈ Icc (0:ℝ) 1)
    {data σ : ℝ} (he : |data - (A.datum ν P H Q c₁ - A.datum ν P H Q c₂)| ≤ σ) :
    |data| - σ ≤ vacuumWidth P H Q * exp (-(2*ν*b)) := by
  have hh := (abs_sub_abs_le_abs_sub _ _).trans he
  linarith [(A.range_bound hν hq hw hc₁ hc₂).trans (A.width hν hq hw)]

end TidalCamouflage.Transfer
