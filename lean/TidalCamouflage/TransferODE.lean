import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mantle transfer with a measurable coefficient

The independent variable is outward log isotropic radius, measured from the inner edge.
We use the first-order system for the column `(X,V)`, with `V = X'/ν`.
No differentiability across a jump of the coefficient is required.
-/

noncomputable section
namespace TidalCamouflage.Transfer

open Set Filter MeasureTheory

/-- A fixed positive-depth mantle with an essential bound on its drift. -/
structure Layer (K : ℝ → ℝ) (b k : ℝ) : Prop where
  depth : 0 < b
  nonneg : 0 ≤ k
  integrable : IntervalIntegrable K volume 0 b
  bound : ∀ᵐ x, x ∈ uIcc 0 b → |K x| ≤ k

/-- The clamped and free transfer columns have `c = 0` and `c = 1` respectively.
The function `V` is the scaled derivative of `X`. -/
structure Solution (K : ℝ → ℝ) (ν b c : ℝ) (X V : ℝ → ℝ) : Prop where
  acX : AbsolutelyContinuousOnInterval X 0 b
  acV : AbsolutelyContinuousOnInterval V 0 b
  startX : X 0 = c
  startV : V 0 = 1 - c
  ode : ∀ᵐ x, x ∈ uIcc 0 b →
    HasDerivAt X (ν * V x) x ∧ HasDerivAt V (ν * X x + K x * V x) x

variable {K X V X₁ X₂ V₁ V₂ : ℝ → ℝ} {ν b k c c₁ c₂ : ℝ}

/-- The two columns generate a solution for every normalized inner datum. -/
theorem Solution.combine (h₁ : Solution K ν b 1 X₁ V₁)
    (h₂ : Solution K ν b 0 X₂ V₂) (c : ℝ) :
    Solution K ν b c (fun x => c * X₁ x + (1 - c) * X₂ x)
      (fun x => c * V₁ x + (1 - c) * V₂ x) := by
  refine ⟨(h₁.acX.const_mul c).add (h₂.acX.const_mul (1 - c)),
    (h₁.acV.const_mul c).add (h₂.acV.const_mul (1 - c)), ?_, ?_, ?_⟩
  · simp [h₁.startX, h₂.startX]
  · simp [h₁.startV, h₂.startV]
  filter_upwards [h₁.ode, h₂.ode] with x p q
  intro hx
  obtain ⟨pX,pV⟩ := p hx
  obtain ⟨qX,qV⟩ := q hx
  exact ⟨((pX.const_mul c).fun_add (qX.const_mul (1 - c))).congr_deriv (by ring),
    ((pV.const_mul c).fun_add (qV.const_mul (1 - c))).congr_deriv (by ring)⟩

private theorem exp_ac {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 b) :
    AbsolutelyContinuousOnInterval (fun x => Real.exp (f x)) 0 b := by
  obtain ⟨_, hl⟩ := Real.contDiff_exp.locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact (isCompact_uIcc.image_of_continuousOn hf.continuousOn)
  exact hl.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hf

/-- Abel's identity, including the small factor `c₁-c₂` exactly.
Setting `c₁=1` and `c₂=0` gives the determinant of the transfer matrix. -/
theorem wronskian (hi : IntervalIntegrable K volume 0 b)
    (h₁ : Solution K ν b c₁ X₁ V₁) (h₂ : Solution K ν b c₂ X₂ V₂) :
    X₁ b * V₂ b - X₂ b * V₁ b = Real.exp (∫ x in (0 : ℝ)..b, K x) * (c₁ - c₂) := by
  let W := fun x => Real.exp (-(∫ z in (0 : ℝ)..x, K z))
  let D := fun x => X₁ x * V₂ x - X₂ x * V₁ x
  have hw : AbsolutelyContinuousOnInterval W 0 b :=
    exp_ac (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).neg
  have hd : AbsolutelyContinuousOnInterval D 0 b :=
    (h₁.acX.mul h₂.acV).sub (h₂.acX.mul h₁.acV)
  have hz : ∀ᵐ x, x ∈ uIcc 0 b → HasDerivAt (fun z => W z * D z) 0 x := by
    filter_upwards [hi.ae_hasDerivAt_integral, h₁.ode, h₂.ode] with x h p q
    intro hx
    obtain ⟨pX,pV⟩ := p hx
    obtain ⟨qX,qV⟩ := q hx
    have hu := (h hx 0 left_mem_uIcc).neg.exp
    refine (hu.fun_mul ((pX.fun_mul qV).fun_sub (qX.fun_mul pV))).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  obtain ⟨_, hconst⟩ := (hw.fun_mul hd).const_of_ae_hasDerivAt_zero hz
  have he := (hconst b right_mem_uIcc).trans (hconst 0 left_mem_uIcc).symm
  simp only [W, D, intervalIntegral.integral_same, inv_one, Real.exp_zero, one_mul,
    h₁.startX, h₂.startX, h₁.startV, h₂.startV, Real.exp_neg] at he
  rw [← mul_inv_cancel_left₀ (Real.exp_pos (∫ x in (0 : ℝ)..b, K x)).ne'
    (X₁ b * V₂ b - X₂ b * V₁ b), he]
  ring

/-- Inverse common growth factor, including the inverse square root of the determinant. -/
def weight (K : ℝ → ℝ) (ν x : ℝ) : ℝ :=
  Real.exp (-ν * x - (1 / 2) * ∫ z in (0 : ℝ)..x, K z)

theorem weight_pos (K : ℝ → ℝ) (ν x : ℝ) : 0 < weight K ν x := Real.exp_pos _

theorem weight_sq (K : ℝ → ℝ) (ν b : ℝ) :
    weight K ν b ^ 2 * Real.exp (∫ x in (0 : ℝ)..b, K x) = Real.exp (-(2 * ν * b)) := by
  rw [weight, sq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Twice the growing and decaying amplitudes after removing the common growth. -/
structure Modes (K : ℝ → ℝ) (ν b c : ℝ) (F G : ℝ → ℝ) : Prop where
  acF : AbsolutelyContinuousOnInterval F 0 b
  acG : AbsolutelyContinuousOnInterval G 0 b
  startF : F 0 = 1
  startG : G 0 = 2 * c - 1
  ode : ∀ᵐ x, x ∈ uIcc 0 b →
    HasDerivAt F (-(K x / 2) * G x) x ∧
    HasDerivAt G (-(2 * ν) * G x - K x / 2 * F x) x

theorem Solution.modes (h : Solution K ν b c X V) (hi : IntervalIntegrable K volume 0 b) :
    Modes K ν b c (fun x => weight K ν x * (X x + V x))
      (fun x => weight K ν x * (X x - V x)) := by
  have lin : AbsolutelyContinuousOnInterval (fun x => -ν * x) 0 b := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    fun_prop
  have hw : AbsolutelyContinuousOnInterval (weight K ν) 0 b :=
    exp_ac (lin.sub ((hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).const_mul
      (1 / 2)))
  refine ⟨hw.mul (h.acX.add h.acV), hw.mul (h.acX.sub h.acV), ?_, ?_, ?_⟩
  · simp [weight, h.startX, h.startV]
  · simp only [weight, mul_zero, intervalIntegral.integral_same, sub_zero, Real.exp_zero,
      one_mul, h.startX, h.startV]
    ring
  filter_upwards [hi.ae_hasDerivAt_integral, h.ode] with x p q
  intro hx
  obtain ⟨qX,qV⟩ := q hx
  have dw : HasDerivAt (weight K ν) (weight K ν x * (-ν - 1 / 2 * K x)) x := by
    refine (((hasDerivAt_id' x).const_mul (-ν)).fun_sub
      ((p hx 0 left_mem_uIcc).const_mul (1 / 2))).exp.congr_deriv ?_
    simp only [weight, mul_one]
  exact ⟨(dw.fun_mul (qX.fun_add qV)).congr_deriv (by ring),
    (dw.fun_mul (qX.fun_sub qV)).congr_deriv (by ring)⟩

end TidalCamouflage.Transfer
