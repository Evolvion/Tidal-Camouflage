import TidalCamouflage.TransferExterior

/-!
# Horizon branch on a fixed inner interval

In the surface-based coordinate, the horizon mode extends to the left of zero.
A single interval of fixed length on which that mode is positive and growing
suffices to bound its logarithmic slope. The estimate does not depend on
the size of the inner logarithmic slope.
-/

noncomputable section
namespace TidalCamouflage.Transfer

open Set Real

/-- A fixed interval of the regular Schwarzschild branch before the surface,
in the same Schrödinger variables as `Vacuum`. -/
structure HorizonWindow (V P P' : ℝ → ℝ) (n a B : ℝ) : Prop where
  depth : 0 < a
  nonneg : 0 ≤ B
  bound : ∀ x ∈ Icc (-a) 0, 0 ≤ V x ∧ V x ≤ B
  positive : ∀ x ∈ Icc (-a) 0, 0 < P x
  initial : 0 ≤ P' (-a)
  ode : ∀ x ∈ Icc (-a) 0, HasDerivAt P (P' x) x ∧
    HasDerivAt P' (((n / 2)^2 + V x) * P x) x

variable {V P P' Q Q' : ℝ → ℝ} {ν a B C J R : ℝ} {n : ℕ}

private theorem grows {f df : ℝ → ℝ}
    (hd : ∀ x ∈ Icc (-a) 0, HasDerivAt f (df x) x)
    (hp : ∀ x ∈ Icc (-a) 0, 0 ≤ df x) : MonotoneOn f (Icc (-a) 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact hp x (interior_subset hx)

/-- Explicit bound independent of the degree. -/
def horizonError (a B : ℝ) : ℝ := 4 / a + 2 * (B + 9 / 4)

theorem HorizonWindow.slope (h : HorizonWindow V P P' n a B)
    (hn : (n : ℝ)^2 = 4 * ν^2 + 9) (hν : 1 ≤ ν) (ha : 1 ≤ ν * a) :
    |P' 0 / P 0 - ν| ≤ horizonError a B := by
  have hb := h.depth
  have hk := h.nonneg
  have hp : 0 < ν := by linarith
  have hL : -a ∈ Icc (-a) 0 := left_mem_Icc.mpr (by linarith)
  have hR : (0 : ℝ) ∈ Icc (-a) 0 := right_mem_Icc.mpr (by linarith)
  have hP := h.positive 0 hR
  have hv := grows (a := a) (fun x hx => (h.ode x hx).2) (fun x hx =>
    mul_nonneg (add_nonneg (sq_nonneg _) (h.bound x hx).1) (h.positive x hx).le)
  have hv' (x : ℝ) (hx : x ∈ Icc (-a) 0) : 0 ≤ P' x :=
    h.initial.trans (hv hL hx hx.1)
  have hu := grows (a := a) (fun x hx => (h.ode x hx).1) hv'
  let G := fun x => exp (ν * x) * (P' x - ν * P x)
  let W := fun x => 9 / 4 + V x
  have dg (x : ℝ) (hx : x ∈ Icc (-a) 0) :
      HasDerivAt G (exp (ν * x) * (W x * P x)) x := by
    obtain ⟨du,dv⟩ := h.ode x hx
    refine ((((hasDerivAt_id' x).const_mul ν).exp).fun_mul
      (dv.fun_sub (du.const_mul ν))).congr_deriv ?_
    unfold W
    linear_combination exp (ν * x) * P x / 4 * hn
  have hg := grows dg (fun x hx => mul_nonneg (exp_pos _).le
    (mul_nonneg (add_nonneg (by norm_num) (h.bound x hx).1) (h.positive x hx).le))
  have h₁ := hg hL hR hL.2
  simp only [G, mul_zero, exp_zero, one_mul, mul_neg] at h₁
  have hw : ν * exp (-(ν * a)) ≤ 1 / a := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) hb]
    linarith [add_one_le_exp (ν * a)]
  have hw' : exp (-(ν * a)) ≤ 1 / 2 := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (ν * a)]
  have hlow : -(1 / a) * P 0 ≤ P' 0 - ν * P 0 := by
    have hu' := mul_le_mul hw (hu hL hR hL.2) (h.positive _ hL).le (by positivity)
    linarith [mul_nonneg (exp_pos (-(ν * a))).le h.initial]
  let D := (9 / 4 + B) * P 0
  have hd : 0 ≤ D := by unfold D; positivity
  have dd (x : ℝ) (hx : x ∈ Icc (-a) 0) :
      HasDerivAt (fun z => D * exp (ν * z) - G z)
        (exp (ν * x) * (ν * D - W x * P x)) x := by
    refine ((((hasDerivAt_id' x).const_mul ν).exp.const_mul D).fun_sub
      (dg x hx)).congr_deriv ?_
    ring
  have hde := grows dd (fun x hx => by
    refine mul_nonneg (exp_pos _).le (sub_nonneg.mpr ?_)
    have ht : W x * P x ≤ D :=
      mul_le_mul (add_le_add_right (h.bound x hx).2 _) (hu hx hR hx.2)
        (h.positive _ hx).le (by positivity)
    exact ht.trans (le_mul_of_one_le_left hd hν))
  have h₂ := hde hL hR hL.2
  simp only [G, mul_zero, exp_zero, one_mul, mul_neg] at h₂
  have high : P' 0 - ν * P 0 ≤ (2 / a + 2 * (9 / 4 + B)) * P 0 := by
    rcases le_total (P' 0 - ν * P 0) 0 with hs | hs
    · exact hs.trans (by positivity)
    have hf := mul_le_mul_of_nonneg_left (hv hL hR hL.2) (exp_pos (-(ν * a))).le
    have hu' := mul_le_mul_of_nonneg_right hw' hs
    have hg' := mul_le_mul_of_nonneg_right hw hP.le
    have hd' := mul_nonneg hd (exp_pos (-(ν * a))).le
    unfold D at h₂ hd'
    have hpos := mul_nonneg (exp_pos (-(ν * a))).le
      (mul_nonneg hp.le (h.positive _ hL).le)
    rw [show 2 / a = 2 * (1 / a) by ring]
    linarith
  rw [show P' 0 / P 0 - ν = (P' 0 - ν * P 0) / P 0 by field_simp, abs_div,
    abs_of_pos hP, div_le_iff₀ hP, abs_le]
  unfold horizonError
  rw [show 4 / a = 4 * (1 / a) by ring]
  rw [show 2 / a = 2 * (1 / a) by ring] at high
  have ht : 0 < 1 / a * P 0 := by positivity
  constructor <;> linarith [mul_nonneg hk hP.le]

/-- Uniform exterior error from the potential envelopes, window depth and
the geometric derivative shift at the surface. -/
def vacuumError (a B C J : ℝ) : ℝ := 24 * exteriorBudget C J (horizonError a B + |J|)

/-- All three exterior estimates from mode equations and their normalizations.
The bounds on the horizon branch are just signs on a fixed inner interval. -/
theorem Vacuum.estimates (h : Vacuum V P P' Q Q' n C) (hR : 0 < R)
    (w : HorizonWindow V P P' n a B) (hn : (n : ℝ)^2 = 4 * ν^2 + 9)
    (hν : 1 ≤ ν) (ha : 1 ≤ ν * a) (hl : vacuumError a B C J ≤ ν) :
    Exterior ν n R (R ^ n * (P 0 / Q 0)) (P' 0 / P 0 + J) (Q' 0 / Q 0 + J)
      (vacuumError a B C J) := by
  have hc := (h.envelope 0 le_rfl).1.trans (h.envelope 0 le_rfl).2
  simp only [mul_zero, neg_zero, exp_zero, mul_one] at hc
  have hp := w.positive 0 (right_mem_Icc.mpr (neg_nonpos.mpr w.depth.le))
  have hs : |P' 0 / P 0 + J - ν| ≤ horizonError a B + |J| := by
    rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add (w.slope hn hν ha) le_rfl)
  unfold vacuumError at hl ⊢
  refine h.exterior hR (by linarith) hn hc ?_ hs (by linarith)
  rw [add_sub_cancel_right, div_mul_cancel₀ _ hp.ne']

end TidalCamouflage.Transfer
