import TidalCamouflage.KernelBasic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp

/-!
# From an absolutely continuous slope to the integrated flow

The variable increases inward. The equation for the logarithmic slope
therefore has the opposite sign from the one in outward coordinates.
All differential identities are needed only almost everywhere.
-/
open MeasureTheory Set Filter Topology

noncomputable section
namespace TidalCamouflage.Kernel

variable {a M : ℝ} {B : ℝ → ℝ} {A A₁ A₂ : Plane → ℝ}

variable {τ ν : ℝ} {R y : ℝ → ℝ}

/-- Integrating factor for the Riccati equation with arbitrary terminal data. -/
theorem Flow.of_ac (hm : Measurable R) (hac : AbsolutelyContinuousOnInterval R 0 a)
    (hb : ∀ t ∈ Icc 0 a, |R t| ≤ 1)
    (hode : ∀ᵐ t : ℝ, t ∈ Icc 0 a →
      HasDerivAt R (τ*R t + B t*(1-R t^2)) t) :
    Flow a τ B R := by
  refine ⟨hm,hb,?_⟩
  intro z hz
  let W := fun x : ℝ => Real.exp (-τ*(x-z))
  let f := fun x : ℝ => W x * (B x * (R x^2 - 1))
  have sub : uIcc z a ⊆ uIcc 0 a := by
    rw [uIcc_of_le hz.2, uIcc_of_le (hz.1.trans hz.2)]
    exact Icc_subset_Icc hz.1 le_rfl
  have hw : AbsolutelyContinuousOnInterval W z a := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    unfold W
    fun_prop
  have he : (∫ x in z..a, -f x) = W a * R a - W z * R z := by
    rw [← (hw.fun_mul (hac.mono sub)).integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hode] with x hx h
    have hxa := sub (uIoc_subset_uIcc h)
    rw [uIcc_of_le (hz.1.trans hz.2)] at hxa
    have hd : HasDerivAt W (W x * -τ) x := by
      simpa only [W, mul_one] using (((hasDerivAt_id' x).sub_const z).const_mul (-τ)).exp
    rw [(hd.fun_mul (hx hxa)).deriv]
    unfold f
    ring
  have hint : (∫ u in (0)..(a-z), Real.exp (-τ*u) * (B (z+u) * (R (z+u)^2 - 1))) =
      ∫ x in z..a, f x := by
    have hf := intervalIntegral.integral_comp_add_left (a := 0) (b := a-z) f z
    simpa only [f, W, add_sub_cancel_left, add_zero, add_sub_cancel] using hf
  have hwz : W z = 1 := by simp [W]
  rw [intervalIntegral.integral_neg, hwz] at he
  rw [hint]
  change R z = W a * R a + _
  linarith

/-- The nonnegative logarithmic slope gives a bounded reflection coefficient
and the Riccati flow with spectral parameter `2*ν`. -/
theorem Flow.of_slope (ha : 0 ≤ a) (hν : 0 < ν)
    (hm : Measurable y) (hac : AbsolutelyContinuousOnInterval y 0 a)
    (hy : ∀ t ∈ Icc 0 a, 0 ≤ y t)
    (hode : ∀ᵐ t : ℝ, t ∈ Icc 0 a →
      HasDerivAt y (y t^2 - 2*B t*y t - ν^2) t) :
    Flow a (2*ν) B (fun t => (ν - y t)/(ν + y t)) := by
  apply Flow.of_ac
  · fun_prop
  · obtain ⟨C,hC⟩ := (isCompact_uIcc.image_of_continuousOn hac.continuousOn).bddAbove
    have hmap : MapsTo y (uIcc 0 a) (Icc 0 C) := by
      intro t ht
      exact ⟨hy t (by rwa [← uIcc_of_le ha]), hC ⟨t,ht,rfl⟩⟩
    have hd : ContDiffOn ℝ 1 (fun s : ℝ => (ν-s)/(ν+s)) (Icc 0 C) := by
      apply ContDiffOn.div (f := fun s : ℝ => ν-s) (g := fun s : ℝ => ν+s)
      · fun_prop
      · fun_prop
      · intro x hx
        exact (add_pos_of_pos_of_nonneg hν hx.1).ne'
    obtain ⟨_,hl⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 C) isCompact_Icc
    exact hl.comp_absolutelyContinuousOnInterval hmap hac
  · intro t ht
    have h := hy t ht
    have hp := add_pos_of_pos_of_nonneg hν h
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul, abs_sub_le_iff]
    constructor <;> linarith
  · filter_upwards [hode] with t ht h
    have hp := (add_pos_of_pos_of_nonneg hν (hy t h)).ne'
    refine (((ht h).const_sub ν).fun_div ((ht h).const_add ν) hp).congr_deriv ?_
    field_simp
    ring

end TidalCamouflage.Kernel
