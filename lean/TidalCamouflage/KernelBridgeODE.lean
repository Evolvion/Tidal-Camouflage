import TidalCamouflage.KernelFlow
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TidalCamouflage.TransferODE

/-!
# Reflection of an absolutely continuous transfer column

The transfer equation uses outward distance, and the Riccati flow uses
inward distance. We reverse the coordinate on a closed interval and pass
to the slope only where the first component is positive. No regularity of
the original column away from the interval of definition is needed.
-/

noncomputable section
namespace TidalCamouflage.Kernel

open MeasureTheory Set Filter Topology

variable {a b k ν c d M τ : ℝ} {K X V B R : ℝ → ℝ}

/-- Reflect an absolutely continuous function by reflecting the integral
of its derivative. No choice of endpoint derivatives enters the argument. -/
lemma ac_reverse {f : ℝ → ℝ} (ha : 0 ≤ a)
    (h : AbsolutelyContinuousOnInterval f (b-a) b) :
    AbsolutelyContinuousOnInterval (fun z => f (b-z)) 0 a := by
  have hi : IntervalIntegrable (fun z => deriv f (b-z)) volume 0 a := by
    simpa using h.intervalIntegrable_deriv.symm.comp_sub_left b
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => f b) 0 a :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  refine (hc.sub (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr ?_
  intro z hz
  rw [uIcc_of_le ha] at hz
  have hsub : uIcc (b-z) b ⊆ uIcc (b-a) b := by
    rw [uIcc_of_le (sub_le_self _ hz.1), uIcc_of_le (sub_le_self _ ha)]
    exact Icc_subset_Icc (by linarith [hz.2]) le_rfl
  change f b - (∫ t in (0)..z, deriv f (b-t)) = f (b-z)
  rw [intervalIntegral.integral_comp_sub_left, sub_zero, (h.mono hsub).integral_deriv_eq_sub]
  ring

lemma ac_inv_positive {f : ℝ → ℝ} (h : AbsolutelyContinuousOnInterval f a b)
    (hf : ∀ t ∈ uIcc a b, 0 < f t) :
    AbsolutelyContinuousOnInterval (fun x => (f x)⁻¹) a b := by
  obtain ⟨x,hx,hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc h.continuousOn
  obtain ⟨y,_,hmax⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc h.continuousOn
  have hd : ContDiffOn ℝ 1 (fun t : ℝ => t⁻¹) (Icc (f x) (f y)) := by
    exact contDiffOn_id.inv (fun _ ht => ((hf x hx).trans_le ht.1).ne')
  obtain ⟨_,hl⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hmap : MapsTo f (uIcc a b) (Icc (f x) (f y)) := fun _ ht => ⟨hmin ht,hmax ht⟩
  exact hl.comp_absolutelyContinuousOnInterval hmap h

/-- An absolutely continuous slope on the collar admits a Borel representative
on the entire real line. Its extension beyond the collar is immaterial. -/
theorem flow_of_local_slope {y : ℝ → ℝ} (ha : 0 ≤ a) (hν : 0 < ν)
    (hac : AbsolutelyContinuousOnInterval y 0 a)
    (hy : ∀ z ∈ Icc 0 a, 0 ≤ y z)
    (hode : ∀ᵐ z : ℝ, z ∈ Icc 0 a →
      HasDerivAt y (y z^2 - 2*B z*y z - ν^2) z) :
    ∃ R, Flow a (2*ν) B R ∧ ∀ z ∈ Icc 0 a, R z = 2*(ν/(ν+y z))-1 := by
  classical
  let Y := (Icc 0 a).piecewise y (fun _ => 0)
  have he : EqOn Y y (Icc 0 a) := piecewise_eqOn _ _ _
  have hm : Measurable Y :=
    (show ContinuousOn y (Icc 0 a) by rw [← uIcc_of_le ha]; exact hac.continuousOn
    ).measurable_piecewise continuousOn_const measurableSet_Icc
  have hY : AbsolutelyContinuousOnInterval Y 0 a :=
    hac.congr (by rw [uIcc_of_le ha]; exact he.symm)
  have hpos : ∀ z ∈ Icc 0 a, 0 ≤ Y z := fun z hz => (he hz).symm ▸ hy z hz
  have hn (r : ℝ) : ∀ᵐ z : ℝ, z ≠ r := by
    rw [ae_iff]
    simp
  have hd : ∀ᵐ z : ℝ, z ∈ Icc 0 a →
      HasDerivAt Y (Y z^2 - 2*B z*Y z - ν^2) z := by
    filter_upwards [hode,hn 0,hn a] with z h h₀ h₁
    intro hz
    rw [he hz]
    apply (h hz).congr_of_eventuallyEq
    exact eventually_iff_exists_mem.mpr ⟨Icc 0 a,
      Icc_mem_nhds (lt_of_le_of_ne hz.1 (Ne.symm h₀)) (lt_of_le_of_ne hz.2 h₁),
      fun _ hmem => he hmem⟩
  refine ⟨_,Flow.of_slope ha hν hm hY hpos hd,?_⟩
  intro z hz
  rw [he hz]
  have hp := (add_pos_of_pos_of_nonneg hν (hy z hz)).ne'
  field_simp
  ring

/-- The nonnegative logarithmic slope on the positive part of a column. -/
theorem slopeOfPositive (ha : 0 ≤ a) (hab : a ≤ b) (hν : 0 < ν)
    (h : Transfer.Solution K ν b c X V)
    (hp : ∀ x ∈ Icc (b-a) b, 0 < X x ∧ 0 ≤ V x) :
    let u := fun z => ν*V (b-z)/X (b-z)
    AbsolutelyContinuousOnInterval u 0 a ∧ (∀ z ∈ Icc 0 a, 0 ≤ u z) ∧
    ∀ᵐ z : ℝ, z ∈ Icc 0 a → HasDerivAt u (u z^2-2*(K (b-z)/2)*u z-ν^2) z := by
  have hsub : uIcc (b-a) b ⊆ uIcc 0 b := by
    rw [uIcc_of_le (sub_le_self _ ha), uIcc_of_le (ha.trans hab)]
    exact Icc_subset_Icc (sub_nonneg.mpr hab) le_rfl
  have hmem (z : ℝ) (hz : z ∈ Icc 0 a) : b-z ∈ Icc (b-a) b :=
    ⟨by linarith [hz.2], sub_le_self _ hz.1⟩
  have hx : ∀ x ∈ uIcc (b-a) b, 0 < X x := by
    rw [uIcc_of_le (sub_le_self _ ha)]
    exact fun x hmem => (hp x hmem).1
  let y := fun x => ν * V x / X x
  have hy : AbsolutelyContinuousOnInterval y (b-a) b := by
    simpa only [y,div_eq_mul_inv] using
      ((h.acV.mono hsub).const_mul ν).fun_mul (ac_inv_positive (h.acX.mono hsub) hx)
  have hc : AbsolutelyContinuousOnInterval (fun z => y (b-z)) 0 a := ac_reverse ha hy
  dsimp only [y] at hc
  dsimp only
  refine ⟨hc,?_,?_⟩
  · intro z hz
    obtain ⟨hX,hV⟩ := hp _ (hmem z hz)
    exact div_nonneg (mul_nonneg hν.le hV) hX.le
  · filter_upwards [((volume : Measure ℝ).measurePreserving_sub_left b).quasiMeasurePreserving.ae h.ode]
      with z hODE
    intro hz
    have hm := hmem z hz
    have hX := (hp _ hm).1.ne'
    obtain ⟨dx,dv⟩ := hODE (hsub (by rwa [uIcc_of_le (sub_le_self _ ha)]))
    have hd := ((dv.const_mul ν).fun_div dx hX).comp z ((hasDerivAt_id' z).const_sub b)
    refine hd.congr_deriv ?_
    field_simp
    ring

/-- Convert the positive part of an outward solution to an inward flow.
The interval can include arbitrary jumps of the measurable drift. -/
theorem transferFlowOfPositive (ha : 0 ≤ a) (hab : a ≤ b) (hν : 0 < ν)
    (h : Transfer.Solution K ν b c X V)
    (hp : ∀ x ∈ Icc (b-a) b, 0 < X x ∧ 0 ≤ V x) :
    ∃ R, Flow a (2*ν) (fun z => K (b-z)/2) R ∧
      ∀ z ∈ Icc 0 a, R z = 2*(ν/(ν+ν*V (b-z)/X (b-z)))-1 := by
  obtain ⟨hac,hy,hode⟩ := slopeOfPositive ha hab hν h hp
  exact flow_of_local_slope ha hν hac hy hode

end TidalCamouflage.Kernel
