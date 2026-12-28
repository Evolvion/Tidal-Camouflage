import TidalCamouflage.Rate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
For a one-sided density contrast the first Volterra correction is a
relative error. Positive mass arbitrarily close to the interface then
suffices for a full root limit, even on a very sparse set of degrees.
-/

noncomputable section
namespace TidalCamouflage.Sampling

open MeasureTheory Real Filter
open scoped Topology

variable {g F : ℝ → ℝ} {a C E τ d t : ℝ}

/-- No power-law bound is imposed. The value at an individual jump is immaterial. -/
structure PositiveEdge (a : ℝ) (g : ℝ → ℝ) : Prop where
  width : 0 < a
  integ : IntervalIntegrable g volume 0 a
  nonneg : ∀ᵐ t : ℝ, t ∈ Set.Icc 0 a → 0 ≤ g t
  start : StartsAtZero a g

theorem PositiveEdge.abs_integral (h : PositiveEdge a g) (ht : 0 ≤ t) (ha : t ≤ a) :
    (∫ x in (0:ℝ)..t, |g x|) = ∫ x in (0:ℝ)..t, g x := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [h.nonneg] with x hx h'
  rw [Set.uIoc_of_le ht] at h'
  exact abs_of_nonneg (hx ⟨h'.1.le,h'.2.trans ha⟩)

theorem PositiveEdge.mass (h : PositiveEdge a g) (ht : 0 < t) (ha : t ≤ a) :
    0 < ∫ x in (0:ℝ)..t, g x := by
  rw [← h.abs_integral ht.le ha]
  exact h.start t ht ha

theorem PositiveEdge.lower (h : PositiveEdge a g) (hτ : 0 < τ)
    (ht : 0 < t) (ha : t ≤ a) :
    exp (-τ*t) * (∫ x in (0:ℝ)..t, g x) ≤ sample a g τ := by
  have hi := h.integ.mono_set (c := 0) (d := t) (by
    simp only [Set.uIcc_of_le h.width.le, Set.uIcc_of_le ht.le]
    exact Set.Icc_subset_Icc_right ha)
  have hc : Continuous fun x => exp (-τ*x) := by fun_prop
  rw [← intervalIntegral.integral_const_mul]
  refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl ht.le ha ?_
    (h.integ.continuousOn_mul hc.continuousOn))
  · apply intervalIntegral.integral_mono_ae_restrict ht.le (hi.const_mul _)
      (hi.continuousOn_mul hc.continuousOn)
    rw [EventuallyLE,ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h.nonneg] with x hp hx
    apply mul_le_mul_of_nonneg_right _ (hp ⟨hx.1,hx.2.trans ha⟩)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.2 (by linarith))
  · rw [EventuallyLE,ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h.nonneg] with x hp hx
    exact mul_nonneg (exp_pos _).le (hp (Set.Ioc_subset_Icc_self hx))

theorem PositiveEdge.sample_pos (h : PositiveEdge a g) (hτ : 0 < τ) :
    0 < sample a g τ :=
  (mul_pos (exp_pos _) (h.mass h.width le_rfl)).trans_le (h.lower hτ h.width le_rfl)

/-- Integration by parts with the increasing primitive of the density.
The finite upper boundary contributes with a favorable sign. -/
theorem PositiveEdge.primitive_bound (h : PositiveEdge a g) (hτ : 0 < τ) :
    sample a (fun x => ∫ y in (0:ℝ)..x, g y) τ ≤ sample a g τ / τ := by
  let J := fun x => ∫ y in (0:ℝ)..x, g y
  let W := fun x => exp (-τ*x)
  have hJ : AbsolutelyContinuousOnInterval J 0 a :=
    h.integ.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
  have hW : AbsolutelyContinuousOnInterval W 0 a := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    dsimp [W]
    fun_prop
  have hw (x : ℝ) : deriv W x = -τ * W x := by
    have hu := (((hasDerivAt_id' x).const_mul (-τ)).exp).deriv
    simpa [W,mul_comm] using hu
  have hL : sample a g τ = ∫ x in (0:ℝ)..a, W x * deriv J x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [h.integ.ae_hasDerivAt_integral] with x hx h'
    have hder : deriv J x = g x := (hx (Set.uIoc_subset_uIcc h') 0 Set.left_mem_uIcc).deriv
    rw [hder]
  rw [hL, hW.integral_mul_deriv_eq_deriv_mul hJ]
  simp_rw [hw, mul_assoc (-τ)]
  rw [intervalIntegral.integral_const_mul]
  have hzero : J 0 = 0 := by simp [J]
  have hpos : 0 < W a * J a := mul_pos (exp_pos _) (h.mass h.width le_rfl)
  rw [hzero, le_div_iff₀ hτ]
  change (∫ x in (0:ℝ)..a, W x * J x) * τ ≤ _
  linarith

theorem PositiveEdge.relative_error (h : PositiveEdge a g) (hτ : 0 < τ)
    (hC : 0 ≤ C) (hf : IntervalIntegrable F volume 0 a)
    (he : ∀ t ∈ Set.Icc 0 a, |F t - g t| ≤ C * ∫ x in (0:ℝ)..t, |g x|) :
    |sample a F τ - sample a g τ| ≤ C / τ * sample a g τ := by
  let J := fun x => ∫ y in (0:ℝ)..x, g y
  let W := fun x => exp (-τ*x)
  have hJ : ContinuousOn J (Set.uIcc 0 a) :=
    (h.integ.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc).continuousOn
  have hW : Continuous W := by unfold W; fun_prop
  have hbound : |sample a F τ - sample a g τ| ≤ C * sample a J τ := by
    unfold sample
    rw [← intervalIntegral.integral_sub (hf.continuousOn_mul hW.continuousOn)
      (h.integ.continuousOn_mul hW.continuousOn), ← Real.norm_eq_abs,
      ← intervalIntegral.integral_const_mul]
    have hi : IntervalIntegrable (fun x => C * (W x * J x)) volume 0 a :=
      (hJ.intervalIntegrable.continuousOn_mul hW.continuousOn).const_mul _
    apply intervalIntegral.norm_integral_le_of_norm_le h.width.le _ hi
    filter_upwards with x hx
    have hje : (∫ y in (0:ℝ)..x, |g y|) = J x := h.abs_integral hx.1.le hx.2
    have hle := he x (Set.Ioc_subset_Icc_self hx)
    rw [hje] at hle
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (show 0 < W x from exp_pos _),
      mul_left_comm C]
    exact mul_le_mul_of_nonneg_left hle (exp_pos _).le
  apply hbound.trans
  convert mul_le_mul_of_nonneg_left (h.primitive_bound hτ) hC using 1
  ring

/-- An endpoint error at any fixed positive depth is eventually smaller
than the leading signal divided by the rate. -/
theorem PositiveEdge.absorb (h : PositiveEdge a g) (hd : 0 < d) (B : ℝ) :
    ∀ᶠ r : ℝ in atTop, B * exp (-r*d) ≤ sample a g r / r := by
  let t := min a (d/2)
  have ht : 0 < t := lt_min h.width (half_pos hd)
  have hta : t ≤ a := min_le_left _ _
  have htd : 0 < d-t := sub_pos.mpr ((min_le_right a (d/2)).trans_lt (half_lt_self hd))
  let J := ∫ x in (0:ℝ)..t, g x
  have hJ : 0 < J := h.mass ht hta
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2*B / ((d-t)^2*J))] with r hr hbig
  apply le_trans _ (div_le_div_of_nonneg_right (h.lower hr ht hta) hr.le)
  have hpoly := pow_div_factorial_le_exp (r*(d-t)) (by positivity) 2
  norm_num [Nat.factorial] at hpoly
  have hb : B * r ≤ exp (r*(d-t))*J := by
    have := (div_le_iff₀ (by positivity : 0 < (d-t)^2*J)).mp hbig
    apply le_trans _ (mul_le_mul_of_nonneg_right hpoly hJ.le)
    nlinarith [mul_le_mul_of_nonneg_left this hr.le]
  rw [le_div_iff₀ hr]
  calc
    B * exp (-r*d) * r = exp (-r*d) * (B*r) := by ring
    _ ≤ exp (-r*d) * (exp (r*(d-t))*J) := mul_le_mul_of_nonneg_left hb (exp_pos _).le
    _ = exp (-r*t) * J := by rw [← mul_assoc, ← exp_add]; congr 2; ring

variable {l : ℕ → ℕ} {X Y : ℕ → ℝ} {R : ℝ}

/-- The relative estimate includes both the kernel correction and an
arbitrary terminal error of size at most E exp(-rate * a). -/
theorem PositiveEdge.relative (h : PositiveEdge a g) (L : Degrees l)
    (hC : 0 ≤ C) (hf : IntervalIntegrable F volume 0 a)
    (hfg : ∀ t ∈ Set.Icc 0 a, |F t - g t| ≤ C * ∫ x in (0:ℝ)..t, |g x|)
    (he : ∀ᶠ i in atTop, |X i - sample a F (rate (l i))| ≤ E * exp (-rate (l i)*a)) :
    ∀ᶠ i in atTop, |X i - sample a g (rate (l i))| ≤
      (C+1) / rate (l i) * sample a g (rate (l i)) := by
  filter_upwards [he, L.rate_tendsto.eventually (h.absorb h.width E)] with i hi hsmall
  have hτ : 0 < rate (l i) := L.rate_pos i
  apply (abs_sub_le _ _ _).trans
  refine le_trans (add_le_add (hi.trans hsmall) (h.relative_error hτ hC hf hfg)) ?_
  simp only [Function.comp_apply]
  exact le_of_eq (by ring)

/-- A positive signal at an arbitrarily flat edge beats every exponential
with a strictly positive depth. No reciprocal-sum test is needed. -/
theorem PositiveEdge.visible (h : PositiveEdge a g) (L : Degrees l)
    (hrel : ∀ᶠ i in atTop, |X i - sample a g (rate (l i))| ≤
      C / rate (l i) * sample a g (rate (l i))) {d : ℝ} (hd : 0 < d) (B : ℝ) :
    ∀ᶠ i in atTop, B * exp (-d*rate (l i)) ≤ X i := by
  filter_upwards [hrel,L.rate_tendsto.eventually (h.absorb hd B),
    L.rate_tendsto.eventually (eventually_ge_atTop (C+1))] with i hi hc hd'
  simp only [Function.comp_apply] at hc hd'
  have hr : 0 < rate (l i) := L.rate_pos i
  rw [mul_comm (-d), mul_neg, ← neg_mul] -- normalize the exponent
  have hb := (abs_le.mp hi).1
  have hpos := h.sample_pos hr
  apply le_trans hc
  have hle : sample a g (rate (l i)) / rate (l i) +
      C / rate (l i) * sample a g (rate (l i)) ≤ sample a g (rate (l i)) := by
    field_simp
    nlinarith
  linarith

theorem ordered_radius (L : Degrees l) (h : PositiveEdge a g)
    (H : Transmitted l R X Y) (hR : 0 < R)
    (hb : ∀ᶠ i in atTop, |X i| ≤ 2)
    (hrel : ∀ᶠ i in atTop, |X i - sample a g (rate (l i))| ≤
      C / rate (l i) * sample a g (rate (l i))) :
    Tendsto (root l Y) atTop (𝓝 R) := by
  apply H.tendsto L hR hb
  intro d hd
  filter_upwards [h.visible L hrel hd 4] with i hi
  exact hi.trans (le_abs_self _)

end TidalCamouflage.Sampling
