import TidalCamouflage.Kernel

/-!
# The slope bound from the Volterra kernel alone

The transform of a bounded kernel is at most its bound divided by
the frequency. This recovers a uniform additive bound on the slope
from a bounded reflection flow without invoking the transfer estimates.
-/

noncomputable section
namespace TidalCamouflage.Kernel

open MeasureTheory Set Filter Topology

variable {a b k ν c d M τ : ℝ} {K X V B R : ℝ → ℝ}

/-- Exact integral of the Laplace weight, without dividing by the frequency. -/
lemma weight_integral (τ a : ℝ) :
    τ*(∫ t in (0)..a, w τ t) = 1 - w τ a := by
  have hc : AbsolutelyContinuousOnInterval (w τ) 0 a := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    unfold w
    fun_prop
  have he : (∫ t in (0)..a, -τ * w τ t) = w τ a - w τ 0 := by
    rw [← hc.integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr
    intro t _
    have hd : HasDerivAt (w τ) (w τ t * -τ) t := by
      unfold w
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-τ)).exp
    exact (mul_comm _ _).trans hd.deriv.symm
  rw [intervalIntegral.integral_const_mul, show w τ 0 = 1 by simp [w]] at he
  linarith

theorem Good.transform_frequency {A : Plane → ℝ} (h : Good M A)
    (hτ : 0 < τ) (ha : 0 ≤ a) (z : ℝ) :
    |transform A τ z a| ≤ M/τ := by
  have hm := (abs_nonneg _).trans (h.bound (z,0))
  have hi : IntervalIntegrable (w τ) volume 0 a :=
    (show Continuous (w τ) by unfold w; fun_prop).intervalIntegrable _ _
  calc
    _ ≤ ∫ t in (0)..a, |w τ t*A (z,t)| :=
      intervalIntegral.abs_integral_le_integral_abs ha
    _ ≤ ∫ t in (0)..a, w τ t*M := by
      apply intervalIntegral.integral_mono_on ha
        (h.weighted_int hτ.le z le_rfl ha).abs (hi.mul_const M)
      intro t _
      rw [abs_mul, w_abs]
      exact mul_le_mul_of_nonneg_left (h.bound _) (w_pos τ t).le
    _ ≤ _ := by
      rw [intervalIntegral.integral_mul_const, le_div_iff₀ hτ,
        mul_comm _ τ, ← mul_assoc, weight_integral]
      nlinarith [(w_pos τ a).le]

lemma weight_frequency (ha : 0 < a) (hτ : 0 < τ) : w τ a ≤ (1/a)/τ := by
  unfold w
  rw [neg_mul, Real.exp_neg, ← one_div, show (1/a)/τ = 1/(a*τ) by ring]
  exact one_div_le_one_div_of_le (by positivity)
    (by rw [mul_comm]; linarith [Real.add_one_le_exp (τ*a)])

/-- Uniform decay of the reflection at the outer endpoint. -/
theorem Flow.endpoint (s : Scale a M) (h : Profile a M B)
    (hτ : 0 < τ) (r : Flow a τ B R) : |R 0| ≤ (M+4/a)/τ := by
  obtain ⟨A,hA⟩ := solve s h
  have he := residual s h hA hτ.le r 0 ⟨le_rfl,s.pos.le⟩
  rw [sub_zero] at he
  have h₁ := hA.toGood.transform_frequency hτ s.pos.le 0
  have h₂ := abs_sub_le (R 0) (transform A τ 0 a) 0
  simp only [sub_zero] at h₂
  rw [add_div, show 4/a/τ = 4*((1/a)/τ) by ring]
  linarith [weight_frequency s.pos hτ]

/-- Recover a bounded additive error in the slope from the outer reflection.
The threshold and the error constant are independent of terminal data. -/
theorem Flow.slope {y : ℝ} (s : Scale a M) (h : Profile a M B)
    (hν : 0 < ν) (r : Flow a (2*ν) B R) (he : R 0 = 2*(ν/(ν+y))-1)
    (hl : M+4/a ≤ ν) : |y-ν| ≤ 2*(M+4/a) := by
  have hr := r.endpoint s h (by positivity)
  rw [le_div_iff₀ (by positivity)] at hr
  have hhalf : |R 0| ≤ 1/2 :=
    le_of_mul_le_mul_right (by linarith) (by positivity : 0 < 2*ν)
  have hp : 1/2 ≤ 1+R 0 := by linarith [(abs_le.mp hhalf).1]
  have hid : (y-ν)*(1+R 0) = -(2*ν)*R 0 := by
    have hn : ν+y ≠ 0 := by
      intro hz
      rw [he,hz] at hhalf
      norm_num at hhalf
    rw [he]
    field_simp
    ring
  have hs := congrArg abs hid
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2*ν),
    abs_of_pos (by linarith : 0 < 1+R 0)] at hs
  linarith [mul_le_mul_of_nonneg_left hp (abs_nonneg (y-ν))]

end TidalCamouflage.Kernel
