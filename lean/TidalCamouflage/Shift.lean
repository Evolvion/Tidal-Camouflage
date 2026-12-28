import TidalCamouflage.Reduction
import TidalCamouflage.FiniteRadius

/-!
The known exterior conversion from the normal form to the physical
logarithmic slope. R = s_R/M, x = log(s/s_R). The horizon is at
R exp x = 1/2. All estimates here hold at every exterior radius.
-/

noncomputable section
namespace TidalCamouflage

open Real Set Transfer

namespace Schwarzschild

variable {R x : ℝ}

/-- The shift −q'/(2q) in the Schwarzschild exterior. -/
def shift (R x : ℝ) : ℝ := 3/2 + 3 / (4*(R*exp x)^2-1)

theorem denominator (hR : 1/2 < R) (hx : 0 ≤ x) :
    0 < 4*(R*exp x)^2-1 := by
  have hr : 0 < R := by linarith
  have hl := le_mul_of_one_le_right hr.le (one_le_exp hx)
  nlinarith

theorem bounds (hR : 1/2 < R) (hx : 0 ≤ x) :
    0 < shift R x ∧ shift R x ≤ shift R 0 := by
  have hd := denominator hR hx
  have hr : 0 < R := by linarith
  have hd' := denominator hR le_rfl
  simp only [exp_zero,mul_one] at hd'
  simp only [shift,exp_zero,mul_one]
  refine ⟨by positivity,add_le_add_right (div_le_div_of_nonneg_left (by norm_num) hd' ?_) _⟩
  have hl := le_mul_of_one_le_right hr.le (one_le_exp hx)
  nlinarith

theorem potential_eq (hR : 1/2 < R) (hx : 0 ≤ x) :
    potential R x = 60*(R*exp x)^2 / (4*(R*exp x)^2-1)^2 := by
  have hr : 0 < R := by linarith
  have ht := denominator hR hx
  have he : vacuumRadius (R*exp x) = (4*(R*exp x)^2-1)/(4*(R*exp x)) := by
    unfold vacuumRadius
    field_simp
  rw [potential,he]
  field_simp
  ring

theorem square (hR : 1/2 < R) (hx : 0 ≤ x) :
    shift R x ^ 2 = 9/4 + 3/5 * potential R x := by
  rw [shift,potential_eq hR hx]
  have ht := denominator hR hx
  generalize hs : 4*(R*exp x)^2-1 = d at ht ⊢
  field_simp
  rw [← hs]
  ring

theorem derivative (hR : 1/2 < R) (hx : 0 ≤ x) :
    HasDerivAt (shift R) (shift R x^2-9/4-potential R x) x := by
  have ht := denominator hR hx
  have h := ((((Real.hasDerivAt_exp x).const_mul R).fun_pow 2).const_mul 4).sub_const 1
  refine (((h.inv ht.ne').const_mul 3).const_add (3/2:ℝ)).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · rw [square hR hx,potential_eq hR hx]
    field_simp
    ring
  · filter_upwards with t
    simp [shift, div_eq_mul_inv]


/-- With Schwarzschild h and lapse gradient v the shift is exactly K/2. -/
theorem match_drift {h v : ℝ} (hR : 1/2 < R) (hx : 0 ≤ x)
    (hh : 0 < h) (hv : 0 < v) (hg : h^2 + 2*h*v = 1)
    (hV : potential R x = 15*v^2/4) :
    shift R x = Reduction.drift h v 0 0/2 := by
  have he := square hR hx
  rw [hV] at he
  have hp := (bounds hR hx).1
  simp only [Reduction.drift,mul_zero,add_zero,zero_div,sub_zero]
  nlinarith

end Schwarzschild
end TidalCamouflage
