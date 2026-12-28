import TidalCamouflage.TransferExistenceContrast
import TidalCamouflage.KernelBridgeODE

/-!
A finite-degree energy inequality. The drift cancels in the derivative
of F²−G². For the reversed adjoint this controls the product of the
two exterior matching denominators, independently of the mantle.
-/

noncomputable section
namespace TidalCamouflage.Transfer

open MeasureTheory Set Real Filter

variable {b k ν c t : ℝ} {K F G X V U W : ℝ → ℝ}

theorem Modes.balance (L : Layer K b k) (h : Modes K ν b c F G) (ht : t ∈ Icc 0 b) :
    F t ^ 2 - G t ^ 2 = 4*c*(1-c) + ∫ x in (0:ℝ)..t, 4*ν*G x^2 := by
  let D := fun x => F x*F x - G x*G x
  have hs : uIcc 0 t ⊆ uIcc 0 b := by
    rw [uIcc_of_le ht.1, uIcc_of_le L.depth.le]
    exact Icc_subset_Icc_right ht.2
  have hd : AbsolutelyContinuousOnInterval D 0 t :=
    ((h.acF.fun_mul h.acF).sub (h.acG.fun_mul h.acG)).mono hs
  have hi : (∫ x in (0:ℝ)..t, 4*ν*G x^2) = D t-D 0 := by
    rw [← hd.integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [h.ode] with x hx hx'
    obtain ⟨hf,hg⟩ := hx (hs (uIoc_subset_uIcc hx'))
    have he : HasDerivAt D (4*ν*G x^2) x := by
      exact ((hf.fun_mul hf).fun_sub (hg.fun_mul hg)).congr_deriv (by ring)
    exact he.deriv.symm
  rw [hi]
  unfold D
  rw [h.startF,h.startG]
  ring

theorem Modes.strict (L : Layer K b k) (hν : 0 < ν)
    (h : Modes K ν b c F G) (hc : c ∈ Icc (0:ℝ) 1) (ht : t ∈ Ioc 0 b) :
    G t^2 < F t^2 := by
  have hb : 0 ≤ 4*c*(1-c) :=
    mul_nonneg (mul_nonneg (by norm_num) hc.1) (sub_nonneg.mpr hc.2)
  apply sub_pos.mp
  rw [h.balance L (Ioc_subset_Icc_self ht)]
  by_cases hg : G 0 = 0
  · have hm : 4*c*(1-c) = 1 := by rw [h.startG] at hg; nlinarith
    rw [hm]
    exact add_pos_of_pos_of_nonneg one_pos (intervalIntegral.integral_nonneg ht.1.le
      (fun x _ => by positivity))
  · have hcG : ContinuousOn G (Icc 0 t) := by
      have hh := h.acG.continuousOn
      rw [uIcc_of_le L.depth.le] at hh
      exact hh.mono (Icc_subset_Icc_right ht.2)
    apply add_pos_of_nonneg_of_pos hb
    have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ => (0:ℝ)) (g := fun x => 4*ν*G x^2)
      ht.1 continuousOn_const (continuousOn_const.mul (hcG.pow 2)) (fun _ _ => by positivity)
      ⟨0,left_mem_Icc.mpr ht.1.le,by positivity⟩
    simpa using hi

theorem Modes.positive (L : Layer K b k) (hν : 0 < ν)
    (h : Modes K ν b c F G) (hc : c ∈ Icc (0:ℝ) 1) :
    |G b| < F b := by
  have hpos : 0 < F b := by
    by_contra! hle
    have hcont := h.acF.continuousOn
    rw [uIcc_of_le L.depth.le] at hcont
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' L.depth.le hcont
      (show 0 ∈ Icc (F b) (F 0) from ⟨hle,by rw [h.startF]; norm_num⟩)
    have ht' : 0 < t := ht.1.lt_of_ne (by rintro rfl; linarith [h.startF])
    nlinarith [h.strict L hν hc ⟨ht',ht.2⟩,sq_nonneg (G t)]
  nlinarith [h.strict L hν hc ⟨L.depth,le_rfl⟩,sq_abs (G b),abs_nonneg (G b)]

/-- Nonnegative inner data become strictly positive in every nonzero
layer, including the free and clamped endpoints. -/
theorem Solution.positive (L : Layer K b k) (hν : 0 < ν)
    (h : Solution K ν b c X V) (hc : c ∈ Icc (0:ℝ) 1) :
    0 < X b ∧ 0 < V b := by
  have hp := (h.modes L.integrable).positive L hν hc
  rw [abs_mul,abs_of_pos (weight_pos _ _ _)] at hp
  have hd := abs_lt.mp ((mul_lt_mul_iff_right₀ (weight_pos K ν b)).mp hp)
  constructor <;> linarith [hd.1,hd.2]

theorem Solution.product (L : Layer K b k) (hν : 0 < ν)
    (h : Solution K ν b c X V) :
    c*(1-c) * exp (∫ x in (0:ℝ)..b, K x) * exp (2*ν*b) ≤ X b*V b := by
  have he := (h.modes L.integrable).balance L (right_mem_Icc.mpr L.depth.le)
  have hn : 0 ≤ ∫ x in (0:ℝ)..b, 4*ν*(weight K ν x*(X x - V x))^2 :=
    intervalIntegral.integral_nonneg L.depth.le fun _ _ => by positivity
  have hh : c*(1-c) ≤ weight K ν b ^ 2 * (X b*V b) := by linarith
  have hw : weight K ν b ^ 2 * exp (∫ x in (0:ℝ)..b, K x) * exp (2*ν*b) = 1 := by
    rw [weight_sq,← exp_add,neg_add_cancel,exp_zero]
  apply (mul_le_mul_iff_right₀ (pow_pos (weight_pos K ν b) 2)).mp
  convert hh using 1
  linear_combination c*(1-c)*hw

theorem Layer.reverse (L : Layer K b k) : Layer (fun x => K (b-x)) b k := by
  refine ⟨L.depth,L.nonneg,?_,?_⟩
  · simpa only [sub_zero,sub_self] using (L.integrable.comp_sub_left b).symm
  · filter_upwards [((volume : Measure ℝ).measurePreserving_sub_left b
      ).quasiMeasurePreserving.ae L.bound] with x hx
    intro ht
    apply hx
    rw [uIcc_of_le L.depth.le] at ht ⊢
    exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

/-- Pair a solution with the adjoint integrated from the outer sphere.
The first-order matrix is symmetric, so the adjoint in the reversed
coordinate has precisely the same form. -/
theorem adjoint {d : ℝ} (L : Layer K b k) (h : Solution K ν b c X V)
    (g : Solution (fun x => K (b-x)) ν b d U W) :
    d * X b + (1-d) * V b = c * U b + (1-c) * W b := by
  have ha := Kernel.ac_reverse (b := b) L.depth.le (by simpa using g.acX :
    AbsolutelyContinuousOnInterval U (b-b) b)
  have ht := Kernel.ac_reverse (b := b) L.depth.le (by simpa using g.acV :
    AbsolutelyContinuousOnInterval W (b-b) b)
  let f := fun x => X x * U (b-x) + V x * W (b-x)
  have hf : AbsolutelyContinuousOnInterval f 0 b :=
    (h.acX.fun_mul ha).add (h.acV.fun_mul ht)
  have hd : ∀ᵐ x, x ∈ uIcc 0 b → HasDerivAt f 0 x := by
    filter_upwards [h.ode,((volume : Measure ℝ).measurePreserving_sub_left b
      ).quasiMeasurePreserving.ae g.ode] with x hx hy
    intro hxb
    obtain ⟨dx,dv⟩ := hx hxb
    have hz : b-x ∈ uIcc 0 b := by
      rw [uIcc_of_le L.depth.le] at hxb ⊢
      exact ⟨sub_nonneg.mpr hxb.2,sub_le_self _ hxb.1⟩
    obtain ⟨du,dw⟩ := hy hz
    have dz := (hasDerivAt_id' x).const_sub b
    apply ((dx.fun_mul (du.comp x dz)).fun_add (dv.fun_mul (dw.comp x dz))).congr_deriv
    simp only [Function.comp_apply,sub_sub_cancel]
    ring
  obtain ⟨_,hg⟩ := hf.const_of_ae_hasDerivAt_zero hd
  have he := (hg _ right_mem_uIcc).trans (hg _ left_mem_uIcc).symm
  simp only [f,sub_self,sub_zero,g.startX,g.startV,h.startX,h.startV] at he
  linarith

end TidalCamouflage.Transfer
