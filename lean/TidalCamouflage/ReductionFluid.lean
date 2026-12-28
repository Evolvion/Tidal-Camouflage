import TidalCamouflage.ReductionBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Deriving the scaled fluid equations from the physical ones

The coordinate is x = log s. The input m' = r h E is the usual radial
equation mᵣ = E in this coordinate. The density derivative is imposed only
inside a phase. The jump lemma uses one-sided data without χ.
-/

noncomputable section
namespace TidalCamouflage.Reduction

open Filter Set Topology

variable {x χ ν ℓ : ℝ} {h v ρ E P H D : ℝ → ℝ}

variable {r N m e p : ℝ → ℝ}

def weighted (r f : ℝ → ℝ) (x : ℝ) : ℝ := 4*Real.pi*(r x)^2*f x

def rho (r N : ℝ → ℝ) (x : ℝ) : ℝ := r x*N x

/-- Smooth-phase hypotheses. Only the two algebraic identities hold in
a neighborhood, as they must be differentiated. The positive branch
of h is selected by continuity. -/
structure PhysicalAt (r N m h v e p : ℝ → ℝ) (χ x : ℝ) : Prop where
  posR : 0 < r x
  posN : 0 < N x
  posH : 0 < h x
  posV : 0 < v x
  contH : ContinuousAt h x
  metric : ∀ᶠ t in 𝓝 x, h t^2 = 1 - 2*(m t/r t)
  balance : ∀ᶠ t in 𝓝 x, h t*v t = m t/r t + weighted r p t
  dr : HasDerivAt r (r x*h x) x
  dN : HasDerivAt N (N x*v x) x
  dm : HasDerivAt m (r x*h x*weighted r e x) x
  dp : HasDerivAt p (-(e x+p x)*v x) x
  de : HasDerivAt e (-χ*(e x+p x)*v x) x

variable (b : PhysicalAt r N m h v e p χ x)
include b

theorem PhysicalAt.log_lapse : HasDerivAt (fun t => Real.log (N t)) (v x) x :=
  (b.dN.log b.posN.ne').congr_deriv (mul_div_cancel_left₀ _ b.posN.ne')

theorem PhysicalAt.density :
    HasDerivAt (weighted r e) (2*h x*weighted r e x -
      χ*(weighted r e x+weighted r p x)*v x) x := by
  refine (((b.dr.fun_pow 2).const_mul (4*Real.pi)).fun_mul b.de).congr_deriv ?_
  unfold weighted
  norm_num
  ring

theorem PhysicalAt.pressure :
    HasDerivAt (weighted r p) (2*h x*weighted r p x -
      (weighted r e x+weighted r p x)*v x) x := by
  refine (((b.dr.fun_pow 2).const_mul (4*Real.pi)).fun_mul b.dp).congr_deriv ?_
  unfold weighted
  norm_num
  ring

theorem PhysicalAt.compactness :
    HasDerivAt (fun t => m t/r t) (h x*(weighted r e x - m x/r x)) x := by
  refine (b.dm.fun_div b.dr b.posR.ne').congr_deriv ?_
  have hr := b.posR.ne'
  field_simp

theorem PhysicalAt.dh : HasDerivAt h (h x*v x - weighted r e x - weighted r p x) x := by
  have hm := b.metric.self_of_nhds
  have hp := b.posH
  have hp' : 0 < 1 - 2*(m x/r x) := by rw [← hm]; positivity
  have he : h =ᶠ[𝓝 x] fun t => Real.sqrt (1 - 2*(m t/r t)) := by
    filter_upwards [b.metric, b.contH.eventually (lt_mem_nhds hp)] with t ht ht'
    exact (by rw [← ht, Real.sqrt_sq ht'.le])
  have hd := ((b.compactness.const_mul 2).const_sub 1).sqrt hp'.ne'
  refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
  rw [← hm, Real.sqrt_sq hp.le, b.balance.self_of_nhds]
  field_simp
  ring

theorem PhysicalAt.dv :
    HasDerivAt v (weighted r e x + 3*weighted r p x - (h x+v x)*v x) x := by
  have he : v =ᶠ[𝓝 x] fun t => (m t/r t + weighted r p t)/h t := by
    filter_upwards [b.balance,b.contH.eventually (lt_mem_nhds b.posH)] with t hb hp
    exact (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans hb)
  have hd := (b.compactness.fun_add b.pressure).fun_div b.dh b.posH.ne'
  refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
  have hv := b.balance.self_of_nhds
  have hh := b.posH.ne'
  rw [show m x/r x = h x*v x - weighted r p x by linarith]
  field_simp
  ring

/-- All scaled identities for the dipole calculation follow from the
smooth-phase physical equations. -/
theorem PhysicalAt.fluid :
    FluidAt h v (rho r N) (weighted r e) (weighted r p) χ x := by
  refine ⟨b.posV,mul_pos b.posR b.posN,?_,b.dh,b.dv,?_,b.density,b.pressure⟩
  · linarith [b.metric.self_of_nhds,b.balance.self_of_nhds]
  · refine (b.dr.fun_mul b.dN).congr_deriv ?_
    unfold rho
    ring

end TidalCamouflage.Reduction
