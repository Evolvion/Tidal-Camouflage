import TidalCamouflage.ReductionQuotient

/-!
# Equilibrium jumps

The traces of the physical derivative need not agree. The common density
term cancels in the derivative of H/w, giving a two-sided derivative with
a continuous derivative trace, even at a step to vacuum.
-/

noncomputable section
namespace TidalCamouflage.Reduction

open Filter Set Topology

variable {x χ ν ℓ : ℝ} {h v ρ E P H D : ℝ → ℝ}

/-- A one-sided derivative with a continuous trace from the open phase.
The punctured set requires differentiability only near this point. -/
structure Trace (f : ℝ → ℝ) (s : Set ℝ) (x d : ℝ) : Prop where
  side : HasDerivWithinAt f d s x
  smooth : ∀ᶠ t in 𝓝[s \ {x}] x, DifferentiableAt ℝ f t
  limit : Tendsto (deriv f) (𝓝[s \ {x}] x) (𝓝 d)

variable {f g : ℝ → ℝ} {s : Set ℝ} {u z : ℝ}

theorem Trace.divide (a : Trace f s x u) (b : Trace g s x z) (hg : g x ≠ 0) :
    Trace (quotient f g) s x ((u*g x-f x*z)/g x^2) := by
  have hf := (a.side.continuousWithinAt.mono (sdiff_subset (s := s) (t := {x}))).tendsto
  have h := (b.side.continuousWithinAt.mono (sdiff_subset (s := s) (t := {x}))).tendsto
  refine ⟨a.side.fun_div b.side hg,?_,?_⟩
  · filter_upwards [a.smooth,b.smooth,h.eventually_ne hg] with t ha hb ht
    exact ha.fun_div hb ht
  · have hl := ((a.limit.mul h).sub (hf.mul b.limit)).div (h.pow 2) (pow_ne_zero 2 hg)
    apply hl.congr'
    filter_upwards [a.smooth,b.smooth,h.eventually_ne hg] with t ha hb ht
    exact (ha.hasDerivAt.fun_div hb.hasDerivAt ht).deriv.symm

theorem Trace.join (a : Trace f (Iic x) x u) (b : Trace f (Ici x) x u) :
    HasDerivAt f u x ∧ ContinuousAt (deriv f) x := by
  have hd : HasDerivAt f u x := by
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using a.side.union b.side
  refine ⟨hd,continuousAt_iff_continuous_left_right.mpr ⟨?_,?_⟩⟩
  · apply continuousWithinAt_sdiff_self.mp
    unfold ContinuousWithinAt
    rw [hd.deriv]
    exact a.limit
  · apply continuousWithinAt_sdiff_self.mp
    unfold ContinuousWithinAt
    rw [hd.deriv]
    exact b.limit

/-- Convert the input [r H_r] to the derivative in x = log s. -/
theorem radial_jump {r h v H Ei Eo Di Do : ℝ} (hh : h ≠ 0) (hv : v ≠ 0)
    (hj : r*Do - r*Di = (Eo-Ei)*H/(h*v)) :
    r*h*Do - r*h*Di = (Eo-Ei)*H/v := by
  rw [show r*h*Do - r*h*Di = h*(r*Do - r*Di) by ring,hj]
  field_simp

/-- One-sided derivative data with E the only discontinuous background
coefficient. The outward derivative jump is the physical matching input. -/
structure Jump (H v ρ : ℝ → ℝ) (x h P Ei Eo Di Do : ℝ) : Prop where
  posV : 0 < v x
  posRho : 0 < ρ x
  hin : Trace H (Iic x) x Di
  hout : Trace H (Ici x) x Do
  vin : Trace v (Iic x) x (Ei+3*P-(h+v x)*v x)
  vout : Trace v (Ici x) x (Eo+3*P-(h+v x)*v x)
  rin : Trace ρ (Iic x) x ((h+v x)*ρ x)
  rout : Trace ρ (Ici x) x ((h+v x)*ρ x)
  matchH : Do-Di = (Eo-Ei)*H x/v x

/-- Trace of w' as an algebraic function of the density trace. -/
def wTrace (h v ρ E P : ℝ) : ℝ :=
  ((E+3*P-(h+v)*v)*ρ - v*((h+v)*ρ))/ρ^2

variable {h₀ P₀ Ei Eo Di Do : ℝ} (j : Jump H v ρ x h₀ P₀ Ei Eo Di Do)
include j

theorem Jump.w_jump :
    wTrace h₀ (v x) (ρ x) Eo P₀ - wTrace h₀ (v x) (ρ x) Ei P₀ =
      (Eo-Ei)*w v ρ x/v x := by
  have hv := j.posV.ne'
  have hr := j.posRho.ne'
  unfold wTrace w
  field_simp
  ring

theorem Jump.cancel :
    Do*w v ρ x - H x*wTrace h₀ (v x) (ρ x) Eo P₀ =
    Di*w v ρ x - H x*wTrace h₀ (v x) (ρ x) Ei P₀ := by
  linear_combination w v ρ x * j.matchH - H x * j.w_jump

/-- Both X and its actual derivative are continuous across the interface. -/
theorem Jump.regular :
    ContinuousAt (quotient H (w v ρ)) x ∧
    HasDerivAt (quotient H (w v ρ))
      ((Di*w v ρ x - H x*wTrace h₀ (v x) (ρ x) Ei P₀)/(w v ρ x)^2) x ∧
    ContinuousAt (deriv (quotient H (w v ρ))) x := by
  have hw : w v ρ x ≠ 0 := (div_pos j.posV j.posRho).ne'
  have wi : Trace (w v ρ) (Iic x) x (wTrace h₀ (v x) (ρ x) Ei P₀) :=
    j.vin.divide j.rin j.posRho.ne'
  have wo : Trace (w v ρ) (Ici x) x (wTrace h₀ (v x) (ρ x) Eo P₀) :=
    j.vout.divide j.rout j.posRho.ne'
  have xi := j.hin.divide wi hw
  have xo := j.hout.divide wo hw
  rw [j.cancel] at xo
  have hr := xi.join xo
  exact ⟨hr.1.continuousAt,hr⟩

end TidalCamouflage.Reduction
