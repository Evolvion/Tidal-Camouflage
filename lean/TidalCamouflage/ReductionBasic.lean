import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dipole solution of the monic static electric equation

The independent variable is outward log isotropic radius, so all primes are
ordinary derivatives in this variable. A monic equation is stated for a pair
of functions (amplitude, first derivative). The degree-one substitution
uses the background equations only, with no hypothesis about the tide.
-/

noncomputable section
namespace TidalCamouflage.Reduction

open Filter Set Topology

variable {x χ ν ℓ : ℝ} {h v ρ E P H D : ℝ → ℝ}

/-- Pointwise first-order system for H'' + A H' + U H = 0. -/
structure Monic (H D : ℝ → ℝ) (A U x : ℝ) : Prop where
  first : HasDerivAt H (D x) x
  second : HasDerivAt D (-A*D x - U*H x) x

/-- Monic zeroth-order coefficient. The symbol χ denotes dε/dp on a
smooth phase. In particular the derivative term is absent in vacuum. -/
def coefficient (E P v χ ℓ : ℝ) : ℝ :=
  5*E+9*P+χ*(E+P)-4*v^2-ℓ*(ℓ+1)

def drift (h v E P : ℝ) : ℝ := 3*(h+v)-2*(E+3*P)/v

def w (v ρ : ℝ → ℝ) (x : ℝ) : ℝ := v x / ρ x

def q (v ρ : ℝ → ℝ) (x : ℝ) : ℝ := v x^2 / ρ x

def numerator (h v E P : ℝ → ℝ) (x : ℝ) : ℝ :=
  E x + 3*P x - 2*(h x+v x)*v x

def wPrime (h v ρ E P : ℝ → ℝ) (x : ℝ) : ℝ :=
  numerator h v E P x / ρ x

/-- The state and its first derivatives at a smooth point. The algebraic
constraint eliminates the mass in favor of h, v and P. -/
structure FluidAt (h v ρ E P : ℝ → ℝ) (χ x : ℝ) : Prop where
  posV : 0 < v x
  posRho : 0 < ρ x
  constraint : h x^2 + 2*h x*v x = 1 + 2*P x
  dh : HasDerivAt h (h x*v x - E x - P x) x
  dv : HasDerivAt v (E x + 3*P x - (h x+v x)*v x) x
  dρ : HasDerivAt ρ ((h x+v x)*ρ x) x
  dE : HasDerivAt E (2*h x*E x - χ*(E x+P x)*v x) x
  dP : HasDerivAt P (2*h x*P x - (E x+P x)*v x) x

variable (b : FluidAt h v ρ E P χ x)
include b

theorem FluidAt.w_pos : 0 < w v ρ x := div_pos b.posV b.posRho

theorem FluidAt.q_pos : 0 < q v ρ x := div_pos (pow_pos b.posV 2) b.posRho

theorem FluidAt.dw : HasDerivAt (w v ρ) (wPrime h v ρ E P x) x := by
  refine (b.dv.fun_div b.dρ b.posRho.ne').congr_deriv ?_
  unfold wPrime numerator
  have hr := b.posRho.ne'
  field_simp
  ring

/-- Multiplying w' by ρ removes the first derivative term in the dipole
equation. The constraint supplies precisely the constant 2. -/
theorem FluidAt.dNumerator : HasDerivAt (numerator h v E P)
    (-coefficient (E x) (P x) (v x) χ 1 * v x) x := by
  have dA := (b.dh.fun_add b.dv).congr_deriv
    (show _ = 2*P x - v x^2 by ring)
  refine ((b.dE.fun_add (b.dP.const_mul 3)).fun_sub
    ((dA.const_mul 2).fun_mul b.dv)).congr_deriv ?_
  unfold coefficient
  linear_combination 2 * v x * b.constraint

theorem FluidAt.dipole : Monic (w v ρ) (wPrime h v ρ E P)
    (h x+v x) (coefficient (E x) (P x) (v x) χ 1) x := by
  refine ⟨b.dw, (b.dNumerator.fun_div b.dρ b.posRho.ne').congr_deriv ?_⟩
  have hr := b.posRho.ne'
  unfold wPrime w
  field_simp
  ring

/-- The first-derivative coefficient after substituting H = w X. -/
theorem FluidAt.drift_eq :
    -(h x+v x) - 2*wPrime h v ρ E P x / w v ρ x = drift (h x) (v x) (E x) (P x) := by
  have hr := b.posRho.ne'
  have hv := b.posV.ne'
  unfold drift wPrime numerator w
  field_simp
  ring

theorem FluidAt.dq :
    HasDerivAt (q v ρ) (-drift (h x) (v x) (E x) (P x) * q v ρ x) x := by
  refine ((b.dv.fun_pow 2).fun_div b.dρ b.posRho.ne').congr_deriv ?_
  have hr := b.posRho.ne'
  have hv := b.posV.ne'
  unfold drift q
  norm_num
  field_simp
  ring

theorem FluidAt.log_q :
    HasDerivAt (fun t => Real.log (q v ρ t)) (-drift (h x) (v x) (E x) (P x)) x :=
  (b.dq.log b.q_pos.ne').congr_deriv (mul_div_cancel_right₀ _ b.q_pos.ne')

end TidalCamouflage.Reduction
