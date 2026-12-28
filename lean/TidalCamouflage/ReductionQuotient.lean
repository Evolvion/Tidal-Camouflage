import TidalCamouflage.ReductionBasic

/-!
# Reduction to divergence form and the Riccati equation

The division by the dipole is independent of the sign of the physical
perturbation. Only the final logarithmic slope requires a nonzero amplitude.
-/

noncomputable section
namespace TidalCamouflage.Reduction

open Filter Set Topology

variable {x χ ν ℓ : ℝ} {h v ρ E P H D : ℝ → ℝ}

def quotient (H W : ℝ → ℝ) (x : ℝ) : ℝ := H x / W x

def quotientPrime (H D W W' : ℝ → ℝ) (x : ℝ) : ℝ :=
  (D x - W' x * quotient H W x) / W x

structure Reduced (X U : ℝ → ℝ) (ν K x : ℝ) : Prop where
  first : HasDerivAt X (U x) x
  second : HasDerivAt U (ν^2 * X x + K * U x) x

/-- Eliminate a nonvanishing comparison solution from two monic equations
whose potentials differ by ν². -/
theorem Monic.divide {W W' : ℝ → ℝ} {A Q : ℝ}
    (m : Monic H D A (Q-ν^2) x) (m₀ : Monic W W' A Q x) (hw : W x ≠ 0) :
    Reduced (quotient H W) (quotientPrime H D W W') ν (-A-2*W' x/W x) x := by
  have dx : HasDerivAt (quotient H W) (quotientPrime H D W W' x) x := by
    refine (m.first.fun_div m₀.first hw).congr_deriv ?_
    unfold quotientPrime quotient
    field_simp
  refine ⟨dx, ((m.second.fun_sub (m₀.second.fun_mul dx)).fun_div m₀.first hw).congr_deriv ?_⟩
  unfold quotientPrime quotient
  field_simp
  ring

/-- Real ℓ allows the same statement for the physical natural-number
degrees after coercion. -/
theorem FluidAt.reduced (b : FluidAt h v ρ E P χ x)
    (hν : ν^2 = (ℓ-1)*(ℓ+2))
    (m : Monic H D (h x+v x) (coefficient (E x) (P x) (v x) χ ℓ) x) :
    Reduced (quotient H (w v ρ)) (quotientPrime H D (w v ρ) (wPrime h v ρ E P))
      ν (drift (h x) (v x) (E x) (P x)) x := by
  have hc : coefficient (E x) (P x) (v x) χ ℓ =
      coefficient (E x) (P x) (v x) χ 1 - ν^2 := by
    unfold coefficient
    rw [hν]
    ring
  rw [hc] at m
  rw [← b.drift_eq]
  exact m.divide b.dipole b.w_pos.ne'

variable {X U : ℝ → ℝ} {K : ℝ}

/-- The Riccati equation in the outward coordinate. -/
theorem Reduced.riccati (r : Reduced X U ν K x) (hx : X x ≠ 0) :
    HasDerivAt (fun t => U t / X t) (ν^2 + K*(U x/X x) - (U x/X x)^2) x := by
  refine (r.second.fun_div r.first hx).congr_deriv ?_
  field_simp

/-- The state used by the transfer matrix is (X,X'/ν). -/
theorem Reduced.scaled (r : Reduced X U ν K x) (hν : ν ≠ 0) :
    HasDerivAt X (ν*(U x/ν)) x ∧
    HasDerivAt (fun t => U t/ν) (ν*X x + K*(U x/ν)) x := by
  refine ⟨r.first.congr_deriv (mul_div_cancel₀ _ hν).symm, (r.second.div_const ν).congr_deriv ?_⟩
  field_simp

theorem Reduced.divergence {Q : ℝ → ℝ} (r : Reduced X U ν K x)
    (hq : HasDerivAt Q (-K*Q x) x) :
    HasDerivAt (fun t => Q t * U t) (ν^2 * Q x * X x) x :=
  (hq.fun_mul r.second).congr_deriv (by ring)

/-- Direct divergence-form equation for the material variables. -/
theorem FluidAt.divergence (b : FluidAt h v ρ E P χ x)
    (hν : ν^2 = (ℓ-1)*(ℓ+2))
    (m : Monic H D (h x+v x) (coefficient (E x) (P x) (v x) χ ℓ) x) :
    HasDerivAt (fun t => q v ρ t * quotientPrime H D (w v ρ) (wPrime h v ρ E P) t)
      (ν^2 * q v ρ x * quotient H (w v ρ) x) x :=
  (b.reduced hν m).divergence b.dq

end TidalCamouflage.Reduction
