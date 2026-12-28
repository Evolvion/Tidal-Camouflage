import TidalCamouflage.ReductionFluid
import TidalCamouflage.ReductionQuotient
import TidalCamouflage.TransferExterior

/-!
# Vacuum normal form and the measured amplitude quotient

With x = log(s/s_R) the potential is written in the isotropic radius
used by the exterior estimates. We also relate the two logarithmic slopes
and solve the two-mode matching equation algebraically.
-/

noncomputable section
namespace TidalCamouflage.Reduction

open Filter Set Topology

variable {x χ ν ℓ : ℝ} {h v ρ E P H D : ℝ → ℝ}

variable {r N m e p : ℝ → ℝ} {n R : ℝ}

def Z (ρ H : ℝ → ℝ) (x : ℝ) := Real.sqrt (ρ x) * H x

def ZPrime (h v ρ H D : ℝ → ℝ) (x : ℝ) :=
  Real.sqrt (ρ x) * (D x + (h x + v x)/2 * H x)

/-- The two expressions for the normal-form variable coincide. -/
theorem normal_eq (hv : 0 < v x) (hr : 0 < ρ x) :
    Real.sqrt (q v ρ x) * quotient H (w v ρ) x = Z ρ H x := by
  unfold q quotient w Z
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hv.le]
  have hs := Real.sqrt_pos.mpr hr
  field_simp
  rw [Real.sq_sqrt hr.le,mul_comm]

/-- The measured logarithmic slope differs by K/2 from Z'/Z. -/
theorem slope_shift (hv : 0 < v x) (hr : 0 < ρ x) (hH : H x ≠ 0) :
    quotientPrime H D (w v ρ) (wPrime h v ρ E P) x / quotient H (w v ρ) x =
      ZPrime h v ρ H D x / Z ρ H x + drift (h x) (v x) (E x) (P x)/2 := by
  have hs := Real.sqrt_pos.mpr hr
  unfold quotientPrime quotient wPrime numerator w ZPrime Z drift
  field_simp
  ring

theorem FluidAt.sqrt_rho (b : FluidAt h v ρ E P χ x) :
    HasDerivAt (fun t => Real.sqrt (ρ t)) ((h x+v x)/2 * Real.sqrt (ρ x)) x := by
  refine (b.dρ.sqrt b.posRho.ne').congr_deriv ?_
  have hpos := Real.sqrt_pos.mpr b.posRho
  field_simp
  rw [Real.sq_sqrt b.posRho.le]

theorem FluidAt.vacuum (b : FluidAt h v ρ E P χ x) (he : E x = 0) (hp : P x = 0)
    (hn : n = 2*ℓ+1)
    (mH : Monic H D (h x+v x) (coefficient (E x) (P x) (v x) χ ℓ) x) :
    HasDerivAt (Z ρ H) (ZPrime h v ρ H D x) x ∧
    HasDerivAt (ZPrime h v ρ H D) (((n/2)^2 + 15*v x^2/4) * Z ρ H x) x := by
  have dA : HasDerivAt (fun t => h t + v t) (-(v x)^2) x := by
    refine (b.dh.fun_add b.dv).congr_deriv ?_
    rw [he,hp]
    ring
  have hA : (h x + v x)^2 = 1 + v x^2 := by
    have hc := b.constraint
    rw [hp] at hc
    linarith
  constructor
  · refine (b.sqrt_rho.fun_mul mH.first).congr_deriv ?_
    unfold ZPrime
    ring
  · refine (b.sqrt_rho.fun_mul (mH.second.fun_add
      ((dA.div_const 2).fun_mul mH.first))).congr_deriv ?_
    unfold coefficient Z
    rw [he,hp,hn]
    linear_combination Real.sqrt (ρ x) * H x / 4 * hA

/-- Schwarzschild geometry in isotropic radius. -/
theorem vacuum_radius {r h m : ℝ} (hr : 0 < r) (hh : 0 < h) (hm : 0 < m)
    (hg : h^2 = 1 - 2*(m/r)) :
    Transfer.vacuumRadius (r*(1+h)^2/(4*m)) = r*h/m := by
  have he : m = r*(1-h^2)/2 := by
    field_simp at hg
    linarith
  have h₁ : 0 < 1+h := by positivity
  have h₂ : 1-h^2 ≠ 0 := by
    intro h
    rw [h] at he
    linarith
  unfold Transfer.vacuumRadius
  rw [he]
  field_simp
  ring

/-- Both forms of the vacuum potential use the same fixed mass. -/
theorem PhysicalAt.potential (b : PhysicalAt r N m h v e p χ x)
    (hN : N x = h x) (hm : 0 < m x)
    (hR : R * Real.exp x = r x*(1+h x)^2/(4*m x)) :
    Transfer.potential R x = 15*m x^2/(4*(rho r N x)^2) := by
  have hr := b.posR
  have hh := b.posH
  unfold Transfer.potential rho
  rw [hR,vacuum_radius hr hh hm b.metric.self_of_nhds,hN]
  field_simp

/-- The vacuum potential obtained from the monic H equation is exactly the
one used by the transfer estimates. The radius ratio is s_R/M, and the lapse
and mass here have their Schwarzschild values. -/
theorem PhysicalAt.vacuum (b : PhysicalAt r N m h v e p χ x)
    (hN : N x = h x) (hm : 0 < m x) (he : e x = 0) (hp : p x = 0)
    (hR : R * Real.exp x = r x*(1+h x)^2/(4*m x)) (hn : n = 2*ℓ+1)
    (mH : Monic H D (h x+v x)
      (coefficient (weighted r e x) (weighted r p x) (v x) χ ℓ) x) :
    HasDerivAt (Z (rho r N) H) (ZPrime h v (rho r N) H D x) x ∧
    HasDerivAt (ZPrime h v (rho r N) H D)
      (((n/2)^2 + Transfer.potential R x) * Z (rho r N) H x) x := by
  have hr := b.posR
  have hh := b.posH
  have hE : weighted r e x = 0 := by simp [weighted,he]
  have hP : weighted r p x = 0 := by simp [weighted,hp]
  have hv : v x = m x/(r x*h x) := by
    have h := b.balance.self_of_nhds
    rw [hP, add_zero, eq_div_iff hr.ne'] at h
    field_simp
    linarith
  have hV : Transfer.potential R x = 15*v x^2/4 := by
    rw [b.potential hN hm hR,rho,hN,hv]
    field_simp
  rw [hV]
  exact b.fluid.vacuum hE hP hn mH

/-- Two-mode matching. Here p and q are the values of the two X modes
at the surface; their quotient is unchanged by the common factor 1/w. -/
theorem amplitude_ratio {p q a b y yP yQ : ℝ} (ha : a ≠ 0) (hq : q ≠ 0)
    (hy : y ≠ yQ)
    (hmatch : y*(a*p + b*q) = a*p*yP + b*q*yQ) :
    b/(2*a) = Transfer.love (p/q) yP yQ y := by
  have hd := sub_ne_zero.mpr hy
  unfold Transfer.love
  field_simp
  linarith

end TidalCamouflage.Reduction
