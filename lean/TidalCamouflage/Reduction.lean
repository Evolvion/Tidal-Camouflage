import TidalCamouflage.ReductionGluing
import TidalCamouflage.ReductionJump
import TidalCamouflage.ReductionVacuum

/-!
# Section 2: from the physical metric equation to the mantle transfer

The metric, equilibrium fluid equations, monic electric equation and
equilibrium derivative jump are physical inputs. The following steps are
derived:

* `PhysicalAt.fluid` and `FluidAt.dipole` give the comparison solution w.
* `FluidAt.reduced`, `FluidAt.divergence` and `Reduced.riccati` give the three
  differential forms in the paper. `Jump.regular` glues both X and X'.
* `physical_transfer` produces the absolutely continuous column required by
  Section 3, with no hypothesis of absolute continuity for the column.
* `PhysicalAt.vacuum`, `slope_shift` and `amplitude_ratio` give the exterior
  Schrödinger potential, the conversion of slopes and the matching ratio.
-/

noncomputable section
namespace TidalCamouflage.Reduction

open Filter Set Topology

variable {x χ ν ℓ : ℝ} {h v ρ E P H D : ℝ → ℝ}

variable {r N m e p χf : ℝ → ℝ} {a b k c : ℝ} {S : Set ℝ}

/-- The K used by the transfer matrix, as a function of outward distance. -/
def physicalDrift (r h v e p : ℝ → ℝ) (x : ℝ) :=
  drift (h x) (v x) (weighted r e x) (weighted r p x)

def physicalX (r N v H : ℝ → ℝ) := quotient H (w v (rho r N))

theorem PhysicalAt.drift_continuous (f : PhysicalAt r N m h v e p χ x) :
    ContinuousAt (physicalDrift r h v e p) x := by
  exact ((f.contH.add f.dv.continuousAt).const_mul 3).sub
    (((f.density.continuousAt.add (f.pressure.continuousAt.const_mul 3)).const_mul 2).div
      f.dv.continuousAt f.posV.ne')

/-- A normalized mantle column. The finite set S contains the phase
boundaries, where the pointwise density is immaterial. The function D
specifies the outward derivative of H on the smooth phases. -/
theorem physical_transfer (hs : S.Finite) (hb : 0 < b) (hk : 0 ≤ k)
    (hν : 0 < ν) (hℓ : ν^2 = (ℓ-1)*(ℓ+2))
    (hf : ∀ t ∈ Icc 0 b, t ∉ S → PhysicalAt r N m h v e p (χf t) t)
    (hH : ∀ t ∈ Icc 0 b, t ∉ S → Monic H D (h t+v t)
      (coefficient (weighted r e t) (weighted r p t) (v t) (χf t) ℓ) t)
    (hj : ∀ t ∈ Icc 0 b, t ∈ S → ∃ Ei Eo Di Do,
      Jump H v (rho r N) t (h t) (weighted r p t) Ei Eo Di Do)
    (hK : ∀ t ∈ Icc 0 b, t ∉ S → |physicalDrift r h v e p t| ≤ k)
    (hX : physicalX r N v H 0 = c) (hV : deriv (physicalX r N v H) 0 / ν = 1-c) :
    Transfer.Layer (physicalDrift r h v e p) b k ∧
    Transfer.Solution (physicalDrift r h v e p) ν b c
      (physicalX r N v H) (fun t => deriv (physicalX r N v H) t / ν) := by
  refine ⟨piecewise_layer hs hb hk (fun t ht h₀ =>
    ⟨(hf t ht h₀).drift_continuous,hK t ht h₀⟩),
    piecewise_solution hs hb hk hν hK
      (fun t ht h₀ => (hf t ht h₀).fluid.reduced hℓ (hH t ht h₀)) ?_ hX hV⟩
  intro t ht h₀
  obtain ⟨_,_,_,_,j⟩ := hj _ ht h₀
  exact ⟨j.regular.1,j.regular.2.2⟩

end TidalCamouflage.Reduction
