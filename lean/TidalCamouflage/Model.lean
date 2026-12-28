import TidalCamouflage.Records
import TidalCamouflage.Shift
import TidalCamouflage.VacuumSigns

/-!
The radius theorem with the explicit Schwarzschild shift and potential.
At the inner end of the comparison collar the only tidal input is a
normalized positive displacement and nonnegative derivative. The slopes
at the first density difference, and both of the needed exterior signs,
are derived in this file.
-/

noncomputable section
namespace TidalCamouflage

open MeasureTheory Set Real Filter Transfer
open scoped Topology

variable {l : ℕ → ℕ} {a b k R : ℝ} {K : ℝ → ℝ} {m : Modes l R}

namespace Schwarzschild

/-- The outer matching sphere is above the horizon. Exterior modes use
the potential and slope conversion of the Schwarzschild metric. -/
structure Exterior (m : Modes l R) : Prop where
  outside : 1/2 < R
  shift_at_zero : shift R 0 = m.J
  equation : ∀ x : ℝ, 0 ≤ x → m.W x = potential R x

theorem Exterior.signs (h : Exterior m) (L : Degrees l)
    (i : ℕ) : m.signs i := by
  apply m.signs_of_shift L h.shift_at_zero (bounds h.outside le_rfl).1.le _ i
  intro x hx
  rw [h.equation x hx]
  exact derivative h.outside hx

end Schwarzschild

/-- An inner datum with a positive displacement and nonnegative derivative
induces nonnegative slopes across the whole collar, including any jumps. -/
theorem propagated_slopes (L : Degrees l) (A : Layer K b k) (c : ℕ → ℝ)
    (hc : ∀ i, c i ∈ Ioc (0:ℝ) 1) :
    Slopes l b (fun z => K (b-z)/2) (outward l A c) ∧
    ∀ i, 0 < outward l A c i := by
  constructor
  · apply Eventually.of_forall
    intro i
    obtain ⟨X,V,h⟩ := A.exists_solution (nu (l i)) (c i)
    have pos (x : ℝ) (hx : x ∈ Icc (b-b) b) : 0 < X x ∧ 0 ≤ V x := by
      rw [sub_self] at hx
      rcases hx.1.eq_or_lt with he | hp
      · rw [← he,h.startX,h.startV]
        exact ⟨(hc i).1,sub_nonneg.mpr (hc i).2⟩
      obtain ⟨A',h'⟩ := Kernel.initialSegment A h hp hx.2
      have hu := h'.positive A' (nu_pos (L.valid i)) (Ioc_subset_Icc_self (hc i))
      exact ⟨hu.1,hu.2.le⟩
    refine ⟨fun z => nu (l i)*V (b-z)/X (b-z),?_,
      Kernel.slopeOfPositive A.depth.le le_rfl (nu_pos (L.valid i)) h pos⟩
    simpa only [sub_zero,outward] using (h.surfaceSlope_eq A).symm
  · intro i
    obtain ⟨X,V,h⟩ := A.exists_solution (nu (l i)) (c i)
    obtain ⟨hx,hv⟩ := h.positive A (nu_pos (L.valid i)) (Ioc_subset_Icc_self (hc i))
    rw [outward,h.surfaceSlope_eq A]
    exact div_pos (mul_pos (nu_pos (L.valid i)) hv) hx

/-- Fluid data extending an arbitrary distance past the discrepancy.
The positive inner traces may be supplied separately at each degree. -/
structure Model (l : ℕ → ℕ) (R b a : ℝ) where
  density : ℝ → ℝ
  outer : Fluid.Profile b
  inner : Fluid.Profile a
  join : outer.U b = inner.U 0
  above : ∀ᵐ z : ℝ, z ∈ Icc 0 b → outer.density z = density (R * exp (-z))
  below : ∀ᵐ z : ℝ, z ∈ Icc 0 a → inner.density z = density (R * exp (-b) * exp (-z))
  c : ℕ → ℝ
  positive : ∀ i, c i ∈ Ioc (0:ℝ) 1

namespace Model

variable (s : Model l R b a)

def slope (ha : 0 < a) := outward l (s.inner.layer ha).choose_spec s.c

theorem regular (L : Degrees l) (ha : 0 < a) :
    Slopes l a s.inner.B (s.slope ha) ∧ ∀ i, 0 < s.slope ha i := by
  have he : (fun z => s.inner.K (a-z)/2) = s.inner.B := by
    ext z
    rw [Fluid.Profile.K,sub_sub_cancel]
    ring
  have h := propagated_slopes L (s.inner.layer ha).choose_spec s.c s.positive
  rwa [he] at h

def star (L : Degrees l) (ha : 0 < a) : Star l R b a :=
  ⟨s.density,s.outer,s.inner,s.join,s.above,s.below,s.slope ha,(s.regular L ha).1⟩

def love (m : Modes l R) (ha : 0 < a) := s.outer.love m (s.slope ha)

end Model

/-- Theorem 1 from normalized interior data at any smaller positive
radius and the two normalized exterior modes. All radii are divided by
the common mass. -/
theorem density_theorem (L : Degrees l) (E : Schwarzschild.Exterior m)
    (hb : 0 ≤ b) (ha : 0 < a) (s t : Model l R b a) (h₀ : s.outer.U 0 = t.outer.U 0)
    (he : ∀ᵐ r : ℝ, R * exp (-b) < r → s.density r = t.density r)
    (hr : Radius.Reaches (R*exp (-b)) s.density t.density)
    (data σ : ℕ → ℝ) (herr : ∀ i, |data i-(s.love m ha i-t.love m ha i)| ≤ σ i) :
    let S := R*exp (-b)
    let estimates := fun i => m.lower i (data i) (σ i)
    let ordered := (∀ᵐ z : ℝ, z ∈ Icc 0 a → t.inner.density z ≤ s.inner.density z) ∨
      (∀ᵐ z : ℝ, z ∈ Icc 0 a → s.inner.density z ≤ t.inner.density z)
    (∀ i, estimates i ≤ S) ∧ Monotone (running estimates) ∧
    (∀ n, running estimates n ≤ S) ∧
    (Divergent l → Filter.limsup (root l (s.love m ha - t.love m ha)) atTop = S) ∧
    (ordered → Tendsto (root l (s.love m ha - t.love m ha)) atTop (𝓝 S)) ∧
    ((Divergent l ∨ ordered) → ∀ r < S, (∀ᶠ i in atTop, root l σ i ≤ r) →
      Tendsto (running estimates) atTop (𝓝 S)) := by
  intro S estimates ordered
  have hs : ∀ i, 0 ≤ (s.star L ha).slope i := fun i => ((s.regular L ha).2 i).le
  have ht : ∀ i, 0 ≤ (t.star L ha).slope i := fun i => ((t.regular L ha).2 i).le
  have hc : ∀ i, estimates i ≤ S := fun i =>
    finite_radius L m (s := s.star L ha) (t := t.star L ha)
      hb h₀ he (E.signs L i) (hs i) (ht i) (herr i)
  have he' := radius_recovery L m hb ha (s.star L ha) (t.star L ha) h₀ he hr
  refine ⟨hc,running_mono _,running_bound hc,he'.1,he'.2,?_⟩
  intro hseq r hsmall hσ
  exact (noisy_radius_from_below L m hb ha (s.star L ha) (t.star L ha) h₀ he hr
    (E.signs L) hs ht hseq data σ herr hsmall hσ).2.2

end TidalCamouflage
