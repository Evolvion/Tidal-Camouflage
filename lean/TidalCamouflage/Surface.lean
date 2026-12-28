import TidalCamouflage.Depth
import TidalCamouflage.Cancellation

/-!
Comparison with vacuum at the stellar surface. The actual density is
integrated, so neither the order of its first nonzero derivative nor a
power law at the surface is part of the assumptions.
-/

noncomputable section
namespace TidalCamouflage

open MeasureTheory Set Real Filter Sampling Transfer
open scoped Topology

variable {l : ℕ → ℕ} {R b k : ℝ} {K : ℝ → ℝ} {c : ℕ → ℝ}

/-- The mantle joins a Schwarzschild comparison profile at the surface.
Only a positive-width fluid collar is needed. The horizon solution in that
collar is the continuation of the growing exterior mode. -/
structure Surface (m : Modes l R) (A : Layer K b k) where
  width : ℝ
  pos : 0 < width
  depth : width ≤ b
  fluid : Fluid.Profile width
  vacuum : Fluid.Profile width
  match_state : fluid.U 0 = vacuum.U 0
  match_K : ∀ᵐ z : ℝ, z ∈ Icc 0 width → K (b-z)/2 = fluid.B z
  nonneg : ∀ z ∈ Icc 0 width, 0 ≤ fluid.density z
  present : StartsAtZero width fluid.density
  empty : ∀ z ∈ Icc 0 width, vacuum.density z = 0
  horizon : Slopes l width vacuum.B m.horizon

/-- The measured Love family, defined via the unique layer solution. -/
def response (m : Modes l R) (A : Layer K b k) (c : ℕ → ℝ) :=
  m.read (outward l A c)

/-- A family with a two-sided bound independent of degree. -/
def BoundedReflection (c : ℕ → ℝ) : Prop :=
  ∃ d : ℝ, ∀ᶠ i in atTop, |2*c i-1| ≤ d

theorem clamped_bounded : BoundedReflection 0 :=
  ⟨1,Eventually.of_forall fun _ => by norm_num⟩

namespace Surface

variable {m : Modes l R} {A : Layer K b k} (S : Surface m A)

theorem starts : StartsAtZero S.width (S.fluid.density - S.vacuum.density) := by
  intro t ht ht'
  convert S.present t ht ht' using 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.le]
  intro z hz
  simp only [Pi.sub_apply,S.empty _ ⟨hz.1,hz.2.trans ht'⟩,sub_zero]

theorem traces (L : Degrees l) (hc : BoundedReflection c) :
    Traces l S.width S.fluid.B (reflect l (outward l A c)) := by
  obtain ⟨d,hd⟩ := hc
  intro a ha ha'
  have hab := ha'.trans_le S.depth
  filter_upwards [hd,L.nu_tendsto.eventually
    (eventually_ge_atTop (2*Kernel.collarError a b k d))] with i hi hl
  obtain ⟨X,V,h⟩ := A.exists_solution (nu (l i)) (c i)
  obtain ⟨r,hr,he,_⟩ := Kernel.transferFlow A ha hab (nu_pos (L.valid i)) h hi hl
  refine ⟨r, hr.congr_ae (S.match_K.mono fun z hz hx => hz ⟨hx.1,hx.2.trans ha'.le⟩),?_⟩
  simpa only [reflect,outward,h.surfaceSlope_eq A,sub_zero] using
    he 0 (left_mem_Icc.mpr ha.le)

theorem comparison (L : Degrees l) (hc : BoundedReflection c) :
    ∃ a C : ℝ, a < S.width ∧ 0 < C ∧
      PositiveEdge a (Fluid.source S.fluid S.vacuum) ∧
      ∀ᶠ i in atTop, |(reflect l (outward l A c) - reflect l m.horizon) i -
         sample a (Fluid.source S.fluid S.vacuum) (rate (l i))| ≤
        C / rate (l i) * sample a (Fluid.source S.fluid S.vacuum) (rate (l i)) :=
  Fluid.positive_edge L S.pos S.match_state S.starts
    (Eventually.of_forall fun z hz => (S.empty z hz).trans_le (S.nonneg z hz))
    (S.traces L hc) (S.horizon.traces L)

include S in
theorem transmission (L : Degrees l) (hc : BoundedReflection c) :
    Transmitted l R (reflect l (outward l A c) - reflect l m.horizon) (response m A c) := by
  have H := (at_surface L m S.pos (S.traces L hc) (S.horizon.traces L)).half L
  rwa [m.read_horizon, sub_zero] at H

include S in
theorem visible (L : Degrees l) (hc : BoundedReflection c) (d : ℝ) (hd : 0 < d)
    (E : ℝ) (hE : 0 < E) :
    ∀ᶠ i in atTop, R ^ power (l i) * (E * exp (-d * rate (l i))) ≤ response m A c i := by
  obtain ⟨a,C,_,_,hg,he⟩ := S.comparison L hc
  filter_upwards [hg.visible L he hd (4*E), S.transmission L hc] with i hi ht
  obtain ⟨f,⟨hf,_⟩,hy⟩ := ht
  rw [hy,mul_assoc (R ^ power (l i))]
  have hR := m.radius
  apply mul_le_mul_of_nonneg_left _ (pow_pos hR _).le
  have hp := lt_of_lt_of_le (by positivity) hi
  nlinarith [mul_le_mul_of_nonneg_left hf hp.le]

include S in
theorem law (L : Degrees l) (hc : BoundedReflection c) :
    (∀ᶠ i in atTop, 0 < response m A c i) ∧
    Tendsto (root l (response m A c)) atTop (𝓝 R) := by
  obtain ⟨a,C,_,_,hg,he⟩ := S.comparison L hc
  refine ⟨?_,ordered_radius L hg (S.transmission L hc) m.radius
    (difference_bound S.pos (S.traces L hc) (S.horizon.traces L)) he⟩
  have hR := m.radius
  exact (S.visible L hc 1 one_pos 1 one_pos).mono fun _ hi => lt_of_lt_of_le (by positivity) hi

end Surface

end TidalCamouflage
