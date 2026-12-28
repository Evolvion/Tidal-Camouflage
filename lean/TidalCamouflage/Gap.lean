import TidalCamouflage.Surface

/-!
For the actual clamped column the surface gap dominates every exponential.
This removes the conditional gap assumption from the cancellation theorem.
-/

noncomputable section
namespace TidalCamouflage.Surface

open MeasureTheory Set Real Filter Sampling Transfer Cancellation
open scoped Topology

variable {l : ℕ → ℕ} {R b k : ℝ} {K : ℝ → ℝ} {c : ℕ → ℝ}
    {m : Modes l R} {A : Layer K b k} (S : Surface m A)

private theorem reflection_le_gap {ν x y : ℝ} (hν : 2 ≤ ν) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 0 ≤ 2*(ν/(ν+x))-1 - (2*(ν/(ν+y))-1)) :
    2*(ν/(ν+x))-1 - (2*(ν/(ν+y))-1) ≤ y - x := by
  have hn : 0 < ν := by linarith
  have he : 2*(ν/(ν+x))-1 - (2*(ν/(ν+y))-1) =
      2*ν*(y-x)/((ν+x)*(ν+y)) := by field_simp; ring
  rw [he] at h ⊢
  have hp := (le_div_iff₀ (by positivity : 0 < (ν+x)*(ν+y))).mp h
  rw [zero_mul] at hp
  have hh : 0 ≤ y-x := nonneg_of_mul_nonneg_right hp (by positivity)
  rw [div_le_iff₀ (by positivity),mul_comm (2*ν)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hh

include S in
theorem dominates (L : Degrees l) (hc : BoundedReflection c) :
    Dominates l (m.horizon - outward l A c) := by
  obtain ⟨_,_,_,_,hg,he⟩ := S.comparison L hc
  obtain ⟨C,hC⟩ := (S.traces L hc).slope L S.pos
  intro d hd E hE
  filter_upwards [hg.visible L he hd E,hC,m.estimates L,
    L.nu_tendsto.eventually (eventually_ge_atTop 2),
    L.nu_tendsto.eventually (eventually_ge_atTop C),
    L.nu_tendsto.eventually (eventually_ge_atTop m.cost)] with i hi hx hy hn hc' he'
  have hu : 0 ≤ outward l A c i := by linarith [(abs_le.mp hx).1]
  have hv : 0 ≤ m.horizon i := by linarith [(abs_le.mp hy.horizon).1]
  exact hi.trans (reflection_le_gap hn hu hv ((show 0 ≤ E*exp (-d*rate (l i))
    by positivity).trans hi))

variable {X₁ X₂ V₁ V₂ : ℕ → ℝ → ℝ}

include S in
theorem gap_dominates (L : Degrees l)
    (hc : ∀ᶠ i in atTop, Solution K (nu (l i)) b 0 (X₂ i) (V₂ i)) :
    Dominates l (gap l b m.horizon X₂ V₂) := by
  intro d hd E hE
  filter_upwards [S.dominates L clamped_bounded d hd E hE,hc] with i hi h
  simpa only [Pi.sub_apply,outward, Pi.zero_apply,h.surfaceSlope_eq A,gap] using hi

include S in
/-- The clamped gap is derived from density at the surface. The two
endpoints are actual examples violating exactly one growth assumption. -/
theorem cancellation (L : Degrees l)
    (hf : ∀ᶠ i in atTop, Solution K (nu (l i)) b 1 (X₁ i) (V₁ i))
    (hc : ∀ᶠ i in atTop, Solution K (nu (l i)) b 0 (X₂ i) (V₂ i)) :
    let y := target l b m.horizon X₁ V₁ X₂ V₂
    Tendsto (fun i => y i / nu (l i)) atTop (𝓝 (-1)) ∧
    Tendsto (fun i => ((nu (l i))^2 + y i)/(nu (l i))^2) atTop (𝓝 1) ∧
    Tendsto (fun i => 1-1/y i) atTop (𝓝 1) ∧
    (∀ d : ℝ, d < b → ∀ᶠ i in atTop, 0 < pole l b X₁ X₂ i - y i ∧
      pole l b X₁ X₂ i - y i ≤ exp (-d * rate (l i))) ∧
    ∀ᶠ i in atTop, Exact (nu (l i)) (X₁ i b) (X₂ i b) (V₁ i b) (V₂ i b)
      (m.ratio i) (m.horizon i) (m.decay i) (y i) := by
  have hg := S.gap_dominates L hc
  obtain ⟨h₁,h₂,h₃,h₄⟩ := realization L A hf hc hg (m.estimates L)
  exact ⟨h₁,h₂,h₃,displacement L A hf hc hg,h₄⟩

end TidalCamouflage.Surface
