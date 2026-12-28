import TidalCamouflage.PowerLaw
import TidalCamouflage.Model

/-!
# From a density coefficient to the measured Love contrast

The two stars may be identical outside any given sphere. The formulas
hold for signed coefficients and include a vanishing coefficient.
-/

noncomputable section
namespace TidalCamouflage

open MeasureTheory Set Real Filter
open scoped Topology

variable {l : ℕ → ℕ} {R a b G β : ℝ} {p q : Fluid.Profile b}
    {Y₁ Y₂ y₁ y₂ : ℕ → ℝ}

/-- The normalized Love contrast recovers the inner trace of the geometric
density source. The value assigned at the jump is irrelevant. -/
theorem jump_first_difference (L : Degrees l)
    (hb : 0 < b) (h₀ : p.U 0 = q.U 0)
    (h₁ : Slopes l b p.B y₁) (h₂ : Slopes l b q.B y₂)
    (H : Measurement l R y₁ y₂ Y₁ Y₂)
    (hG : Tendsto (Fluid.source p q) (𝓝[>] 0) (𝓝 G)) :
    Tendsto (fun i => 4 * nu (l i) * (Y₁ i - Y₂ i) / R ^ power (l i)) atTop (𝓝 G) := by
  have ht := power_first_difference L hb h₀ h₁ h₂ H (le_refl (0:ℝ))
    (G := G) (by simpa only [Real.rpow_zero,div_one] using hG)
  simp only [zero_add,Real.Gamma_one,mul_one,Real.rpow_one] at ht
  apply ht.congr'
  filter_upwards with i
  unfold rate
  ring

/-- The state factor 4πr²/v is continuous from the inside. -/
theorem Fluid.weighted_limit (hb : 0 < b)
    (hG : Tendsto (fun x : ℝ => (p.density x - q.density x) / x^β) (𝓝[>] 0) (𝓝 G)) :
    Tendsto (fun x : ℝ => Fluid.source p q x / x^β)
      (𝓝[>] 0) (𝓝 ((p.U 0).1 * G)) := by
  have hn : Icc 0 b ∈ 𝓝[>] (0:ℝ) :=
    mem_of_superset (Ioc_mem_nhdsGT hb) Ioc_subset_Icc_self
  have hx : Tendsto p.U (𝓝[>] 0) (𝓝 (p.U 0)) :=
    (p.regular _ (left_mem_Icc.mpr hb.le)).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hn))
  simpa only [Fluid.source,mul_div_assoc] using hx.fst_nhds.mul hG

/-- A direct formula for two fluid models. At β = 0 the datum G is
the signed density jump in the difference of the profiles. Positive
and negative coefficients are handled by the same theorem. -/
theorem density_coefficient (L : Degrees l) (m : Modes l R) (hb : 0 ≤ b) (ha : 0 < a)
    (s t : Model l R b a) (h₀ : s.outer.U 0 = t.outer.U 0)
    (he : ∀ᵐ r : ℝ, R * exp (-b) < r → s.density r = t.density r)
    (hβ : 0 ≤ β)
    (hG : Tendsto (fun x : ℝ => (s.inner.density x - t.inner.density x) / x^β)
      (𝓝[>] 0) (𝓝 G)) :
    let S := R * exp (-b)
    Tendsto (fun i => (rate (l i)) ^ (β+1) * (2 * (s.love m ha i - t.love m ha i) /
      S ^ power (l i))) atTop (𝓝 ((s.inner.U 0).1 * G * Gamma (β+1))) := by
  have hc := Radius.common_profiles m.radius le_rfl he s.outer t.outer s.above t.above
  have hjoin : s.inner.U 0 = t.inner.U 0 :=
    s.join.symm.trans (((Fluid.same_state hb h₀ hc) (right_mem_Icc.mpr hb)).trans t.join)
  have H := Fluid.measure (y₁ := s.slope ha) (y₂ := t.slope ha) m hb h₀ hc
  exact power_first_difference L ha hjoin (s.regular L ha).1 (t.regular L ha).1 H hβ
    (Fluid.weighted_limit ha hG)

end TidalCamouflage
