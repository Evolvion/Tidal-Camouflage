import TidalCamouflage.Depth
import TidalCamouflage.Radius

/-!
The common outer layer is determined by the two radial density profiles
and their shared exterior data. Use a weighted maximum for uniqueness
on the entire layer, without a smallness hypothesis on its depth.
-/

noncomputable section
namespace TidalCamouflage

open MeasureTheory Set Real Filter Sampling Transfer
open scoped Topology

variable {l : ℕ → ℕ} {a b R : ℝ}
    {p q : Fluid.Profile b} {y₁ y₂ : ℕ → ℝ}

theorem Fluid.same_state (hb : 0 ≤ b) (h₀ : p.U 0 = q.U 0)
    (h : ∀ᵐ z : ℝ, z ∈ Icc 0 b → p.density z = q.density z) :
    EqOn p.U q.U (Icc 0 b) := by
  obtain ⟨L,hL₁,hL⟩ := Fluid.field_estimates p q hb
  let D := fun x => ‖p.U x - q.U x‖ / exp (L*x)
  have hc : ContinuousOn D (Icc 0 b) :=
    (p.regular.sub q.regular).norm.div (by fun_prop) (fun _ _ => (exp_pos _).ne')
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr hb⟩ hc
  have he : p.U z-q.U z =
      ∫ x in (0:ℝ)..z, Fluid.rhs (p.U x,p.density x) - Fluid.rhs (q.U x,q.density x) := by
    rw [intervalIntegral.integral_sub (p.rhs_integrable hz) (q.rhs_integrable hz),
      ← p.equation z hz, ← q.equation z hz, h₀, sub_sub_sub_cancel_right]
  let f := fun x => D z * exp (L*x)
  let df := fun x => L * (D z * exp (L*x))
  have hi : IntervalIntegrable df volume 0 z :=
    (show Continuous df by unfold df; fun_prop).intervalIntegrable _ _
  have hd : ∀ x : ℝ, HasDerivAt f (df x) x := by
    intro x
    apply ((((hasDerivAt_id' x).const_mul L).exp).const_mul (D z)).congr_deriv
    unfold df
    ring
  have hu : ‖p.U z-q.U z‖ ≤ ∫ x in (0:ℝ)..z, df x := by
    rw [he]
    apply intervalIntegral.norm_integral_le_of_norm_le hz.1 _ hi
    filter_upwards [h] with x hx hx'
    have hm : x ∈ Icc 0 b := ⟨hx'.1.le,hx'.2.trans hz.2⟩
    have hg := (hL x hm).1
    rw [Fluid.source,hx hm,sub_self,mul_zero,abs_zero,add_zero] at hg
    rw [hx hm]
    apply hg.trans
    have hn : 0 ≤ L := by linarith
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (exp_pos _)).mp (hmax hm)) hn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi] at hu
  have hv : f z = ‖p.U z - q.U z‖ := div_mul_cancel₀ _ (exp_pos _).ne'
  rw [hv,show f 0 = D z by simp [f]] at hu
  intro t ht
  have ht' : D t ≤ 0 := (hmax ht).trans (by linarith)
  have hn := (div_le_iff₀ (exp_pos (L*t))).mp ht'
  rw [zero_mul] at hn
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)

namespace Fluid

/-- Outward drift on a common layer. Fluid profiles use inward distance. -/
def Profile.K (p : Profile b) (x : ℝ) : ℝ := 2 * p.B (b-x)

theorem Profile.layer (p : Profile b) (hb : 0 < b) : ∃ k : ℝ, Layer p.K b k := by
  obtain ⟨C,hC⟩ := p.drift_bounded
  have hc := (abs_nonneg _).trans (hC 0 (left_mem_Icc.mpr hb.le))
  have hm : Measurable p.K :=
    measurable_const.mul (p.B_meas.comp (measurable_const.sub measurable_id))
  have hK (x : ℝ) (hx : x ∈ Icc 0 b) : |p.K x| ≤ 2*C := by
    rw [Profile.K,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hC _ ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩)
      (by norm_num)
  refine ⟨2*C,hb,by positivity,Kernel.intBounded hb.le hm hK,?_⟩
  rw [uIcc_of_le hb.le]
  exact Eventually.of_forall hK

/-- Matching the two actual solutions through a common outer layer.
The values assigned at individual density jumps do not affect transfer. -/
theorem same_drift (hb : 0 ≤ b) (h₀ : p.U 0 = q.U 0)
    (h : ∀ᵐ z : ℝ, z ∈ Icc 0 b → p.density z = q.density z) :
    ∀ᵐ x : ℝ, x ∈ uIcc 0 b → p.K x = q.K x := by
  have he := same_state hb h₀ h
  filter_upwards [((volume : Measure ℝ).measurePreserving_sub_left b).quasiMeasurePreserving.ae h]
    with x hx
  rw [uIcc_of_le hb]
  intro hx'
  have hu : b-x ∈ Icc 0 b := ⟨sub_nonneg.mpr hx'.2,sub_le_self _ hx'.1⟩
  simp only [Profile.K,Profile.B,he hu,hx hu]

/-- Love numbers from the outer fluid profile and its given inner slopes. -/
def Profile.love (p : Profile b) (m : Modes l R) (y : ℕ → ℝ) :=
  if hb : 0 < b then
    m.read (outward l (p.layer hb).choose_spec (fun i => (1 + reflect l y i)/2))
  else m.read y

theorem measure (m : Modes l R) (hb : 0 ≤ b) (h₀ : p.U 0 = q.U 0)
    (h : ∀ᵐ z : ℝ, z ∈ Icc 0 b → p.density z = q.density z) :
    Measurement l (R*exp (-b)) y₁ y₂ (p.love m y₁) (q.love m y₂) := by
  by_cases hd : 0 < b
  · rw [Profile.love, Profile.love, dite_eq_left hd, dite_eq_left hd]
    have he := same_drift hb h₀ h
    refine .mantle m (p.layer hd).choose_spec rfl (propagates_outward l _ _) ?_
    filter_upwards [propagates_outward l (q.layer hd).choose_spec
      (fun i => (1+reflect l y₂ i)/2)] with i hi
    obtain ⟨X,V,hg,hy⟩ := hi
    refine ⟨X,V,⟨hg.acX,hg.acV,hg.startX,hg.startV,?_⟩,hy⟩
    filter_upwards [hg.ode, he] with x hx hk
    intro ht
    rw [hk ht]
    exact hx ht
  · have he := le_antisymm (not_lt.mp hd) hb
    rw [Profile.love, Profile.love, dite_eq_right hd, dite_eq_right hd]
    simp only [he,neg_zero,exp_zero,mul_one]
    exact .surface m

end Fluid

/-- Local data for one star, divided at a trial radius R exp(−b).
All radii in the radial profile are expressed in units of the common
mass. The outer profile may contain a vacuum region. -/
structure Star (l : ℕ → ℕ) (R b a : ℝ) where
  density : ℝ → ℝ
  outer : Fluid.Profile b
  inner : Fluid.Profile a
  join : outer.U b = inner.U 0
  above : ∀ᵐ z : ℝ, z ∈ Icc 0 b → outer.density z = density (R * exp (-z))
  below : ∀ᵐ z : ℝ, z ∈ Icc 0 a → inner.density z = density (R * exp (-b) * exp (-z))
  slope : ℕ → ℝ
  regular : Slopes l a inner.B slope

def Star.love (s : Star l R b a) (m : Modes l R) := s.outer.love m s.slope

/-- The radial density statement. Common states, a common transfer
equation and support in log distance are conclusions of the proof.
The two inputs on densities say exactly that R exp(−b) is the essential
outer edge of their difference. -/
theorem radius_recovery (L : Degrees l) (m : Modes l R) (hb : 0 ≤ b) (ha : 0 < a)
    (s t : Star l R b a) (h₀ : s.outer.U 0 = t.outer.U 0)
    (he : ∀ᵐ r : ℝ, R * exp (-b) < r → s.density r = t.density r)
    (hr : Radius.Reaches (R*exp (-b)) s.density t.density) :
    (Divergent l → Filter.limsup (root l (s.love m - t.love m)) atTop = R*exp (-b)) ∧
    (((∀ᵐ z : ℝ, z ∈ Icc 0 a → t.inner.density z ≤ s.inner.density z) ∨
      (∀ᵐ z : ℝ, z ∈ Icc 0 a → s.inner.density z ≤ t.inner.density z)) →
      Tendsto (root l (s.love m - t.love m)) atTop (𝓝 (R*exp (-b)))) := by
  have hc := Radius.common_profiles m.radius le_rfl he s.outer t.outer s.above t.above
  have hs := Fluid.same_state hb h₀ hc
  have hjoin : s.inner.U 0 = t.inner.U 0 :=
    s.join.symm.trans ((hs (right_mem_Icc.mpr hb)).trans t.join)
  have he' := hr.profile_starts (mul_pos m.radius (exp_pos _)) ha s.inner t.inner s.below t.below
  have H := Fluid.measure (y₁ := s.slope) (y₂ := t.slope) m hb h₀ hc
  exact ⟨fun hd => first_difference L hd ha hjoin he' s.regular t.regular H,
         fun ho => one_sign_first_difference L ha hjoin he' ho s.regular t.regular H⟩

end TidalCamouflage
