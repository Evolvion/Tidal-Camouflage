import TidalCamouflage.Background
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# From an essential isotropic radius to the depth of a density contrast

On each finite collar the changes of coordinates `s = S exp(-z)` and
`z = -log(s/S)` preserve null sets. In particular signs, jumps and values
assigned at the joining sphere have no bearing on the support test.
-/

noncomputable section
namespace TidalCamouflage.Radius

open MeasureTheory Set Real Filter

variable {S a b : ℝ} {ρ₁ ρ₂ F : ℝ → ℝ}

/-- The two densities differ on a positive-measure set in every interval
immediately inside S. Equality outside S is used separately. -/
def Reaches (S : ℝ) (ρ₁ ρ₂ : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → 0 < volume {s | s ∈ Ioo (S - η) S ∧ ρ₁ s ≠ ρ₂ s}

/-- A statement holds almost everywhere in an open logarithmic collar
exactly when it holds almost everywhere on the corresponding radial interval. -/
theorem ae_depth_iff (hS : 0 < S) (a b : ℝ) (P : ℝ → Prop) :
    (∀ᵐ z, z ∈ Ioo a b → P (S * exp (-z))) ↔
      ∀ᵐ s, s ∈ Ioo (S * exp (-b)) (S * exp (-a)) → P s := by
  rw [ae_iff, ae_iff]
  constructor
  · intro h
    have hd : Differentiable ℝ (fun z : ℝ => S * exp (-z)) := by fun_prop
    apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume hd.differentiableOn h)
    intro s hs
    obtain ⟨h₁,h₂⟩ := not_imp.mp hs
    have hp : 0 < s / S := div_pos ((mul_pos hS (exp_pos _)).trans h₁.1) hS
    have hu : log (s / S) < -a := (log_lt_iff_lt_exp hp).mpr
      ((div_lt_iff₀ hS).mpr (by rw [mul_comm]; exact h₁.2))
    have hv : -b < log (s / S) := (lt_log_iff_exp_lt hp).mpr
      ((lt_div_iff₀ hS).mpr (by rw [mul_comm]; exact h₁.1))
    have he : S * exp (- -log (s / S)) = s := by
      rw [neg_neg, exp_log hp, mul_div_cancel₀ _ hS.ne']
    refine ⟨-log (s / S), ?_, he⟩
    exact not_imp.mpr ⟨⟨by linarith, by linarith⟩, by rwa [he]⟩
  · intro h
    let N := {s | ¬ (s ∈ Ioo (S * exp (-b)) (S * exp (-a)) → P s)}
    have hd : DifferentiableOn ℝ (fun s => -log (s / S)) N := by
      intro s hs
      have hp := (mul_pos hS (exp_pos _)).trans (not_imp.mp hs).1.1
      have hdiv : DifferentiableAt ℝ (fun x => x / S) s := by fun_prop
      exact (hdiv.log (div_pos hp hS).ne').neg.differentiableWithinAt
    apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume hd h)
    intro z hz
    obtain ⟨h₁,h₂⟩ := not_imp.mp hz
    have hu := mul_lt_mul_of_pos_left (exp_lt_exp.mpr (neg_lt_neg h₁.2)) hS
    have hv := mul_lt_mul_of_pos_left (exp_lt_exp.mpr (neg_lt_neg h₁.1)) hS
    refine ⟨S * exp (-z), not_imp.mpr ⟨⟨hu,hv⟩, h₂⟩, ?_⟩
    simp only [mul_div_cancel_left₀ _ hS.ne', log_exp, neg_neg]

/-- Pull a common outer layer back to a closed depth interval. The endpoints
are harmless even when one or both assigned densities jump there. -/
theorem common_layer (hS : 0 < S)
    (h : ∀ᵐ s, s ∈ Ioo (S * exp (-b)) S → ρ₁ s = ρ₂ s) :
    ∀ᵐ z, z ∈ Icc 0 b → ρ₁ (S * exp (-z)) = ρ₂ (S * exp (-z)) := by
  have he := (ae_depth_iff hS 0 b (fun s => ρ₁ s = ρ₂ s)).mpr (by simpa using h)
  rw [← ae_restrict_iff' measurableSet_Icc, ← Measure.restrict_congr_set Ioo_ae_eq_Icc,
    ae_restrict_iff' measurableSet_Ioo]
  exact he

/-- An integrable representative of the pulled-back contrast satisfies the
exact support hypothesis of the sampled Laplace theorem. -/
theorem Reaches.starts_of_ae (h : Reaches S ρ₁ ρ₂) (hS : 0 < S)
    (hi : IntervalIntegrable F volume 0 b)
    (he : ∀ᵐ z, z ∈ Icc 0 b → F z = ρ₁ (S * exp (-z)) - ρ₂ (S * exp (-z))) :
    Sampling.StartsAtZero b F := by
  intro t ht htb
  have hs : uIcc 0 t ⊆ uIcc 0 b := by
    rw [uIcc_of_le ht.le, uIcc_of_le (ht.le.trans htb)]
    exact Icc_subset_Icc_right htb
  have hf : 0 ≤ᵐ[volume] fun z => |F z| := Eventually.of_forall fun _ => abs_nonneg _
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae hf (hi.mono_set hs).abs]
  refine ⟨ht, ?_⟩
  by_contra! hzero
  have hn := nonpos_iff_eq_zero.mp hzero
  have hz : ∀ᵐ z, z ∈ Ioo 0 t → F z = 0 := by
    rw [ae_iff]
    apply measure_mono_null _ hn
    intro z hz
    obtain ⟨hm,hz'⟩ := not_imp.mp hz
    exact ⟨Function.mem_support.mpr (abs_ne_zero.mpr hz'), Ioo_subset_Ioc_self hm⟩
  have hrad : ∀ᵐ s, s ∈ Ioo (S * exp (-t)) S → ρ₁ s = ρ₂ s := by
    have hu := ae_depth_iff hS 0 t (fun s => ρ₁ s = ρ₂ s)
    simp only [neg_zero, exp_zero, mul_one] at hu
    apply hu.mp
    filter_upwards [hz, he] with z h₁ h₂
    intro hm
    exact sub_eq_zero.mp ((h₂ ⟨hm.1.le, hm.2.le.trans htb⟩).symm.trans (h₁ hm))
  have hd : 0 < S - S * exp (-t) :=
    sub_pos.mpr (mul_lt_of_lt_one_right hS (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)))
  have hp := h _ hd
  rw [sub_sub_cancel] at hp
  rw [ae_iff] at hrad
  exact hp.ne' (measure_mono_null (fun _ hx => not_imp.mpr hx) hrad)

/-- Bounded Borel densities need only be bounded on the collar in question. -/
theorem Reaches.starts (h : Reaches S ρ₁ ρ₂) (hS : 0 < S) (hb : 0 < b)
    (h₁ : Measurable ρ₁) (h₂ : Measurable ρ₂)
    (hbound : ∃ L : ℝ, ∀ s ∈ Icc (S * exp (-b)) S, |ρ₁ s - ρ₂ s| ≤ L) :
    Sampling.StartsAtZero b (fun z => ρ₁ (S * exp (-z)) - ρ₂ (S * exp (-z))) := by
  obtain ⟨L,hL⟩ := hbound
  refine h.starts_of_ae hS ?_ (Eventually.of_forall fun _ _ => rfl)
  apply Kernel.intBounded (C := L) hb.le (by fun_prop)
  intro z hz
  exact hL _ ⟨mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hz.2)) hS.le,
    mul_le_of_le_one_right hS.le (exp_le_one_iff.mpr (neg_nonpos.mpr hz.1))⟩

/-- Direct profile version for the signed and one-sign radius theorems.
Identification of densities in the two coordinates is needed only a.e. -/
theorem Reaches.profile_starts (h : Reaches S ρ₁ ρ₂) (hS : 0 < S) (hb : 0 < b)
    (p q : Fluid.Profile b)
    (hp : ∀ᵐ z, z ∈ Icc 0 b → p.density z = ρ₁ (S * exp (-z)))
    (hq : ∀ᵐ z, z ∈ Icc 0 b → q.density z = ρ₂ (S * exp (-z))) :
    Sampling.StartsAtZero b (p.density - q.density) := by
  have hm := right_mem_Icc.mpr hb.le
  refine h.starts_of_ae hS ((Fluid.density_integrable p hm).sub
    (Fluid.density_integrable q hm)) ?_
  filter_upwards [hp, hq] with z h₁ h₂
  intro hz
  rw [Pi.sub_apply, h₁ hz, h₂ hz]

/-- If the densities agree essentially outside S, they agree in depth
on every layer whose inner radius is at least S. Zero thickness is allowed. -/
theorem common_profiles {R : ℝ} (hR : 0 < R) (hS : S ≤ R * exp (-b))
    (h : ∀ᵐ s, S < s → ρ₁ s = ρ₂ s) (p q : Fluid.Profile b)
    (hp : ∀ᵐ z, z ∈ Icc 0 b → p.density z = ρ₁ (R * exp (-z)))
    (hq : ∀ᵐ z, z ∈ Icc 0 b → q.density z = ρ₂ (R * exp (-z))) :
    ∀ᵐ z, z ∈ Icc 0 b → p.density z = q.density z := by
  have he : ∀ᵐ s, s ∈ Ioo (R * exp (-b)) R → ρ₁ s = ρ₂ s :=
    h.mono fun _ hs hx => hs (hS.trans_lt hx.1)
  filter_upwards [common_layer hR he, hp, hq] with z h₀ h₁ h₂
  intro hz
  exact (h₁ hz).trans ((h₀ hz).trans (h₂ hz).symm)

end TidalCamouflage.Radius
