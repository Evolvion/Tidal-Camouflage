import TidalCamouflage.KernelBridgeODE

/-!
# Borel representatives of an essentially bounded layer

A transfer layer specifies a coefficient up to null sets. The Volterra
construction uses pointwise bounded Borel representatives. We may choose
one representative for the entire family of frequencies.
-/

noncomputable section
namespace TidalCamouflage.Kernel

open MeasureTheory Set Filter Topology

variable {a b k ν c d M τ : ℝ} {K X V B R : ℝ → ℝ}

/-- Changes of the coefficient on a null set leave every flow unchanged. -/
theorem Flow.congr_ae {B' : ℝ → ℝ} (h : Flow a τ B R)
    (he : ∀ᵐ t : ℝ, t ∈ Icc 0 a → B t = B' t) : Flow a τ B' R := by
  refine ⟨h.meas,h.bound,?_⟩
  intro z hz
  refine (h.eqn z hz).trans (congrArg (Real.exp (-τ*(a-z))*R a + ·) ?_)
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(measurePreserving_add_left (volume : Measure ℝ) z
    ).quasiMeasurePreserving.ae he] with u hu
  intro hu'
  rw [uIoc_of_le (sub_nonneg.mpr hz.2)] at hu'
  have hu₁ : z+u ∈ Icc 0 a := ⟨add_nonneg hz.1 hu'.1.le, by linarith [hu'.2]⟩
  simp only [hu hu₁]

/-- Passing to the inward coordinate preserves the essential drift bound.
Only a.e. equality is needed to reuse the integral flow. -/
theorem collarProfile (L : Transfer.Layer K b k) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ B, Profile a k B ∧ ∀ᵐ t : ℝ, t ∈ Icc 0 a → K (b-t)/2 = B t := by
  let f := fun t => K (b-t)/2
  have hi : IntervalIntegrable f volume 0 a := by
    have hsub : uIcc (b-a) b ⊆ uIcc 0 b := by
      rw [uIcc_of_le (sub_le_self _ ha), uIcc_of_le L.depth.le]
      exact Icc_subset_Icc (sub_nonneg.mpr hab) le_rfl
    simpa [f] using (((L.integrable.mono_set hsub).symm.comp_sub_left b).div_const 2)
  have hm : AEStronglyMeasurable f (volume.restrict (Icc 0 a)) :=
    Integrable.aestronglyMeasurable ((intervalIntegrable_iff_integrableOn_Icc_of_le ha).mp hi)
  let F := hm.mk f
  let S := {t | |F t| ≤ k/2}
  have hF : Measurable F := hm.stronglyMeasurable_mk.measurable
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  refine ⟨S.indicator F, ⟨hF.indicator hS,?_⟩,?_⟩
  · intro t _
    by_cases h : t ∈ S
    · rw [indicator_of_mem h]; exact h
    · rw [indicator_of_notMem h,abs_zero]; linarith [L.nonneg]
  · have he : ∀ᵐ t : ℝ, t ∈ Icc 0 a → f t = F t :=
      (ae_restrict_iff' measurableSet_Icc).mp hm.ae_eq_mk
    filter_upwards [he,
      ((volume : Measure ℝ).measurePreserving_sub_left b).quasiMeasurePreserving.ae L.bound]
      with t ht hb
    intro ht'
    have hmem : b-t ∈ uIcc 0 b := by
      rw [uIcc_of_le L.depth.le]
      exact ⟨by linarith [ht'.2], sub_le_self _ ht'.1⟩
    have hmem' : t ∈ S := by
      change |F t| ≤ k/2
      rw [← ht ht']
      unfold f
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (hb hmem) (by norm_num)
    exact (ht ht').trans (indicator_of_mem hmem' F).symm

end TidalCamouflage.Kernel
