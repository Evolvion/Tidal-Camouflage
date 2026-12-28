import TidalCamouflage.ReductionQuotient
import TidalCamouflage.TransferODE
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Gluing across finitely many interfaces

A continuous function with uniformly bounded derivative away from a finite
set is Lipschitz. Applying this twice gives the absolute continuity required
by the transfer problem. A bounded drift is allowed to jump on the same set.
-/

noncomputable section
namespace TidalCamouflage.Reduction

open Filter Set Topology

variable {x χ ν ℓ : ℝ} {h v ρ E P H D : ℝ → ℝ}

open MeasureTheory

variable {a b k c : ℝ} {S : Set ℝ} {f X U K : ℝ → ℝ}

private theorem piecewise_bound (hs : S.Finite)
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ S → DifferentiableAt ℝ f t ∧ |deriv f t| ≤ k) :
    |f b - f a| ≤ k*(b-a) := by
  induction S,hs using Set.Finite.induction_on generalizing a b with
  | empty =>
    rcases hab.eq_or_lt with rfl|hlt
    · simp
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f hlt hf (fun t ht =>
      (hd t ht (notMem_empty _)).1.differentiableWithinAt)
    have h := (hd _ ht (notMem_empty _)).2
    rw [he, abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at h
    exact h
  | @insert t S _ _ ih =>
    by_cases ht : t ∈ Ioo a b
    · have h₁ := ih ht.1.le (hf.mono (Icc_subset_Icc le_rfl ht.2.le))
        (fun y hy hs => hd _ ⟨hy.1,hy.2.trans ht.2⟩
          (by simp only [mem_insert_iff,not_or]; exact ⟨hy.2.ne,hs⟩))
      have h₂ := ih ht.2.le (hf.mono (Icc_subset_Icc ht.1.le le_rfl))
        (fun y hy hs => hd _ ⟨ht.1.trans hy.1,hy.2⟩
          (by simp only [mem_insert_iff,not_or]; exact ⟨hy.1.ne',hs⟩))
      exact (abs_sub_le (f b) (f t) (f a)).trans (by linarith)
    · apply ih hab hf
      intro y hy hs
      exact hd y hy (by simp only [mem_insert_iff,not_or]; exact ⟨by rintro rfl; contradiction,hs⟩)

theorem piecewise_ac (hs : S.Finite) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hf : ContinuousOn f (Icc 0 b))
    (hd : ∀ t ∈ Ioo 0 b, t ∉ S → DifferentiableAt ℝ f t ∧ |deriv f t| ≤ k) :
    AbsolutelyContinuousOnInterval f 0 b := by
  have h (x : ℝ) (hx : x ∈ Icc 0 b) (y : ℝ) (hy : y ∈ Icc 0 b) (hxy : x ≤ y) :
      dist (f y) (f x) ≤ k*dist y x := by
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact piecewise_bound hs hxy (hf.mono (Icc_subset_Icc hx.1 hy.2))
      (fun z hz => hd z ⟨hx.1.trans_lt hz.1,hz.2.trans_le hy.2⟩)
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨k,hk⟩)
  rw [uIcc_of_le hb]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total y x with hxy|hxy
  · exact h _ hy _ hx hxy
  · rw [dist_comm,dist_comm x]
    exact h _ hx _ hy hxy

/-- The layer bound only concerns smooth points. No value assigned to
a discontinuity can affect the measurements. -/
theorem piecewise_layer (hs : S.Finite) (hb : 0 < b) (hk : 0 ≤ k)
    (hK : ∀ t ∈ Icc 0 b, t ∉ S → ContinuousAt K t ∧ |K t| ≤ k) :
    Transfer.Layer K b k := by
  have hmem := hs.countable.ae_notMem volume
  have he : Icc 0 b =ᵐ[volume] (Icc 0 b \ S) := by
    filter_upwards [hmem] with x hx
    exact propext ⟨fun h => ⟨h,hx⟩,fun h => h.1⟩
  have hc : ContinuousOn K (Icc 0 b \ S) :=
    fun t ht => (hK _ ht.1 ht.2).1.continuousWithinAt
  have hm : AEStronglyMeasurable K (volume.restrict (Icc 0 b)) := by
    rw [Measure.restrict_congr_set he]
    exact hc.aestronglyMeasurable (measurableSet_Icc.diff hs.measurableSet)
  refine ⟨hb,hk,?_,?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb.le]
    apply (integrableOn_const (C := k) (measure_Icc_lt_top (μ := volume)
      (a := 0) (b := b)).ne).mono' hm
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hmem] with t ht ht'
    exact (Real.norm_eq_abs _).trans_le (hK _ ht ht').2
  · rw [uIcc_of_le hb.le]
    filter_upwards [hmem] with t ht
    exact fun h => (hK t h ht).2

/-- Pass to the actual derivative of X. The auxiliary formula U for X'
need not be assigned its continuous trace on the exceptional set. -/
theorem piecewise_solution (hs : S.Finite) (hb : 0 < b) (hk : 0 ≤ k) (hν : 0 < ν)
    (hK : ∀ t ∈ Icc 0 b, t ∉ S → |K t| ≤ k)
    (hreg : ∀ t ∈ Icc 0 b, t ∉ S → Reduced X U ν (K t) t)
    (hj : ∀ t ∈ Icc 0 b, t ∈ S → ContinuousAt X t ∧ ContinuousAt (deriv X) t)
    (hX : X 0 = c) (hV : deriv X 0 / ν = 1-c) :
    Transfer.Solution K ν b c X (fun t => deriv X t / ν) := by
  have hXu : EqOn (deriv X) U (Icc 0 b \ S) :=
    fun _ ht => (hreg _ ht.1 ht.2).first.deriv
  have hc : ContinuousOn X (Icc 0 b) := by
    intro t ht
    by_cases h : t ∈ S
    · exact (hj _ ht h).1.continuousWithinAt
    · exact (hreg _ ht h).first.continuousAt.continuousWithinAt
  have hv : ContinuousOn (deriv X) (Icc 0 b) := by
    intro t ht
    by_cases h : t ∈ S
    · exact (hj _ ht h).2.continuousWithinAt
    · have he : deriv X =ᶠ[𝓝[Icc 0 b] t] U := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (hs.isClosed.isOpen_compl.mem_nhds h)] with y hy hy'
        exact hXu ⟨hy,hy'⟩
      exact ((hreg t ht h).second.hasDerivWithinAt.congr_of_eventuallyEq_of_mem
        he ht).continuousWithinAt
  have he (t : ℝ) (ht : t ∈ Ioo 0 b) (h : t ∉ S) : Reduced X (deriv X) ν (K t) t := by
    have hu : deriv X =ᶠ[𝓝 t] U := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2,
        hs.isClosed.isOpen_compl.mem_nhds h] with y hy hy'
      exact hXu ⟨hy,hy'⟩
    have h₀ := hreg t (Ioo_subset_Icc_self ht) h
    refine ⟨h₀.first.differentiableAt.hasDerivAt,?_⟩
    rw [hu.self_of_nhds]
    exact h₀.second.congr_of_eventuallyEq hu
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  simp only [Real.norm_eq_abs] at hA hB
  have ha := (abs_nonneg _).trans (hA 0 ⟨le_rfl,hb.le⟩)
  have hbp := (abs_nonneg _).trans (hB 0 ⟨le_rfl,hb.le⟩)
  have hx := piecewise_ac hs hb.le hbp hc (fun t ht h =>
    ⟨(he t ht h).first.differentiableAt,hB _ (Ioo_subset_Icc_self ht)⟩)
  have hd : AbsolutelyContinuousOnInterval (deriv X) 0 b := by
    apply piecewise_ac hs hb.le (by positivity : 0 ≤ ν^2*A + k*B) hv
    intro t ht h
    have hd := (he t ht h).second
    have hm := Ioo_subset_Icc_self ht
    refine ⟨hd.differentiableAt,?_⟩
    rw [hd.deriv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hA _ hm) (sq_nonneg _))
      (mul_le_mul (hK _ hm h) (hB _ hm) (abs_nonneg _) hk)
  refine ⟨hx,?_,hX,hV,?_⟩
  · simpa only [div_eq_mul_inv,mul_comm] using hd.const_mul ν⁻¹
  · rw [uIcc_of_le hb.le]
    filter_upwards [(hs.insert 0 |>.insert b).countable.ae_notMem volume] with t ht
    intro ht'
    simp only [mem_insert_iff,not_or] at ht
    exact (he _ ⟨lt_of_le_of_ne ht'.1 (Ne.symm ht.2.1),lt_of_le_of_ne ht'.2 ht.1⟩
      ht.2.2).scaled hν.ne'

end TidalCamouflage.Reduction
