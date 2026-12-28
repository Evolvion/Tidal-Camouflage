import TidalCamouflage.SamplingBounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
The local support theorem for separated, divergent-reciprocal samples.
An exponentially small transform on the specified samples forces a
bounded density to vanish almost everywhere on an initial interval.
The proof uses the finite observation inequality, with no restriction
on how often the density can change sign.
-/

noncomputable section
namespace TidalCamouflage.Sampling

open MeasureTheory Finset Real Filter
open scoped Topology

variable {β : ℕ → ℝ} {a t C : ℝ} {F : ℝ → ℝ}

theorem Spaced.tendsto (h : Spaced β) (hp : ∀ i, 0 < β i) :
    Tendsto β atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
  intro i
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · simpa only [Nat.cast_zero] using (hp 0).le
  have := h hi
  rw [Nat.sub_zero] at this
  linarith [hp 0]

/-- Every tail contains a finite block whose center is near the chosen
depth, with small variance. -/
theorem exists_block (hp : ∀ i, 0 < β i) (h : Spaced β)
    (hdiv : ¬ Summable fun i => (β i)⁻¹) (ht : 0 < t)
    {ε : ℝ} (hε : 0 < ε) {P : ℕ → Prop} (he : ∀ᶠ i in atTop, P i) :
    ∃ s : Finset ℕ, (∀ i ∈ s, P i) ∧ t ≤ center β s ∧ center β s ≤ t + ε ∧
      variance β s ≤ ε * (t + ε) := by
  have hinv := tendsto_inv_atTop_zero.comp (h.tendsto hp)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.and (hinv.eventually (gt_mem_nhds hε)))
  have big : ∃ s : Finset ℕ, (∀ i ∈ s, N ≤ i) ∧ t ≤ center β s := by
    by_contra! hsmall
    apply hdiv
    apply summable_of_sum_le (c := t + center β (range N)) (fun i => (inv_pos.mpr (hp i)).le)
    intro s
    rw [← sum_filter_add_sum_filter_not s (N ≤ ·)]
    refine add_le_add (hsmall (s.filter (N ≤ ·)) (fun i hi => (mem_filter.mp hi).2)).le ?_
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun i hi => mem_range.mpr (lt_of_not_ge (mem_filter.mp hi).2)
    · exact fun i _ _ => (inv_pos.mpr (hp i)).le
  obtain ⟨s,hs,hb⟩ := big
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hsm : center β s ≤ t + ε
    · refine ⟨s, fun i hi => (hN i (hs i hi)).1, hb, hsm, ?_⟩
      apply le_trans _ (mul_le_mul_of_nonneg_left hsm hε.le)
      unfold variance center
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hN i (hs i hi)).2.le (inv_pos.mpr (hp i)).le
    · have hne : s.Nonempty := by
        by_contra! hem
        simp [hem, center] at hb
        linarith
      obtain ⟨i,hi⟩ := hne
      refine ih (s.erase i) (erase_ssubset hi) (fun j hj => hs j (mem_of_mem_erase hj)) ?_
      have heq : (β i)⁻¹ + center β (s.erase i) = center β s := add_sum_erase s (fun j => (β j)⁻¹) hi
      have hir : (β i)⁻¹ < ε := (hN i (hs i hi)).2
      linarith

/-- Exponential decay of the samples forces the primitive to vanish
on an explicitly specified interval. -/
theorem primitive_zero (hp : ∀ i, 0 < β i) (h : Spaced β)
    (hdiv : ¬ Summable fun i => (β i)⁻¹)
    (hf : IntervalIntegrable F volume 0 a) (hC : 0 ≤ C)
    (hF : ∀ x ∈ Set.Icc 0 a, |F x| ≤ C)
    {B d D : ℝ} (hB : 0 ≤ B) (hd : 0 < d) (hD : 1 ≤ D)
    (hdec : ∀ᶠ i in atTop, |sample a F (β i)| ≤ B * exp (-d*β i))
    (ht : 0 < t) (ha : t ≤ a) (hsmall : 2*D*t + 4/D < d/2) :
    (∫ x in (0:ℝ)..t, F x) = 0 := by
  have hD' : 0 < D := by linarith
  let bound := fun ε : ℝ => C * √(ε^2 + ε*(t+ε)) + B * (8/d^2) * (ε*(t+ε))
  have hc : Continuous bound := by unfold bound; fun_prop
  have h0 : Tendsto bound (𝓝[>] 0) (𝓝 0) := by
    simpa [bound] using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hs : ∀ᶠ ε : ℝ in 𝓝[>] 0, 2*D*(t+ε) + 4/D < d/2 := by
    have hc' : Continuous (fun ε : ℝ => 2*D*(t+ε) + 4/D) := by fun_prop
    exact (hc'.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto.eventually
      (gt_mem_nhds (show 2*D*(t+0) + 4/D < d/2 by simpa using hsmall))
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto h0
  filter_upwards [self_mem_nhdsWithin,hs] with ε hε he
  have hpos : 0 < ε := hε
  obtain ⟨s,hse,hlo,hhi,hv⟩ := exists_block hp h hdiv ht hpos hdec
  have small : 2*D*center β s + 4/D ≤ d/2 := by nlinarith
  have hcert := finite_certificate h.strictMono.injective hp s ht.le ha hC hf hF
    (fun _ => 0) (fun i => B * exp (-d*β i)) (by simpa using hse)
  simp only [mul_zero, sum_const_zero, sub_zero] at hcert
  refine hcert.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC)
    ((weighted_noise hp h hD s hd hB small).trans (mul_le_mul_of_nonneg_left hv (by positivity))))
  exact add_le_add (by nlinarith) hv

/-- A nonzero signal is present in every interval adjacent to depth zero.
This convention ignores the values assigned at individual interfaces. -/
def StartsAtZero (a : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ t, 0 < t → t ≤ a → 0 < ∫ x in (0:ℝ)..t, |F x|

theorem local_support (hp : ∀ i, 0 < β i) (h : Spaced β)
    (hdiv : ¬ Summable fun i => (β i)⁻¹) (ha : 0 < a)
    (hf : IntervalIntegrable F volume 0 a) (hC : 0 ≤ C)
    (hF : ∀ x ∈ Set.Icc 0 a, |F x| ≤ C) (hstart : StartsAtZero a F)
    {B d : ℝ} (hB : 0 ≤ B) (hd : 0 < d) :
    ∃ᶠ i in atTop, B * exp (-d*β i) < |sample a F (β i)| := by
  by_contra! hdec
  let D := max 1 (16/d)
  have hD : 1 ≤ D := le_max_left _ _
  have hDp : 0 < D := by linarith
  have hdD : 4/D ≤ d/4 := by
    have := (div_le_iff₀ hd).mp (show 16/d ≤ D from le_max_right _ _)
    rw [div_le_iff₀ hDp]
    linarith
  let b := min a (d/(16*D))
  have hb : 0 < b := lt_min ha (by positivity)
  have hba : b ≤ a := min_le_left _ _
  have hz : Set.EqOn (fun y => ∫ x in (0:ℝ)..y, F x) (fun _ => 0) (Set.Ioo 0 b) := by
    intro t ht
    apply primitive_zero hp h hdiv hf hC hF hB hd hD hdec ht.1 (ht.2.le.trans hba)
    have hlt : t * (16 * D) < d :=
      (lt_div_iff₀ (by positivity)).mp (ht.2.trans_le (min_le_right _ _))
    linarith
  have hzero : (∫ x in (0:ℝ)..b, |F x|) = ∫ _ in (0:ℝ)..b, (0:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hf.ae_hasDerivAt_integral, show ∀ᵐ x : ℝ, x ≠ b by simp [ae_iff]] with x hx hne hxb
    rw [Set.uIoc_of_le hb.le] at hxb
    have hxi : x ∈ Set.Ioo 0 b := ⟨hxb.1, lt_of_le_of_ne hxb.2 hne⟩
    rw [Set.uIcc_of_le ha.le] at hx
    have hdv := hx ⟨hxb.1.le, hxb.2.trans hba⟩ 0 ⟨le_rfl, ha.le⟩
    have heq : F x = 0 := hdv.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      (hz.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxi)))
    simp [heq]
  have hpos := hstart b hb hba
  simp [hzero] at hpos


/-- A Volterra error of lower integral order preserves the initial
support, even for signed functions. -/
theorem startsAtZero_of_volterra {g : ℝ → ℝ} (hstart : StartsAtZero a g)
    (hg : IntervalIntegrable (fun x => |g x|) volume 0 a)
    (hf : IntervalIntegrable F volume 0 a) (hC : 0 ≤ C)
    (he : ∀ t ∈ Set.Icc 0 a, |F t - g t| ≤ C * ∫ x in (0:ℝ)..t, |g x|) :
    StartsAtZero a F := by
  intro t ht hta
  let b := min t (1 / (C+1))
  have hb : 0 < b := lt_min ht (by positivity)
  have hbt : b ≤ t := min_le_left _ _
  have hba := hbt.trans hta
  have hbC : b * C < 1 := by
    have := (le_div_iff₀ (by positivity)).mp (show b ≤ 1/(C+1) from min_le_right _ _)
    linarith
  have hgt := hg.mono_set (c := 0) (d := b) (by
    simp only [Set.uIcc_of_le hb.le, Set.uIcc_of_le (ht.le.trans hta)]
    exact Set.Icc_subset_Icc_right hba)
  have hft : IntervalIntegrable (fun x => |F x|) volume 0 t := by
    simpa only [Real.norm_eq_abs] using hf.norm.mono_set (c := 0) (d := t) (by
      simp only [Set.uIcc_of_le ht.le, Set.uIcc_of_le (ht.le.trans hta)]
      exact Set.Icc_subset_Icc_right hta)
  have hfb := hft.mono_set (c := 0) (d := b) (by
    simp only [Set.uIcc_of_le ht.le, Set.uIcc_of_le hb.le]
    exact Set.Icc_subset_Icc_right hbt)
  let J := ∫ x in (0:ℝ)..b, |g x|
  have hJ : 0 < J := hstart _ hb hba
  have hbound : J ≤ ∫ x in (0:ℝ)..b, (|F x| + C*J) := by
    refine intervalIntegral.integral_mono_on hb.le hgt (hfb.add intervalIntegrable_const) ?_
    intro x hx
    have hm : (∫ u in (0:ℝ)..x, |g u|) ≤ J :=
      intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Eventually.of_forall fun _ => abs_nonneg _) hgt
    have hu := (he x ⟨hx.1,hx.2.trans hba⟩).trans (mul_le_mul_of_nonneg_left hm hC)
    have htriangle := abs_sub (F x) (F x-g x)
    rw [sub_sub_cancel] at htriangle
    exact htriangle.trans (add_le_add le_rfl hu)
  rw [intervalIntegral.integral_add hfb intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hbound
  apply lt_of_lt_of_le _ (intervalIntegral.integral_mono_interval le_rfl hb.le hbt
    (Eventually.of_forall fun _ => abs_nonneg _) hft)
  nlinarith [mul_lt_mul_of_pos_right hbC hJ]

end TidalCamouflage.Sampling
