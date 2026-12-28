import TidalCamouflage.Weights

/-!
A finite observation inequality. Lagrange weights recover the primitive
of a bounded function, with a bias controlled by two sums of the inverse
sample rates. This proof uses neither a sign nor continuity of the signal.
-/

noncomputable section
namespace TidalCamouflage.Sampling

open MeasureTheory Finset Real

/-- A Laplace sample restricted to the known interval of depth. -/
def sample (a : ℝ) (F : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..a, exp (-r*x) * F x

private theorem ramp {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    (∫ x in (0:ℝ)..a, max 0 (d-x)) ≤ d^2/2 := by
  let c := min a d
  have hc : c ≤ a := min_le_left _ _
  have htc : 0 ≤ c := le_min ha hd
  have h1 : (∫ x in c..a, max 0 (d-x)) = 0 := by
    rcases le_total a d with h|h
    · simp [c, min_eq_left h]
    · have h' : (∫ x in c..a, max 0 (d-x)) = ∫ _ in c..a, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hc]
        exact fun x hx => max_eq_left (sub_nonpos.mpr (by simpa only [c, min_eq_right h] using hx.1))
      simp [h']
  have h2 : (∫ x in (0:ℝ)..c, max 0 (d-x)) = ∫ x in (0:ℝ)..c, d-x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le htc]
    exact fun x hx => max_eq_right (sub_nonneg.mpr (hx.2.trans (min_le_right _ _)))
  have hcont : Continuous fun x : ℝ => max 0 (d-x) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 c)
    (hcont.intervalIntegrable c a), h1, h2, intervalIntegral.integral_sub
      intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  nlinarith [sq_nonneg (c-d)]

private theorem cut_bound {w u : ℝ → ℝ} {a b d m : ℝ}
    (hw : Continuous w) (hu : Continuous u) (hab : a ≤ b) (hm : 0 ≤ m)
    (hb : ∀ x ∈ Set.Icc a b, w x ∈ Set.Icc (0:ℝ) m)
    (hr : (∫ x in a..b, max 0 (u x)) ≤ d^2/2) :
    (∫ x in a..b, u x * w x) ≤ m * (d^2/2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hr hm)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab ((hu.mul hw).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_const.max hu)).intervalIntegrable _ _)
  intro x hx
  change u x * w x ≤ m * max 0 (u x)
  rw [mul_comm m]
  exact mul_le_mul (le_max_right _ _) (hb x hx).2 (hb x hx).1 (le_max_left _ _)

/-- The discrepancy between a decreasing weight and the indicator of
the interval ending at the target. -/
def discrepancy (S : ℝ → ℝ) (a t : ℝ) : ℝ :=
  (∫ x in (0:ℝ)..t, 1-S x) + ∫ x in t..a, S x

theorem discrepancy_bound {S : ℝ → ℝ} (hc : Continuous S)
    (hm : AntitoneOn S (Set.Ici 0)) (hb : ∀ x, 0 ≤ x → S x ∈ Set.Icc (0:ℝ) 1)
    {t a d : ℝ} (ht : 0 ≤ t) (ha : t ≤ a) (hd : 0 ≤ d) :
    d * discrepancy S a t ≤
      (∫ x in (0:ℝ)..a, (x-t)*S x) + t^2/2 + d^2/2 := by
  have rl : (∫ x in (0:ℝ)..t, max 0 (d-(t-x))) ≤ d^2/2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => max 0 (d-x)) t, sub_self, sub_zero]
    exact ramp ht hd
  have rr : (∫ x in t..a, max 0 (d-(x-t))) ≤ d^2/2 := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => max 0 (d-x)) t, sub_self]
    exact ramp (sub_nonneg.mpr ha) hd
  have h₁ := cut_bound (w := fun x => 1-S x) (u := fun x => d-(t-x))
    (continuous_const.sub hc) (by fun_prop) ht (sub_nonneg.mpr (hb _ ht).2)
    (fun x hx => ⟨sub_nonneg.mpr (hb x hx.1).2,
      sub_le_sub_left (hm hx.1 ht hx.2) 1⟩) rl
  have h₂ := cut_bound (w := S) (u := fun x => d-(x-t)) hc (by fun_prop)
    ha (hb t ht).1 (fun x hx => ⟨(hb x (ht.trans hx.1)).1, hm ht (ht.trans hx.1) hx.1⟩) rr
  have hw : Continuous (fun x => (x-t)*S x) := by fun_prop
  have hl : (∫ x in (0:ℝ)..t, (d-(t-x))*(1-S x)) =
      d * (∫ x in (0:ℝ)..t, 1-S x) +
      (∫ x in (0:ℝ)..t, x-t) - ∫ x in (0:ℝ)..t, (x-t)*S x := by
    have hC : Continuous (fun x => d*(1-S x)) := by fun_prop
    have hD : Continuous (fun x : ℝ => x-t) := by fun_prop
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hC.intervalIntegrable _ _) (hD.intervalIntegrable _ _),
      ← intervalIntegral.integral_sub ((show Continuous (fun x => d*(1-S x)+(x-t)) by fun_prop).intervalIntegrable _ _) (hw.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  have hr : (∫ x in t..a, (d-(x-t))*S x) =
      d * (∫ x in t..a, S x) - ∫ x in t..a, (x-t)*S x := by
    have hC : Continuous (fun x => d*S x) := by fun_prop
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hC.intervalIntegrable _ _) (hw.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  rw [hl, intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
    intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul] at h₁
  rw [hr] at h₂
  rw [discrepancy, ← intervalIntegral.integral_add_adjacent_intervals
    (hw.intervalIntegrable 0 t) (hw.intervalIntegrable t a)]
  linarith

private theorem integral_weight_bound {a b C : ℝ} {w F : ℝ → ℝ}
    (h : a ≤ b) (hw : Continuous w)
    (hp : ∀ x ∈ Set.Icc a b, 0 ≤ w x) (hb : ∀ x ∈ Set.Icc a b, |F x| ≤ C) :
    |∫ x in a..b, w x * F x| ≤ C * ∫ x in a..b, w x := by
  rw [← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le h _ ((continuous_const.mul hw).intervalIntegrable _ _)
  filter_upwards with x hx
  have hx' := Set.Ioc_subset_Icc_self hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp x hx'), mul_comm]
  exact mul_le_mul_of_nonneg_right (hb x hx') (hp x hx')

private theorem integral_discrepancy {a t C : ℝ} {S F : ℝ → ℝ}
    (ht : 0 ≤ t) (ha : t ≤ a) (hc : Continuous S)
    (hs : ∀ x, 0 ≤ x → S x ∈ Set.Icc (0:ℝ) 1)
    (hf : IntervalIntegrable F volume 0 a) (hF : ∀ x ∈ Set.Icc 0 a, |F x| ≤ C) :
    |(∫ x in (0:ℝ)..t, F x) - ∫ x in (0:ℝ)..a, S x * F x| ≤ C * discrepancy S a t := by
  have hf₁ := hf.mono_set (c := 0) (d := t) (by
    simp only [Set.uIcc_of_le ht, Set.uIcc_of_le (ht.trans ha)]
    exact Set.Icc_subset_Icc_right ha)
  have hf₂ := hf.mono_set (c := t) (d := a) (by
    simp only [Set.uIcc_of_le ha, Set.uIcc_of_le (ht.trans ha)]
    exact Set.Icc_subset_Icc_left ht)
  have h₁ := integral_weight_bound (w := fun x => 1-S x) (F := F)
    ht (continuous_const.sub hc) (fun x hx => sub_nonneg.mpr (hs x hx.1).2)
    (C := C) (fun x hx => hF x ⟨hx.1, hx.2.trans ha⟩)
  have h₂ := integral_weight_bound ha hc (fun x hx => (hs x (ht.trans hx.1)).1)
    (F := F) (C := C) (fun x hx => hF x ⟨ht.trans hx.1, hx.2⟩)
  simp_rw [sub_mul, one_mul] at h₁
  rw [intervalIntegral.integral_sub hf₁ (hf₁.continuousOn_mul hc.continuousOn)] at h₁
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf₁.continuousOn_mul hc.continuousOn) (hf₂.continuousOn_mul hc.continuousOn),
    ← sub_sub, discrepancy, mul_add]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

theorem weighted_integral {β : ℕ → ℝ} {F : ℝ → ℝ} {a : ℝ}
    (s : Finset ℕ) (hf : IntervalIntegrable F volume 0 a) :
    (∫ x in (0:ℝ)..a, tail β s x * F x) =
      ∑ i ∈ s, weight β s i * sample a F (β i) := by
  have H (i : ℕ) : IntervalIntegrable (fun x => weight β s i * (exp (-β i*x) * F x))
      volume 0 a := by
    refine IntervalIntegrable.const_mul ?_ _
    exact hf.continuousOn_mul (by fun_prop)
  unfold tail sample
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum (fun i _ => H i)]
  simp_rw [intervalIntegral.integral_const_mul]

/-- At the center of the sample block the error is at most the uniform
bound times the root-sum-square of the inverse rates. Off center, the
squared displacement is added to the variance. -/
theorem finite_bias {β : ℕ → ℝ} (hinj : Function.Injective β) (hp : ∀ i, 0 < β i)
    (s : Finset ℕ) {a t C : ℝ} (ht : 0 ≤ t) (ha : t ≤ a) (hC : 0 ≤ C)
    {F : ℝ → ℝ} (hf : IntervalIntegrable F volume 0 a)
    (hF : ∀ x ∈ Set.Icc 0 a, |F x| ≤ C) :
    |(∫ x in (0:ℝ)..t, F x) - ∑ i ∈ s, weight β s i * sample a F (β i)| ≤
      C * √((center β s - t)^2 + variance β s) := by
  rw [← weighted_integral s hf]
  have htc := tail_continuous β s
  have hb := tail_bounds hinj hp s
  refine (integral_discrepancy ht ha htc hb hf hF).trans (mul_le_mul_of_nonneg_left ?_ hC)
  let D := discrepancy (tail β s) a t
  have hD : 0 ≤ D := add_nonneg
    (intervalIntegral.integral_nonneg ht (fun x hx => sub_nonneg.mpr (hb _ hx.1).2))
    (intervalIntegral.integral_nonneg ha (fun x hx => (hb _ (ht.trans hx.1)).1))
  have h := discrepancy_bound htc (tail_antitone hinj hp s) hb ht ha hD
  have h' := (tail_moments hinj hp s (ht.trans ha) ha).2
  apply Real.le_sqrt_of_sq_le
  change D^2 ≤ _
  change D * D ≤ _ at h
  linarith

end TidalCamouflage.Sampling
