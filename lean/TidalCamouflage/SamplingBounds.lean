import TidalCamouflage.FiniteData

/-!
Amplification of errors by the finite reconstruction rule. The estimate
is uniform in the number of samples and in the largest gap. Rates need
only grow at least as fast as their indices.
-/

noncomputable section
namespace TidalCamouflage.Sampling

open MeasureTheory Finset Real

private theorem factorial_le (s : Finset ℕ) (h : ∀ i ∈ s, 0 < i) :
    (s.card.factorial : ℝ) ≤ ∏ i ∈ s, (i : ℝ) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hi ih =>
    have hp : ∀ j ∈ s, 0 < j := fun j hj => h j (mem_insert_of_mem hj)
    have hpos : 0 < i := h i (mem_insert_self _ _)
    have hne : i ∉ s := fun he => (lt_irrefl _) (hi _ he)
    have hsub : s ⊆ Icc 1 (i-1) := fun j hj => mem_Icc.mpr ⟨hp j hj, Nat.le_sub_one_of_lt (hi _ hj)⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Icc] at hcard
    rw [card_insert_of_notMem hne, Nat.factorial_succ, Nat.cast_mul, prod_insert hne]
    apply mul_le_mul _ (ih hp) (by positivity) (by positivity)
    exact_mod_cast (show s.card + 1 ≤ i by omega)

private theorem side_bound {s : Finset ℕ} (f : ℕ → ℕ) (hinj : Set.InjOn f s)
    (hp : ∀ j ∈ s, 0 < f j) {L : ℝ} (hL : 0 ≤ L) :
    ∏ j ∈ s, L / (f j : ℝ) ≤ exp L := by
  have h := factorial_le (s.image f) (by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact hp j hj)
  rw [card_image_iff.mpr hinj, prod_image hinj] at h
  rw [prod_div_distrib, prod_const]
  exact (div_le_div_of_nonneg_left (pow_nonneg hL _) (by positivity) h).trans
    (pow_div_factorial_le_exp L hL s.card)

/-- Gaps of at least one, in a form useful for estimating products. -/
def Spaced (β : ℕ → ℝ) : Prop :=
  ∀ ⦃i j⦄, i < j → ((j-i : ℕ) : ℝ) ≤ β j - β i

variable {β : ℕ → ℝ} {i j : ℕ} {D : ℝ}

theorem Spaced.strictMono (h : Spaced β) : StrictMono β := by
  intro i j hij
  have hp : 0 < ((j-i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hij
  exact sub_pos.mp (hp.trans_le (h hij))

private theorem near_bound {s : Finset ℕ} (h : Spaced β) {L : ℝ} (hL : 0 ≤ L)
    (hne : ∀ j ∈ s, j ≠ i) :
    ∏ j ∈ s, L / |β j - β i| ≤ exp (2*L) := by
  rw [← prod_filter_mul_prod_filter_not s (· < i), two_mul, exp_add]
  apply mul_le_mul _ _ (prod_nonneg fun _ _ => by positivity) (exp_pos _).le
  · have inj : Set.InjOn (fun j => i-j) ↑(s.filter (· < i)) := by
      intro j hj k hk he
      simp only [mem_coe, mem_filter] at hj hk
      dsimp at he
      omega
    refine le_trans ?_ (side_bound _ inj (fun j hj => Nat.sub_pos_of_lt (mem_filter.mp hj).2) hL)
    refine prod_le_prod₀ (fun _ _ => by positivity) (fun j hj => ?_)
    have hl := (mem_filter.mp hj).2
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (h.strictMono hl))]
    exact div_le_div_of_nonneg_left hL (by exact_mod_cast Nat.sub_pos_of_lt hl) (h hl)
  · have hg (j : ℕ) (hj : j ∈ s.filter (fun j => ¬ j < i)) : i < j :=
      lt_of_le_of_ne (le_of_not_gt (mem_filter.mp hj).2) (hne j (mem_filter.mp hj).1).symm
    have inj : Set.InjOn (fun j => j-i) ↑(s.filter (fun j => ¬ j < i)) := by
      intro j hj k hk he
      have := hg j hj
      have := hg k hk
      dsimp at he
      omega
    refine le_trans ?_ (side_bound _ inj (fun j hj => Nat.sub_pos_of_lt (hg j hj)) hL)
    refine prod_le_prod₀ (fun _ _ => by positivity) (fun j hj => ?_)
    have hl := hg j hj
    rw [abs_of_pos (sub_pos.mpr (h.strictMono hl))]
    exact div_le_div_of_nonneg_left hL (by exact_mod_cast Nat.sub_pos_of_lt hl) (h hl)

private theorem factor_bound (hp : ∀ i, 0 < β i) (h : Spaced β) (hD : 1 ≤ D)
    (hne : j ≠ i) :
    |β j / (β j - β i)| ≤ exp (2*D*β i * (β j)⁻¹) *
      (if β j < 2*β i then (2*β i/D) / |β j - β i| else 1) := by
  have hj := hp j
  have hi := hp i
  have hd : 0 < D := by linarith
  have hgap := abs_pos.mpr (sub_ne_zero.mpr (h.strictMono.injective.ne hne))
  rw [abs_div, abs_of_pos hj]
  split
  next hlt =>
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hgap.le
    have h₁ : D ≤ 2*D*β i * (β j)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hj]
      nlinarith
    have h₂ : D ≤ exp (2*D*β i * (β j)⁻¹) :=
      h₁.trans (by linarith [add_one_le_exp (2*D*β i * (β j)⁻¹)])
    exact hlt.le.trans (by
      convert mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 2*β i/D by positivity) using 1
      field_simp)
  next hle =>
    rw [mul_one, abs_of_pos (show 0 < β j - β i by linarith)]
    apply le_trans _ (add_one_le_exp _)
    have h₁ : β j / (β j - β i) ≤ 2*β i * (β j)⁻¹ + 1 := by
      have hj' : 0 < β j - β i := by linarith
      field_simp
      nlinarith
    apply h₁.trans
    gcongr
    nlinarith

/-- For sufficiently short target intervals the absolute amplification
can be made slower than any prescribed exponential in the rate. -/
theorem weight_bound (hp : ∀ i, 0 < β i) (h : Spaced β) (hD : 1 ≤ D)
    (s : Finset ℕ) (i : ℕ) :
    |weight β s i| ≤ exp ((2*D*center β s + 4/D)*β i) := by
  have hd : 0 < D := by linarith
  have hi := hp i
  rw [weight, abs_prod]
  refine le_trans (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j hj =>
    factor_bound hp h hD (mem_erase.mp hj).1)) ?_
  rw [prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, ← prod_filter]
  have hsum : ∑ j ∈ s.erase i, (β j)⁻¹ ≤ center β s :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => (inv_pos.mpr (hp j)).le
  have hleft := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*D*β i by positivity))
  have hright := near_bound (i := i) (s := (s.erase i).filter (fun j => β j < 2*β i))
    h (show 0 ≤ 2*β i/D by positivity) (fun _ hj => (mem_erase.mp (mem_filter.mp hj).1).1)
  apply le_trans (mul_le_mul hleft hright (prod_nonneg fun _ _ => by positivity) (exp_pos _).le)
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

/-- The measured values may include arbitrary errors, with a different
error budget for each sample. -/
theorem finite_certificate (hinj : Function.Injective β) (hp : ∀ i, 0 < β i)
    (s : Finset ℕ) {a t C : ℝ} (ht : 0 ≤ t) (ha : t ≤ a) (hC : 0 ≤ C)
    {F : ℝ → ℝ} (hf : IntervalIntegrable F volume 0 a)
    (hF : ∀ x ∈ Set.Icc 0 a, |F x| ≤ C) (data err : ℕ → ℝ)
    (he : ∀ i ∈ s, |data i - sample a F (β i)| ≤ err i) :
    |(∫ x in (0:ℝ)..t, F x) - ∑ i ∈ s, weight β s i * data i| ≤
      C * √((center β s - t)^2 + variance β s) + ∑ i ∈ s, |weight β s i| * err i := by
  refine (abs_sub_le _ _ _).trans (add_le_add (finite_bias hinj hp s ht ha hC hf hF) ?_)
  rw [← Finset.sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub, abs_mul, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (he i hi) (abs_nonneg _)

private theorem exp_neg_le_inv_sq {d x : ℝ} (hd : 0 < d) (hx : 0 < x) :
    exp (-(d/2*x)) ≤ 8 / d^2 * x⁻¹^2 := by
  have h := Real.pow_div_factorial_le_exp (d/2*x) (by positivity) 2
  norm_num [Nat.factorial] at h
  rw [exp_neg]
  rw [← one_div (exp _)]
  refine le_trans (one_div_le_one_div_of_le (by positivity) h) ?_
  exact le_of_eq (by field_simp; ring)

theorem weighted_noise {d B : ℝ} (hp : ∀ i, 0 < β i) (h : Spaced β) (hD : 1 ≤ D)
    (s : Finset ℕ) (hd : 0 < d) (hB : 0 ≤ B)
    (hsmall : 2*D*center β s + 4/D ≤ d/2) :
    (∑ i ∈ s, |weight β s i| * (B * exp (-d*β i))) ≤
      B * (8 / d^2) * variance β s := by
  unfold variance
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi := hp i
  calc
    _ ≤ exp ((2*D*center β s + 4/D)*β i) * (B * exp (-d*β i)) :=
      mul_le_mul_of_nonneg_right (weight_bound hp h hD s i) (by positivity)
    _ = B * exp ((2*D*center β s + 4/D)*β i + -d * β i) := by rw [exp_add]; ring
    _ ≤ B * exp (-(d/2*β i)) := by
      apply mul_le_mul_of_nonneg_left _ hB
      exact Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (exp_neg_le_inv_sq hd hi) hB

end TidalCamouflage.Sampling
