import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar rational germs at positive infinity and elimination with dependent rows.

All data are functions of the squared frequency t. The polynomial degree gap
in `RatAtTop.decay` is the only use of rationality in the projection estimate.
-/

open Filter Polynomial Matrix
open scoped Topology

noncomputable section

namespace TidalCamouflage.Interface

/-- Agreement with a real rational function outside a bounded interval at +∞. -/
def RatAtTop (f : ℝ → ℝ) : Prop :=
  ∃ p q : ℝ[X], q ≠ 0 ∧ ∀ᶠ t in atTop, f t = p.eval t / q.eval t

namespace RatAtTop

variable {f g : ℝ → ℝ}

theorem const (a : ℝ) : RatAtTop (fun _ => a) :=
  ⟨C a, 1, one_ne_zero, Eventually.of_forall fun _ => by simp⟩

theorem variable_t : RatAtTop (fun t => t) :=
  ⟨X, 1, one_ne_zero, Eventually.of_forall fun _ => by simp⟩

theorem dichotomy (h : RatAtTop f) :
    (∀ᶠ t in atTop, f t = 0) ∨ ∀ᶠ t in atTop, f t ≠ 0 := by
  obtain ⟨p, q, hq, he⟩ := h
  by_cases hp : p = 0
  · left
    exact he.mono fun t ht => by simp [ht, hp]
  right
  filter_upwards [he, p.eventually_atTop_not_isRoot hp,
    q.eventually_atTop_not_isRoot hq] with t ht h₁ h₂
  rw [ht]
  exact div_ne_zero h₁ h₂

theorem sub (hf : RatAtTop f) (hg : RatAtTop g) : RatAtTop (fun t => f t - g t) := by
  obtain ⟨p, q, hq, e⟩ := hf
  obtain ⟨r, s, hs, d⟩ := hg
  refine ⟨p*s-q*r, q*s, mul_ne_zero hq hs, ?_⟩
  filter_upwards [e, d, q.eventually_atTop_not_isRoot hq,
    s.eventually_atTop_not_isRoot hs] with t h₁ h₂ h₃ h₄
  simp only [h₁, h₂, eval_sub, eval_mul]
  exact div_sub_div _ _ h₃ h₄

theorem add (hf : RatAtTop f) (hg : RatAtTop g) : RatAtTop (fun t => f t + g t) := by
  simpa only [zero_sub, sub_neg_eq_add] using hf.sub ((const 0).sub hg)

theorem mul (hf : RatAtTop f) (hg : RatAtTop g) : RatAtTop (fun t => f t * g t) := by
  obtain ⟨p, q, hq, e⟩ := hf
  obtain ⟨r, s, hs, d⟩ := hg
  refine ⟨p*r, q*s, mul_ne_zero hq hs, ?_⟩
  filter_upwards [e, d] with t h₁ h₂
  simp only [h₁, h₂, eval_mul, div_mul_div_comm]

theorem div (hf : RatAtTop f) (hg : RatAtTop g) : RatAtTop (fun t => f t / g t) := by
  obtain ⟨p, q, hq, e⟩ := hg
  by_cases hp : p = 0
  · exact ⟨0, 1, one_ne_zero, e.mono fun t ht => by simp [hp, ht]⟩
  have hi : RatAtTop (fun t => (g t)⁻¹) :=
    ⟨q, p, hp, e.mono fun t ht => by simp only [ht, inv_div]⟩
  simpa only [div_eq_mul_inv] using hf.mul hi

theorem sum {ι : Type*} (s : Finset ι) {x : ℝ → ι → ℝ}
    (h : ∀ i, RatAtTop (fun t => x t i)) : RatAtTop (fun t => ∑ i ∈ s, x t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem dot {ι : Type*} [Fintype ι] {x y : ℝ → ι → ℝ}
    (hx : ∀ i, RatAtTop (fun t => x t i)) (hy : ∀ i, RatAtTop (fun t => y t i)) :
    RatAtTop (fun t => x t ⬝ᵥ y t) :=
  sum (x := fun t i => x t i * y t i) Finset.univ fun i => (hx i).mul (hy i)

/-- A vanishing rational function is O(1/t), by the integral degree gap. -/
theorem rate (hf : RatAtTop f) (ht : Tendsto f atTop (𝓝 0)) :
    ∃ C > (0 : ℝ), ∀ᶠ t in atTop, t * |f t| ≤ C := by
  obtain ⟨p, q, hq, he⟩ := hf
  have hd := (p.div_tendsto_atTop_zero_iff_degree_lt q hq).mp (ht.congr' he)
  have he' : (X * p).degree ≤ q.degree := by
    by_cases hp : p = 0
    · simp [hp]
    rw [degree_eq_natDegree hp, degree_eq_natDegree hq] at hd
    have hl : p.natDegree < q.natDegree := WithBot.coe_lt_coe.mp hd
    rw [degree_mul, degree_X, degree_eq_natDegree hp, degree_eq_natDegree hq, add_comm]
    exact WithBot.coe_le_coe.mpr (Nat.succ_le_of_lt hl)
  obtain ⟨c, hc, h⟩ := ((X * p).isBigO_atTop_of_degree_le q he').exists_pos
  refine ⟨c, hc, ?_⟩
  filter_upwards [h.bound, he, q.eventually_atTop_not_isRoot hq,
    eventually_gt_atTop 0] with t h₁ h₂ h₃ h₄
  simp only [Real.norm_eq_abs, eval_mul, eval_X, abs_mul, abs_of_pos h₄] at h₁
  rw [h₂, abs_div, ← mul_div_assoc]
  exact (div_le_iff₀ (abs_pos.mpr h₃)).mpr h₁

/-- A rational function with square bounded by 1/t is itself O(1/t). -/
theorem decay (hf : RatAtTop f) (hb : ∀ᶠ t in atTop, t * (f t)^2 ≤ 1) :
    ∃ C > (0 : ℝ), ∀ᶠ t in atTop, t * |f t| ≤ C := by
  apply hf.rate
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hb, eventually_gt_atTop (1 / ε^2)] with t h h'
    rw [Real.dist_eq, sub_zero]
    by_contra! hε'
    have h₁ := (div_lt_iff₀ (sq_pos_of_pos hε)).mp h'
    have h₂ : ε^2 ≤ (f t)^2 := by nlinarith [sq_abs (f t)]
    exact (h₁.trans_le ((mul_le_mul_of_nonneg_left h₂
      ((by positivity : 0 < 1 / ε^2).trans h').le).trans h)).false

end RatAtTop

section Elimination

variable {ι κ : Type*} [Fintype κ]

/-- Row elimination over rational germs. Neither rank nor uniqueness is assumed.
A pivot in the next row gives an affine retraction onto that hyperplane. -/
theorem solveRows (s : Finset ι)
    (A : ℝ → ι → κ → ℝ) (b : ℝ → ι → ℝ)
    (hA : ∀ i j, RatAtTop (fun t => A t i j))
    (hb : ∀ i, RatAtTop (fun t => b t i))
    (he : ∀ᶠ t in atTop, ∃ x, ∀ i ∈ s, A t i ⬝ᵥ x = b t i) :
    ∃ x : ℝ → κ → ℝ, (∀ j, RatAtTop (fun t => x t j)) ∧
      ∀ᶠ t in atTop, ∀ i ∈ s, A t i ⬝ᵥ x t = b t i := by
  classical
  induction s using Finset.induction_on generalizing A b with
  | empty => exact ⟨0, fun _ => RatAtTop.const 0, by simp⟩
  | @insert i s _ ih =>
    by_cases hz : ∀ j, ∀ᶠ t in atTop, A t i j = 0
    · obtain ⟨x, hx, hx'⟩ := ih A b hA hb (he.mono fun _ ⟨y, hy⟩ =>
        ⟨y, fun k hk => hy k (Finset.mem_insert_of_mem hk)⟩)
      refine ⟨x, hx, ?_⟩
      filter_upwards [hx', eventually_all.mpr hz, he] with t h₁ h₂ h₃
      obtain ⟨y, hy⟩ := h₃
      have h₄ : A t i = 0 := funext h₂
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [← hy k (Finset.mem_insert_self _ _), h₄, zero_dotProduct, zero_dotProduct]
      · exact h₁ k hk
    obtain ⟨j, hj⟩ := not_forall.mp hz
    have hp := (hA i j).dichotomy.resolve_left hj
    let d := fun (t : ℝ) (k : ι) => A t k j / A t i j
    have hd k : RatAtTop (fun t => d t k) := (hA k j).div (hA i j)
    let B := fun (t : ℝ) (k : ι) => A t k - d t k • A t i
    let c := fun (t : ℝ) (k : ι) => b t k - d t k * b t i
    have hB k l : RatAtTop (fun t => B t k l) :=
      (hA k l).sub ((hd k).mul (hA i l))
    have hc k : RatAtTop (fun t => c t k) := (hb k).sub ((hd k).mul (hb i))
    have hs : ∀ᶠ t in atTop, ∃ x, ∀ k ∈ s, B t k ⬝ᵥ x = c t k := by
      filter_upwards [he] with t ht
      obtain ⟨x, hx⟩ := ht
      refine ⟨x, fun k hk => ?_⟩
      dsimp only [B, c]
      rw [sub_dotProduct, smul_dotProduct, hx k (Finset.mem_insert_of_mem hk),
        hx i (Finset.mem_insert_self _ _), smul_eq_mul]
    obtain ⟨x, hx, hx'⟩ := ih B c hB hc hs
    let a := fun t => (b t i - A t i ⬝ᵥ x t) / A t i j
    have ha : RatAtTop a :=
      ((hb i).sub (RatAtTop.dot (x := fun t => A t i) (hA i) hx)).div (hA i j)
    refine ⟨fun t => x t + a t • Pi.single j 1,
      fun l => (hx l).add (ha.mul (RatAtTop.const ((Pi.single j 1 : κ → ℝ) l))), ?_⟩
    filter_upwards [hx', hp] with t ht ht'
    intro k hk
    rw [dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    dsimp only [a]
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [div_mul_cancel₀ _ ht']
      ring
    have h := ht k hk
    dsimp only [B, c, d] at h
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul] at h
    field_simp at h ⊢
    linarith only [h]

theorem solveMatrix [Fintype ι]
    (A : ℝ → Matrix ι κ ℝ) (b : ℝ → ι → ℝ)
    (hA : ∀ i j, RatAtTop (fun t => A t i j)) (hb : ∀ i, RatAtTop (fun t => b t i))
    (he : ∀ᶠ t in atTop, ∃ x, A t *ᵥ x = b t) :
    ∃ x : ℝ → κ → ℝ, (∀ j, RatAtTop (fun t => x t j)) ∧
      ∀ᶠ t in atTop, A t *ᵥ x t = b t := by
  obtain ⟨x, hx, hx'⟩ := solveRows Finset.univ (fun t i => A t i) b hA hb
    (he.mono fun _ ⟨x, hx⟩ => ⟨x, fun i _ => congrFun hx i⟩)
  exact ⟨x, hx, hx'.mono fun _ h => funext fun i => h i (Finset.mem_univ _)⟩

end Elimination
end TidalCamouflage.Interface
