import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
For a finite set of positive rates, the signed Lagrange sum of decaying
exponentials is between zero and one. Adjoining one rate gives a linear
first-order equation. Its first two integral estimates quantify the
concentration of this sum around the indicator of an initial interval.
-/

noncomputable section

open Finset MeasureTheory Real
namespace TidalCamouflage.Sampling

/-- Value of the Lagrange basis polynomial at zero. -/
def weight (β : ℕ → ℝ) (s : Finset ℕ) (i : ℕ) : ℝ :=
  ∏ j ∈ s.erase i, β j / (β j - β i)

/-- The survival function for a sum of independent exponentials,
used here only through its elementary differential equation. -/
def tail (β : ℕ → ℝ) (s : Finset ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, weight β s i * exp (-β i * x)

def center (β : ℕ → ℝ) (s : Finset ℕ) : ℝ := ∑ i ∈ s, (β i)⁻¹

def variance (β : ℕ → ℝ) (s : Finset ℕ) : ℝ := ∑ i ∈ s, (β i)⁻¹ ^ 2

variable {β : ℕ → ℝ} {s : Finset ℕ} {i : ℕ}

theorem weight_sum (hinj : Function.Injective β) (hs : s.Nonempty) :
    ∑ i ∈ s, weight β s i = 1 := by
  have he : ∀ i, weight β s i = (Lagrange.basis s β i).eval 0 := by
    intro i
    rw [weight, Lagrange.basis, Polynomial.eval_prod]
    refine prod_congr rfl fun j _ => ?_
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, zero_sub]
    rw [← neg_sub (β j), inv_neg, neg_mul_neg, div_eq_mul_inv, mul_comm]
  simp_rw [he]
  rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hinj.injOn hs, Polynomial.eval_one]

theorem tail_zero (hinj : Function.Injective β) (hs : s.Nonempty) :
    tail β s 0 = 1 := by simp [tail, weight_sum hinj hs]

theorem tail_continuous (β : ℕ → ℝ) (s : Finset ℕ) : Continuous (tail β s) := by
  unfold tail
  fun_prop

theorem tail_insert_deriv (hinj : Function.Injective β) (hi : i ∉ s) (x : ℝ) :
    HasDerivAt (tail β (insert i s))
      (β i * (tail β s x - tail β (insert i s) x)) x := by
  have hd : HasDerivAt (tail β (insert i s))
      (∑ j ∈ insert i s, weight β (insert i s) j * (exp (-β j * x) * (-β j))) x := by
    apply HasDerivAt.fun_sum
    intro j _
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul (-β j)).exp).const_mul
      (weight β (insert i s) j)
  convert hd using 1
  unfold tail
  rw [sum_insert hi, sum_insert hi, sub_add_eq_sub_sub_swap, mul_sub, mul_sub]
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  have hw : (∑ j ∈ s, (β i * (weight β s j * exp (-β j * x)) -
                      β i * (weight β (insert i s) j * exp (-β j * x)))) =
      ∑ j ∈ s, weight β (insert i s) j * (exp (-β j * x) * -β j) := by
    refine sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := by rintro rfl; contradiction
    have hne : β i - β j ≠ 0 := sub_ne_zero.mpr (hinj.ne hij)
    have hprod : weight β (insert i s) j = β i / (β i - β j) * weight β s j := by
      rw [weight, erase_insert_of_ne hij, prod_insert, weight]
      exact fun h => hi (mem_of_mem_erase h)
    rw [hprod]
    field_simp
    ring
  rw [hw]
  ring

/-- A nonnegative forcing with nonnegative initial value gives a
nonnegative response. -/
private theorem relax_nonneg {f g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (h0 : 0 ≤ f 0) (hg : ∀ x, 0 ≤ x → 0 ≤ g x)
    (hd : ∀ x, HasDerivAt f (r * (g x - f x)) x) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ f x := by
  have H (t : ℝ) : HasDerivAt (fun z => exp (r*z) * f z) (exp (r*t) * r * g t) t := by
    convert (((hasDerivAt_id' t).const_mul r).exp.mul (hd t)) using 1
    ring
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
    ((continuous_iff_continuousAt.mpr fun t => (H t).continuousAt).continuousOn)
    (fun t _ => (H t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(H t).deriv]
      have := hg t (interior_subset ht)
      positivity)
  have := hm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx) hx
  exact
    (nonneg_of_mul_nonneg_right ((show 0 ≤ exp (r*0)*f 0 by positivity).trans this)
      (exp_pos (r*x)))

theorem tail_bounds (hinj : Function.Injective β) (hp : ∀ i, 0 < β i)
    (s : Finset ℕ) (x : ℝ) (hx : 0 ≤ x) : tail β s x ∈ Set.Icc (0:ℝ) 1 := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [tail]
  | @insert i s hi ih =>
    have h0 := tail_zero (β := β) hinj (insert_nonempty i s)
    constructor
    · exact relax_nonneg (hp i) (by rw [h0]; norm_num)
        (fun t ht => (ih t ht).1) (tail_insert_deriv hinj hi) x hx
    · rw [← sub_nonneg]
      refine relax_nonneg (f := fun z => 1 - tail β (insert i s) z)
        (g := fun z => 1 - tail β s z) (hp i) (by simp [h0])
        (fun t ht => sub_nonneg.mpr (ih t ht).2) (fun t => ?_) x hx
      convert (tail_insert_deriv hinj hi t).const_sub 1 using 1
      ring

/-- The area and tilted first moment on a *finite* interval. The omitted
tail has the right sign when the target lies inside the interval. -/
theorem tail_moments (hinj : Function.Injective β) (hp : ∀ i, 0 < β i)
    (s : Finset ℕ) {a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ a) :
    (∫ x in (0:ℝ)..a, tail β s x) ≤ center β s ∧
    (∫ x in (0:ℝ)..a, (x-t)*tail β s x) ≤
      (center β s ^ 2 + variance β s) / 2 - t * center β s := by
  induction s using Finset.induction_on with
  | empty => simp [tail, center, variance]
  | @insert i s hi ih =>
    let S := tail β (insert i s)
    let T := tail β s
    let r := β i
    have hr : 0 < r := hp i
    have hs : Continuous S := tail_continuous _ _
    have ht' : Continuous T := tail_continuous _ _
    have hS0 : S 0 = 1 := tail_zero hinj (insert_nonempty i s)
    have hSa : 0 ≤ S a := (tail_bounds hinj hp _ a ha).1
    have hd : ∀ x, HasDerivAt S (r*(T x-S x)) x := tail_insert_deriv hinj hi
    have hiS := hs.intervalIntegrable (μ := volume) 0 a
    have hiT := ht'.intervalIntegrable (μ := volume) 0 a
    have hce : center β (insert i s) = r⁻¹ + center β s := sum_insert hi
    have hva : variance β (insert i s) = r⁻¹ ^ 2 + variance β s := sum_insert hi
    have hm : (∫ x in (0:ℝ)..a, S x) ≤ r⁻¹ + center β s := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := a)
        (f' := fun x => r * (T x - S x)) (fun x _ => hd x)
        ((hiT.sub hiS).const_mul r)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hiT hiS, hS0] at h
      rw [← sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hr, mul_inv_cancel₀ hr.ne']
      have h1 : (∫ x in (0:ℝ)..a, T x) ≤ center β s := ih.1
      nlinarith [mul_le_mul_of_nonneg_left h1 hr.le]
    rw [hce, hva]
    refine ⟨hm, ?_⟩
    have hd' (x : ℝ) : HasDerivAt (fun z => (z-t) * S z)
        (S x + r * ((x-t)*T x - (x-t)*S x)) x := by
      convert (((hasDerivAt_id' x).sub_const t).mul (hd x)) using 1
      ring
    have iT : IntervalIntegrable (fun x => (x-t)*T x) volume 0 a :=
      ((continuous_id'.sub continuous_const).mul ht').intervalIntegrable _ _
    have iS : IntervalIntegrable (fun x => (x-t)*S x) volume 0 a :=
      ((continuous_id'.sub continuous_const).mul hs).intervalIntegrable _ _
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := a)
      (f' := fun x => S x + r * ((x-t)*T x - (x-t)*S x)) (fun x _ => hd' x)
      (hiS.add ((iT.sub iS).const_mul r))
    rw [intervalIntegral.integral_add hiS ((iT.sub iS).const_mul r),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub iT iS, hS0] at h
    have h2 := ih.2
    change (∫ x in (0:ℝ)..a, (x-t) * T x) ≤ _ at h2
    have hb : (∫ x in (0:ℝ)..a, (x-t)*S x) ≤
        (∫ x in (0:ℝ)..a, (x-t)*T x) + (r⁻¹ + center β s - t) / r := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hr]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) hSa]
    apply hb.trans
    rw [div_eq_mul_inv (r⁻¹ + _ - t)]
    linarith

/-- Adjoining a stage can only increase the survival function. Equivalently
the signed exponential sum is nonincreasing on the positive half-line. -/
theorem tail_antitone (hinj : Function.Injective β) (hp : ∀ i, 0 < β i)
    (s : Finset ℕ) : AntitoneOn (tail β s) (Set.Ici 0) := by
  induction s using Finset.induction_on with
  | empty => intro x _ y _ _; simp [tail]
  | @insert i s hi ih =>
    let S := tail β (insert i s)
    let T := tail β s
    have dS := tail_insert_deriv hinj hi
    have hST (x : ℝ) (hx : 0 ≤ x) : T x ≤ S x := by
      have h0 := tail_zero (β := β) hinj (insert_nonempty i s)
      let H := fun z => exp (β i*z) * (S z - T x)
      have hd (t : ℝ) : HasDerivAt H (exp (β i*t)*β i*(T t - T x)) t := by
        convert (((hasDerivAt_id' t).const_mul (β i)).exp.mul ((dS t).sub_const (T x))) using 1
        dsimp [S,T]
        ring
      have hmon := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        ((continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hd t).deriv]
          obtain ⟨hl,hu⟩ := Set.mem_Icc.mp (interior_subset ht)
          exact mul_nonneg (mul_pos (exp_pos _) (hp i)).le
            (sub_nonneg.mpr (ih (Set.mem_Ici.mpr hl) (Set.mem_Ici.mpr hx) hu)))
      have H0 : 0 ≤ H 0 := by
        apply mul_nonneg (exp_pos _).le
        change 0 ≤ tail β (insert i s) 0 - tail β s x
        rw [h0]
        exact sub_nonneg.mpr (tail_bounds hinj hp s x hx).2
      have := H0.trans (hmon (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx)
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right this (exp_pos _))
    exact antitoneOn_of_deriv_nonpos (convex_Ici (0:ℝ))
      (tail_continuous _ _).continuousOn
      (fun t _ => (dS t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(dS t).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (hp i).le
          (sub_nonpos.mpr (hST t (interior_subset ht))))

end TidalCamouflage.Sampling
