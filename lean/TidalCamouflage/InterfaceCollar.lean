import TidalCamouflage.InterfaceCore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Extremal energies of a coercive continuum collar

We compare with free and clamped constant-coefficient trials. The free
bound uses a square-completion identity valid for absolutely continuous
competitors, so no regularity of an optimizing profile beyond finite energy
is necessary.
-/

open Filter Matrix MeasureTheory Set Real

noncomputable section
namespace TidalCamouflage.Interface
namespace Collar

variable {ι : Type*} [Fintype ι] {ν L u : ℝ}

def density (ν : ℝ) (f : ℝ → ℝ) (x : ℝ) := (deriv f x)^2 + ν^2 * (f x)^2

def cost (ν L : ℝ) (f : ℝ → ℝ) := ∫ x in (0 : ℝ)..L, density ν f x

structure Competitor (ν L u : ℝ) (f : ℝ → ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval f 0 L
  int : IntervalIntegrable (density ν f) volume 0 L
  start : f 0 = u

/-- The comparison profile w solves w'' = ν²w; v denotes w'. -/
structure Trial (ν L u : ℝ) (w v : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 w
  smooth' : ContDiff ℝ 1 v
  start : w 0 = u
  ode : ∀ x, HasDerivAt w (v x) x ∧ HasDerivAt v (ν^2 * w x) x

theorem Trial.admissible {w v : ℝ → ℝ} (h : Trial ν L u w v) : Competitor ν L u w := by
  refine ⟨h.smooth.contDiffOn.absolutelyContinuousOnInterval, ?_, h.start⟩
  have he : deriv w = v := funext fun x => (h.ode x).1.deriv
  unfold density
  rw [he]
  exact ((h.smooth'.continuous.pow 2).add
    (continuous_const.mul (h.smooth.continuous.pow 2))).intervalIntegrable _ _

theorem Trial.energy {w v : ℝ → ℝ} (h : Trial ν L u w v) :
    cost ν L w = w L * v L - u * v 0 := by
  have he : density ν w = deriv (fun x => w x * v x) := by
    ext x
    obtain ⟨a, b⟩ := h.ode x
    rw [density, (a.fun_mul b).deriv, a.deriv]
    ring
  have hw : AbsolutelyContinuousOnInterval w 0 L :=
    h.smooth.contDiffOn.absolutelyContinuousOnInterval
  have hv : AbsolutelyContinuousOnInterval v 0 L :=
    h.smooth'.contDiffOn.absolutelyContinuousOnInterval
  rw [cost, he, (hw.fun_mul hv).integral_deriv_eq_sub, h.start]

theorem Trial.free_minimum {w v f : ℝ → ℝ} (h : Trial ν L u w v)
    (hL : 0 < L) (hb : v L = 0) (hf : Competitor ν L u f) :
    -u * v 0 ≤ cost ν L f := by
  let G := fun x => (2 * f x - w x) * v x
  have hw : AbsolutelyContinuousOnInterval w 0 L :=
    h.smooth.contDiffOn.absolutelyContinuousOnInterval
  have hv : AbsolutelyContinuousOnInterval v 0 L :=
    h.smooth'.contDiffOn.absolutelyContinuousOnInterval
  have hg : AbsolutelyContinuousOnInterval G 0 L :=
    ((hf.ac.const_mul 2).sub hw).mul hv
  have hle : deriv G ≤ᵐ[volume.restrict (Icc 0 L)] density ν f := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hf.ac.ae_differentiableAt] with x hx
    intro hi
    have d := (hx (by rwa [uIcc_of_le hL.le])).hasDerivAt
    obtain ⟨a,b⟩ := h.ode x
    rw [show deriv G x = _ from (((d.const_mul 2).fun_sub a).fun_mul b).deriv, density]
    nlinarith only [sq_nonneg (deriv f x - v x), sq_nonneg (ν * (f x - w x))]
  have hh := intervalIntegral.integral_mono_ae_restrict hL.le
    hg.intervalIntegrable_deriv hf.int hle
  rw [hg.integral_deriv_eq_sub] at hh
  simp only [G, hb, h.start, hf.start] at hh
  unfold cost
  linarith

theorem free_cost {f : ℝ → ℝ} (hL : 0 < L) (hf : Competitor ν L u f) :
    ν * tanh (ν*L) * u^2 ≤ cost ν L f := by
  let c := u / cosh (ν*L)
  let w := fun x => c * cosh (ν*(L-x))
  let v := fun x => -(ν*c) * sinh (ν*(L-x))
  have h : Trial ν L u w v := by
    refine ⟨contDiff_const.mul (Real.contDiff_cosh.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))),
      contDiff_const.mul (Real.contDiff_sinh.comp
        (contDiff_const.mul (contDiff_const.sub contDiff_id))), ?_, ?_⟩
    · simp [w, c, (cosh_pos (ν*L)).ne']
    intro x
    have d := ((hasDerivAt_id' x).const_sub L).const_mul ν
    exact ⟨(d.cosh.const_mul c).congr_deriv (by dsimp only [v]; ring),
      (d.sinh.const_mul (-(ν*c))).congr_deriv (by dsimp only [w]; ring)⟩
  have he := h.free_minimum hL (by simp [v]) hf
  convert he using 1
  simp only [v, c, sub_zero, tanh_eq_sinh_div_cosh]
  ring

theorem clamped_cost (hν : 0 < ν) (hL : 0 < L) (u : ℝ) :
    ∃ w, Competitor ν L u w ∧ w L = 0 ∧ cost ν L w = ν / tanh (ν*L) * u^2 := by
  let c := u / sinh (ν*L)
  let w := fun x => c * sinh (ν*(L-x))
  let v := fun x => -(ν*c) * cosh (ν*(L-x))
  have hs := (sinh_pos_iff.mpr (mul_pos hν hL)).ne'
  have h : Trial ν L u w v := by
    refine ⟨contDiff_const.mul (Real.contDiff_sinh.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))),
      contDiff_const.mul (Real.contDiff_cosh.comp
        (contDiff_const.mul (contDiff_const.sub contDiff_id))), ?_, ?_⟩
    · simp [w, c, hs]
    intro x
    have d := ((hasDerivAt_id' x).const_sub L).const_mul ν
    exact ⟨(d.sinh.const_mul c).congr_deriv (by dsimp only [v]; ring),
      (d.cosh.const_mul (-(ν*c))).congr_deriv (by dsimp only [w]; ring)⟩
  have hz : w L = 0 := by simp [w]
  refine ⟨w, h.admissible, hz, ?_⟩
  rw [h.energy, hz, tanh_eq_sinh_div_cosh]
  simp only [v, c, sub_zero]
  field_simp
  ring


/-- Weighted integrand of the collar. Families are component-first. -/
def weighted (ν : ℝ) (A B : ℝ → Matrix ι ι ℝ) (f : ι → ℝ → ℝ) (x : ℝ) :=
  let v := fun j => deriv (f j) x
  let w := fun j => f j x
  v ⬝ᵥ A x *ᵥ v + ν^2 * (w ⬝ᵥ B x *ᵥ w)

/-- The remainder energy is arbitrary and nonnegative. It vanishes on zero input. -/
def energy (ν L : ℝ) (A B : ℝ → Matrix ι ι ℝ) (R : (ι → ℝ) → ℝ)
    (f : ι → ℝ → ℝ) :=
  (∫ x in (0 : ℝ)..L, weighted ν A B f x) + R (fun j => f j L)

def Forms (m M : ℝ) (A : Matrix ι ι ℝ) : Prop :=
  ∀ v, m * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v ∧ v ⬝ᵥ A *ᵥ v ≤ M * (v ⬝ᵥ v)

structure Model (ν L m M : ℝ) (A B : ℝ → Matrix ι ι ℝ)
    (R : (ι → ℝ) → ℝ) (Y : Matrix ι ι ℝ) : Prop where
  positive : ∀ v, 0 ≤ R v
  zero : R 0 = 0
  bounds : ∀ᵐ x, x ∈ Icc 0 L → Forms m M (A x) ∧ Forms m M (B x)
  integrable : ∀ (u : ι → ℝ) (f : ι → ℝ → ℝ), (∀ j, Competitor ν L (u j) (f j)) →
    IntervalIntegrable (weighted ν A B f) volume 0 L
  symmetric : Y.IsSymm
  minimum : ∀ u : ι → ℝ, IsLeast {r | ∃ f : ι → ℝ → ℝ, (∀ j, Competitor ν L (u j) (f j)) ∧
    energy ν L A B R f = r} (u ⬝ᵥ Y *ᵥ u)

variable {m M : ℝ} {A B : ℝ → Matrix ι ι ℝ} {R : (ι → ℝ) → ℝ}
  {Y : Matrix ι ι ℝ}

theorem pointwise (f : ι → ℝ → ℝ) {x : ℝ}
    (h : Forms m M (A x) ∧ Forms m M (B x)) :
    m * (∑ j, density ν (f j) x) ≤ weighted ν A B f x ∧
      weighted ν A B f x ≤ M * (∑ j, density ν (f j) x) := by
  let v := fun j => deriv (f j) x
  let w := fun j => f j x
  have he : (∑ j, density ν (f j) x) = v ⬝ᵥ v + ν^2 * (w ⬝ᵥ w) := by
    simp only [density, dotProduct, v, w, sq, Finset.sum_add_distrib, Finset.mul_sum]
  rw [he]
  change m * _ ≤ v ⬝ᵥ A x *ᵥ v + ν^2 * (w ⬝ᵥ B x *ᵥ w) ∧
    v ⬝ᵥ A x *ᵥ v + ν^2 * (w ⬝ᵥ B x *ᵥ w) ≤ M * _
  constructor
  · linarith only [(h.1 v).1, mul_le_mul_of_nonneg_left (h.2 w).1 (sq_nonneg ν)]
  · linarith only [(h.1 v).2, mul_le_mul_of_nonneg_left (h.2 w).2 (sq_nonneg ν)]

theorem Model.integral_bounds (h : Model ν L m M A B R Y) (hL : 0 < L)
    {u : ι → ℝ} {f : ι → ℝ → ℝ} (hf : ∀ j, Competitor ν L (u j) (f j)) :
    m * (∑ j, cost ν L (f j)) ≤ (∫ x in (0 : ℝ)..L, weighted ν A B f x) ∧
      (∫ x in (0 : ℝ)..L, weighted ν A B f x) ≤ M * (∑ j, cost ν L (f j)) := by
  let D := fun j => density ν (f j)
  let d := fun x => ∑ j, D j x
  have hi (j) (_ : j ∈ Finset.univ) : IntervalIntegrable (D j) volume 0 L := (hf j).int
  have hd : IntervalIntegrable d volume 0 L := by
    have e : d = ∑ i, D i := funext fun _ => (Finset.sum_apply ..).symm
    rw [e]
    exact IntervalIntegrable.sum _ hi
  have he : (∑ j, cost ν L (f j)) = ∫ x in (0 : ℝ)..L, d x :=
    (intervalIntegral.integral_finsetSum hi).symm
  rw [he, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  constructor
  · apply intervalIntegral.integral_mono_ae_restrict hL.le (hd.const_mul _)
      (h.integrable u f hf)
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    exact h.bounds.mono fun _ hx hi => (pointwise f (ν := ν) (hx hi)).1
  · apply intervalIntegral.integral_mono_ae_restrict hL.le (h.integrable u f hf)
      (hd.const_mul _)
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    exact h.bounds.mono fun _ hx hi => (pointwise f (ν := ν) (hx hi)).2

/-- The sharp free/clamped bounds, with no limit assumption on Y/ν. -/
theorem Model.compare (h : Model ν L m M A B R Y)
    (hν : 0 < ν) (hL : 0 < L) (hm : 0 < m) (u : ι → ℝ) :
    m * (ν * tanh (ν*L)) * (u ⬝ᵥ u) ≤ u ⬝ᵥ Y *ᵥ u ∧
      u ⬝ᵥ Y *ᵥ u ≤ M * (ν / tanh (ν*L)) * (u ⬝ᵥ u) := by
  constructor
  · obtain ⟨f, hf, he⟩ := (h.minimum u).1
    rw [← he, energy]
    refine le_trans ?_ (le_add_of_nonneg_right (h.positive _))
    apply le_trans _ (h.integral_bounds hL hf).1
    rw [mul_assoc, dotProduct, Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hm.le
    exact Finset.sum_le_sum fun j _ => by simpa only [sq] using free_cost hL (hf j)
  · choose w hw hz he using fun j => clamped_cost hν hL (u j)
    have h₀ : (fun j => w j L) = 0 := funext hz
    refine le_trans ((h.minimum u).2 (show energy ν L A B R w ∈ _ from ⟨w, hw, rfl⟩)) ?_
    rw [energy, h₀, h.zero, add_zero]
    refine (h.integral_bounds hL hw).2.trans ?_
    simp only [he, dotProduct, mul_assoc, Finset.mul_sum, sq, le_refl]


private theorem half_tanh {x : ℝ} (hx : 2 ≤ x) : 1/2 ≤ tanh x := by
  rw [tanh_eq, le_div_iff₀ (by positivity)]
  have he := Real.exp_le_one_iff.mpr (show -x ≤ 0 by linarith)
  linarith only [he, Real.add_one_le_exp x, hx]

/-- Fixed depth and uniform coercivity force both growth assumptions.
The coefficients and far boundary law may vary with frequency. -/
theorem growth {α : Type*} {l : Filter α} {n : α → ℝ} {Y : α → Matrix ι ι ℝ}
    (hn : Tendsto n l atTop) (hL : 0 < L) (hm : 0 < m) (hM : 0 < M)
    (h : ∀ᶠ i in l, ∃ A B R, Model (n i) L m M A B R (Y i)) :
    CoreGrowth l n Y := by
  have he : ∀ᶠ i in l, 1/2 ≤ tanh (n i * L) := by
    filter_upwards [hn.eventually (eventually_ge_atTop (2/L))] with i hi
    exact half_tanh ((div_le_iff₀ hL).mp hi)
  constructor
  · exact h.mono fun _ ⟨_, _, _, h⟩ => h.symmetric
  · intro C hc
    filter_upwards [h, he, hn.eventually (eventually_ge_atTop (2*C/m))] with i hi ht hi'
    obtain ⟨_, _, _, h⟩ := hi
    have hp : 0 < n i := (by positivity : 0 < 2*C/m).trans_le hi'
    intro u
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (dot_nonneg _)) (h.compare hp hL hm u).1
    linarith only [(div_le_iff₀ hm).mp hi', mul_le_mul_of_nonneg_left ht (mul_pos hm hp).le]
  · intro C hc
    filter_upwards [h, he, hn.eventually (eventually_ge_atTop (2*C*M))] with i hi ht hi'
    obtain ⟨_, _, _, h⟩ := hi
    have hp : 0 < n i := (by positivity : 0 < 2*C*M).trans_le hi'
    intro u
    refine le_trans (mul_le_mul_of_nonneg_left (h.compare hp hL hm u).2 hc.le) ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (dot_nonneg _)
    have hpos : 0 < tanh (n i * L) := (by norm_num : (0 : ℝ) < 1/2).trans_le ht
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hpos]
    linarith only [mul_le_mul_of_nonneg_right hi' hp.le,
      mul_le_mul_of_nonneg_left ht (sq_nonneg (n i))]

end Collar
end TidalCamouflage.Interface
