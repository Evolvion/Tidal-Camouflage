import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Local representation of the Riccati flow

We use ordinary Borel functions, not equivalence classes. All Volterra
identities hold at every point of the closed triangle `0 ≤ z, 0 ≤ t, z+t ≤ a`.
-/
open MeasureTheory Set Filter Topology

noncomputable section
namespace TidalCamouflage.Kernel

/-- A common scale for the two coefficients and their Volterra kernels. -/
structure Scale (a M : ℝ) : Prop where
  pos : 0 < a
  norm : 1 ≤ M
  short : 4*a*M ≤ 1

structure Profile (a M : ℝ) (B : ℝ → ℝ) : Prop where
  meas : Measurable B
  bound : ∀ t ∈ Icc 0 a, |B t| ≤ M/2

/-- Integrated form of the reflection equation R' = τ R + B(1−R²).
The terminal value is not fixed and can depend arbitrarily on τ. -/
structure Flow (a τ : ℝ) (B R : ℝ → ℝ) : Prop where
  meas : Measurable R
  bound : ∀ t ∈ Icc 0 a, |R t| ≤ 1
  eqn : ∀ z ∈ Icc 0 a, R z = Real.exp (-τ*(a-z))*R a +
    ∫ u in (0)..(a-z), Real.exp (-τ*u) * (B (z+u) * (R (z+u)^2 - 1))

abbrev Plane := ℝ × ℝ

structure Good (M : ℝ) (A : Plane → ℝ) : Prop where
  meas : Measurable A
  bound : ∀ p, |A p| ≤ M

def triangle (a : ℝ) : Set Plane :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ a}

variable {a M : ℝ} {B : ℝ → ℝ} {A : Plane → ℝ}

lemma Scale.nonneg (s : Scale a M) : 0 ≤ M := le_trans zero_le_one s.norm
lemma Scale.small (s : Scale a M) : a*M ≤ 1/4 := by linarith [s.short]
lemma Scale.unit (s : Scale a M) : a*M ≤ 1 := by linarith [s.short]

lemma Profile.loose (s : Scale a M) (b : Profile a M B) (t : ℝ) (ht : t ∈ Icc 0 a) :
    |B t| ≤ M := by linarith [b.bound t ht, s.nonneg]

lemma absInt {f : ℝ → ℝ} {l r C : ℝ} (hlr : l ≤ r)
    (h : ∀ x ∈ Icc l r, |f x| ≤ C) :
    |∫ x in l..r, f x| ≤ (r-l)*C := by
  rw [← Real.norm_eq_abs, mul_comm, ← abs_of_nonneg (sub_nonneg.mpr hlr)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le hlr]
  exact fun x hx => (Real.norm_eq_abs _).trans_le (h x (Ioc_subset_Icc_self hx))

lemma absInt0 {f : ℝ → ℝ} {r C : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ Icc 0 r, |f x| ≤ C) :
    |∫ x in (0)..r, f x| ≤ r*C := by simpa using absInt hr h

lemma intBounded {f : ℝ → ℝ} {l r C : ℝ} (hlr : l ≤ r) (hf : Measurable f)
    (h : ∀ x ∈ Icc l r, |f x| ≤ C) : IntervalIntegrable f volume l r := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlr]
  apply (integrableOn_const (C := C) (measure_Icc_lt_top (μ := volume) (a := l)
    (b := r)).ne).mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simpa only [Real.norm_eq_abs] using h x hx

/-- Borel measurability with a moving interval endpoint. -/
lemma measurableInt {X : Type*} [MeasurableSpace X] {f : X × ℝ → ℝ}
    {d : X → ℝ} (hd : Measurable d) (hf : Measurable f) :
    Measurable (fun x => ∫ t in (0)..d x, f (x,t)) := by
  have p : MeasurableSet {q : X × ℝ | 0 < q.2 ∧ q.2 ≤ d q.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hd.comp measurable_fst))
  have n : MeasurableSet {q : X × ℝ | d q.1 < q.2 ∧ q.2 ≤ 0} :=
    (measurableSet_lt (hd.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have h := ((hf.indicator p).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable.sub
      ((hf.indicator n).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  suffices (fun x => ∫ t in (0)..d x, f (x,t)) =
      (fun x => ∫ t, (Set.indicator {q : X × ℝ | 0 < q.2 ∧ q.2 ≤ d q.1} f) (x,t)) -
      (fun x => ∫ t, (Set.indicator {q : X × ℝ | d q.1 < q.2 ∧ q.2 ≤ 0} f) (x,t))
      from this ▸ h
  funext x
  simp only [Pi.sub_apply, intervalIntegral, ← integral_indicator measurableSet_Ioc]
  rfl

/-- Causal self-convolution in the second coordinate. -/
def conv (A : Plane → ℝ) (p : Plane) : ℝ :=
  ∫ v in (0)..p.2, A (p.1,v) * A (p.1,p.2-v)

def correction (B : ℝ → ℝ) (A : Plane → ℝ) (p : Plane) : ℝ :=
  ∫ u in (0)..p.2, B (p.1+u) * conv A (p.1+u,p.2-u)

def step (a : ℝ) (B : ℝ → ℝ) (A : Plane → ℝ) : Plane → ℝ :=
  (triangle a).indicator (fun p => -B (p.1+p.2) + correction B A p)

lemma step_on {p : Plane} (hp : p ∈ triangle a) :
    step a B A p = -B (p.1+p.2) + correction B A p :=
  indicator_of_mem hp _

lemma Good.conv_meas (h : Good M A) : Measurable (conv A) := by
  exact measurableInt (f := fun q : Plane × ℝ =>
    A (q.1.1,q.2) * A (q.1.1,q.1.2-q.2)) measurable_snd (by have := h.meas; fun_prop)

lemma Good.conv_bound (h : Good M A) (z : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |conv A (z,t)| ≤ t*(M*M) := by
  apply absInt0 ht
  intro v _
  rw [abs_mul]
  exact mul_le_mul (h.bound _) (h.bound _) (abs_nonneg _)
    ((abs_nonneg _).trans (h.bound (z,v)))

lemma Good.conv_int (h : Good M A) (z : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun v => A (z,v) * A (z,t-v)) volume 0 t := by
  apply intBounded (C := M*M) ht (by have := h.meas; fun_prop)
  intro v _
  rw [abs_mul]
  exact mul_le_mul (h.bound _) (h.bound _) (abs_nonneg _)
    ((abs_nonneg _).trans (h.bound (z,v)))

lemma bounds {z t : ℝ} (p : (z,t) ∈ triangle a) :
    0 ≤ z ∧ 0 ≤ t ∧ z+t ≤ a ∧ t ≤ a := by
  change 0 ≤ z ∧ 0 ≤ t ∧ z+t ≤ a at p
  exact ⟨p.1, p.2.1, p.2.2, by linarith [p.1,p.2.2]⟩

lemma inside {z t u : ℝ} (p : (z,t) ∈ triangle a) (hu : u ∈ Icc 0 t) :
    z+u ∈ Icc 0 a ∧ 0 ≤ t-u ∧ t-u ≤ a := by
  obtain ⟨hz,_,hzt,ht⟩ := bounds p
  exact ⟨⟨add_nonneg hz hu.1, by linarith [hu.2]⟩,
    sub_nonneg.mpr hu.2, by linarith [hu.1]⟩

lemma correction_bound (s : Scale a M) (b : Profile a M B) (h : Good M A)
    {z t : ℝ} (p : (z,t) ∈ triangle a) (u : ℝ) (hu : u ∈ Icc 0 t) :
    |B (z+u) * conv A (z+u,t-u)| ≤ M*(a*(M*M)) := by
  have hin := inside p hu
  rw [abs_mul]
  exact mul_le_mul (b.loose s _ hin.1)
    ((h.conv_bound _ hin.2.1).trans
      (mul_le_mul_of_nonneg_right hin.2.2 (mul_self_nonneg _))) (abs_nonneg _) s.nonneg

lemma correction_int (s : Scale a M) (b : Profile a M B) (h : Good M A)
    {z t : ℝ} (p : (z,t) ∈ triangle a) :
    IntervalIntegrable (fun u => B (z+u) * conv A (z+u,t-u)) volume 0 t := by
  apply intBounded (bounds p).2.1 _ (correction_bound s b h p)
  have := h.conv_meas
  have := b.meas
  fun_prop

lemma step_good (s : Scale a M) (b : Profile a M B) (h : Good M A) :
    Good M (step a B A) := by
  have hm := s.nonneg
  have ha := s.pos
  constructor
  · have hb := b.meas
    have hc := h.conv_meas
    have ht : MeasurableSet (triangle a) :=
      (measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
    apply Measurable.indicator _ ht
    have he : Measurable (correction B A) :=
      measurableInt (f := fun q : Plane × ℝ =>
        B (q.1.1+q.2) * conv A (q.1.1+q.2,q.1.2-q.2)) measurable_snd (by fun_prop)
    fun_prop
  · rintro ⟨z,t⟩
    by_cases p : (z,t) ∈ triangle a
    · obtain ⟨hz,ht,hzt,hta⟩ := bounds p
      rw [step_on p]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      have hB := b.bound (z+t) ⟨add_nonneg hz ht,hzt⟩
      have hC : |correction B A (z,t)| ≤ M/2 := by
        calc
          _ ≤ t*(M*(a*(M*M))) := absInt0 ht (correction_bound s b h p)
          _ ≤ a*(M*(a*(M*M))) := by gcongr
          _ = a*M*(a*M)*M := by ring
          _ ≤ 1/4*1*M := by gcongr; exact s.small; exact s.unit
          _ ≤ M/2 := by linarith
      exact (add_le_add hB hC).trans (by linarith)
    · rw [step, indicator_of_notMem p, abs_zero]
      exact hm

end TidalCamouflage.Kernel
