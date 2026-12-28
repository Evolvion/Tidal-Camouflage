import TidalCamouflage.KernelBasic

/-!
# Truncated Laplace transforms of Volterra integrals

The exact change of order on a triangle isolates the part of the product
of transforms that is discarded by truncation. This part is exponentially
small even when neither factor has a sign.
-/
open MeasureTheory Set Filter Topology

noncomputable section
namespace TidalCamouflage.Kernel

variable {a M : ℝ} {B : ℝ → ℝ} {A A₁ A₂ : Plane → ℝ}

variable {τ d : ℝ} {f : Plane → ℝ} {C : ℝ}

/-- The two iterated integrals over `0 ≤ u ≤ t ≤ d`, followed by `v = t-u`. -/
theorem triangleInt (hd : 0 ≤ d) (hf : Measurable f) (hc : 0 ≤ C)
    (hb : ∀ p ∈ triangle d, |f p| ≤ C) :
    (∫ t in (0)..d, ∫ u in (0)..t, f (u,t-u)) =
      ∫ u in (0)..d, ∫ v in (0)..(d-u), f (u,v) := by
  let F : Plane → ℝ := {p : Plane | p.2 ≤ p.1}.indicator (fun p => f (p.2,p.1-p.2))
  have hm : Measurable F := by
    exact (show Measurable (fun p : Plane => f (p.2,p.1-p.2)) by fun_prop).indicator
      (measurableSet_le measurable_snd measurable_fst)
  have hi : Integrable (Function.uncurry (fun t u => F (t,u)))
      ((volume.restrict (Icc 0 d)).prod (volume.restrict (Icc 0 d))) := by
    apply (integrable_const C).mono' hm.aestronglyMeasurable
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    change ‖F p‖ ≤ C
    rw [Real.norm_eq_abs]
    by_cases h : p.2 ≤ p.1
    · rw [show F p = f (p.2,p.1-p.2) from indicator_of_mem (show p ∈ {q : Plane | q.2 ≤ q.1} from h) (fun q => f (q.2,q.1-q.2))]
      exact hb _ ⟨hp.2.1,sub_nonneg.mpr h,
        by change p.2+(p.1-p.2) ≤ d; linarith [hp.1.2]⟩
    · rw [show F p = 0 from indicator_of_notMem (show p ∉ {q : Plane | q.2 ≤ q.1} from h) (fun q => f (q.2,q.1-q.2)), abs_zero]
      exact hc
  rw [intervalIntegral.integral_of_le hd, intervalIntegral.integral_of_le hd,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    change (∫ u in (0)..t, f (u,t-u)) =
      ∫ u in Icc 0 d, (Iic t).indicator (fun u => f (u,t-u)) u
    have he : Icc 0 d ∩ Iic t = Icc 0 t := by
      ext u
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans ht.2⟩,h.2⟩⟩
    rw [setIntegral_indicator measurableSet_Iic, he, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le ht.1]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    change (∫ t in Icc 0 d, (Ici u).indicator (fun t => f (u,t-u)) t) =
      ∫ v in (0)..(d-u), f (u,v)
    have he : Icc 0 d ∩ Ici u = Icc u d := by
      ext t
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hu.1.trans h.1,h.2⟩,h.1⟩⟩
    rw [setIntegral_indicator measurableSet_Ici, he, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hu.2,
      intervalIntegral.integral_comp_sub_right (fun v => f (u,v)), sub_self]

def w (τ t : ℝ) : ℝ := Real.exp (-τ*t)

lemma w_pos (τ t : ℝ) : 0 < w τ t := Real.exp_pos _
lemma w_abs (τ t : ℝ) : |w τ t| = w τ t := abs_of_pos (w_pos τ t)
lemma w_meas (τ : ℝ) : Measurable (w τ) := by unfold w; fun_prop

lemma w_mono (hτ : 0 ≤ τ) {s t : ℝ} (hst : s ≤ t) : w τ t ≤ w τ s :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hst (neg_nonpos.mpr hτ))

lemma w_one (hτ : 0 ≤ τ) {t : ℝ} (ht : 0 ≤ t) : w τ t ≤ 1 :=
  (w_mono hτ ht).trans_eq (by simp [w])

lemma w_add (τ u v : ℝ) : w τ (u+v) = w τ u * w τ v := by
  unfold w
  rw [mul_add, Real.exp_add]

lemma w_split (τ t u : ℝ) : w τ u * w τ (t-u) = w τ t := by
  rw [← w_add, add_sub_cancel]

lemma weighted_triangle (hτ : 0 ≤ τ) (hd : 0 ≤ d) (hf : Measurable f) (hc : 0 ≤ C)
    (hb : ∀ p ∈ triangle d, |f p| ≤ C) :
    (∫ t in (0)..d, w τ t * ∫ u in (0)..t, f (u,t-u)) =
      ∫ u in (0)..d, w τ u * ∫ v in (0)..(d-u), w τ v * f (u,v) := by
  let F := fun p : Plane => w τ p.1 * (w τ p.2 * f p)
  have hw := w_meas τ
  have hm : Measurable F := by unfold F; fun_prop
  have h (p : Plane) (hp : p ∈ triangle d) : |F p| ≤ C := by
    unfold F
    rw [abs_mul, abs_mul, w_abs, w_abs, ← mul_assoc, ← w_add]
    exact (mul_le_mul (w_one hτ (add_nonneg hp.1 hp.2.1)) (hb p hp)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have he (t u : ℝ) : F (u,t-u) = w τ t * f (u,t-u) := by
    change w τ u * (w τ (t-u) * f (u,t-u)) = _
    rw [← mul_assoc, w_split]
  have hr (u : ℝ) : (∫ v in (0)..(d-u), F (u,v)) =
      w τ u * ∫ v in (0)..(d-u), w τ v * f (u,v) :=
    intervalIntegral.integral_const_mul (w τ u) (fun v => w τ v * f (u,v))
  simpa only [he, hr, intervalIntegral.integral_const_mul] using triangleInt hd hm hc h

def transform (A : Plane → ℝ) (τ z d : ℝ) : ℝ :=
  ∫ t in (0)..d, w τ t * A (z,t)

lemma Good.transform_meas (h : Good M A) (τ : ℝ) :
    Measurable (fun p : Plane => transform A τ p.1 p.2) := by
  have hm := h.meas
  have hw := w_meas τ
  exact measurableInt (f := fun q : Plane × ℝ => w τ q.2 * A (q.1.1,q.2))
    measurable_snd (by fun_prop)

lemma Good.weighted_bound (h : Good M A) (hτ : 0 ≤ τ) (z : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |w τ t * A (z,t)| ≤ M := by
  rw [abs_mul, w_abs]
  exact (mul_le_mul (w_one hτ ht) (h.bound _) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

lemma Good.weighted_int (h : Good M A) (hτ : 0 ≤ τ) (z : ℝ) {l r : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) :
    IntervalIntegrable (fun t => w τ t * A (z,t)) volume l r := by
  have hm := h.meas
  have hw := w_meas τ
  exact intBounded hlr (by fun_prop) fun _ ht => h.weighted_bound hτ z (hl.trans ht.1)

lemma Good.transform_bound (h : Good M A) (hτ : 0 ≤ τ) (z : ℝ) (hd : 0 ≤ d) :
    |transform A τ z d| ≤ d*M :=
  absInt0 hd (fun _ ht => h.weighted_bound hτ z ht.1)

lemma transform_tail (s : Scale a M) (h : Good M A) (hτ : 0 ≤ τ) (z : ℝ)
    {l : ℝ} (hl : 0 ≤ l) (hld : l ≤ d) (hd : d ≤ a) :
    |transform A τ z l - transform A τ z d| ≤ a*(w τ l*M) := by
  have hm := s.nonneg
  have hw := w_pos τ l
  have he : transform A τ z l + (∫ t in l..d, w τ t * A (z,t)) = transform A τ z d :=
    intervalIntegral.integral_add_adjacent_intervals
      (h.weighted_int hτ z le_rfl hl) (h.weighted_int hτ z hl hld)
  rw [← he, sub_add_cancel_left, abs_neg]
  refine (absInt hld ?_).trans (mul_le_mul_of_nonneg_right
    (by linarith : d-l ≤ a) (by positivity))
  intro t ht
  rw [abs_mul, w_abs]
  exact mul_le_mul (w_mono hτ ht.1) (h.bound _) (abs_nonneg _) hw.le

end TidalCamouflage.Kernel
