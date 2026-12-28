import TidalCamouflage.KernelTriangle
import TidalCamouflage.KernelIteration

/-!
# The polynomial nonlinearity after Laplace transformation

The identity for the transformed Volterra equation uses the truncated
transform of the self-convolution. Its difference from the square is bounded
directly by the exponential at the truncation point.
-/
open MeasureTheory Set Filter Topology

noncomputable section
namespace TidalCamouflage.Kernel

variable {a M : ℝ} {B : ℝ → ℝ} {A A₁ A₂ : Plane → ℝ}

variable {τ d z : ℝ}

lemma transform_unit (s : Scale a M) (h : Good M A) (hτ : 0 ≤ τ) (z : ℝ)
    (hd : 0 ≤ d) (hda : d ≤ a) : |transform A τ z d| ≤ 1 :=
  (h.transform_bound hτ z hd).trans
    ((mul_le_mul_of_nonneg_right hda s.nonneg).trans s.unit)

lemma transform_conv (s : Scale a M) (h : Good M A) (hτ : 0 ≤ τ) (z : ℝ)
    (hd : 0 ≤ d) (hda : d ≤ a) :
    |transform (conv A) τ z d - transform A τ z d ^ 2| ≤ w τ d := by
  have ha := s.pos
  have hm := s.nonneg
  have hw := w_pos τ d
  have hw₁ := w_meas τ
  have hm₁ := h.meas
  have ht := h.transform_meas τ
  have hf : Measurable (fun p : Plane => A (z,p.1)*A (z,p.2)) := by fun_prop
  have hb (p : Plane) (_ : p ∈ triangle d) : |A (z,p.1)*A (z,p.2)| ≤ M*M := by
    rw [abs_mul]
    exact mul_le_mul (h.bound _) (h.bound _) (abs_nonneg _) hm
  have he : transform (conv A) τ z d =
      ∫ u in (0)..d, (w τ u * A (z,u)) * transform A τ z (d-u) := by
    refine (weighted_triangle hτ hd hf (mul_self_nonneg _) hb).trans ?_
    apply intervalIntegral.integral_congr
    intro u _
    change w τ u * (∫ v in (0)..(d-u), w τ v * (A (z,u) * A (z,v))) = _
    simp only [transform, mul_left_comm (w τ _) (A (z,u)),
      intervalIntegral.integral_const_mul, mul_assoc]
  have hi : IntervalIntegrable (fun u => (w τ u * A (z,u)) * transform A τ z (d-u))
      volume 0 d := by
    have hh : Measurable (fun u => transform A τ z (d-u)) :=
      ht.comp (show Measurable (fun u : ℝ => (z,d-u)) by fun_prop)
    apply intBounded (C := M*1) hd (by fun_prop)
    intro u hu
    rw [abs_mul]
    exact mul_le_mul (h.weighted_bound hτ _ hu.1)
      (transform_unit s h hτ z (sub_nonneg.mpr hu.2) (by linarith [hu.1])) (abs_nonneg _) hm
  have hsq : transform A τ z d ^ 2 =
      ∫ u in (0)..d, (w τ u * A (z,u)) * transform A τ z d := by
    rw [sq, intervalIntegral.integral_mul_const]; rfl
  rw [he, hsq, ← intervalIntegral.integral_sub hi
    ((h.weighted_int hτ z le_rfl hd).mul_const _)]
  calc
    _ ≤ d*(a*(M*M)*w τ d) := by
      apply absInt0 hd
      intro u hu
      rw [← mul_sub, abs_mul, abs_mul, w_abs]
      calc
        _ ≤ w τ u * M * (a*(w τ (d-u)*M)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h.bound _) (w_pos τ u).le)
            (transform_tail s h hτ z (sub_nonneg.mpr hu.2) (by linarith [hu.1]) hda)
            (abs_nonneg _) (mul_nonneg (w_pos τ u).le hm)
        _ = _ := by rw [← w_split τ d u]; ring
    _ ≤ a*(a*(M*M)*w τ d) := by gcongr
    _ = (a*M)*(a*M)*w τ d := by ring
    _ ≤ 1*1*w τ d := by gcongr <;> exact s.unit
    _ = _ := by ring

lemma transform_correction (s : Scale a M) (b : Profile a M B) (h : Good M A)
    (hτ : 0 ≤ τ) (p : (z,d) ∈ triangle a) :
    transform (correction B A) τ z d =
      ∫ u in (0)..d, w τ u * (B (z+u) * transform (conv A) τ (z+u) (d-u)) := by
  have hm := s.nonneg
  have ha := s.pos
  have hm₁ := b.meas
  have hm₂ := h.conv_meas
  have hf : Measurable (fun p : Plane => B (z+p.1)*conv A (z+p.1,p.2)) := by fun_prop
  obtain ⟨hz,hd,hzd,hda⟩ := bounds p
  have hb (q : Plane) (hq : q ∈ triangle d) :
      |B (z+q.1)*conv A (z+q.1,q.2)| ≤ M*(a*(M*M)) := by
    rw [abs_mul]
    have h₁ : z+q.1 ∈ Icc 0 a :=
      ⟨add_nonneg hz hq.1,by linarith [hq.2.1,hq.2.2]⟩
    exact mul_le_mul (b.loose s _ h₁) ((h.conv_bound _ hq.2.1).trans
      (mul_le_mul_of_nonneg_right (by linarith [hq.1,hq.2.2] : q.2 ≤ a)
        (mul_self_nonneg _))) (abs_nonneg _) hm
  refine (weighted_triangle hτ hd hf (by positivity) hb).trans ?_
  apply intervalIntegral.integral_congr
  intro u _
  change w τ u * (∫ v in (0)..(d-u), w τ v * (B (z+u) * conv A (z+u,v))) = _
  simp only [transform, mul_left_comm (w τ _) (B (z+u)), intervalIntegral.integral_const_mul]

lemma correction_weighted_int (s : Scale a M) (b : Profile a M B) (h : Good M A)
    (hτ : 0 ≤ τ) (p : (z,d) ∈ triangle a) :
    IntervalIntegrable (fun t => w τ t * correction B A (z,t)) volume 0 d := by
  have hm := s.nonneg
  have ha := s.pos
  have hm₁ := b.meas
  have hm₂ := h.conv_meas
  have hw := w_meas τ
  have hc : Measurable (correction B A) :=
    measurableInt (f := fun q : Plane × ℝ =>
      B (q.1.1+q.2) * conv A (q.1.1+q.2,q.1.2-q.2)) measurable_snd (by fun_prop)
  obtain ⟨hz,hd,hzd,hda⟩ := bounds p
  apply intBounded (C := 1*(a*(M*(a*(M*M))))) hd (by fun_prop)
  intro t ht
  have hp : (z,t) ∈ triangle a := ⟨hz,ht.1,by change z+t ≤ a; linarith [ht.2]⟩
  rw [abs_mul, w_abs]
  exact mul_le_mul (w_one hτ ht.1) ((absInt0 ht.1 (correction_bound s b h hp)).trans
    (mul_le_mul_of_nonneg_right (ht.2.trans hda) (by positivity))) (abs_nonneg _) zero_le_one

lemma conv_transform_meas (h : Good M A) (τ z d : ℝ) :
    Measurable (fun u => transform (conv A) τ (z+u) (d-u)) := by
  have hm := h.conv_meas
  have hw := w_meas τ
  exact measurableInt (f := fun q : Plane => w τ q.2 * conv A (z+q.1,q.2))
    (measurable_const.sub measurable_id) (by fun_prop)

lemma transformed_int (s : Scale a M) (b : Profile a M B) (h : Good M A)
    (hτ : 0 ≤ τ) (p : (z,d) ∈ triangle a) :
    IntervalIntegrable (fun u => w τ u * (B (z+u) * transform (conv A) τ (z+u) (d-u)))
      volume 0 d := by
  have hm := s.nonneg
  have ha := s.pos
  have hb := b.meas
  have hc := conv_transform_meas h τ z d
  have hw := w_meas τ
  apply intBounded (C := 1*(M*2)) (bounds p).2.1 (by fun_prop)
  intro u hu
  obtain ⟨hzu,hud,hua⟩ := inside p hu
  rw [abs_mul,abs_mul, w_abs]
  apply mul_le_mul (w_one hτ hu.1) _ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
  apply mul_le_mul (b.loose s _ hzu) _ (abs_nonneg _) hm
  have h₁ := transform_conv s h hτ (z+u) hud hua
  have h₂ := transform_unit s h hτ (z+u) hud hua
  have h₃ : |transform A τ (z+u) (d-u)^2| ≤ 1 := by
    rw [abs_pow]
    simpa using pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  have he := abs_sub_le (transform (conv A) τ (z+u) (d-u)) (transform A τ (z+u) (d-u)^2) 0
  simp only [sub_zero] at he
  linarith [w_one hτ hud]

lemma transformed_B_int (s : Scale a M) (b : Profile a M B)
    (hτ : 0 ≤ τ) (p : (z,d) ∈ triangle a) :
    IntervalIntegrable (fun u => w τ u * B (z+u)) volume 0 d := by
  have hb := b.meas
  have hw := w_meas τ
  apply intBounded (C := 1*M) (bounds p).2.1 (by fun_prop)
  intro u hu
  rw [abs_mul, w_abs]
  exact mul_le_mul (w_one hτ hu.1) (b.loose s _ (inside p hu).1) (abs_nonneg _) zero_le_one

lemma transform_eq (s : Scale a M) (b : Profile a M B) (h : Solution a M B A)
    (hτ : 0 ≤ τ) (p : (z,d) ∈ triangle a) :
    transform A τ z d =
      ∫ u in (0)..d, w τ u * (B (z+u) * (transform (conv A) τ (z+u) (d-u) - 1)) := by
  obtain ⟨hz,hd,hzd,_⟩ := bounds p
  have hab := h.toGood
  have hi := transformed_B_int s b hτ p
  have hc := transformed_int s b hab hτ p
  calc
    _ = ∫ t in (0)..d, w τ t * correction B A (z,t) - w τ t * B (z+t) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hd]
      intro t ht
      have hp : (z,t) ∈ triangle a := ⟨hz,ht.1, by change z+t ≤ a; linarith [ht.2]⟩
      change w τ t * A (z,t) = _
      rw [h.fixed (z,t), step_on hp]
      change w τ t * (-B (z+t) + _) = _
      ring
    _ = transform (correction B A) τ z d - ∫ t in (0)..d, w τ t * B (z+t) :=
      intervalIntegral.integral_sub (correction_weighted_int s b hab hτ p) hi
    _ = _ := by
      rw [transform_correction s b hab hτ p, ← intervalIntegral.integral_sub hc hi]
      apply intervalIntegral.integral_congr
      intro u _
      ring

end TidalCamouflage.Kernel
