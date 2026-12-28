import TidalCamouflage.KernelTransform

/-!
# Uniform terminal-error estimate

Instead of introducing a supremum, iterate the affine bound D ↦ 2 + D/2
on the exponentially weighted error. The initial bound can depend on τ,
whereas its limit, 4, is uniform in τ and in the terminal value.
-/
open MeasureTheory Set Filter Topology

noncomputable section
namespace TidalCamouflage.Kernel

variable {a M : ℝ} {B : ℝ → ℝ} {A A₁ A₂ : Plane → ℝ}

variable {τ d z : ℝ} {R : ℝ → ℝ}

lemma sq_diff {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x^2-y^2| ≤ 2*|x-y| := by
  rw [sq_sub_sq, abs_mul]
  have h := (abs_add_le x y).trans ((add_le_add hx hy).trans (by norm_num : (1:ℝ)+1 ≤ 2))
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

lemma integrated_flux {U : ℝ → ℝ} (s : Scale a M) (b : Profile a M B) (hτ : 0 ≤ τ)
    (p : (z,d) ∈ triangle a) (hm : Measurable U) (hu : ∀ u ∈ Icc 0 d, |U u| ≤ 1) :
    IntervalIntegrable (fun u => w τ u * (B (z+u) * (U u ^ 2 - 1))) volume 0 d := by
  have hb := b.meas
  have hw := w_meas τ
  have hM := s.nonneg
  apply intBounded (C := 1*(M*2)) (bounds p).2.1 (by fun_prop)
  intro u h
  rw [abs_mul, w_abs]
  apply mul_le_mul (w_one hτ h.1) _ (abs_nonneg _) zero_le_one
  rw [abs_mul]
  apply mul_le_mul (b.loose s _ (inside p h).1) _ (abs_nonneg _) hM
  refine (abs_sub _ _).trans ?_
  rw [abs_pow, abs_one]
  have he := pow_le_pow_left₀ (abs_nonneg _) (hu u h) 2
  linarith

lemma integrated_conv (s : Scale a M) (b : Profile a M B) (h : Good M A)
    (hτ : 0 ≤ τ) (p : (z,d) ∈ triangle a) :
    IntervalIntegrable
      (fun u => w τ u * (B (z+u) * (transform (conv A) τ (z+u) (d-u) - 1))) volume 0 d := by
  simpa only [mul_sub, mul_one, Pi.sub_def] using
    (transformed_int s b h hτ p).sub (transformed_B_int s b hτ p)

lemma residual_step (s : Scale a M) (b : Profile a M B) (h : Solution a M B A)
    (hτ : 0 ≤ τ) (r : Flow a τ B R) {D : ℝ} (hD : 0 ≤ D)
    (hE : ∀ y ∈ Icc 0 a, |R y - transform A τ y (a-y)| ≤ D * w τ (a-y))
    (z : ℝ) (hz : z ∈ Icc 0 a) :
    |R z - transform A τ z (a-z)| ≤ (2 + D/2) * w τ (a-z) := by
  have ha := s.pos
  have hm := s.nonneg
  have hr := r.meas
  have hd := sub_nonneg.mpr hz.2
  have hw := w_pos τ (a-z)
  have hp : (z,a-z) ∈ triangle a := ⟨hz.1,hd,by change z+(a-z) ≤ a; linarith⟩
  have hi := integrated_flux (U := fun u => R (z+u)) s b hτ hp (by fun_prop)
    (fun _ hu => r.bound _ (inside hp hu).1)
  have hc := integrated_conv s b h.toGood hτ hp
  have he (u : ℝ) (hu : u ∈ Icc 0 (a-z)) :
      |R (z+u)^2 - transform (conv A) τ (z+u) (a-z-u)| ≤ (2*D+1)*w τ (a-z-u) := by
    obtain ⟨hzu,hud,hua⟩ := inside hp hu
    have hu₁ := hE (z+u) hzu
    rw [show a-(z+u) = a-z-u by ring] at hu₁
    have hu₂ := transform_unit s h.toGood hτ (z+u) hud hua
    have hu₃ := transform_conv s h.toGood hτ (z+u) hud hua
    refine (abs_sub_le _ (transform A τ (z+u) (a-z-u)^2) _).trans ?_
    rw [abs_sub_comm (_ ^ 2) (transform (conv A) _ _ _)]
    refine (add_le_add ((sq_diff (r.bound _ hzu) hu₂).trans
      (mul_le_mul_of_nonneg_left hu₁ (by norm_num))) hu₃).trans_eq ?_
    ring
  erw [r.eqn z hz, transform_eq s b h hτ hp, add_sub_assoc,
    ← intervalIntegral.integral_sub hi hc]
  refine (abs_add_le _ _).trans ?_
  have hterm : |w τ (a-z) * R a| ≤ w τ (a-z) := by
    rw [abs_mul, w_abs]
    exact (mul_le_mul_of_nonneg_left (r.bound a ⟨ha.le,le_rfl⟩) hw.le).trans_eq (mul_one _)
  have haux : a-z ≤ a := by linarith [hz.1]
  calc
    _ ≤ w τ (a-z) + (a-z) * (M*(2*D+1)*w τ (a-z)) := by
      refine add_le_add hterm (absInt0 hd ?_)
      intro u hu
      have hzu := (inside hp hu).1
      change |w τ u * (B (z+u) * (R (z+u)^2 - 1)) -
        w τ u * (B (z+u) * (transform (conv A) τ (z+u) (a-z-u) - 1))| ≤ _
      rw [← mul_sub, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_mul, w_abs]
      calc
        _ ≤ w τ u * (M*((2*D+1)*w τ (a-z-u))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (b.loose s _ hzu) (he u hu)
            (abs_nonneg _) hm) (w_pos τ u).le
        _ = M*(2*D+1)*w τ (a-z) := by
          rw [show w τ u * (M*((2*D+1)*w τ (a-z-u))) =
             M*(2*D+1)*(w τ u * w τ (a-z-u)) by ring, w_split]
    _ ≤ w τ (a-z) + a*(M*(2*D+1)*w τ (a-z)) := by gcongr
    _ = (1 + a*M*(2*D+1))*w τ (a-z) := by ring
    _ ≤ (1 + 1/4*(2*D+1))*w τ (a-z) := by gcongr; exact s.small
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hw.le

theorem residual (s : Scale a M) (b : Profile a M B) (h : Solution a M B A)
    (hτ : 0 ≤ τ) (r : Flow a τ B R) (z : ℝ) (hz : z ∈ Icc 0 a) :
    |R z - transform A τ z (a-z)| ≤ 4 * w τ (a-z) := by
  let D := 2 / w τ a
  have hw := w_pos τ a
  have hD : 0 ≤ D := by unfold D; positivity
  have he (n : ℕ) (y : ℝ) (hy : y ∈ Icc 0 a) :
      |R y - transform A τ y (a-y)| ≤ (4 + (1/2:ℝ)^n*D)*w τ (a-y) := by
    induction n generalizing y with
    | zero =>
      have hw₁ := w_pos τ (a-y)
      have hd : a-y ≤ a := by linarith [hy.1]
      calc
        _ ≤ 1 + 1 := (abs_sub _ _).trans (add_le_add (r.bound _ hy)
          (transform_unit s h.toGood hτ y (sub_nonneg.mpr hy.2) hd))
        _ = D*w τ a := by unfold D; rw [div_mul_cancel₀ _ hw.ne']; norm_num
        _ ≤ D*w τ (a-y) := mul_le_mul_of_nonneg_left (w_mono hτ hd) hD
        _ ≤ _ := by gcongr; rw [pow_zero]; linarith
    | succ n ih =>
      refine (residual_step s b h hτ r (by positivity) ih y hy).trans_eq ?_
      rw [pow_succ]; ring
  have hd : Tendsto (fun n : ℕ => (4 + (1/2:ℝ)^n*D)*w τ (a-z)) atTop
      (𝓝 (4*w τ (a-z))) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const D).const_add 4).mul_const (w τ (a-z))
  exact ge_of_tendsto hd (.of_forall fun n => he n z hz)

end TidalCamouflage.Kernel
