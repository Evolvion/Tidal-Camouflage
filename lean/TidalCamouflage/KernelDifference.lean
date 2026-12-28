import TidalCamouflage.KernelIteration

/-!
# Preservation of the first point of support

At each Picard step the shifted kernel difference is controlled by the
integrated absolute contrast. No order or sign assumption is used.
-/
open MeasureTheory Set Filter Topology

noncomputable section
namespace TidalCamouflage.Kernel

variable {a M : ℝ} {B : ℝ → ℝ} {A A₁ A₂ : Plane → ℝ}

variable {B₁ B₂ g : ℝ → ℝ} {z t : ℝ}

def mass (g : ℝ → ℝ) (t : ℝ) := ∫ u in (0)..t, |g u|

structure Contrast (a M : ℝ) (B₁ B₂ g : ℝ → ℝ) : Prop where
  integrable : IntervalIntegrable (fun t => |g t|) volume 0 a
  diff : ∀ t ∈ Icc 0 a, |B₂ t - B₁ t - g t| ≤ M * mass g t

lemma mass_nonneg (g : ℝ → ℝ) (ht : 0 ≤ t) : 0 ≤ mass g t :=
  intervalIntegral.integral_nonneg ht (fun _ _ => abs_nonneg _)

lemma Contrast.subinterval (c : Contrast a M B₁ B₂ g) (hz : 0 ≤ z)
    (hzt : z ≤ t) (ht : t ≤ a) : IntervalIntegrable (fun u => |g u|) volume z t := by
  apply c.integrable.mono_set
  rw [uIcc_of_le hzt, uIcc_of_le (hz.trans (hzt.trans ht))]
  exact Icc_subset_Icc hz ht

lemma Contrast.slice (c : Contrast a M B₁ B₂ g) (s : Scale a M)
    (p : (z,t) ∈ triangle a) {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 t)
    (h : ∀ u ∈ Icc 0 t, f u ≤ |g (z+u)| + 4*M*mass g (z+u)) :
    (∫ u in (0)..t, f u) ≤ 2*mass g (z+t) := by
  obtain ⟨hz,ht,hzt,hta⟩ := bounds p
  have hm := s.nonneg
  have hn := mass_nonneg g (add_nonneg hz ht)
  have hi₀ := c.subinterval le_rfl (add_nonneg hz ht) hzt
  have hi₁ : IntervalIntegrable (fun u => |g (z+u)|) volume 0 t := by
    simpa using (c.subinterval hz (le_add_of_nonneg_right ht) hzt).comp_add_left z
  have hh : ∀ u ∈ Icc 0 t, f u ≤ |g (z+u)| + 4*M*mass g (z+t) := by
    intro u hu
    refine (h u hu).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact intervalIntegral.integral_mono_interval le_rfl (add_nonneg hz hu.1)
      (by linarith [hu.2]) (.of_forall fun _ => abs_nonneg _) hi₀
  calc
    _ ≤ ∫ u in (0)..t, |g (z+u)| + 4*M*mass g (z+t) :=
      intervalIntegral.integral_mono_on ht hi (hi₁.add intervalIntegrable_const) hh
    _ = (∫ u in z..(z+t), |g u|) + 4*t*M*mass g (z+t) := by
      rw [intervalIntegral.integral_add hi₁ intervalIntegrable_const,
        intervalIntegral.integral_const, intervalIntegral.integral_comp_add_left
          (fun u => |g u|), add_zero, smul_eq_mul]
      ring
    _ ≤ mass g (z+t) + 1*mass g (z+t) := by
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ hn)
      · exact intervalIntegral.integral_mono_interval hz (le_add_of_nonneg_right ht)
          le_rfl (.of_forall fun _ => abs_nonneg _) hi₀
      · exact le_trans (by gcongr : 4*t*M ≤ 4*a*M) s.short
    _ = _ := by ring

/-- A bound propagated at every iteration, including the zero iterate. -/
def Majorant (a M : ℝ) (g : ℝ → ℝ) (A₁ A₂ : Plane → ℝ) : Prop :=
  ∀ z t, (z,t) ∈ triangle a → |A₁ (z,t) - A₂ (z,t)| ≤ |g (z+t)| + 4*M*mass g (z+t)

lemma Contrast.conv (c : Contrast a M B₁ B₂ g) (s : Scale a M)
    (h₁ : Good M A₁) (h₂ : Good M A₂) (h : Majorant a M g A₁ A₂)
    (p : (z,t) ∈ triangle a) :
    |conv A₁ (z,t) - conv A₂ (z,t)| ≤ 4*M*mass g (z+t) := by
  obtain ⟨hz,ht,hzt,_⟩ := bounds p
  have hm₁ := h₁.meas
  have hm₂ := h₂.meas
  have hi : IntervalIntegrable (fun v => |A₁ (z,v) - A₂ (z,v)|) volume 0 t := by
    apply intBounded (C := M+M) ht (by fun_prop)
    intro v _
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (h₁.bound _) (h₂.bound _))
  have hs := c.slice s p hi (fun u hu => h z u
    ⟨hz,hu.1,by change z+u ≤ a; linarith [hu.2]⟩)
  have hm := s.nonneg
  refine (conv_diff h₁ h₂ z ht).trans ?_
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*M)).trans_eq (by ring)

private lemma abs_split (x y : ℝ) : |x| ≤ |x-y| + |y| := by
  simpa only [sub_zero] using abs_sub_le x y 0

lemma Contrast.coefficient (c : Contrast a M B₁ B₂ g) (s : Scale a M)
    (b₁ : Profile a M B₁) (b₂ : Profile a M B₂) (p : (z,t) ∈ triangle a) :
    (∫ u in (0)..t, |B₁ (z+u) - B₂ (z+u)|) ≤ 2*mass g (z+t) := by
  have hm := s.nonneg
  apply c.slice s p
  · have hb₁ := b₁.meas
    have hb₂ := b₂.meas
    apply intBounded (C := M+M) (bounds p).2.1 (by fun_prop)
    intro u hu
    have hzu := (inside p hu).1
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (b₁.loose s _ hzu) (b₂.loose s _ hzu))
  · intro u hu
    have hzu := (inside p hu).1
    rw [abs_sub_comm]
    have hn := mass_nonneg g hzu.1
    have hh := c.diff _ hzu
    exact (abs_split _ (g (z+u))).trans (by nlinarith)

lemma correction_diff (s : Scale a M) (b₁ : Profile a M B₁) (b₂ : Profile a M B₂)
    (c : Contrast a M B₁ B₂ g) (h₁ : Good M A₁) (h₂ : Good M A₂)
    (h : Majorant a M g A₁ A₂) (p : (z,t) ∈ triangle a) :
    |correction B₁ A₁ (z,t) - correction B₂ A₂ (z,t)| ≤ 3*M*mass g (z+t) := by
  obtain ⟨hz,ht,hzt,hta⟩ := bounds p
  have hm := s.nonneg
  have ha := s.pos
  have hn := mass_nonneg g (add_nonneg hz ht)
  have hb₁ := b₁.meas
  have hb₂ := b₂.meas
  have hi : IntervalIntegrable (fun u => |B₁ (z+u) - B₂ (z+u)|) volume 0 t := by
    apply intBounded (C := M+M) ht (by fun_prop)
    intro u hu
    have hzu := (inside p hu).1
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (b₁.loose s _ hzu) (b₂.loose s _ hzu))
  calc
    _ ≤ ∫ u in (0)..t,
        |B₁ (z+u) - B₂ (z+u)| * (a*(M*M)) + M*(4*M*mass g (z+t)) := by
      refine intDiff ht (correction_int s b₁ h₁ p) (correction_int s b₂ h₂ p)
        ((hi.mul_const _).add intervalIntegrable_const) ?_
      intro u hu
      obtain ⟨hzu,hut,hua⟩ := inside p hu
      have hh := c.conv s h₁ h₂ h (z := z+u) (t := t-u)
        ⟨hzu.1,hut, by change z+u+(t-u) ≤ a; linarith⟩
      rw [show z+u+(t-u) = z+t by ring] at hh
      refine (product_diff ((h₂.conv_bound (z+u) hut).trans
        (mul_le_mul_of_nonneg_right hua (mul_self_nonneg _))) (b₁.loose s _ hzu)).trans ?_
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hm)
    _ = (∫ u in (0)..t, |B₁ (z+u) - B₂ (z+u)|) * (a*(M*M))
        + t*(M*(4*M*mass g (z+t))) := by
      rw [intervalIntegral.integral_add (hi.mul_const _) intervalIntegrable_const,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ ≤ 2*mass g (z+t)*(a*(M*M)) + a*(M*(4*M*mass g (z+t))) := by
      gcongr
      exact c.coefficient s b₁ b₂ p
    _ = 6*(a*M)*M*mass g (z+t) := by ring
    _ ≤ 6*(1/4)*M*mass g (z+t) := by gcongr; exact s.small
    _ ≤ _ := by nlinarith

lemma step_diff (s : Scale a M) (b₁ : Profile a M B₁) (b₂ : Profile a M B₂)
    (c : Contrast a M B₁ B₂ g) (h₁ : Good M A₁) (h₂ : Good M A₂)
    (h : Majorant a M g A₁ A₂) (p : (z,t) ∈ triangle a) :
    |step a B₁ A₁ (z,t) - step a B₂ A₂ (z,t) - g (z+t)| ≤ 4*M*mass g (z+t) := by
  obtain ⟨hz,ht,hzt,_⟩ := bounds p
  rw [step_on p, step_on p]
  change |-B₁ (z+t) + _ - (-B₂ (z+t) + _) - _| ≤ _
  rw [show -B₁ (z+t) + correction B₁ A₁ (z,t) -
      (-B₂ (z+t) + correction B₂ A₂ (z,t)) - g (z+t) =
      B₂ (z+t) - B₁ (z+t) - g (z+t) +
      (correction B₁ A₁ (z,t) - correction B₂ A₂ (z,t)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (c.diff _ ⟨add_nonneg hz ht, hzt⟩)
    (correction_diff s b₁ b₂ c h₁ h₂ h p)).trans_eq (by ring))

lemma iter_majorant (s : Scale a M) (b₁ : Profile a M B₁) (b₂ : Profile a M B₂)
    (c : Contrast a M B₁ B₂ g) (n : ℕ) :
    Majorant a M g (iter a B₁ n) (iter a B₂ n) := by
  induction n with
  | zero =>
    intro z t hp
    obtain ⟨hz,ht,_,_⟩ := bounds hp
    have hm := s.nonneg
    have hn := mass_nonneg g (add_nonneg hz ht)
    simp only [iter, sub_zero, abs_zero]
    positivity
  | succ n ih =>
    intro z t hp
    have hd := step_diff s b₁ b₂ c (iter_good s b₁ n) (iter_good s b₂ n) ih hp
    rw [iter, iter]
    exact (abs_split _ (g (z+t))).trans (by linarith)

theorem solution_diff (s : Scale a M) (b₁ : Profile a M B₁) (b₂ : Profile a M B₂)
    (c : Contrast a M B₁ B₂ g) (h₁ : Solution a M B₁ A₁) (h₂ : Solution a M B₂ A₂)
    (p : (z,t) ∈ triangle a) :
    |A₁ (z,t) - A₂ (z,t) - g (z+t)| ≤ 4*M*mass g (z+t) := by
  have h : Majorant a M g A₁ A₂ := by
    intro y v hy
    exact le_of_tendsto ((h₁.limit (y,v)).sub (h₂.limit (y,v))).abs
      (.of_forall fun n => iter_majorant s b₁ b₂ c n y v hy)
  rw [h₁.fixed, h₂.fixed]
  exact step_diff s b₁ b₂ c h₁.toGood h₂.toGood h p

end TidalCamouflage.Kernel
