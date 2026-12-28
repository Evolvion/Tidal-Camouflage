import TidalCamouflage.KernelBasic

/-!
# Picard iteration on the triangle

Geometric convergence is uniform, so the limit is a Borel representative.
The convolution estimate uses the integral of a difference rather than its
supremum. This will give control in terms of integrated density contrast.
-/
open MeasureTheory Set Filter Topology

noncomputable section
namespace TidalCamouflage.Kernel

variable {a M : ℝ} {B : ℝ → ℝ} {A A₁ A₂ : Plane → ℝ}

lemma intDiff {t : ℝ} {f g h : ℝ → ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t)
    (hh : IntervalIntegrable h volume 0 t) (hfg : ∀ x ∈ Icc 0 t, |f x - g x| ≤ h x) :
    |(∫ x in (0)..t, f x) - ∫ x in (0)..t, g x| ≤ ∫ x in (0)..t, h x := by
  rw [← intervalIntegral.integral_sub hf hg]
  exact (intervalIntegral.abs_integral_le_integral_abs ht).trans
    (intervalIntegral.integral_mono_on ht (hf.sub hg).abs hh hfg)

lemma product_diff {x y u v s t : ℝ} (hv : |v| ≤ t) (hx : |x| ≤ s) :
    |x*y-u*v| ≤ |x-u| * t + s*|y-v| := by
  rw [show x*y-u*v = (x-u)*v + x*(y-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hx (abs_nonneg _))

lemma conv_diff (h₁ : Good M A₁) (h₂ : Good M A₂) (z : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |conv A₁ (z,t) - conv A₂ (z,t)| ≤
      2*M*(∫ v in (0)..t, |A₁ (z,v) - A₂ (z,v)|) := by
  let f := fun v : ℝ => |A₁ (z,v) - A₂ (z,v)|
  have hm₁ := h₁.meas
  have hm₂ := h₂.meas
  have hi {u : ℝ → ℝ} (hu : Measurable u) : IntervalIntegrable (fun v => f (u v)) volume 0 t :=
    intBounded (C := M+M) ht (by unfold f; fun_prop) fun _ _ => by
      rw [show ∀ v, f v = |A₁ (z,v) - A₂ (z,v)| from fun _ => rfl, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (h₁.bound _) (h₂.bound _))
  have hi₁ : IntervalIntegrable f volume 0 t := hi measurable_id
  have hi₂ : IntervalIntegrable (fun v => f (t-v)) volume 0 t := hi (by fun_prop)
  have he : (∫ v in (0)..t, f (t-v)) = ∫ v in (0)..t, f v := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  calc
    _ ≤ ∫ v in (0)..t, f v*M + M*f (t-v) :=
      intDiff ht (h₁.conv_int z ht) (h₂.conv_int z ht)
        ((hi₁.mul_const _).add (hi₂.const_mul _)) fun _ _ =>
        product_diff (h₂.bound _) (h₁.bound _)
    _ = _ := by
      rw [intervalIntegral.integral_add (hi₁.mul_const _) (hi₂.const_mul _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, he]
      unfold f
      ring

lemma step_contract (s : Scale a M) (b : Profile a M B)
    (h₁ : Good M A₁) (h₂ : Good M A₂) {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ p, |A₁ p - A₂ p| ≤ D) (p : Plane) :
    |step a B A₁ p - step a B A₂ p| ≤ D/2 := by
  have hm := s.nonneg
  have ha := s.pos
  rcases p with ⟨z,t⟩
  by_cases hp : (z,t) ∈ triangle a
  · have ht := (bounds hp).2.1
    have hta := (bounds hp).2.2.2
    rw [step_on hp, step_on hp, add_sub_add_left_eq_sub]
    change |(∫ u in (0)..t, B (z+u)*conv A₁ (z+u,t-u)) -
      ∫ u in (0)..t, B (z+u)*conv A₂ (z+u,t-u)| ≤ _
    rw [← intervalIntegral.integral_sub (correction_int s b h₁ hp)
      (correction_int s b h₂ hp)]
    calc
      _ ≤ t*(M*(2*M*(a*D))) := by
        apply absInt0 ht
        intro u hu
        obtain ⟨hzu,hut,hua⟩ := inside hp hu
        rw [← mul_sub, abs_mul]
        apply mul_le_mul (b.loose s _ hzu) _ (abs_nonneg _) hm
        refine (conv_diff h₁ h₂ (z+u) hut).trans ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (le_abs_self _).trans ?_
        exact (absInt0 hut (fun _ _ => by rw [abs_abs]; exact h _)).trans
          (mul_le_mul_of_nonneg_right hua hd)
      _ ≤ a*(M*(2*M*(a*D))) := by gcongr
      _ = 2*(a*M)*(a*M)*D := by ring
      _ ≤ 2*(1/4)*1*D := by gcongr; exact s.small; exact s.unit
      _ = D/2 := by ring
  · rw [step, step, indicator_of_notMem hp, indicator_of_notMem hp, sub_zero, abs_zero]
    positivity

def iter (a : ℝ) (B : ℝ → ℝ) : ℕ → Plane → ℝ
  | 0 => fun _ => 0
  | n+1 => step a B (iter a B n)

lemma iter_good (s : Scale a M) (b : Profile a M B) (n : ℕ) : Good M (iter a B n) := by
  induction n with
  | zero => exact ⟨measurable_const,fun _ => by simpa [iter] using s.nonneg⟩
  | succ n ih => exact step_good s b ih

lemma iter_close (s : Scale a M) (b : Profile a M B) (m n : ℕ) (hn : n ≤ m) (p : Plane) :
    |iter a B m p - iter a B n p| ≤ (1/2:ℝ)^n * M := by
  induction n generalizing m p with
  | zero => simpa [iter] using (iter_good s b m).bound p
  | succ n ih =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hn)
    | succ m =>
      have hm := s.nonneg
      rw [iter,iter, pow_succ, show (1/2:ℝ)^n*(1/2)*M = ((1/2:ℝ)^n*M)/2 by ring]
      exact step_contract s b (iter_good s b m) (iter_good s b n) (by positivity)
        (ih m (Nat.le_of_succ_le_succ hn)) p

structure Solution (a M : ℝ) (B : ℝ → ℝ) (A : Plane → ℝ)  : Prop extends Good M A where
  fixed : ∀ p, A p = step a B A p
  limit : ∀ p, Tendsto (fun n => iter a B n p) atTop (𝓝 (A p))

theorem solve (s : Scale a M) (b : Profile a M B) :
    ∃ A, Solution a M B A := by
  have decay : Tendsto (fun n : ℕ => (1/2:ℝ)^n*M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const M
  have hc (p : Plane) : CauchySeq (fun n => iter a B n p) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N,hN⟩ := (decay.eventually (gt_mem_nhds hε)).exists
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact (iter_close s b n N hn p).trans_lt hN
  choose A hA using fun p => cauchySeq_tendsto_of_complete (hc p)
  have hg : Good M A :=
    ⟨measurable_of_tendsto_metrizable (fun n => (iter_good s b n).meas)
      (tendsto_pi_nhds.mpr hA),
     fun p => le_of_tendsto (hA p).abs (.of_forall fun n => (iter_good s b n).bound p)⟩
  refine ⟨A,hg,?_,hA⟩
  intro p
  have hl : Tendsto (fun n => iter a B (n+1) p) atTop (𝓝 (step a B A p)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [decay.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq, abs_sub_comm, iter]
    have hm := s.nonneg
    have he (q : Plane) : |A q - iter a B n q| ≤ (1/2:ℝ)^n*M :=
      le_of_tendsto ((hA q).sub_const _).abs (by
        filter_upwards [eventually_ge_atTop n] with m hmn using iter_close s b m n hmn q)
    exact (step_contract s b hg (iter_good s b n) (by positivity) he p).trans_lt
      (by change (1/2:ℝ)^n*M < ε at hn; linarith)
  exact tendsto_nhds_unique ((hA p).comp (tendsto_add_atTop_nat 1)) hl

end TidalCamouflage.Kernel
