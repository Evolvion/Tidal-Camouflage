import TidalCamouflage.Depth
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
The surface coefficient for a density contrast of order t^β. A local
one-sided limit suffices. Outside the initial interval we only use the
integrability of the source. The beta-zero case includes a density jump.
-/

noncomputable section
namespace TidalCamouflage

open MeasureTheory Set Real Filter
open scoped Topology

namespace Sampling

variable {a d r G ε β : ℝ} {g : ℝ → ℝ}

/-- The truncated Laplace transform of a monomial tends to the gamma
integral after rescaling the integration variable. -/
theorem monomial_limit (hd : 0 < d) (hβ : 0 ≤ β) :
    Tendsto (fun r : ℝ => r ^ (β+1) * sample d (fun x => x^β) r)
      atTop (𝓝 (Gamma (β+1))) := by
  have hb : 0 < β+1 := by linarith
  have ht : Tendsto (fun r : ℝ => r*d) atTop atTop :=
    tendsto_id.atTop_mul_const hd
  have hi := intervalIntegral_tendsto_integral_Ioi 0 (GammaIntegral_convergent hb) ht
  rw [Gamma_eq_integral hb]
  apply hi.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [add_sub_cancel_right]
  have h := intervalIntegral.smul_integral_comp_mul_left
    (fun x : ℝ => exp (-x)*x^β) (a := 0) (b := d) r
  simp only [smul_eq_mul,mul_zero] at h
  rw [← h,sample,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hd.le]
  intro x hx
  dsimp only
  rw [Real.mul_rpow hr.le hx.1, Real.rpow_add hr,Real.rpow_one,neg_mul]
  ring

/-- Error estimate with a multiplicative near-zero tolerance and a
separate absolute remainder from the unmodelled part of the collar. -/
theorem power_estimate (hi : IntervalIntegrable g volume 0 a)
    (hd : 0 < d) (ha : d ≤ a) (hr : 0 < r) (hβ : 0 ≤ β)
    (hnear : ∀ x ∈ Ioc 0 d, |g x-G*x^β| ≤ ε*x^β) :
    |sample a g r - G * sample d (fun x => x^β) r| ≤
      ε * sample d (fun x => x^β) r + exp (-r*d) * (∫ x in d..a, |g x|) := by
  let W := fun x => exp (-r*x)
  have hc : Continuous W := by unfold W; fun_prop
  have h₁ : IntervalIntegrable g volume 0 d := hi.mono_set (by
    rw [uIcc_of_le hd.le,uIcc_of_le (hd.le.trans ha)]
    exact Icc_subset_Icc_right ha)
  have h₂ : IntervalIntegrable g volume d a := hi.mono_set (by
    rw [uIcc_of_le ha,uIcc_of_le (hd.le.trans ha)]
    exact Icc_subset_Icc_left hd.le)
  have h₃ : IntervalIntegrable (fun x => W x * x^β) volume 0 d :=
    (hc.mul (continuous_id.rpow_const (fun _ => Or.inr hβ))).intervalIntegrable _ _
  have hn : |sample d g r - G * sample d (fun x => x^β) r| ≤
      ε * sample d (fun x => x^β) r := by
    unfold sample
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (h₁.continuousOn_mul hc.continuousOn)
        (h₃.const_mul G),← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hd.le _ (h₃.const_mul ε)
    filter_upwards with x hx
    rw [Real.norm_eq_abs,mul_left_comm G,← mul_sub,abs_mul,abs_of_pos (exp_pos _),
      mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left (hnear x hx) (exp_pos _).le
  have ht : |∫ x in d..a, W x * g x| ≤ exp (-r*d) * ∫ x in d..a, |g x| := by
    rw [← intervalIntegral.integral_const_mul,← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le ha _ (h₂.abs.const_mul _)
    filter_upwards with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < W x from exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.1.le (neg_nonpos.mpr hr.le))
  have hs : sample a g r = sample d g r + ∫ x in d..a, W x * g x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (h₁.continuousOn_mul hc.continuousOn) (h₂.continuousOn_mul hc.continuousOn)).symm
  rw [hs,add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add hn ht)

/-- If the source has one-sided leading term G x^β, the leading term
of its transform is G Γ(β+1) / r^(β+1). The coefficient may vanish. -/
theorem sample_power (ha : 0 < a) (hi : IntervalIntegrable g volume 0 a)
    (hβ : 0 ≤ β) (hG : Tendsto (fun x : ℝ => g x / x^β) (𝓝[>] 0) (𝓝 G)) :
    Tendsto (fun r : ℝ => r ^ (β+1) * sample a g r)
      atTop (𝓝 (G * Gamma (β+1))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hgam := Gamma_pos_of_pos (by linarith : 0 < β+1)
  let η := ε / (2 * Gamma (β+1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (Metric.tendsto_nhds.mp hG η hη)
  let d := min δ a
  have hd : 0 < d := lt_min hδ ha
  have hnear (x : ℝ) (hx : x ∈ Ioc 0 d) : |g x-G*x^β| ≤ η*x^β := by
    have hc : dist (g x / x^β) G < η := hu ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
    have hxβ := Real.rpow_pos_of_pos hx.1 β
    rw [Real.dist_eq,div_sub' hxβ.ne',abs_div,abs_of_pos hxβ,div_lt_iff₀ hxβ,
      mul_comm (x^β) G] at hc
    exact hc.le
  have hm := monomial_limit hd hβ
  have hr : Tendsto (fun r : ℝ => r^(β+1)*exp (-r*d)) atTop (𝓝 0) := by
    simpa only [neg_mul,mul_comm d] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (β+1) d hd
  have ht := ((hm.const_mul η).add (hr.mul_const (∫ x in d..a, |g x|))).add
    (((hm.const_mul G).sub (tendsto_const_nhds (x := G*Gamma (β+1)))).abs)
  have hc : η * Gamma (β+1) = ε / 2 := by unfold η; field_simp
  simp only [zero_mul,sub_self,abs_zero,add_zero,hc] at ht
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds (half_lt_self hε))]
    with r h hh
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ hh
  refine (abs_sub_le _ (G*(r^(β+1)*sample d (fun x => x^β) r)) _).trans (add_le_add ?_ le_rfl)
  rw [mul_left_comm G,← mul_sub,abs_mul,abs_of_pos (rpow_pos_of_pos h _)]
  convert mul_le_mul_of_nonneg_left (power_estimate hi hd (min_le_right _ _) h hβ hnear)
    (rpow_pos_of_pos h (β+1)).le using 1
  ring

end Sampling

open Sampling

variable {l : ℕ → ℕ} {R a b G β M : ℝ} {p q : Fluid.Profile b}
    {Y₁ Y₂ y₁ y₂ : ℕ → ℝ}

/-- The Volterra remainder has an extra factor of t. This also applies
to a signed source with zero coefficient, even if it oscillates. -/
theorem kernel_power {g F : ℝ → ℝ} (s : Kernel.Scale a M)
    (hi : IntervalIntegrable g volume 0 a)
    (he : ∀ t ∈ Icc 0 a, |F t - g t| ≤ 4*M*Kernel.mass g t)
    (hβ : 0 ≤ β) (hG : Tendsto (fun t : ℝ => g t / t^β) (𝓝[>] 0) (𝓝 G)) :
    Tendsto (fun t : ℝ => F t / t^β) (𝓝[>] 0) (𝓝 G) := by
  obtain ⟨d,hd,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hG.abs.eventually (gt_mem_nhds (show |G| < |G|+1 by linarith)))
  have ht : Tendsto (fun t : ℝ => 4*M*t*(|G|+1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul
      (4*M)).mul_const (|G|+1)
  have hz : Tendsto (fun t : ℝ => F t / t^β - g t / t^β) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [Ioc_mem_nhdsGT (lt_min hd s.pos)] with t h
    have hs : 0 < t := h.1
    have hta : t ≤ a := h.2.trans (min_le_right _ _)
    have htd : t ≤ d := h.2.trans (min_le_left _ _)
    have hj : IntervalIntegrable g volume 0 t := hi.mono_set (by
      rw [uIcc_of_le hs.le,uIcc_of_le s.pos.le]
      exact Icc_subset_Icc_right hta)
    have hm : Kernel.mass g t ≤ t * ((|G|+1) * t^β) := by
      have hh : Kernel.mass g t ≤ ∫ _ in (0:ℝ)..t, (|G|+1)*t^β := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hs.le hj.abs intervalIntegrable_const
        intro x hx
        have hp : |g x / x^β| < |G|+1 := hu ⟨hx.1,hx.2.le.trans htd⟩
        rw [abs_div,abs_of_pos (rpow_pos_of_pos hx.1 _),
          div_lt_iff₀ (rpow_pos_of_pos hx.1 _)] at hp
        exact hp.le.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hx.1.le hx.2.le hβ) (by positivity))
      simpa only [intervalIntegral.integral_const,smul_eq_mul,sub_zero] using hh
    rw [← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos (rpow_pos_of_pos hs _),
      div_le_iff₀ (rpow_pos_of_pos hs _)]
    refine (he t ⟨hs.le,hta⟩).trans
      ((mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num) s.nonneg)).trans_eq ?_)
    ring
  simpa only [sub_add_cancel,zero_add] using hz.add hG

/-- A multiplicative transmission error of order 1/ν preserves the
leading coefficient, including at a vanishing coefficient. -/
theorem Scaled.coefficient {X Y : ℕ → ℝ} (L : Degrees l) (hR : 0 < R)
    (S : Scaled l R (fun i => X i / 2) Y)
    (ht : Tendsto (fun i => (rate (l i)) ^ (β+1) * X i) atTop (𝓝 G)) :
    Tendsto (fun i => (rate (l i)) ^ (β+1) * (2 * Y i / R ^ power (l i)))
      atTop (𝓝 G) := by
  obtain ⟨C,_,hf⟩ := S
  let T := fun i => (rate (l i)) ^ (β+1) * X i
  let Z := fun i => (rate (l i)) ^ (β+1) * (2 * Y i / R ^ power (l i))
  have hd : Tendsto (fun i => C / nu (l i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop L.nu_tendsto
  have hz : Tendsto (fun i => Z i - T i) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun i => C / nu (l i) * |T i|) atTop (𝓝 0)
      by simpa only [zero_mul] using hd.mul ht.abs)
    filter_upwards [hf] with i hi
    obtain ⟨f,hw,hy⟩ := hi
    have he : Z i - T i = (f-1)*T i := by
      unfold Z T
      rw [hy]
      field_simp
    rw [Real.norm_eq_abs,he,abs_mul]
    exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  simpa only [T,sub_add_cancel,zero_add] using hz.add ht

/-- Exact edge coefficient for any signed source with the given one-sided
limit. There is no separate support, sign or sampling density assumption. -/
theorem power_first_difference (L : Degrees l)
    (hb : 0 < b) (h₀ : p.U 0 = q.U 0)
    (h₁ : Slopes l b p.B y₁) (h₂ : Slopes l b q.B y₂)
    (H : Measurement l R y₁ y₂ Y₁ Y₂)
    (hβ : 0 ≤ β)
    (hG : Tendsto (fun x : ℝ => Fluid.source p q x / x^β) (𝓝[>] 0) (𝓝 G)) :
    Tendsto (fun i => (rate (l i)) ^ (β+1) * (2 * (Y₁ i - Y₂ i) / R ^ power (l i)))
      atTop (𝓝 (G * Gamma (β+1))) := by
  have t₁ := h₁.traces L
  have t₂ := h₂.traces L
  apply (H.scale L hb t₁ t₂).coefficient L H.positive
  obtain ⟨a,M,hab,s,F,hF,_,hg,he⟩ := Fluid.signal L hb h₀ t₁ t₂
  have hI := Fluid.source_integrable p q (show a ∈ Icc 0 b from ⟨s.pos.le,hab.le⟩)
  have hf := kernel_power s hI hg hβ hG
  let X := reflect l y₁ - reflect l y₂
  let T := fun i => (rate (l i)) ^ (β+1) * sample a F (rate (l i))
  have ht : Tendsto T atTop (𝓝 (G * Gamma (β+1))) :=
    (sample_power s.pos hF hβ hf).comp L.rate_tendsto
  have hr : Tendsto (fun r : ℝ => 8 * (r^(β+1)*exp (-r*a))) atTop (𝓝 0) := by
    simpa only [neg_mul,mul_comm a,mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (β+1) a s.pos).const_mul 8
  have hz : Tendsto (fun i => (rate (l i)) ^ (β+1) * X i - T i) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hr.comp L.rate_tendsto)
    filter_upwards [he] with i hi
    have hp : 0 < (rate (l i)) ^ (β+1) := Real.rpow_pos_of_pos (L.rate_pos i) (β+1)
    unfold T
    simp only [Function.comp_apply,Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_pos hp]
    rw [mul_left_comm (8:ℝ)]
    exact mul_le_mul_of_nonneg_left hi hp.le
  simpa only [sub_add_cancel,zero_add] using hz.add ht

end TidalCamouflage
