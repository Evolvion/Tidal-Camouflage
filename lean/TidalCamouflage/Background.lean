import TidalCamouflage.KernelDifference
import TidalCamouflage.Support
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
The local fluid comparison uses the polynomial state (w,h,v,p), where
w = 4πr²/v > 0. This coordinate is unrelated to the change of dependent
variable H ↦ X. It makes both the equation and the half-drift polynomial
even at zero pressure. Profiles need only be measurable in the density.
-/

noncomputable section
namespace TidalCamouflage.Fluid

open MeasureTheory Set Real Filter

abbrev State := ℝ × ℝ × ℝ × ℝ
abbrev Input := State × ℝ

/-- Inward coordinate z = log(s₀/s). This is Eq. (4) after replacing
r by w = 4πr²/v. -/
def rhs (u : Input) : State :=
  let w := u.1.1
  let h := u.1.2.1
  let v := u.1.2.2.1
  let p := u.1.2.2.2
  let e := u.2
  (w * (w*(e+3*p) - 3*h - v), -h*v + v*w*(e+p),
    (h+v)*v - v*w*(e+3*p), v*(e+p))

def halfDrift (u : Input) : ℝ :=
  3/2 * (u.1.2.1 + u.1.2.2.1) - u.1.1 * (u.2 + 3*u.1.2.2.2)

/-- The change of state used in this file follows from the original
radial and lapse-gradient equations, with no density derivative. -/
theorem coordinate {r v : ℝ → ℝ} {x h e p : ℝ}
    (hr : HasDerivAt r (-r x * h) x)
    (hv : HasDerivAt v ((h+v x)*v x - 4*π*(r x)^2*(e+3*p)) x)
    (hp : 0 < v x) :
    HasDerivAt (fun z => 4*π*(r z)^2 / v z)
      (rhs ((4*π*(r x)^2 / v x,h,v x,p),e)).1 x := by
  apply ((((hr.pow 2).const_mul (4*π)).div hv hp.ne')).congr_deriv
  simp only [rhs, Pi.pow_apply]
  field_simp
  ring

theorem rhs_smooth : ContDiff ℝ 1 rhs := by unfold rhs; fun_prop
theorem halfDrift_smooth : ContDiff ℝ 1 halfDrift := by unfold halfDrift; fun_prop

/-- Integrated balance law, valid through equilibrium jumps. No equation
of state, density monotonicity or differentiation of the density is used. -/
structure Profile (b : ℝ) where
  U : ℝ → State
  density : ℝ → ℝ
  regular : ContinuousOn U (Icc 0 b)
  measurable : Measurable U
  weight_pos : ∀ t ∈ Icc 0 b, 0 < (U t).1
  density_meas : Measurable density
  bounded : ∃ L : ℝ, ∀ t ∈ Icc 0 b, |density t| ≤ L
  equation : ∀ t ∈ Icc 0 b, U t - U 0 = ∫ z in (0:ℝ)..t, rhs (U z, density z)

variable {a b : ℝ} (p q : Profile b)

def Profile.B (x : ℝ) := halfDrift (p.U x,p.density x)
def source (x : ℝ) := (p.U x).1 * (p.density x - q.density x)

theorem Profile.B_meas : Measurable p.B :=
  halfDrift_smooth.continuous.measurable.comp (p.measurable.prodMk p.density_meas)

theorem source_meas : Measurable (source p q) :=
  p.measurable.fst.mul (p.density_meas.sub q.density_meas)

theorem source_identity (x : ℝ) :
    q.B x - p.B x - source p q x =
    halfDrift (q.U x,q.density x) - halfDrift (p.U x,q.density x) := by
  unfold Profile.B source halfDrift
  ring

theorem Profile.compactInput : ∃ K : Set Input, IsCompact K ∧
    ∀ x ∈ Icc 0 b, (p.U x,p.density x) ∈ K := by
  obtain ⟨L,hL⟩ := p.bounded
  exact ⟨(p.U '' Icc 0 b) ×ˢ Icc (-L) L,
    (isCompact_Icc.image_of_continuousOn p.regular).prod isCompact_Icc,
    fun x hx => ⟨mem_image_of_mem _ hx, abs_le.mp (hL _ hx)⟩⟩

theorem Profile.drift_bounded : ∃ L : ℝ, ∀ x ∈ Icc 0 b, |p.B x| ≤ L := by
  obtain ⟨K,hK,hs⟩ := p.compactInput
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn halfDrift_smooth.continuous.continuousOn
  exact ⟨L, fun x hx => (Real.norm_eq_abs _).symm.trans_le (hL _ (hs _ hx))⟩

theorem Profile.rhs_integrable {t : ℝ} (ht : t ∈ Icc 0 b) :
    IntervalIntegrable (fun z => rhs (p.U z, p.density z)) volume 0 t := by
  obtain ⟨K,hK,hs⟩ := p.compactInput
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn rhs_smooth.continuous.continuousOn
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  refine (integrableOn_const (C := L) (measure_Icc_lt_top (μ := volume) (a := 0)
    (b := t)).ne).mono' (rhs_smooth.continuous.measurable.comp
      (p.measurable.prodMk p.density_meas)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hL _ (hs x ⟨hx.1,hx.2.trans ht.2⟩)

theorem density_integrable {t : ℝ} (ht : t ∈ Icc 0 b) :
    IntervalIntegrable p.density volume 0 t := by
  obtain ⟨L,hL⟩ := p.bounded
  exact Kernel.intBounded ht.1 p.density_meas (C := L)
    fun x hx => hL x ⟨hx.1,hx.2.trans ht.2⟩

theorem source_integrable {t : ℝ} (ht : t ∈ Icc 0 b) :
    IntervalIntegrable (source p q) volume 0 t := by
  apply ((density_integrable p ht).sub (density_integrable q ht)).continuousOn_mul
  rw [uIcc_of_le ht.1]
  exact p.regular.fst.mono (Icc_subset_Icc_right ht.2)

theorem weight_lower (hb : 0 ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc 0 b, c ≤ (p.U x).1 := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn ⟨0,left_mem_Icc.mpr hb⟩ p.regular.fst
  exact ⟨_, p.weight_pos _ hx, fun _ hy => hm hy⟩

/-- Multiplication by a continuous, strictly positive geometric weight
preserves the first point of support. -/
theorem source_starts (hba : a ≤ b)
    (hs : Sampling.StartsAtZero b (fun x => p.density x - q.density x)) :
    Sampling.StartsAtZero a (source p q) := by
  intro t ht ht'
  have htb := ht'.trans hba
  have htI : t ∈ Icc 0 b := ⟨ht.le,htb⟩
  obtain ⟨c,hc,hw⟩ := weight_lower p (ht.le.trans htb)
  apply (mul_pos hc (hs t ht htb)).trans_le
  rw [← intervalIntegral.integral_const_mul]
  have hi := ((density_integrable p htI).sub (density_integrable q htI)).norm
  have hj := (source_integrable p q htI).norm
  simp only [Real.norm_eq_abs] at hi hj
  apply intervalIntegral.integral_mono_on ht.le (hi.const_mul _) hj
  intro x hx
  have hb' : x ∈ Icc 0 b := ⟨hx.1,hx.2.trans htb⟩
  rw [source, abs_mul, abs_of_pos (p.weight_pos _ hb')]
  exact mul_le_mul_of_nonneg_right (hw _ hb') (abs_nonneg _)

/-- The compact set also contains mixed states using the other density. -/
theorem common_compact : ∃ K : Set Input, IsCompact K ∧
    ∀ x ∈ Icc 0 b, (p.U x,p.density x) ∈ K ∧
      (q.U x,q.density x) ∈ K ∧ (p.U x,q.density x) ∈ K := by
  obtain ⟨A,hA,hp⟩ := p.compactInput
  obtain ⟨B,hB,hq⟩ := q.compactInput
  obtain ⟨L,hL⟩ := q.bounded
  have hk := (isCompact_Icc.image_of_continuousOn p.regular).prod
    (isCompact_Icc (a := -L) (b := L))
  exact ⟨_, hA.union (hB.union hk), fun x hx =>
    ⟨Or.inl (hp x hx), Or.inr (Or.inl (hq x hx)),
      Or.inr (Or.inr ⟨mem_image_of_mem _ hx, abs_le.mp (hL x hx)⟩)⟩⟩

/-- Uniform local Lipschitz estimates for the physical state equation
and for the lower-order part of the contrast. -/
theorem field_estimates (hb : 0 ≤ b) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x ∈ Icc 0 b,
      ‖rhs (p.U x,p.density x) - rhs (q.U x,q.density x)‖ ≤
        L * (‖p.U x-q.U x‖ + |source p q x|) ∧
      |q.B x - p.B x - source p q x| ≤ L * ‖p.U x-q.U x‖ := by
  obtain ⟨K,hK,hs⟩ := common_compact p q
  obtain ⟨A,hA⟩ := rhs_smooth.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  obtain ⟨B,hB⟩ := halfDrift_smooth.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  obtain ⟨c,hc,hw⟩ := weight_lower p hb
  let L : ℝ := 1 + A*(1+c⁻¹) + B
  have hL : 1 ≤ L := by
    unfold L
    linarith [show 0 ≤ (A:ℝ)*(1+c⁻¹) by positivity, B.coe_nonneg]
  refine ⟨L,hL,fun x hx => ?_⟩
  obtain ⟨ha,hb',hu⟩ := hs x hx
  constructor
  · apply (hA.norm_sub_le ha hb').trans
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    have hε : |p.density x - q.density x| ≤ c⁻¹ * |source p q x| := by
      rw [source, abs_mul, abs_of_pos (p.weight_pos x hx), ← mul_assoc]
      exact le_mul_of_one_le_left (abs_nonneg _)
        (by rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]; exact hw x hx)
    have hgap : max ‖p.U x - q.U x‖ |p.density x - q.density x| ≤
        (1 + c⁻¹) * (‖p.U x - q.U x‖ + |source p q x|) := by
      have hh := norm_nonneg (p.U x-q.U x)
      have hd := abs_nonneg (source p q x)
      have hi := inv_pos.mpr hc
      apply max_le <;> nlinarith
    refine le_trans (mul_le_mul_of_nonneg_left hgap A.coe_nonneg) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold L; linarith [B.coe_nonneg]) (by positivity)
  · rw [source_identity, abs_sub_comm, ← Real.norm_eq_abs]
    apply (hB.norm_sub_le hu hb').trans
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    simp only [sub_self, norm_zero, max_eq_left (norm_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    unfold L
    linarith [show 0 ≤ (A:ℝ)*(1+c⁻¹) by positivity]

/-- Local Gronwall estimate, using the largest difference up to t. -/
theorem state_bound (h₀ : p.U 0 = q.U 0) {L : ℝ} (hl : 1 ≤ L)
    (hfield : ∀ x ∈ Icc 0 b,
      ‖rhs (p.U x,p.density x) - rhs (q.U x,q.density x)‖ ≤
        L * (‖p.U x-q.U x‖ + |source p q x|))
    {t : ℝ} (ht : t ∈ Icc 0 b) (hshort : 2*t*L ≤ 1) :
    ‖p.U t-q.U t‖ ≤ 2*L * Kernel.mass (source p q) t := by
  let D := fun x => ‖p.U x-q.U x‖
  have hc : ContinuousOn D (Icc 0 t) :=
    (p.regular.sub q.regular).norm.mono (Icc_subset_Icc_right ht.2)
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t,right_mem_Icc.mpr ht.1⟩ hc
  have hz' : z ∈ Icc 0 b := ⟨hz.1,hz.2.trans ht.2⟩
  have hi : IntervalIntegrable (fun x => |source p q x|) volume 0 z := by
    simpa only [Real.norm_eq_abs] using (source_integrable p q hz').norm
  have he : p.U z-q.U z =
      ∫ x in (0:ℝ)..z, rhs (p.U x,p.density x) - rhs (q.U x,q.density x) := by
    rw [intervalIntegral.integral_sub (p.rhs_integrable hz') (q.rhs_integrable hz'),
      ← p.equation z hz', ← q.equation z hz', h₀, sub_sub_sub_cancel_right]
  have hL : 0 ≤ L := by linarith
  have hpoint : D z ≤ ∫ x in (0:ℝ)..z, L * (D z + |source p q x|) := by
    change ‖p.U z-q.U z‖ ≤ _
    rw [he]
    apply intervalIntegral.norm_integral_le_of_norm_le hz.1 _
      ((intervalIntegrable_const.add hi).const_mul L)
    filter_upwards with x hx
    apply (hfield x ⟨hx.1.le, hx.2.trans hz'.2⟩).trans
    exact mul_le_mul_of_nonneg_left (add_le_add (hmax ⟨hx.1.le,hx.2.trans hz.2⟩) le_rfl) hL
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hpoint
  have him : (∫ x in (0:ℝ)..z, |source p q x|) ≤ Kernel.mass (source p q) t := by
    apply intervalIntegral.integral_mono_interval le_rfl hz.1 hz.2
      (Eventually.of_forall fun _ => abs_nonneg _)
    simpa only [Real.norm_eq_abs] using (source_integrable p q ht).norm
  have hsmall : 2*z*L ≤ 1 := by nlinarith [hz.2]
  have hn : 0 ≤ D z := norm_nonneg _
  apply (hmax (right_mem_Icc.mpr ht.1)).trans
  nlinarith [mul_le_mul_of_nonneg_right hsmall hn, mul_le_mul_of_nonneg_left him hL]

/-- From two integrated fluid profiles with a common state at the joining
sphere, produce *all* the short-interval coefficients used by the kernel
proof. The interval can subsequently be shortened without changing M. -/
theorem comparison (hb : 0 < b) (h₀ : p.U 0 = q.U 0) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ a : ℝ, 0 < a → a ≤ b → 4*a*M ≤ 1 →
      Kernel.Scale a M ∧ Kernel.Profile a M p.B ∧ Kernel.Profile a M q.B ∧
        Kernel.Contrast a M p.B q.B (source p q) := by
  obtain ⟨L,hL,hest⟩ := field_estimates p q hb.le
  obtain ⟨L₁,h₁⟩ := p.drift_bounded
  obtain ⟨L₂,h₂⟩ := q.drift_bounded
  let M := max (2*L*L) (max (2*L₁) (2*L₂))
  have hm : 2*L*L ≤ M := le_max_left _ _
  have hml : L ≤ M := by nlinarith
  have hml₁ : 2*L₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hml₂ : 2*L₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM := hL.trans hml
  refine ⟨M,hM,fun a ha hab hδ => ⟨⟨ha,hM,hδ⟩,
    ⟨p.B_meas,fun t ht => ?_⟩,⟨q.B_meas,fun t ht => ?_⟩,⟨?_,fun t ht => ?_⟩⟩⟩
  · linarith [h₁ t ⟨ht.1,ht.2.trans hab⟩]
  · linarith [h₂ t ⟨ht.1,ht.2.trans hab⟩]
  · simpa only [Real.norm_eq_abs] using (source_integrable p q ⟨ha.le,hab⟩).norm
  · have htb : t ∈ Icc 0 b := ⟨ht.1, ht.2.trans hab⟩
    have hc : 2*t*L ≤ 1 := by nlinarith [ht.1, ht.2]
    have hst := state_bound p q h₀ hL (fun x hx => (hest x hx).1) htb hc
    apply (hest t htb).2.trans
    have hLj : 0 ≤ L := by linarith
    have hgm := Kernel.mass_nonneg (source p q) ht.1
    nlinarith [mul_le_mul_of_nonneg_left hst hLj, mul_le_mul_of_nonneg_right hm hgm]

theorem local_comparison (hb : 0 < b) (h₀ : p.U 0 = q.U 0) :
    ∃ a M : ℝ, a < b ∧ Kernel.Scale a M ∧ Kernel.Profile a M p.B ∧
      Kernel.Profile a M q.B ∧ Kernel.Contrast a M p.B q.B (source p q) := by
  obtain ⟨M,hM,h⟩ := comparison p q hb h₀
  have hm : 0 < M := by linarith
  let a := min (b/2) (1/(4*M))
  have ha : 0 < a := lt_min (half_pos hb) (by positivity)
  have hab : a < b := (min_le_left _ _).trans_lt (half_lt_self hb)
  have hs : a*(4*M) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact ⟨a,M,hab,h a ha hab.le (by linarith)⟩

end TidalCamouflage.Fluid
