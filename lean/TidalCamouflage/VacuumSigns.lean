import TidalCamouflage.FiniteRadius

/-!
# Exterior signs at every physical degree

Let Q be the decaying Schrödinger mode, F = Q' + J Q and G = Q F.
The shift equation gives G' = F² + ν² Q². A positive G would force
(1/G)' ≤ -1 on a final interval since Q tends to zero. This argument
does not require a separate bound on the shift or derivative asymptotics.
-/

noncomputable section
namespace TidalCamouflage

open Real Set Filter Topology

variable {l : ℕ → ℕ} {R : ℝ} {ν : ℝ} {Q F : ℝ → ℝ}

private theorem flux_negative (hν : 0 < ν)
    (hq : ∀ᶠ t in atTop, 0 < Q t ∧ Q t ≤ 1)
    (hd : ∀ t, 0 ≤ t → HasDerivAt (fun x => Q x * F x) (F t^2 + ν^2*Q t^2) t) :
    ∀ x, 0 ≤ x → Q x * F x < 0 := by
  let G := fun x => Q x * F x
  have hm : MonotoneOn G (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    positivity
  have hn (x : ℝ) (hx : 0 ≤ x) : G x ≤ 0 := by
    by_contra! h
    obtain ⟨a,ha⟩ := eventually_atTop.mp (hq.and (eventually_ge_atTop x))
    have hxa := (ha a le_rfl).2
    have hg (t : ℝ) (ht : a ≤ t) : 0 < G t :=
      h.trans_le (hm hx (hx.trans (hxa.trans ht)) (hxa.trans ht))
    let P := fun t => t + (G t)⁻¹
    have hp (t : ℝ) (ht : a ≤ t) :
        HasDerivAt P (1 + -(F t^2 + ν^2*Q t^2)/G t^2) t :=
      (hasDerivAt_id' t).fun_add ((hd t (hx.trans (hxa.trans ht))).fun_inv (hg t ht).ne')
    have hanti : AntitoneOn P (Ici a) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _)
        (fun t ht => (hp t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hp t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht' : a ≤ t := interior_subset ht
      rw [(hp t ht').deriv]
      have hq' := (ha t ht').1
      have hu : G t^2 ≤ F t^2 := by
        unfold G
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (by nlinarith [hq'.1,hq'.2])
      have hdiv : -(F t^2 + ν^2*Q t^2)/G t^2 ≤ -1 := by
        rw [div_le_iff₀ (pow_pos (hg t ht') 2)]
        linarith [mul_nonneg (sq_nonneg ν) (sq_nonneg (Q t))]
      linarith
    have ha' : a ≤ P a := le_add_of_nonneg_right (inv_pos.mpr (hg a le_rfl)).le
    have hh := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ha') ha'
    have hgt : P a < P (P a) := lt_add_of_pos_right _ (inv_pos.mpr (hg _ ha'))
    exact hgt.not_ge hh
  intro x hx
  by_contra! h
  obtain ⟨t,⟨ht,_⟩,hxt⟩ := (hq.and (eventually_gt_atTop x)).exists
  have he : G =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds hxt] with y hy
    have hxy : x ≤ y := le_of_lt hy
    exact le_antisymm (hn y (hx.trans hxy)) (h.trans (hm hx (hx.trans hxy) hxy))
  have hz := (hd t (hx.trans hxt.le)).unique
    ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he)
  exact (by positivity : 0 < F t^2 + ν^2*Q t^2).ne hz.symm

namespace Modes

variable (m : Modes l R) {J : ℝ → ℝ}

private theorem eventually_small (i : ℕ) :
    ∀ᶠ t in atTop, 0 < m.ZQ i t ∧ m.ZQ i t ≤ 1 := by
  let n : ℝ := power (l i)
  have hn : 0 < n/2 := by unfold n power; positivity
  have ht := (m.exterior i).leadingQ
  have he : Tendsto (fun t => exp (-(n/2*t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hn)
  have hQ : Tendsto (m.ZQ i) atTop (𝓝 0) := by
    have h := he.mul ht
    change Tendsto (fun x => exp (-(n/2*x))*(exp (n/2*x)*m.ZQ i x)) atTop (𝓝 (0*1)) at h
    simpa only [← mul_assoc, ← exp_add,neg_add_cancel,exp_zero,one_mul,zero_mul] using h
  filter_upwards [hQ.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually (lt_mem_nhds zero_lt_one)] with t h₁ h₂
  exact ⟨pos_of_mul_pos_right h₂ (exp_pos _).le,le_of_lt h₁⟩

/-- Strict positivity and negative tidal slope of the decaying mode on
the entire exterior. Only the differential equation for the shift is used. -/
theorem decaying_signs (L : Degrees l)
    (hJ : ∀ x, 0 ≤ x → HasDerivAt J (J x^2 - 9/4 - m.W x) x)
    (i : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 < m.ZQ i x ∧ m.dQ i x / m.ZQ i x + J x < 0 := by
  let F := fun t => m.dQ i t + J t * m.ZQ i t
  have hν := nu_pos (L.valid i)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun y => m.ZQ i y * F y)
      (F t^2 + nu (l i)^2*m.ZQ i t^2) t := by
    obtain ⟨hQ,hdQ⟩ := (m.exterior i).decaying t ht
    refine (hQ.fun_mul (hdQ.fun_add ((hJ t ht).fun_mul hQ))).congr_deriv ?_
    unfold F
    linear_combination m.ZQ i t ^ 2 / 4 * dispersion (L.valid i)
  have hg := flux_negative hν (m.eventually_small i) hd
  have hp : 0 < m.ZQ i x := by
    by_contra! h
    obtain ⟨t,⟨ht,_⟩,hxt⟩ := ((m.eventually_small i).and (eventually_ge_atTop x)).exists
    have hc : ContinuousOn (m.ZQ i) (Icc x t) := fun y hy =>
      ((m.exterior i).decaying y (hx.trans hy.1)).1.continuousAt.continuousWithinAt
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc hxt hc (show (0:ℝ) ∈ Icc _ _ from ⟨h,ht.le⟩)
    have h₀ := hg y (hx.trans hy.1)
    rw [he,zero_mul] at h₀
    exact lt_irrefl _ h₀
  refine ⟨hp,?_⟩
  have hf := neg_of_mul_neg_right (hg x hx) hp.le
  unfold F at hf
  simpa only [add_div,mul_div_cancel_right₀ _ hp.ne'] using div_neg_of_neg_of_pos hf hp

/-- Positive amplitude and nonnegative derivative at the surface from
the increasing horizon branch on an interior window. -/
theorem horizon_signs (i : ℕ) : 0 < m.ZP i 0 ∧ 0 ≤ m.dP i 0 := by
  have h := m.interior i
  have hm : MonotoneOn (m.dP i) (Icc (-m.a) 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (h.ode t ht).2.continuousAt.continuousWithinAt)
      (fun t ht => (h.ode t (interior_subset ht)).2.differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(h.ode t ht').2.deriv]
    exact mul_nonneg (add_nonneg (sq_nonneg _) (h.bound t ht').1) (h.positive _ ht').le
  have ha := neg_nonpos.mpr h.depth.le
  exact ⟨h.positive 0 (right_mem_Icc.mpr ha),
    h.initial.trans (hm (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha) ha)⟩

/-- Both signs used by the single-degree finite-radius bound, derived from
the normalized modes and the Schwarzschild shift. No large-degree threshold. -/
theorem signs_of_shift (L : Degrees l)
    (h₀ : J 0 = m.J) (hp : 0 ≤ J 0)
    (hJ : ∀ x, 0 ≤ x → HasDerivAt J (J x^2 - 9/4 - m.W x) x)
    (i : ℕ) : m.signs i := by
  obtain ⟨hq,hdec⟩ := m.decaying_signs L hJ i 0 le_rfl
  obtain ⟨hP,hP'⟩ := m.horizon_signs i
  have hd : m.decay i < 0 := by rw [decay,← h₀]; exact hdec
  have hh : 0 ≤ m.horizon i := by
    rw [horizon,← h₀]; exact add_nonneg (div_nonneg hP' hP.le) hp
  have hr : 0 < m.ratio i := mul_pos (pow_pos m.radius _) (div_pos hP hq)
  exact ⟨hd,mul_pos (half_pos hr) (sub_pos.mpr (hd.trans_le hh))⟩

end Modes
end TidalCamouflage
