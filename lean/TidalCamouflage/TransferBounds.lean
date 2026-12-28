import TidalCamouflage.TransferODE

/-!
# Quantitative transmission

Use absolute continuity twice, first on the damped mode with an integrating factor,
then on the growing mode. The bounds involve only the length, drift bound and initial
reflection bound, and are uniform in the locations of density jumps.
-/

noncomputable section
namespace TidalCamouflage.Transfer

open Set Filter MeasureTheory

variable {K F G X V : ℝ → ℝ} {ν b k d c M x : ℝ}

private theorem compare {f g : ℝ → ℝ} (hx : 0 ≤ x)
    (hf : AbsolutelyContinuousOnInterval f 0 x) (hg : AbsolutelyContinuousOnInterval g 0 x)
    (hd : ∀ᵐ t, t ∈ uIcc 0 x → |deriv f t| ≤ deriv g t) :
    |f x - f 0| ≤ g x - g 0 := by
  rw [← hf.integral_deriv_eq_sub, ← hg.integral_deriv_eq_sub]
  apply (intervalIntegral.abs_integral_le_integral_abs hx).trans
  apply intervalIntegral.integral_mono_ae_restrict hx
    hf.intervalIntegrable_deriv.abs hg.intervalIntegrable_deriv
  rw [uIcc_of_le hx] at hd
  exact (ae_restrict_iff' measurableSet_Icc).mpr hd

private theorem initial_subset (hx : x ∈ Icc 0 b) : uIcc 0 x ⊆ uIcc 0 b := by
  rw [uIcc_of_le hx.1, uIcc_of_le (hx.1.trans hx.2)]
  exact Icc_subset_Icc_right hx.2

private theorem Modes.damped (L : Layer K b k) (hν : 0 < ν)
    (h : Modes K ν b c F G) (hc : |2 * c - 1| ≤ d)
    (hs : ∀ t ∈ uIcc 0 b, |F t| ≤ M) (hx : x ∈ Icc 0 b) :
    2 * ν * |G x| ≤ 2 * ν * d * Real.exp (-(2 * ν * x)) + k * M := by
  let E := fun t => Real.exp (2 * ν * (t - x))
  have hE : AbsolutelyContinuousOnInterval E 0 x := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    unfold E
    fun_prop
  have hm : 0 ≤ M := (abs_nonneg _).trans (hs 0 left_mem_uIcc)
  have hk := L.nonneg
  have he : |2 * ν * (E x * G x) - 2 * ν * (E 0 * G 0)| ≤
      k * M * E x - k * M * E 0 := by
    apply compare hx.1 ((hE.fun_mul (h.acG.mono (initial_subset hx))).const_mul (2 * ν))
      (hE.const_mul (k * M))
    filter_upwards [L.bound, h.ode] with t p q
    intro ht
    have hu := initial_subset hx ht
    have dE : HasDerivAt E (E t * (2 * ν)) t := by
      refine (((hasDerivAt_id' t).sub_const x).const_mul (2 * ν)).exp.congr_deriv ?_
      simp only [E, mul_one]
    have df := ((dE.fun_mul (q hu).2).const_mul (2 * ν)).congr_deriv
      (show _ = -(E t * (2 * ν) * (K t / 2 * F t)) by ring)
    rw [df.deriv, (dE.const_mul (k * M)).deriv]
    have hp : 0 ≤ E t * (2 * ν) := mul_nonneg (Real.exp_pos _).le (by positivity)
    rw [abs_neg, abs_mul, abs_of_nonneg hp, abs_mul, mul_comm (k * M)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [p hu])
      (hs t hu) (abs_nonneg _) hk) hp
  have ep : 0 < E 0 := Real.exp_pos _
  rw [show E x = 1 by simp [E], one_mul, mul_one, h.startG] at he
  have ht := abs_sub_le (2 * ν * G x) (2 * ν * (E 0 * (2 * c - 1))) 0
  rw [sub_zero, sub_zero, abs_mul (2 * ν), abs_of_pos (by positivity : 0 < 2 * ν),
    abs_mul (2 * ν), abs_of_pos (by positivity : 0 < 2 * ν), abs_mul (E 0),
    abs_of_pos ep] at ht
  rw [show -(2 * ν * x) = 2 * ν * (0 - x) by ring]
  change _ ≤ 2 * ν * d * E 0 + _
  linarith [mul_nonneg (mul_nonneg hk hm) ep.le,
    mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * ν * E 0)]

private theorem Modes.growing (L : Layer K b k) (hν : 0 < ν)
    (h : Modes K ν b c F G) (hc : |2 * c - 1| ≤ d)
    (hs : ∀ t ∈ uIcc 0 b, |F t| ≤ M) (hx : x ∈ Icc 0 b) :
    2 * ν * |F x - 1| ≤ k * d + b * k ^ 2 * M := by
  let P := fun t => -(k * d) * Real.exp (-(2 * ν * t)) + k ^ 2 * M * t
  have hP : AbsolutelyContinuousOnInterval P 0 x := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    unfold P
    fun_prop
  have hm : 0 ≤ M := (abs_nonneg _).trans (hs 0 left_mem_uIcc)
  have hk := L.nonneg
  have hd := (abs_nonneg _).trans hc
  have he : |2 * ν * F x - 2 * ν * F 0| ≤ P x - P 0 := by
    apply compare hx.1 ((h.acF.mono (initial_subset hx)).const_mul (2 * ν)) hP
    filter_upwards [L.bound, h.ode] with t p q
    intro ht
    have hu := initial_subset hx ht
    have dP : HasDerivAt P (k * (2 * ν * d * Real.exp (-(2 * ν * t)) + k * M)) t := by
      refine (((((hasDerivAt_id' t).const_mul (2 * ν)).neg.exp).const_mul
        (-(k * d))).fun_add ((hasDerivAt_id' t).const_mul (k ^ 2 * M))).congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
    rw [((q hu).1.const_mul (2 * ν)).deriv, dP.deriv, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * ν), abs_mul, abs_neg, mul_left_comm]
    have ht' : t ∈ Icc 0 b := by rwa [← uIcc_of_le L.depth.le]
    exact mul_le_mul
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [p hu])
      (h.damped L hν hc hs ht') (by positivity) hk
  rw [h.startF, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * ν)] at he
  refine he.trans ?_
  simp only [P, mul_zero, neg_zero, Real.exp_zero, mul_one, add_zero]
  linarith [mul_le_mul_of_nonneg_left hx.2 (by positivity : 0 ≤ k ^ 2 * M),
    mul_nonneg (mul_nonneg hk hd) (Real.exp_pos (-(2 * ν * x))).le]

/-- At sufficiently high order the full growing amplitude is at most three,
irrespective of the sign of the initial decaying amplitude. -/
theorem Modes.bound (L : Layer K b k) (hν : 0 < ν) (h : Modes K ν b c F G)
    (hc : |2 * c - 1| ≤ d) (h₁ : k * d ≤ ν) (h₂ : b * k ^ 2 ≤ ν) :
    ∀ x ∈ uIcc 0 b, |F x| ≤ 3 := by
  obtain ⟨t, ht, hm⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc
    h.acF.continuousOn.abs
  have hs : ∀ x ∈ uIcc 0 b, |F x| ≤ |F t| := fun _ hx => hm hx
  have ht' : t ∈ Icc 0 b := by rwa [← uIcc_of_le L.depth.le]
  have hg := h.growing L hν hc hs ht'
  have hu := abs_sub_le (F t) 1 0
  rw [sub_zero, sub_zero, abs_one] at hu
  intro x hx
  refine (hs x hx).trans ?_
  apply le_of_mul_le_mul_left _ hν
  linarith [mul_le_mul_of_nonneg_left hu hν.le,
    mul_le_mul_of_nonneg_right h₂ (abs_nonneg (F t))]

/-- Error constant for the scaled transfer entries. -/
def error (b k d : ℝ) : ℝ := k * d + 3 * b * k ^ 2 + d / b + 3 * k

theorem error_nonneg (hb : 0 < b) (hk : 0 ≤ k) (hd : 0 ≤ d) : 0 ≤ error b k d := by
  unfold error
  positivity

theorem Modes.endpoint (L : Layer K b k) (hν : 0 < ν) (h : Modes K ν b c F G)
    (hc : |2 * c - 1| ≤ d) (hl : error b k d ≤ ν) :
    2 * ν * (|F b - 1| + |G b|) ≤ error b k d := by
  have hb := L.depth
  have hk := L.nonneg
  have hd := (abs_nonneg _).trans hc
  have hb' : 0 ≤ b * k ^ 2 := by positivity
  have hd' : 0 ≤ d / b := by positivity
  have h₁ : k * d ≤ ν := by unfold error at hl; linarith
  have h₂ : b * k ^ 2 ≤ ν := by unfold error at hl; linarith [mul_nonneg hk hd]
  have hs := h.bound L hν hc h₁ h₂
  have hg := h.growing L hν hc hs (right_mem_Icc.mpr hb.le)
  have he := h.damped L hν hc hs (right_mem_Icc.mpr hb.le)
  have he' : 2 * ν * d * Real.exp (-(2 * ν * b)) ≤ d / b := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hb]
    have := Real.add_one_le_exp (2 * ν * b)
    linarith [mul_le_mul_of_nonneg_left this hd]
  unfold error
  linarith


/-- Normalize either component by the common leading term
`exp(ν b) √Δ / 2` in the transfer matrix. -/
def scaled (K : ℝ → ℝ) (ν b : ℝ) (X : ℝ → ℝ) : ℝ := 2 * weight K ν b * X b

/-- Uniform two-component estimate. In particular `d = 1` suffices for both
fundamental columns and for every nonnegative incoming logarithmic slope. -/
theorem Solution.endpoints (L : Layer K b k) (hν : 0 < ν)
    (h : Solution K ν b c X V) (hc : |2 * c - 1| ≤ d) (hl : error b k d ≤ ν) :
    |scaled K ν b X - 1| ≤ error b k d / (2 * ν) ∧
    |scaled K ν b V - 1| ≤ error b k d / (2 * ν) := by
  let F := weight K ν b * (X b + V b)
  let G := weight K ν b * (X b - V b)
  have he : |F - 1| + |G| ≤ error b k d / (2 * ν) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (h.modes L.integrable).endpoint L hν hc hl
  constructor
  · rw [show scaled K ν b X - 1 = F - 1 + G by unfold scaled F G; ring]
    exact (abs_add_le _ _).trans he
  · rw [show scaled K ν b V - 1 = F - 1 - G by unfold scaled F G; ring]
    exact (abs_sub _ _).trans he

/-- The measured logarithmic slope has uniformly bounded absolute error. -/
theorem Solution.slope (L : Layer K b k) (hν : 0 < ν)
    (h : Solution K ν b c X V) (hc : |2 * c - 1| ≤ d) (hl : error b k d ≤ ν) :
    0 < X b ∧ |ν * V b / X b - ν| ≤ 2 * error b k d := by
  obtain ⟨hu, hv⟩ := h.endpoints L hν hc hl
  have hw := weight_pos K ν b
  have hp : (1 : ℝ) / 2 ≤ scaled K ν b X := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * ν)).mpr
      (show error b k d ≤ 1 / 2 * (2 * ν) by linarith)
    linarith [(abs_le.mp (hu.trans this)).1]
  have hU : 0 < scaled K ν b X := by linarith
  have hx : 0 < X b := pos_of_mul_pos_right hU (by positivity : 0 ≤ 2 * weight K ν b)
  refine ⟨hx, ?_⟩
  have he : ν * V b / X b - ν =
      ν * (scaled K ν b V - scaled K ν b X) / scaled K ν b X := by
    unfold scaled
    field_simp
  rw [he, abs_div, abs_of_pos hU, abs_mul, abs_of_pos hν, div_le_iff₀ hU]
  have ht := abs_sub_le (scaled K ν b V) 1 (scaled K ν b X)
  rw [abs_sub_comm 1] at ht
  have he' := error_nonneg L.depth L.nonneg ((abs_nonneg _).trans hc)
  rw [le_div_iff₀ (by positivity)] at hu hv
  linarith [mul_le_mul_of_nonneg_left ht hν.le, mul_le_mul_of_nonneg_left hp he']

theorem reflection_of_nonnegative {y : ℝ} (hν : 0 < ν) (hy : 0 ≤ y) :
    |2 * (ν / (ν + y)) - 1| ≤ 1 := by
  have hp := add_pos_of_pos_of_nonneg hν hy
  rw [abs_le]
  have hu : ν / (ν + y) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  constructor <;> linarith [div_nonneg hν.le hp.le]

end TidalCamouflage.Transfer
