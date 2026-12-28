import TidalCamouflage.Resolution

/-!
A conditional refinement of the one-degree bound. The common layer
enters the response ratio only through a positive scalar. Optimizing
over this scalar gives the hyperbolic tangent of a log slope ratio.
-/

noncomputable section
namespace TidalCamouflage

open Real Filter Set MeasureTheory
open scoped Topology

variable {x y ρ b k ν P H Q : ℝ} {K : ℝ → ℝ}

/-- The extra factor needs the two interior slopes at the proposed cut. -/
def slopeFactor (x y : ℝ) : ℝ := tanh (|log (y/x)|/4)

private theorem tanh_ratio (z : ℝ) :
    tanh z = (exp (2*z) - 1) / (exp (2*z) + 1) := by
  rw [Real.tanh_eq, two_mul, exp_add, exp_neg]
  have h := exp_pos z
  field_simp

private theorem tanh_bounds {z : ℝ} (hz : 0 ≤ z) : tanh z ∈ Icc 0 z := by
  rw [tanh_ratio]
  have h : 0 ≤ exp (2*z)-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have hl := Real.le_log_one_add_of_nonneg h
  rw [show 1+(exp (2*z)-1) = exp (2*z) by ring, log_exp,
    show exp (2*z)-1+2 = exp (2*z)+1 by ring,mul_div_assoc] at hl
  exact ⟨div_nonneg h (by positivity),by linarith⟩

theorem slopeFactor_bounds (x y : ℝ) :
    slopeFactor x y ∈ Icc 0 (|log (y/x)|/4) := tanh_bounds (by positivity)

theorem slopeFactor_eq (hx : 0 < x) (hy : 0 < y) :
    slopeFactor x y = |y-x| / (√x + √y)^2 := by
  have ha (z : ℝ) : tanh |z| = |tanh z| := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h,abs_of_nonneg (tanh_bounds h).1]
    rw [abs_of_nonpos h,← abs_neg (tanh z),← tanh_neg,abs_of_nonneg
      (tanh_bounds (neg_nonneg.mpr h)).1]
  unfold slopeFactor
  have he : |log (y/x)|/4 = |log (y/x)/4| := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  rw [he,ha,tanh_ratio,show 2*(log (y/x)/4) = log (y/x)/2 by ring,exp_half,
    exp_log (div_pos hy hx),Real.sqrt_div hy.le]
  have h : (√y/√x-1)/(√y/√x+1) = (y-x)/(√x+√y)^2 := by
    have hu := Real.sqrt_pos.mpr hx
    field_simp
    nlinarith [Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
  rw [h,abs_div,abs_of_nonneg (sq_nonneg (√x+√y))]

private theorem ratio_slack (ρ : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (ρ+x)*(ρ+y)-ρ*(√x+√y)^2 = (ρ-√x*√y)^2 := by
  linear_combination -(ρ+y) * Real.sq_sqrt hx.le - (ρ+(√x)^2) * Real.sq_sqrt hy.le

/-- AM–GM with the exact slack. -/
theorem slope_ratio_bound (hr : 0 < ρ) (hx : 0 < x) (hy : 0 < y) :
    ρ * |y-x| / ((ρ+x)*(ρ+y)) ≤ slopeFactor x y := by
  rw [slopeFactor_eq hx hy,div_le_div_iff₀ (by positivity) (by positivity),mul_comm ρ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← sub_nonneg,ratio_slack ρ hx hy]
  exact sq_nonneg _

/-- Sharpness is over positive scalar denominator ratios. -/
theorem slope_ratio_attained (hx : 0 < x) (hy : 0 < y) :
    let r := √x*√y
    r * |y-x| / ((r+x)*(r+y)) = slopeFactor x y := by
  intro r
  have hr : 0 < r := by unfold r; positivity
  have he := ratio_slack r hx hy
  rw [show r-√x*√y = 0 by exact sub_self _,zero_pow (by decide : 2 ≠ 0)] at he
  rw [slopeFactor_eq hx hy,div_eq_div_iff (by positivity) (by positivity),
    mul_comm r,mul_assoc,sub_eq_zero.mp he]

namespace Transfer

/-- Linear dependence of the matching denominator on the inner data. -/
theorem Layer.den_affine (A : Layer K b k) (ν Q c : ℝ) :
    A.den ν Q c = c * A.den ν Q 1 + (1-c) * A.den ν Q 0 := by
  obtain ⟨_,_,u⟩ := A.exists_solution ν 1
  obtain ⟨_,_,v⟩ := A.exists_solution ν 0
  unfold Layer.den
  rw [(u.combine v c).output_eq A, u.output_eq A, v.output_eq A]
  dsimp
  ring

private theorem coord {y : ℝ} (hn : 0 < ν) (hy : 0 < y) : ν/(ν+y) ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

/-- The normalization by the free-to-clamped interval cancels the determinant. -/
theorem Layer.slope_identity (A : Layer K b k) (hn : 0 < ν) (hq : Q < 0)
    (hx : 0 < x) (hy : 0 < y) (P H : ℝ) :
    let r := ν * A.den ν Q 1 / A.den ν Q 0
    A.datum ν P H Q (ν/(ν+x)) - A.datum ν P H Q (ν/(ν+y)) =
    (A.datum ν P H Q 1 - A.datum ν P H Q 0) * (r*(y-x)/((r+x)*(r+y))) := by
  intro r
  have h₁ := A.den_pos hn hq (right_mem_Icc.mpr zero_le_one)
  have h₀ := A.den_pos hn hq (left_mem_Icc.mpr zero_le_one)
  have hr : 0 < r := by unfold r; positivity
  have hd (z : ℝ) (hz : 0 < z) :
      A.den ν Q (ν/(ν+z)) = A.den ν Q 0 * (r+z)/(ν+z) := by
    rw [A.den_affine]
    unfold r
    field_simp
    ring
  rw [A.exact_contrast hn hq (coord hn hx) (coord hn hy),
    A.exact_contrast hn hq (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one),
    hd x hx,hd y hy]
  field_simp
  unfold r
  field_simp
  ring

private theorem factor_bound {D W U : ℝ} (hr : 0 < ρ) (hx : 0 < x) (hy : 0 < y)
    (hw : 0 ≤ W) (hu : W ≤ U) (h : D = W * (ρ*(y-x)/((ρ+x)*(ρ+y)))) :
    |D| ≤ U * slopeFactor x y := by
  rw [h,abs_mul,abs_of_nonneg hw,abs_div,abs_mul,abs_of_pos hr,
    abs_of_pos (show 0 < (ρ+x)*(ρ+y) by positivity)]
  exact (mul_le_mul_of_nonneg_left (slope_ratio_bound hr hx hy) hw).trans
    (mul_le_mul_of_nonneg_right hu (slopeFactor_bounds x y).1)

/-- No interior drift estimate enters the refined bound. -/
theorem Layer.slope_bound (A : Layer K b k) (hn : 0 < ν)
    (hq : Q < 0) (hw : 0 < P/2*(H-Q)) (hx : 0 < x) (hy : 0 < y) :
    |A.datum ν P H Q (ν/(ν+x)) - A.datum ν P H Q (ν/(ν+y))| ≤
      vacuumWidth P H Q * exp (-(2*ν*b)) * slopeFactor x y := by
  have hr := div_pos (mul_pos hn (A.den_pos hn hq (right_mem_Icc.mpr zero_le_one)))
    (A.den_pos hn hq (left_mem_Icc.mpr zero_le_one))
  have hp := sub_nonneg.mpr ((A.monotone hn hq hw).monotoneOn
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one)
  exact factor_bound hr hx hy hp (A.width hn hq hw) (A.slope_identity hn hq hx hy P H)

/-- At zero depth the exterior matching fraction itself gives the factor. -/
theorem surface_slope_bound (hq : Q < 0) (hw : 0 < P/2*(H-Q)) (hx : 0 < x) (hy : 0 < y) :
    |love P H Q x - love P H Q y| ≤ vacuumWidth P H Q * slopeFactor x y := by
  have hr := neg_pos.mpr hq
  apply factor_bound hr hx hy (div_pos hw hr).le le_rfl
  rw [love_difference P H (hq.trans hx).ne' (hq.trans hy).ne']
  rw [show -Q+x = x-Q by ring, show -Q+y = y-Q by ring]
  field_simp [hq.ne, (sub_pos.mpr (hq.trans hx)).ne', (sub_pos.mpr (hq.trans hy)).ne']

end Transfer

open Transfer

variable {l : ℕ → ℕ} {R a data σ A : ℝ} {i : ℕ} {s t : Star l R b a}

/-- Star-level refinement, including a cut at the matching sphere. -/
theorem slope_attenuation (L : Degrees l) (m : Modes l R) (hb : 0 ≤ b)
    (h₀ : s.outer.U 0 = t.outer.U 0)
    (he : ∀ᵐ r : ℝ, R * exp (-b) < r → s.density r = t.density r)
    (hs : m.signs i) (hx : 0 < s.slope i) (hy : 0 < t.slope i) :
    |s.love m i - t.love m i| ≤
      m.width i * exp (-rate (l i)*b) * slopeFactor (s.slope i) (t.slope i) := by
  have hc := Radius.common_profiles m.radius le_rfl he s.outer t.outer s.above t.above
  unfold Star.love Fluid.Profile.love
  by_cases hd : 0 < b
  · rw [dite_eq_left hd,dite_eq_left hd]
    let B := (s.outer.layer hd).choose_spec
    let C := (t.outer.layer hd).choose_spec
    let ν := nu (l i)
    have hcoord (f : ℕ → ℝ) : (1+reflect l f i)/2 = ν/(ν+f i) := by
      unfold reflect ν
      ring
    change |B.datum ν (m.ratio i) (m.horizon i) (m.decay i) ((1+reflect l s.slope i)/2) -
      C.datum ν (m.ratio i) (m.horizon i) (m.decay i) ((1+reflect l t.slope i)/2)| ≤ _
    rw [hcoord,hcoord,rate,neg_mul]
    unfold Layer.datum
    rw [Fluid.same_surface hd h₀ hc]
    exact B.slope_bound (nu_pos (L.valid i)) hs.1 hs.2 hx hy
  rw [dite_eq_right hd,dite_eq_right hd,
    show -rate (l i)*b = 0 by rw [le_antisymm (not_lt.mp hd) hb,mul_zero], exp_zero,mul_one]
  exact surface_slope_bound hs.1 hs.2 hx hy

/-- Conditional radius, using a supplied bound A/ν on the absolute log
slope ratio. If the bound is loose the original estimator may be better. -/
def Modes.priorLower (m : Modes l R) (i : ℕ) (data σ A : ℝ) :=
  m.lower i data σ * (2 * rate (l i) / A) ^ (rate (l i))⁻¹

theorem prior_radius (L : Degrees l) (m : Modes l R) (hb : 0 ≤ b)
    (h₀ : s.outer.U 0 = t.outer.U 0)
    (he : ∀ᵐ r : ℝ, R * exp (-b) < r → s.density r = t.density r)
    (hs : m.signs i) (hx : 0 < s.slope i) (hy : 0 < t.slope i)
    (hA : 0 < A) (ha : |log (t.slope i/s.slope i)| ≤ A / nu (l i))
    (herr : |data - (s.love m i - t.love m i)| ≤ σ) :
    m.priorLower i data σ A ≤ R*exp (-b) := by
  have hw := Modes.width_pos hs
  have hr : 0 < rate (l i) := L.rate_pos i
  have hf : slopeFactor (s.slope i) (t.slope i) ≤ A/(2 * rate (l i)) := by
    refine (slopeFactor_bounds _ _).2.trans ?_
    calc
      _ ≤ A / nu (l i) / 4 := by gcongr
      _ = _ := by rw [rate]; ring
  have hu := (slope_attenuation L m hb h₀ he hs hx hy).trans
    (mul_le_mul_of_nonneg_left hf (by positivity))
  have hz : max 0 (|data|-σ) ≤ m.width i * exp (-rate (l i)*b) * (A/(2*rate (l i))) :=
    max_le (by positivity) (by linarith [(abs_sub_abs_le_abs_sub _ _).trans herr])
  unfold Modes.priorLower Modes.lower
  rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ m.radius.le
  rw [Real.rpow_inv_le_iff_of_pos (by positivity) (exp_pos _).le hr,← exp_mul,
    show -b*rate (l i) = -rate (l i)*b by ring]
  field_simp at hz ⊢
  linarith

/-- For a jump the added power cancels the entire log-rate term of
Eq. (16). The prior is needed to certify a lower bound, but not for
this identity between the two estimators. -/
theorem prior_resolution (L : Degrees l) (m : Modes l R)
    {S G : ℝ} {D data σ : ℕ → ℝ} (hS : 0 < S) (hG : G ≠ 0) (hA : 0 < A)
    (hD : Tendsto (fun j => rate (l j) * (2 * D j / S ^ power (l j))) atTop (𝓝 G))
    (herr : ∀ j, |data j - D j| ≤ σ j)
    (hσ : Tendsto (fun j => σ j / |D j|) atTop (𝓝 0)) :
    Tendsto (fun j => rate (l j) * log (S / m.priorLower j (data j) (σ j) A))
      atTop (𝓝 (log (A / |G|))) := by
  obtain ⟨hp,hl⟩ := lower_resolution (α := 1) L m hS hG
    (by simpa only [Real.rpow_one] using hD) herr hσ
  have ht := hl.sub_const (log (2/A))
  have hg := (abs_pos.mpr hG).ne'
  rw [show -log (|G|/2) - log (2/A) = log (A/|G|) by
    rw [log_div hg two_ne_zero,log_div two_ne_zero hA.ne',log_div hA.ne' hg]
    ring] at ht
  apply ht.congr'
  filter_upwards [hp] with j hj
  have hr : 0 < rate (l j) := L.rate_pos j
  unfold Modes.priorLower
  rw [← div_div, log_div (div_pos hS hj).ne' (by positivity), log_rpow (by positivity),
    show 2*rate (l j)/A = rate (l j)*(2/A) by ring, log_mul hr.ne' (by positivity)]
  field_simp
  ring

end TidalCamouflage
