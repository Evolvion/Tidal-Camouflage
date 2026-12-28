import TidalCamouflage.Core

/-!
The critical displacement has log rate exactly −b in units of 2ν.
This checks both directions of the exponential proximity in Section 3.
-/

noncomputable section
namespace TidalCamouflage.Surface

open Real Filter Transfer Cancellation
open scoped Topology

variable {l : ℕ → ℕ} {R b k : ℝ} {K : ℝ → ℝ} {c : ℕ → ℝ}
    {m : Modes l R} {A : Layer K b k} (S : Surface m A)
    {X₁ X₂ V₁ V₂ : ℕ → ℝ → ℝ}

/-- The two divisions in the measured response are legitimate for every
sufficiently high degree, including a clamped boundary. -/
theorem admissible (L : Degrees l) (m : Modes l R) (A : Layer K b k)
    (hc : BoundedReflection c) :
    ∀ᶠ i in atTop, 0 < (A.output (nu (l i)) (c i)).1 ∧
      m.decay i < outward l A c i := by
  obtain ⟨d,h⟩ := hc
  filter_upwards [h,m.estimates L,L.nu_tendsto.eventually
    (eventually_ge_atTop (error b k d)),L.nu_tendsto.eventually
    (eventually_gt_atTop (m.cost + 2 * error b k d))] with i hi he hn hl
  obtain ⟨hp,hq⟩ := A.slope (nu_pos (L.valid i)) hi hn
  refine ⟨hp,?_⟩
  unfold outward
  linarith [(abs_le.mp hq).1,(abs_le.mp he.decaying).2,nu_pos (L.valid i)]

include S in
theorem gap_bounds (L : Degrees l)
    (hc : ∀ᶠ i in atTop, Solution K (nu (l i)) b 0 (X₂ i) (V₂ i)) :
    ∀ᶠ i in atTop, 0 < gap l b m.horizon X₂ V₂ i ∧
      gap l b m.horizon X₂ V₂ i ≤ m.cost + 2*error b k 1 := by
  filter_upwards [hc,m.estimates L,S.gap_dominates L hc 1 one_pos 1 one_pos,
    L.nu_tendsto.eventually (eventually_ge_atTop (error b k 1))] with i h he hg hn
  have hd := (h.slope A (nu_pos (L.valid i)) (by norm_num : |2*(0:ℝ)-1| ≤ 1) hn).2
  refine ⟨lt_of_lt_of_le (by positivity) hg,?_⟩
  unfold gap
  linarith [(abs_le.mp hd).1,(abs_le.mp he.horizon).2]

include S in
theorem gap_log (L : Degrees l)
    (hc : ∀ᶠ i in atTop, Solution K (nu (l i)) b 0 (X₂ i) (V₂ i)) :
    Tendsto (fun i => log (gap l b m.horizon X₂ V₂ i) / rate (l i)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [S.gap_dominates L hc (-x/2) (by linarith) 1 one_pos,
      S.gap_bounds L hc] with i hi hg
    have hr : 0 < rate (l i) := L.rate_pos i
    rw [lt_div_iff₀ hr,lt_log_iff_exp_lt hg.1]
    rw [one_mul] at hi
    exact lt_of_lt_of_le (exp_lt_exp.mpr (by nlinarith)) hi
  · intro x hx
    have ht : Tendsto (fun i => log (m.cost+2*error b k 1) / rate (l i)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop L.rate_tendsto
    filter_upwards [S.gap_bounds L hc,ht.eventually (gt_mem_nhds hx)] with i hi hu
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (log_le_log hi.1 hi.2) (L.rate_pos i).le) hu

include S in
theorem pole_rate (L : Degrees l)
    (hf : ∀ᶠ i in atTop, Solution K (nu (l i)) b 1 (X₁ i) (V₁ i))
    (hc : ∀ᶠ i in atTop, Solution K (nu (l i)) b 0 (X₂ i) (V₂ i)) :
    let y := target l b m.horizon X₁ V₁ X₂ V₂
    Tendsto (fun i => log (pole l b X₁ X₂ i - y i)/rate (l i)) atTop (𝓝 (-b)) := by
  intro y
  have lower : ∀ᶠ i in atTop, exp (-b * rate (l i)) ≤ pole l b X₁ X₂ i - y i := by
    filter_upwards [hf,hc,S.gap_bounds L hc,
      L.nu_tendsto.eventually (eventually_ge_atTop (error b k 1)),
      L.nu_tendsto.eventually (eventually_ge_atTop (6*error b k 1)),
      L.nu_tendsto.eventually (eventually_ge_atTop (m.cost+2*error b k 1)),
      L.nu_tendsto.eventually (eventually_ge_atTop 1)] with i hi hj hg hn hu hv hw
    obtain ⟨_,_,f,_,he,hf'⟩ := tuned_estimate A (nu_pos (L.valid i)) hi hj hn
    have hh : 1/2 ≤ f := by
      have hp := (div_le_iff₀ (nu_pos (L.valid i))).mpr
        (show 3*error b k 1 ≤ (1/2)*nu (l i) by linarith)
      linarith [(abs_le.mp he).1]
    have hgap := hg.1
    have hf'' : gap l b m.horizon X₂ V₂ i ≤ 4 * nu (l i)^2 * f := by
      have h₁ := hg.2.trans hv
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (nu (l i)))]
    unfold y target pole
    rw [hf',sub_sub_cancel,div_mul_eq_mul_div,le_div_iff₀ hgap,
      show -b * rate (l i) = -(2*nu (l i)*b) by unfold rate; ring]
    convert mul_le_mul_of_nonneg_left hf'' (exp_pos (-(2*nu (l i)*b))).le using 1
    ring
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [lower] with i hi
    have hr : 0 < rate (l i) := L.rate_pos i
    rw [lt_div_iff₀ hr,lt_log_iff_exp_lt (lt_of_lt_of_le (exp_pos _) hi)]
    exact lt_of_lt_of_le (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hx hr)) hi
  · intro x hx
    obtain ⟨d,hd,hd'⟩ := exists_between (show -x < b by linarith)
    filter_upwards [displacement L A hf hc (S.gap_dominates L hc) d hd'] with i hi
    have hr : 0 < rate (l i) := L.rate_pos i
    rw [div_lt_iff₀ hr,log_lt_iff_lt_exp hi.1]
    exact lt_of_le_of_lt hi.2 (exp_lt_exp.mpr
      (mul_lt_mul_of_pos_right (by linarith) hr))

end TidalCamouflage.Surface
