import TidalCamouflage.Resolution

/-!
# Reading the order of the edge

Translate the two-term logarithmic estimate to the relative radius
error at the observed degree ℓ. The limit isolates the order of
vanishing without knowing the amplitude of the density difference.
-/

noncomputable section
namespace TidalCamouflage

open Real Filter
open scoped Topology

variable {l : ℕ → ℕ} {S α B : ℝ} {w : ℕ → ℝ}

/-- The log-distance divided by its universal scale gives the exponent. -/
theorem logarithmic_order (L : Degrees l)
    (h : Tendsto (fun i => rate (l i) * log (S / w i) - α * log (rate (l i)))
      atTop (𝓝 B)) :
    Tendsto (fun i => rate (l i) * log (S / w i) / log (rate (l i)))
      atTop (𝓝 α) := by
  have ht := tendsto_log_atTop.comp L.rate_tendsto
  have hh := (h.div_atTop ht).add_const α
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply] at hi ⊢
  field_simp
  ring

/-- A positive logarithmic error tending to zero agrees to first order
with the fractional radius deficit. -/
private theorem fraction_limit (hS : 0 < S) (hw : ∀ᶠ i in atTop, 0 < w i)
    (ht : Tendsto (fun i => log (S / w i)) atTop (𝓝[>] 0)) :
    Tendsto (fun i => (1 - w i / S) / log (S / w i)) atTop (𝓝 1) := by
  have hd : HasDerivAt (fun x : ℝ => 1 - exp (-x)) 1 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).neg.exp).const_sub 1)
  apply (hd.tendsto_slope_zero_right.comp ht).congr'
  filter_upwards [hw] with i hi
  simp only [Function.comp_apply,zero_add,neg_zero,exp_zero,sub_self,sub_zero,
    smul_eq_mul,exp_neg,exp_log (div_pos hS hi),inv_div]
  rw [div_eq_inv_mul (1 - w i / S)]

private theorem relative_rate (L : Degrees l) (hS : 0 < S) (hα : 0 < α)
    (hw : ∀ᶠ i in atTop, 0 < w i)
    (h : Tendsto (fun i => rate (l i) * log (S / w i) - α * log (rate (l i)))
      atTop (𝓝 B)) :
    Tendsto (fun i => rate (l i) * (1 - w i / S) / log (rate (l i)))
      atTop (𝓝 α) := by
  have hr := logarithmic_order L h
  have hlog := tendsto_log_atTop.comp L.rate_tendsto
  have hl : ∀ᶠ i in atTop, 0 < log (S / w i) := by
    filter_upwards [hr.eventually (lt_mem_nhds hα),hlog.eventually (eventually_gt_atTop 0)]
      with i hi hp
    simp only [Function.comp_apply] at hp
    rw [lt_div_iff₀ hp,zero_mul] at hi
    exact pos_of_mul_pos_right hi (L.rate_pos i).le
  have hz : Tendsto (fun i => log (S / w i)) atTop (𝓝 0) := by
    have hu := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp L.rate_tendsto
    have hv := hr.mul hu
    rw [mul_zero] at hv
    apply hv.congr'
    filter_upwards [hlog.eventually (eventually_gt_atTop 0)] with i hi
    simp only [Function.comp_apply,id_eq] at hi ⊢
    have hp : 0 < rate (l i) := L.rate_pos i
    field_simp
  have hw' := fraction_limit hS hw (tendsto_nhdsWithin_iff.mpr ⟨hz,hl⟩)
  have he := hr.mul hw'
  rw [mul_one] at he
  apply he.congr'
  filter_upwards [hl] with i hi
  field_simp

/-- The order formula in the abstract. For a jump the limit is 1.
For a first-order taper it is 2. Use the two conclusions of
density_resolution with α = β+1 and the limit B given there. -/
theorem relative_order (L : Degrees l) (hS : 0 < S) (hα : 0 < α)
    (hw : ∀ᶠ i in atTop, 0 < w i)
    (h : Tendsto (fun i => rate (l i) * log (S / w i) - α * log (rate (l i)))
      atTop (𝓝 B)) :
    Tendsto (fun i => 2 * (l i : ℝ) * (1 - w i / S) / log (2 * (l i : ℝ)))
      atTop (𝓝 α) := by
  let k := fun i => 2 * (l i : ℝ)
  have he (i : ℕ) : k i = (power (l i) : ℝ) - 1 := by simp [k,power]
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [L.power_tendsto.eventually (eventually_ge_atTop (r+1))] with i hi
    rw [he]
    exact le_sub_iff_add_le.mpr hi
  have hd : Tendsto (fun i => rate (l i) - k i) atTop (𝓝 1) := by
    simpa only [he,sub_sub_eq_add_sub,zero_add,sub_add_eq_add_sub] using
      L.rate_error.add_const 1
  have hp : Tendsto (fun i => rate (l i) / k i) atTop (𝓝 1) := by
    have hu := (hd.div_atTop hk).add_const 1
    rw [zero_add] at hu
    apply hu.congr'
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with i hi
    rw [sub_div,div_self hi.ne',sub_add_cancel]
  have hq : Tendsto (fun i => log (rate (l i)) / log (k i)) atTop (𝓝 1) := by
    have hu := ((hp.log one_ne_zero).div_atTop (tendsto_log_atTop.comp hk)).add_const 1
    rw [zero_add] at hu
    apply hu.congr'
    filter_upwards [hk.eventually (eventually_gt_atTop 1)] with i hi
    have hr : 0 < rate (l i) := L.rate_pos i
    have hki : 0 < k i := zero_lt_one.trans hi
    simp only [Function.comp_apply]
    rw [log_div hr.ne' hki.ne',sub_div,div_self (log_pos hi).ne',sub_add_cancel]
  have ht := ((relative_rate L hS hα hw h).mul hq).div hp one_ne_zero
  rw [mul_one,div_one] at ht
  apply ht.congr'
  filter_upwards [hk.eventually (eventually_gt_atTop 0),
    L.rate_tendsto.eventually (eventually_gt_atTop 1)] with i hi hj
  simp only [Function.comp_apply,Pi.div_apply] at hj ⊢
  have hr := zero_lt_one.trans hj
  have hl := log_pos hj
  change _ = k i * (1 - w i / S) / log (k i)
  field_simp

open MeasureTheory

variable {a b R β A : ℝ} {data σ : ℕ → ℝ}

/-- The resolution law in Eq. (16) and the relative error in the abstract,
from the density in inward log distance and noisy Love observations.
A denotes the unweighted density coefficient. G and C match the paper. -/
theorem density_resolution (L : Degrees l) (m : Modes l R) (hb : 0 ≤ b) (ha : 0 < a)
    (s t : Model l R b a) (h₀ : s.outer.U 0 = t.outer.U 0)
    (he : ∀ᵐ r : ℝ, R * exp (-b) < r → s.density r = t.density r)
    (hβ : 0 ≤ β) (hn : A ≠ 0)
    (hA : Tendsto (fun x : ℝ => (s.inner.density x - t.inner.density x) / x^β)
      (𝓝[>] 0) (𝓝 A))
    (herr : ∀ i, |data i - (s.love m ha i - t.love m ha i)| ≤ σ i)
    (hσ : Tendsto (fun i => σ i / |s.love m ha i - t.love m ha i|) atTop (𝓝 0)) :
    let S := R * exp (-b)
    let G := (s.inner.U 0).1 * A
    let C := G * Gamma (β+1) / 2
    (∀ᶠ i in atTop, 0 < m.lower i (data i) (σ i)) ∧
    Tendsto (fun i => rate (l i) * log (S / m.lower i (data i) (σ i)) -
      (β+1) * log (rate (l i))) atTop (𝓝 (-log |C|)) ∧
    Tendsto (fun i => 2 * (l i : ℝ) * (1 - m.lower i (data i) (σ i) / S) /
      log (2 * (l i : ℝ))) atTop (𝓝 (1+β)) := by
  have hw := s.inner.weight_pos 0 (Set.left_mem_Icc.mpr ha.le)
  have hc := (mul_ne_zero (mul_ne_zero hw.ne' hn)
    (Gamma_pos_of_pos (by linarith : 0 < β+1)).ne')
  obtain ⟨hp,hl⟩ := lower_resolution (D := s.love m ha - t.love m ha) L m
    (mul_pos m.radius (exp_pos _)) hc (density_coefficient L m hb ha s t h₀ he hβ hA)
    herr hσ
  refine ⟨hp,?_,?_⟩
  · simpa only [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] using hl
  · rw [add_comm (1:ℝ) β]
    exact relative_order L (mul_pos m.radius (exp_pos _)) (by linarith : 0 < β+1) hp hl

end TidalCamouflage
