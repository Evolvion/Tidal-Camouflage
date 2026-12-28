import TidalCamouflage.JumpLimit

/-!
# Resolution of the one-degree lower bound

The logarithmic distance from the lower radius to the true edge has
a universal leading term for each order of vanishing. Its next term
depends on the first density coefficient. The matching sphere drops out.
-/

noncomputable section
namespace TidalCamouflage

open MeasureTheory Set Real Filter Transfer
open scoped Topology

variable {l : ℕ → ℕ} {R S α C : ℝ} {D data σ : ℕ → ℝ}

/-- The two exponents differ by a quantity tending to zero. This is
stronger than the ratio limit needed for root recovery. -/
theorem Degrees.rate_error (L : Degrees l) :
    Tendsto (fun i => rate (l i) - (power (l i) : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => rate (l i) + (power (l i) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right (Nat.cast_nonneg _)) L.rate_tendsto
  apply ((tendsto_const_nhds (x := (-9:ℝ))).div_atTop ht).congr'
  filter_upwards with i
  have hr : 0 < rate (l i) := L.rate_pos i
  rw [div_eq_iff (by positivity : rate (l i) + (power (l i) : ℝ) ≠ 0)]
  unfold rate
  nlinarith [dispersion (L.valid i)]

private theorem unit_limit {f e : ℕ → ℝ} {c : ℝ}
    (ht : Tendsto e atTop (𝓝 0)) (he : ∀ᶠ i in atTop, |f i - c| ≤ e i) :
    Tendsto f atTop (𝓝 c) := by
  have h : Tendsto (fun i => f i - c) atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using he) ht
  simpa only [sub_add_cancel,zero_add] using h.add (tendsto_const_nhds (x := c))

/-- The finite vacuum width is asymptotic to R^n with coefficient one. -/
theorem Modes.width_limit (L : Degrees l) (m : Modes l R) :
    Tendsto (fun i => m.width i / R ^ power (l i)) atTop (𝓝 1) := by
  have ht : Tendsto (fun i => m.cost / nu (l i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop L.nu_tendsto
  have hp : Tendsto (fun i => m.ratio i / R ^ power (l i)) atTop (𝓝 1) :=
    unit_limit ht ((m.estimates L).mono (fun _ h => h.modes))
  have hh : Tendsto (fun i => m.horizon i / nu (l i)) atTop (𝓝 1) := by
    apply unit_limit ht
    filter_upwards [m.estimates L] with i hi
    have hn := nu_pos (L.valid i)
    rw [div_sub_one hn.ne',abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right hi.horizon hn.le
  have hq : Tendsto (fun i => m.decay i / nu (l i)) atTop (𝓝 (-1)) := by
    apply unit_limit ht
    filter_upwards [m.estimates L] with i hi
    have hn := nu_pos (L.valid i)
    rw [sub_neg_eq_add,div_add_one hn.ne',abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right hi.decaying hn.le
  have hl := (((hp.div_const 2).mul (hh.sub hq)).div hq.neg (by norm_num))
  norm_num only at hl
  apply hl.congr'
  filter_upwards with i
  have hn := nu_pos (L.valid i)
  unfold width vacuumWidth
  simp only [Pi.div_apply]
  rw [← sub_div,← neg_div,← mul_div_assoc,div_div_div_cancel_right₀ hn.ne']
  ring

/-- An exact algebraic identity. All logarithms are taken at positive
arguments once the clipped observation is strictly positive. -/
private theorem log_identity {r z w : ℝ} {n : ℕ} (hR : 0 < R) (hS : 0 < S)
    (hr : 0 < r) (hz : 0 < z) (hw : 0 < w) (α : ℝ) :
    r * log (S / (R * (z / w) ^ r⁻¹)) - α * log r =
      log (w / R ^ n) - log (r^α * (z / S ^ n)) + (r - n) * log (S / R) := by
  rw [log_div hS.ne' (by positivity),log_mul hR.ne' (by positivity),
    log_rpow (by positivity),log_div hz.ne' hw.ne',log_div hw.ne' (by positivity),
    log_mul (by positivity) (by positivity),log_rpow hr,log_div hz.ne' (by positivity),
    log_div hS.ne' hR.ne',log_pow,log_pow]
  field_simp
  ring

/-- Clipping a noisy observation at its error bar preserves the full
coefficient in absolute value when the relative error tends to zero. -/
theorem clipped_coefficient (L : Degrees l) (hS : 0 < S)
    (hC : C ≠ 0)
    (hD : Tendsto (fun i => (rate (l i)) ^ α * (2 * D i / S ^ power (l i)))
      atTop (𝓝 C))
    (herr : ∀ i, |data i - D i| ≤ σ i)
    (hσ : Tendsto (fun i => σ i / |D i|) atTop (𝓝 0)) :
    Tendsto (fun i => (rate (l i)) ^ α *
      (max 0 (|data i| - σ i) / S ^ power (l i))) atTop (𝓝 (|C|/2)) := by
  let A := fun i => (rate (l i)) ^ α * (|D i| / S ^ power (l i))
  have ha : Tendsto A atTop (𝓝 (|C|/2)) := by
    apply (hD.abs.div_const 2).congr'
    filter_upwards with i
    have hr : 0 < rate (l i) := L.rate_pos i
    unfold A
    rw [abs_mul,abs_of_pos (rpow_pos_of_pos hr _),abs_div,abs_of_pos (pow_pos hS _),
      abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    ring
  have hd : ∀ᶠ i in atTop, D i ≠ 0 := by
    filter_upwards [hD.abs.eventually (lt_mem_nhds (abs_pos.mpr hC))] with i hi
    intro he
    simp only [he,mul_zero,zero_div,abs_zero,lt_self_iff_false] at hi
  have hb : Tendsto (fun i => A i - 2 * (σ i / |D i|) * A i) atTop (𝓝 (|C|/2)) := by
    simpa only [mul_zero,zero_mul,sub_zero] using ha.sub ((hσ.const_mul 2).mul ha)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hb ha
  · filter_upwards [hd] with i hi
    have hz : |D i| - 2*σ i ≤ max 0 (|data i| - σ i) := by
      have h := (abs_sub_abs_le_abs_sub (D i) (data i)).trans
        ((abs_sub_comm _ _).trans_le (herr i))
      exact le_max_of_le_right (by linarith)
    have hr : 0 < rate (l i) := L.rate_pos i
    have hn := (abs_pos.mpr hi).ne'
    calc
      _ = (rate (l i)) ^ α * ((|D i| - 2*σ i) / S ^ power (l i)) := by
        unfold A
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hz
        (pow_pos hS _).le) (rpow_pos_of_pos hr _).le
  · filter_upwards with i
    have hz : max 0 (|data i| - σ i) ≤ |D i| :=
      max_le (abs_nonneg _) (by linarith [(abs_sub_abs_le_abs_sub (data i) (D i)).trans (herr i)])
    have hr : 0 < rate (l i) := L.rate_pos i
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hz
      (pow_pos hS _).le) (rpow_pos_of_pos hr _).le

/-- At fixed matching radius, the leading logarithmic deficit measures
the order of vanishing, and the next term measures the absolute amplitude. -/
theorem lower_resolution (L : Degrees l) (m : Modes l R) (hS : 0 < S)
    (hC : C ≠ 0)
    (hD : Tendsto (fun i => (rate (l i)) ^ α * (2 * D i / S ^ power (l i)))
      atTop (𝓝 C))
    (herr : ∀ i, |data i - D i| ≤ σ i)
    (hσ : Tendsto (fun i => σ i / |D i|) atTop (𝓝 0)) :
    (∀ᶠ i in atTop, 0 < m.lower i (data i) (σ i)) ∧
    Tendsto (fun i => rate (l i) * log (S / m.lower i (data i) (σ i)) -
      α * log (rate (l i))) atTop (𝓝 (-log (|C|/2))) := by
  have hc := clipped_coefficient L hS hC hD herr hσ
  have ha : 0 < |C|/2 := half_pos (abs_pos.mpr hC)
  have he : ∀ᶠ i in atTop, 0 < m.width i ∧ 0 < max 0 (|data i| - σ i) := by
    filter_upwards [(m.width_limit L).eventually (lt_mem_nhds zero_lt_one),
      hc.eventually (lt_mem_nhds ha)] with i hw hz
    have hr : 0 < rate (l i) := L.rate_pos i
    have hz' := pos_of_mul_pos_right hz (rpow_pos_of_pos hr α).le
    rw [lt_div_iff₀ (pow_pos m.radius _),zero_mul] at hw
    rw [lt_div_iff₀ (pow_pos hS _),zero_mul] at hz'
    exact ⟨hw,hz'⟩
  constructor
  · filter_upwards [he] with i hi
    exact mul_pos m.radius (rpow_pos_of_pos (div_pos hi.2 hi.1) _)
  have ht := (((m.width_limit L).log one_ne_zero).sub (hc.log ha.ne')).add
    (L.rate_error.mul_const (log (S/R)))
  simp only [log_one,zero_sub,zero_mul,add_zero] at ht
  apply ht.congr'
  filter_upwards [he] with i hi
  exact (log_identity (n := power (l i)) m.radius hS (L.rate_pos i) hi.2 hi.1 α).symm

end TidalCamouflage
