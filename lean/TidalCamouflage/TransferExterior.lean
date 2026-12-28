import TidalCamouflage.TransferContrast
import TidalCamouflage.TransferExteriorModes

/-!
# Section 2: the Schwarzschild exterior mode quotient

Combine the vacuum Wronskian and normalized decaying-mode bounds to supply the
`Exterior` inputs to `transmission`. The horizon logarithmic slope bound is the
one independent estimate required on the inside of the matching sphere.
-/

noncomputable section
namespace TidalCamouflage.Transfer

open Real

/-- The factor ρ/M, in terms of normalized isotropic radius s/M. -/
def vacuumRadius (R : ℝ) : ℝ := R - 1 / (4 * R)

/-- For x=log(s/s_R) and R=s_R/M the vacuum potential is 15 M²/(4ρ²). -/
def potential (R x : ℝ) : ℝ := 15 / (4 * vacuumRadius (R * exp x)^2)

theorem potential_envelope {R : ℝ} (hR : 1 / 2 < R) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ potential R x ∧ potential R x ≤ potential R 0 * exp (-(2 * x)) := by
  have hr : 0 < R := by linarith
  have hs : 0 < vacuumRadius R := by
    unfold vacuumRadius
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith
  have he := one_le_exp hx
  have hv : vacuumRadius R * exp x ≤ vacuumRadius (R * exp x) := by
    unfold vacuumRadius
    rw [sub_mul, show 4 * (R * exp x) = 4 * R * exp x by ring]
    apply sub_le_sub_left
    field_simp
    nlinarith
  have hg := mul_pos hs (exp_pos x)
  have ht := hg.trans_le hv
  unfold potential
  rw [exp_zero, mul_one, exp_neg, show 2 * x = x + x by ring, exp_add,
    ← div_eq_mul_inv, div_div]
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ hg.le hv 2]

variable {ν R C J e H : ℝ} {n : ℕ} {V P P' Q Q' : ℝ → ℝ}

/-- The shift J takes the Schrödinger log slope to the tidal log slope.
It equals K(R)/2 for X = Z/√q. -/
def exteriorBudget (C J e : ℝ) : ℝ := 9 + C + |J| + e

private theorem quotient_bound {a z p N D : ℝ} (hν : 0 < ν)
    (hD : 0 ≤ D) (hl : 2 * D ≤ ν) (ha : ν ≤ a) (hz : |z - 1| ≤ D / ν)
    (hg : |N - a| ≤ 3 * D) (hw : a * p * z = N) :
    |p / z - 1| ≤ 24 * D / ν := by
  have hu : D / ν ≤ 1 / 2 := by rw [div_le_iff₀ hν]; linarith
  have hz' : 1 / 2 ≤ z := by linarith [(abs_le.mp hz).1]
  have hp : 0 < z := by linarith
  have hq : 1 / 4 ≤ z^2 := by nlinarith
  have he : |1 - z^2| ≤ 3 * D / ν := by
    have hs : |z + 1| ≤ 3 := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hz).2]
    rw [abs_sub_comm, show z^2 - 1 = (z - 1) * (z + 1) by ring, abs_mul]
    exact (mul_le_mul hz hs (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have hap := hν.trans_le ha
  have h₁ : |(N - a) / (a * z^2)| ≤ 12 * D / ν := by
    rw [abs_div, abs_of_pos (by positivity : 0 < a * z ^ 2)]
    have hb : ν / 4 ≤ a * z ^ 2 := by nlinarith [mul_le_mul ha hq (by norm_num) hap.le]
    exact (div_le_div₀ (by positivity) hg (by positivity) hb).trans (le_of_eq (by ring))
  have h₂ : |(1 - z^2) / z^2| ≤ 12 * D / ν := by
    rw [abs_div, abs_of_pos (by positivity : 0 < z ^ 2)]
    exact (div_le_div₀ (by positivity) he (by norm_num) hq).trans (le_of_eq (by ring))
  rw [show p / z - 1 = (N - a) / (a * z^2) + (1 - z^2) / z^2 by
    rw [← hw]; field_simp; ring]
  exact ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans (le_of_eq (by ring))

/-- The derived exterior estimates in mass normalization. P and Q here are the
rescaled Schrödinger modes of `Vacuum`, so their quotient at zero has to be
multiplied by `R^n` to restore the normalization at infinity. -/
theorem Vacuum.exterior (h : Vacuum V P P' Q Q' n C) (hR : 0 < R) (hν : 0 < ν)
    (hn : (n : ℝ)^2 = 4 * ν^2 + 9) (hC : 0 ≤ C)
    (hP : P' 0 = (H - J) * P 0) (hH : |H - ν| ≤ e)
    (hl : 2 * exteriorBudget C J e ≤ ν) :
    Exterior ν n R (R ^ n * (P 0 / Q 0)) H (Q' 0 / Q 0 + J) (24 * exteriorBudget C J e) := by
  let D := exteriorBudget C J e
  have he := (abs_nonneg _).trans hH
  have hd : 9 + C + |J| + e = D := rfl
  change 2 * D ≤ ν at hl
  have hj := abs_nonneg J
  have hD : 9 ≤ D := by linarith
  have hDC : C ≤ D := by linarith
  have hN : 2 * ν ≤ n := by
    by_contra! h'
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hn' : 0 < (n : ℝ) := by linarith
  have hgap : (n : ℝ) - 2 * ν ≤ 9 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hN) (show 0 ≤ (n : ℝ) + 2 * ν - 1 by linarith)]
  have hc : C ≤ n := by linarith
  obtain ⟨h₁,h₂⟩ := h.endpoint hn' hC hc
  have hq : |Q 0 - 1| ≤ D / ν := h₂.trans
    (div_le_div₀ (by linarith) hDC hν (by linarith))
  have hp : 1 / 2 ≤ Q 0 := by
    have hs : D / ν ≤ 1 / 2 := by rw [div_le_iff₀ hν]; linarith
    linarith [(abs_le.mp hq).1]
  have hpos : 0 < Q 0 := by linarith
  let S := Q' 0 / Q 0 + J
  have hs : |S + ν| ≤ D := by
    have hv : |Q' 0 / Q 0 + n / 2| ≤ 2 := by
      rw [show Q' 0 / Q 0 + n / 2 = (Q' 0 + n / 2 * Q 0) / Q 0 by field_simp,
        abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      exact h₁.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith)
    unfold S
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hv).1, (abs_le.mp hv).2, le_abs_self J, neg_le_abs J]
  have hh : |H - ν| ≤ D := hH.trans (by linarith)
  have ha : ν ≤ H - S := by linarith [(abs_le.mp hs).2, (abs_le.mp hh).1]
  have hg : |(n : ℝ) - (H - S)| ≤ 3 * D := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2,
      (abs_le.mp hh).1, (abs_le.mp hh).2]
  have hw : (H - S) * P 0 * Q 0 = n := by
    have hw' := h.wronskian hn' hC hc
    rw [hP] at hw'
    rw [← hw']
    unfold S
    field_simp
    ring
  refine ⟨hR, ?_, hh.trans (by change D ≤ 24 * D; linarith),
    hs.trans (by change D ≤ 24 * D; linarith)⟩
  rw [mul_div_cancel_left₀ _ (pow_ne_zero n hR.ne')]
  exact quotient_bound hν (by linarith) hl ha hq hg hw

end TidalCamouflage.Transfer
