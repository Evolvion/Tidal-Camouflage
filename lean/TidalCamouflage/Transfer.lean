import TidalCamouflage.TransferCancellation
import TidalCamouflage.TransferExteriorHorizon

/-!
# Section 3: transmission through a fluid mantle

The theorem `transmission` starts with absolutely continuous solutions of the
tidal system on a fixed layer and the three exterior estimates of Section 2.
Its error is multiplicative at every sufficiently large physical degree.
-/

noncomputable section
namespace TidalCamouflage.Transfer

variable {K X₁ X₂ V₁ V₂ : ℝ → ℝ}
variable {ν b k d c₁ c₂ R P H Q e : ℝ} {n : ℕ}

/-- One constant for the degree threshold and the final relative error. -/
def budget (b k d e : ℝ) : ℝ := 9 * b + 2 * error b k d + e

/-- Multiplicative high-order transmission law. Here `n = 2ℓ+1`,
`ν² = (ℓ−1)(ℓ+2)`, `R = s_R/M`, and `R exp(-b) = s_b/M`.
The conclusion does not need a lower bound on the contrast of the two cores. -/
theorem transmission (L : Layer K b k) (hν : 0 < ν)
    (hn : (n : ℝ)^2 = 4 * ν^2 + 9) (he : Exterior ν n R P H Q e)
    (h₁ : Solution K ν b c₁ X₁ V₁) (h₂ : Solution K ν b c₂ X₂ V₂)
    (hc₁ : |2 * c₁ - 1| ≤ d) (hc₂ : |2 * c₂ - 1| ≤ d)
    (hl : 2 * budget b k d e ≤ ν) :
    ∃ f : ℝ, |f - 1| ≤ 254 * budget b k d e / ν ∧
      love P H Q (ν * V₁ b / X₁ b) - love P H Q (ν * V₂ b / X₂ b) =
        (R * Real.exp (-b)) ^ n * (c₁ - c₂) * f := by
  have hb := L.depth
  have hE := error_nonneg hb L.nonneg ((abs_nonneg _).trans hc₁)
  have he' := (abs_nonneg _).trans he.horizon
  have hd : 2 * error b k d ≤ budget b k d e := by unfold budget; linarith
  have hD : e ≤ budget b k d e := by unfold budget; linarith
  have hz : error b k d ≤ ν := by linarith
  have hg : Exterior ν n R P H Q (budget b k d e) :=
    ⟨he.radius, he.modes.trans (div_le_div_of_nonneg_right hD hν.le),
      he.horizon.trans hD, he.decaying.trans hD⟩
  have hw : error b k d / (2 * ν) ≤ budget b k d e / ν :=
    div_le_div₀ (he'.trans hD) (by linarith) hν (by linarith)
  obtain ⟨hx₁,hy₁⟩ := h₁.slope L hν hc₁ hz
  obtain ⟨hx₂,hy₂⟩ := h₂.slope L hν hc₂ hz
  exact contrast hν hb.le (by unfold budget; linarith) hl hn hg (hy₁.trans hd) (hy₂.trans hd)
    ((h₁.endpoints L hν hc₁ hz).1.trans hw) ((h₂.endpoints L hν hc₂ hz).1.trans hw)
    (slope_difference L.integrable h₁ h₂ hx₁.ne' hx₂.ne')

/-- Combined Sections 2–3. The exterior inputs are the normalized vacuum
Schrödinger equations, their value asymptotics at infinity and a positive
horizon branch on a fixed inner window. In particular neither a Wronskian
value nor any high-order estimate of a mode or slope is assumed. -/
theorem transmission_of_modes {W ZP ZP' ZQ ZQ' : ℝ → ℝ} {a B C J : ℝ}
    (L : Layer K b k) (v : Vacuum W ZP ZP' ZQ ZQ' n C)
    (w : HorizonWindow W ZP ZP' n a B) (hR : 0 < R)
    (hν : 1 ≤ ν) (ha : 1 ≤ ν * a) (hn : (n : ℝ)^2 = 4 * ν^2 + 9)
    (h₁ : Solution K ν b c₁ X₁ V₁) (h₂ : Solution K ν b c₂ X₂ V₂)
    (hc₁ : |2 * c₁ - 1| ≤ d) (hc₂ : |2 * c₂ - 1| ≤ d)
    (hl : 2 * budget b k d (vacuumError a B C J) ≤ ν) :
    let data := love (R ^ n * (ZP 0 / ZQ 0)) (ZP' 0 / ZP 0 + J) (ZQ' 0 / ZQ 0 + J)
    ∃ f : ℝ, |f - 1| ≤ 254 * budget b k d (vacuumError a B C J) / ν ∧
      data (ν * V₁ b / X₁ b) - data (ν * V₂ b / X₂ b) =
        (R * Real.exp (-b)) ^ n * (c₁ - c₂) * f := by
  have hb := L.depth
  have hE := error_nonneg hb L.nonneg ((abs_nonneg _).trans hc₁)
  have he : vacuumError a B C J ≤ ν := by unfold budget at hl; linarith
  exact transmission L (by linarith) hn (v.estimates hR w hn hν ha he) h₁ h₂ hc₁ hc₂ hl

end TidalCamouflage.Transfer
