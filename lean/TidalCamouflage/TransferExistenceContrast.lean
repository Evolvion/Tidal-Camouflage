import TidalCamouflage.TransferExistence
import TidalCamouflage.Transfer

/-!
# Transmission as a function of the inner datum

The mantle coefficient and normalized input uniquely determine the surface
pair. The transmission law below therefore requires no choice of ODE solutions
as input. The angular threshold also guarantees a nonzero first component.
-/

noncomputable section
namespace TidalCamouflage.Transfer

variable {K X V : ℝ → ℝ} {ν b k d c c₁ c₂ R P H Q e : ℝ} {n : ℕ}

/-- The unique pair (X(b),V(b)) associated to (c,1−c). -/
def Layer.output (L : Layer K b k) (ν c : ℝ) : ℝ × ℝ :=
  (L.exists_unique_output ν c).exists.choose

theorem Solution.output_eq (h : Solution K ν b c X V) (L : Layer K b k) :
    L.output ν c = (X b, V b) :=
  (L.exists_unique_output ν c).unique (L.exists_unique_output ν c).exists.choose_spec
    ⟨X,V,h,rfl⟩

/-- Outward logarithmic slope wherever the transmitted displacement is nonzero. -/
def Layer.surfaceSlope (L : Layer K b k) (ν c : ℝ) : ℝ :=
  ν * (L.output ν c).2 / (L.output ν c).1

theorem Solution.surfaceSlope_eq (h : Solution K ν b c X V) (L : Layer K b k) :
    L.surfaceSlope ν c = ν * V b / X b := by rw [Layer.surfaceSlope, h.output_eq L]

theorem Layer.slope (L : Layer K b k) (hν : 0 < ν)
    (hc : |2 * c - 1| ≤ d) (hl : error b k d ≤ ν) :
    0 < (L.output ν c).1 ∧ |L.surfaceSlope ν c - ν| ≤ 2 * error b k d := by
  obtain ⟨X,V,h⟩ := L.exists_solution ν c
  rw [h.output_eq L, h.surfaceSlope_eq L]
  exact h.slope L hν hc hl

/-- With the three exterior estimates as inputs, the mantle and two scalar
inner data alone determine the two slopes in the Love-number contrast. -/
theorem Layer.transmission (L : Layer K b k) (hν : 0 < ν)
    (hn : (n : ℝ)^2 = 4 * ν^2 + 9) (he : Exterior ν n R P H Q e)
    (hc₁ : |2 * c₁ - 1| ≤ d) (hc₂ : |2 * c₂ - 1| ≤ d)
    (hl : 2 * budget b k d e ≤ ν) :
    ∃ f : ℝ, |f - 1| ≤ 254 * budget b k d e / ν ∧
      love P H Q (L.surfaceSlope ν c₁) - love P H Q (L.surfaceSlope ν c₂) =
        (R * Real.exp (-b)) ^ n * (c₁ - c₂) * f := by
  obtain ⟨X₁,V₁,h₁⟩ := L.exists_solution ν c₁
  obtain ⟨X₂,V₂,h₂⟩ := L.exists_solution ν c₂
  rw [h₁.surfaceSlope_eq L, h₂.surfaceSlope_eq L]
  exact Transfer.transmission L hν hn he h₁ h₂ hc₁ hc₂ hl

/-- Combined exterior and mantle theorem starting with the bounded measurable
mantle coefficient and normalized vacuum modes. -/
theorem Layer.transmission_of_modes {W ZP ZP' ZQ ZQ' : ℝ → ℝ} {a B C J : ℝ}
    (L : Layer K b k) (v : Vacuum W ZP ZP' ZQ ZQ' n C)
    (w : HorizonWindow W ZP ZP' n a B) (hR : 0 < R)
    (hν : 1 ≤ ν) (ha : 1 ≤ ν * a) (hn : (n : ℝ)^2 = 4 * ν^2 + 9)
    (hc₁ : |2 * c₁ - 1| ≤ d) (hc₂ : |2 * c₂ - 1| ≤ d)
    (hl : 2 * budget b k d (vacuumError a B C J) ≤ ν) :
    let data := love (R ^ n * (ZP 0 / ZQ 0)) (ZP' 0 / ZP 0 + J) (ZQ' 0 / ZQ 0 + J)
    ∃ f : ℝ, |f - 1| ≤ 254 * budget b k d (vacuumError a B C J) / ν ∧
      data (L.surfaceSlope ν c₁) - data (L.surfaceSlope ν c₂) =
        (R * Real.exp (-b)) ^ n * (c₁ - c₂) * f := by
  obtain ⟨X₁,V₁,h₁⟩ := L.exists_solution ν c₁
  obtain ⟨X₂,V₂,h₂⟩ := L.exists_solution ν c₂
  rw [h₁.surfaceSlope_eq L, h₂.surfaceSlope_eq L]
  exact Transfer.transmission_of_modes L v w hR hν ha hn h₁ h₂ hc₁ hc₂ hl

end TidalCamouflage.Transfer
