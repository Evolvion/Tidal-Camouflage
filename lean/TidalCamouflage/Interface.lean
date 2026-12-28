import TidalCamouflage.InterfaceCollar
import TidalCamouflage.InterfaceLimit
import TidalCamouflage.InterfaceSpectrum
import TidalCamouflage.InterfaceSharpness

/-!
# Section 4. Reciprocal matching

`reflection` controls the entire line of traces and fluxes for every admissible
core. Its constant depends only on the rational interface. The theorem
`reflection_on_sequence` chooses the coordinate used in the transmission law.
`negative_gap` records a consequence directly in terms of physical slopes.
-/

open Filter Matrix

noncomputable section
namespace TidalCamouflage.Interface

variable {ι κ α : Type*} [Fintype ι] [Fintype κ]

theorem reflection_on_sequence {M : ℝ → Matrix (Option κ) (Option κ) ℝ}
    {P : ℝ → Matrix ι (Option κ) ℝ}
    {l : Filter α} {ν : α → ℝ} {Y : α → Matrix ι ι ℝ}
    (hs : ∀ᶠ t in atTop, (M t).IsSymm)
    (hM : ∀ i j, RatAtTop (fun t => M t i j))
    (hP : ∀ i j, RatAtTop (fun t => P t i j))
    (hν : Tendsto ν l atTop) (hy : CoreGrowth l ν Y) :
    ∃ C > (0 : ℝ), ∃ c : α → ℝ, ∀ᶠ i in l,
      BoundaryLine (M ((ν i)^2)) (P ((ν i)^2)) (Y i) (ν i) (c i) ∧
      |2*c i-1| ≤ 1 + C/ν i ∧ |2*c i-1| ≤ 2 := by
  classical
  obtain ⟨C, hc, he⟩ := reflection (α := α) hs hM hP
  let good := fun (i : α) (c : ℝ) => |2*c-1| ≤ 1+C/ν i ∧
    BoundaryLine (M ((ν i)^2)) (P ((ν i)^2)) (Y i) (ν i) c
  let c := fun i => if h : ∃ c, good i c then h.choose else 0
  refine ⟨C, hc, c, ?_⟩
  filter_upwards [he hν hy, hν.eventually (eventually_ge_atTop C)] with i hi hn
  have h : ∃ c, good i c := hi
  have hc' : good i (c i) := by simpa only [c, dite_eq_left h] using h.choose_spec
  exact ⟨hc'.2, hc'.1, hc'.1.trans (by linarith only [(div_le_one (hc.trans_le hn)).mpr hn])⟩

/-- A negative allowed Robin slope is bounded or has at least quadratic
magnitude. In particular no strictly negative linear leading term is possible. -/
theorem negative_gap {M : Matrix (Option κ) (Option κ) ℝ}
    {P : Matrix ι (Option κ) ℝ} {Y : Matrix ι ι ℝ} {ν C c y : ℝ}
    (hν : 0 < ν) (hc : 0 < C) (h : BoundaryLine M P Y ν c)
    (hb : |2*c-1| ≤ 1+C/ν) (ha : Allowed M P Y 1 y) :
    -C/2 ≤ y ∨ C*y ≤ -2*ν^2 := by
  obtain ⟨hd, he⟩ := h.coordinate hν ha (Or.inl one_ne_zero)
  rw [mul_one] at hd he
  have h₀ := (div_eq_iff hd).mp he
  have h₁ := (le_div_iff₀ hν).mp (show 2*c-2 ≤ C/ν from
    by linarith only [(abs_le.mp hb).2])
  have h₂ := (le_div_iff₀ hν).mp (show -(2*c) ≤ C/ν from
    by linarith only [(abs_le.mp hb).1])
  have h₃ := congrArg (fun x => ν*x) h₀
  rcases hd.lt_or_gt with hn | hn
  · right
    linarith only [mul_le_mul_of_nonpos_right h₂ hn.le, h₃, mul_pos hc hν]
  · left
    by_contra! hneg
    have hy : y < 0 := by linarith
    linarith only [mul_le_mul_of_nonneg_right h₁ hn.le, h₃,
      mul_lt_mul_of_pos_left hneg hν, mul_neg_of_pos_of_neg hc hy]

end TidalCamouflage.Interface
