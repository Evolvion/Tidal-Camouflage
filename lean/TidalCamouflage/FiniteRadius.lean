import TidalCamouflage.Window
import TidalCamouflage.Common

/-!
Each single Love-number difference gives a lower bound for the radius
of the first density difference. Only the exterior normalization enters
the estimator. The proof permits an absolute error on the observed
difference and is valid even when no common fluid layer is present.
-/

noncomputable section
namespace TidalCamouflage

open MeasureTheory Set Real Filter Transfer
open scoped Topology

variable {l : ℕ → ℕ} {a b k R : ℝ} {K : ℝ → ℝ} {i : ℕ}
    {y₁ y₂ : ℕ → ℝ} {Y₁ Y₂ : ℕ → ℝ} {data σ : ℝ}
    {s t : Star l R b a} {m : Modes l R}

/-- The two exterior signs needed at a single measured degree. -/
def Modes.signs (m : Modes l R) (i : ℕ) :=
  m.decay i < 0 ∧ 0 < m.ratio i/2*(m.horizon i-m.decay i)

/-- The difference between the two extremal responses at the surface. -/
def Modes.width (m : Modes l R) (i : ℕ) :=
  vacuumWidth (m.ratio i) (m.horizon i) (m.decay i)

theorem Modes.width_pos (h : m.signs i) : 0 < m.width i :=
  div_pos h.2 (neg_pos.mpr h.1)

/-- The radius estimate, in units of mass. It is zero when the observed
difference is consistent with zero. -/
def Modes.lower (m : Modes l R) (i : ℕ) (data σ : ℝ) :=
  R * (max 0 (|data|-σ) / m.width i) ^ (rate (l i))⁻¹

theorem Modes.shorten (L : Degrees l) (h : m.signs i)
    (hu : |data| - σ ≤ m.width i * exp (-rate (l i)*b)) :
    m.lower i data σ ≤ R * exp (-b) := by
  have hw := Modes.width_pos h
  have hr : 0 < rate (l i) := L.rate_pos i
  apply mul_le_mul_of_nonneg_left _ m.radius.le
  rw [Real.rpow_inv_le_iff_of_pos (by positivity) (exp_pos _).le hr,← exp_mul,
    div_le_iff₀ hw,mul_comm (exp _),show -b*rate (l i) = -rate (l i)*b by ring]
  exact max_le (by positivity) hu

theorem surface_range {P H Q y : ℝ} (hq : Q < 0) (hw : 0 < P/2*(H-Q)) (hy : 0 ≤ y) :
    love P H Q y + P/2 ∈ Icc 0 (vacuumWidth P H Q) := by
  have hd := hq.trans_le hy
  have he : love P H Q y + P/2 = P/2*(H-Q)/(y-Q) := by
    unfold love
    have := (sub_pos.mpr hd).ne'
    field_simp
    ring
  rw [he]
  exact ⟨div_nonneg hw.le (sub_pos.mpr hd).le,
    div_le_div_of_nonneg_left hw.le (neg_pos.mpr hq) (by linarith)⟩

theorem coordinate_mem (L : Degrees l) {y : ℕ → ℝ} (hy : 0 ≤ y i) :
    (1+reflect l y i)/2 ∈ Icc (0:ℝ) 1 := by
  have hn := nu_pos (L.valid i)
  rw [reflect, show (1+(2*(nu (l i)/(nu (l i)+y i))-1))/2 =
    nu (l i)/(nu (l i)+y i) by ring]
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

/-- Equal density above the cut and equal exterior state give a single
surface map for every normalized initial datum. -/
theorem Fluid.same_surface {p q : Fluid.Profile b} (hd : 0 < b) (h₀ : p.U 0 = q.U 0)
    (h : ∀ᵐ z : ℝ, z ∈ Icc 0 b → p.density z = q.density z) (ν c : ℝ) :
    (q.layer hd).choose_spec.surfaceSlope ν c = (p.layer hd).choose_spec.surfaceSlope ν c := by
  obtain ⟨X,V,hX⟩ := (q.layer hd).choose_spec.exists_solution ν c
  have hY : Solution p.K ν b c X V := by
    refine ⟨hX.acX,hX.acV,hX.startX,hX.startV,?_⟩
    filter_upwards [hX.ode, Fluid.same_drift hd.le h₀ h] with x hx hx'
    intro ht
    rw [hx' ht]
    exact hx ht
  rw [hX.surfaceSlope_eq (q.layer hd).choose_spec,hY.surfaceSlope_eq (p.layer hd).choose_spec]

/-- A common outer layer is enough for the finite bound. It need not
be a maximal layer and its drift never occurs in the conclusion. -/
theorem finite_attenuation (L : Degrees l) (m : Modes l R)
    {p q : Fluid.Profile b} (hb : 0 ≤ b) (h₀ : p.U 0 = q.U 0)
    (h : ∀ᵐ z : ℝ, z ∈ Icc 0 b → p.density z = q.density z)
    (hs : m.signs i) (h₁ : 0 ≤ y₁ i) (h₂ : 0 ≤ y₂ i)
    (he : |data - (p.love m y₁ i - q.love m y₂ i)| ≤ σ) :
    |data|-σ ≤ m.width i * exp (-rate (l i)*b) := by
  by_cases hd : 0 < b
  · rw [Fluid.Profile.love,Fluid.Profile.love,dite_eq_left hd,dite_eq_left hd] at he
    let A := (p.layer hd).choose_spec
    let B := (q.layer hd).choose_spec
    let c := (1+reflect l y₂ i)/2
    have eq : B.surfaceSlope (nu (l i)) c = A.surfaceSlope (nu (l i)) c :=
      Fluid.same_surface hd h₀ h _ _
    change |data - (A.datum (nu (l i)) (m.ratio i) (m.horizon i) (m.decay i) ((1+reflect l y₁ i)/2) -
      B.datum (nu (l i)) (m.ratio i) (m.horizon i) (m.decay i) c)| ≤ σ at he
    unfold Layer.datum at he
    rw [eq] at he
    rw [rate,neg_mul]
    exact A.noisy (nu_pos (L.valid i)) hs.1 hs.2
      (coordinate_mem L h₁) (coordinate_mem L h₂) he
  · have hz := le_antisymm (not_lt.mp hd) hb
    rw [Fluid.Profile.love,Fluid.Profile.love,dite_eq_right hd,dite_eq_right hd] at he
    rw [hz,mul_zero,exp_zero,mul_one]
    have hu := surface_range hs.1 hs.2 h₁
    have hv := surface_range hs.1 hs.2 h₂
    have hc := (abs_sub_abs_le_abs_sub _ _).trans he
    simp only [Modes.read] at hc
    unfold Modes.width
    have hw := abs_le.mpr (show
        -m.width i ≤ m.read y₁ i - m.read y₂ i ∧ m.read y₁ i - m.read y₂ i ≤ m.width i by
      unfold Modes.read Modes.width
      constructor <;> linarith [hu.1,hu.2,hv.1,hv.2])
    simp only [Modes.read,Modes.width] at hw
    linarith

theorem finite_radius (L : Degrees l) (m : Modes l R) (hb : 0 ≤ b)
    (h₀ : s.outer.U 0 = t.outer.U 0)
    (he : ∀ᵐ r : ℝ, R * exp (-b) < r → s.density r = t.density r)
    (hs : m.signs i) (h₁ : 0 ≤ s.slope i) (h₂ : 0 ≤ t.slope i)
    (herr : |data - (s.love m i - t.love m i)| ≤ σ) :
    m.lower i data σ ≤ R*exp (-b) := by
  have hc := Radius.common_profiles m.radius le_rfl he s.outer t.outer s.above t.above
  exact Modes.shorten L hs (finite_attenuation L m hb h₀ hc hs h₁ h₂ herr)

end TidalCamouflage
