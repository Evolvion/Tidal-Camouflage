import TidalCamouflage.Observation
import TidalCamouflage.KernelBridge
import TidalCamouflage.TransferExistenceContrast

/-!
Glue the exterior modes and the common mantle to the inward Riccati
equation. Both the positive-depth and zero-depth formulas have errors
multiplying the entire contrast, even at a zero of a signed measurement.
-/

noncomputable section
namespace TidalCamouflage

open MeasureTheory Set Real Filter Transfer
open scoped Topology

/-- Normalized exterior solutions in the coordinate log(s/s_R). The
constant J converts the slope of Z to that of X at the matching sphere.
R denotes the dimensionless radius s_R/M. -/
structure Modes (l : ℕ → ℕ) (R : ℝ) where
  radius : 0 < R
  W : ℝ → ℝ
  ZP : ℕ → ℝ → ℝ
  dP : ℕ → ℝ → ℝ
  ZQ : ℕ → ℝ → ℝ
  dQ : ℕ → ℝ → ℝ
  a : ℝ
  B : ℝ
  C : ℝ
  J : ℝ
  exterior : ∀ i, Vacuum W (ZP i) (dP i) (ZQ i) (dQ i) (power (l i)) C
  interior : ∀ i, HorizonWindow W (ZP i) (dP i) (power (l i)) a B

variable {l : ℕ → ℕ} {R b k : ℝ} {K : ℝ → ℝ}
    {X Y c₁ c₂ Y₁ Y₂ y y₁ y₂ : ℕ → ℝ}

namespace Modes

variable (m : Modes l R)

def ratio (i : ℕ) := R ^ power (l i) * (m.ZP i 0 / m.ZQ i 0)
def horizon (i : ℕ) := m.dP i 0 / m.ZP i 0 + m.J
def decay (i : ℕ) := m.dQ i 0 / m.ZQ i 0 + m.J
def cost := vacuumError m.a m.B m.C m.J
def read (y : ℕ → ℝ) (i : ℕ) := love (m.ratio i) (m.horizon i) (m.decay i) (y i)

theorem read_horizon : m.read m.horizon = 0 := by
  ext i
  simp [read,love]

theorem estimates (L : Degrees l) :
    ∀ᶠ i in atTop, Exterior (nu (l i)) (power (l i)) R (m.ratio i)
      (m.horizon i) (m.decay i) m.cost := by
  have ha := (m.interior 0).depth
  filter_upwards [L.nu_tendsto.eventually (eventually_ge_atTop 1),
    L.nu_tendsto.eventually (eventually_ge_atTop (1/m.a)),
    L.nu_tendsto.eventually (eventually_ge_atTop m.cost)] with i hi ha' he
  exact (m.exterior i).estimates m.radius (m.interior i) (dispersion (L.valid i))
    hi ((div_le_iff₀ ha).mp ha') he

end Modes

/-- A multiplicative estimate. It is well defined at every exact zero. -/
def Scaled (l : ℕ → ℕ) (R : ℝ) (X Y : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∃ f : ℝ, |f-1| ≤ C / nu (l i) ∧
    Y i = R ^ power (l i) * X i * f

theorem Scaled.uniform (h : Scaled l R X Y) (L : Degrees l) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∃ f ∈ Icc (1/2:ℝ) 2,
      |f-1| ≤ C / nu (l i) ∧ Y i = R ^ power (l i) * X i * f := by
  obtain ⟨C,hC,he⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [he,L.nu_tendsto.eventually (eventually_ge_atTop (2*C))] with i hi hl
  obtain ⟨f,hf,hy⟩ := hi
  have hb : |f-1| ≤ 1/2 :=
    hf.trans ((div_le_iff₀ (nu_pos (L.valid i))).mpr (by linarith))
  exact ⟨f,⟨by linarith [(abs_le.mp hb).1], by linarith [(abs_le.mp hb).2]⟩,hf,hy⟩

theorem Scaled.half (h : Scaled l R (fun i => X i / 2) Y) (L : Degrees l) :
    Transmitted l R X Y := by
  obtain ⟨_,_,he⟩ := h.uniform L
  filter_upwards [he] with i hi
  obtain ⟨f,⟨hf,hg⟩,_,hy⟩ := hi
  exact ⟨f/2,⟨by linarith, by linarith⟩,hy.trans (by ring)⟩

/-- The measured slope is obtained by transport from (c,1-c). -/
def Propagates (l : ℕ → ℕ) (K : ℝ → ℝ) (b : ℝ) (c y : ℕ → ℝ) : Prop :=
  ∀ᶠ i in atTop, ∃ X V : ℝ → ℝ, Solution K (nu (l i)) b (c i) X V ∧
    y i = nu (l i) * V b / X b

theorem across (L : Degrees l) (m : Modes l R) (A : Layer K b k)
    (h₁ : Propagates l K b c₁ y₁) (h₂ : Propagates l K b c₂ y₂)
    (hc₁ : ∀ᶠ i in atTop, |2*c₁ i - 1| ≤ 2)
    (hc₂ : ∀ᶠ i in atTop, |2*c₂ i - 1| ≤ 2) :
    Scaled l (R*exp (-b)) (c₁-c₂) (m.read y₁ - m.read y₂) := by
  let D := budget b k 2 m.cost
  refine ⟨|254*D|+1,by positivity,?_⟩
  filter_upwards [h₁,h₂,hc₁,hc₂,m.estimates L,
    L.nu_tendsto.eventually (eventually_ge_atTop (2*D))] with i hi hj hci hcj he hl
  obtain ⟨X,V,hX,hy⟩ := hi
  obtain ⟨Z,U,hZ,hz⟩ := hj
  have hn := nu_pos (L.valid i)
  obtain ⟨f,hf,hg⟩ := transmission A hn (dispersion (L.valid i)) he hX hZ hci hcj hl
  refine ⟨f,hf.trans (div_le_div_of_nonneg_right ?_ hn.le),?_⟩
  · exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  · simp only [Pi.sub_apply,Modes.read,hy,hz]
    exact hg

/-- Reflection of a slope, with the normalization used at the mantle edge. -/
def reflect (l : ℕ → ℕ) (y : ℕ → ℝ) (i : ℕ) : ℝ :=
  2 * (nu (l i)/(nu (l i)+y i)) - 1

/-- A nonnegative AC solution in the inward coordinate. This is the
input from the region on the inner side of the comparison sphere. -/
def Slopes (l : ℕ → ℕ) (b : ℝ) (B : ℝ → ℝ) (y : ℕ → ℝ) : Prop :=
  ∀ᶠ i in atTop, ∃ u : ℝ → ℝ, u 0 = y i ∧ AbsolutelyContinuousOnInterval u 0 b ∧
    (∀ x ∈ Icc 0 b, 0 ≤ u x) ∧ (∀ᵐ x : ℝ, x ∈ Icc 0 b →
      HasDerivAt u (u x^2 - 2*B x*u x - nu (l i)^2) x)

theorem Slopes.traces {B : ℝ → ℝ} (h : Slopes l b B y) (L : Degrees l) :
    Traces l b B (reflect l y) := by
  intro a ha hab
  filter_upwards [h] with i hi
  obtain ⟨u,hu,hac,hpos,hode⟩ := hi
  have hs : uIcc 0 a ⊆ uIcc 0 b := by
    rw [uIcc_of_le ha.le, uIcc_of_le (ha.trans hab).le]
    exact Icc_subset_Icc_right hab.le
  have ht : Icc (0:ℝ) a ⊆ Icc 0 b := Icc_subset_Icc_right hab.le
  obtain ⟨r,hr,he⟩ := Kernel.flow_of_local_slope ha.le (nu_pos (L.valid i))
    (hac.mono hs) (fun x hx => hpos x (ht hx))
    (hode.mono fun x hx hx' => hx (ht hx'))
  exact ⟨r,hr,by simpa only [hu, reflect] using he 0 (left_mem_Icc.mpr ha.le)⟩

theorem Traces.slope {p : Fluid.Profile b} (h : Traces l b p.B (reflect l y))
    (L : Degrees l) (hb : 0 < b) :
    ∃ C : ℝ, ∀ᶠ i in atTop, |y i - nu (l i)| ≤ C := by
  obtain ⟨a,M,hab,s,b₁,_,_⟩ := Fluid.local_comparison p p hb rfl
  refine ⟨2*(M+4/a),?_⟩
  filter_upwards [h a s.pos hab,L.nu_tendsto.eventually
    (eventually_ge_atTop (M+4/a))] with i hi hl
  obtain ⟨r,hr,he⟩ := hi
  exact Kernel.Flow.slope s b₁ (nu_pos (L.valid i)) hr he hl

theorem at_surface (L : Degrees l) (m : Modes l R)
    {p q : Fluid.Profile b} (hb : 0 < b)
    (h₁ : Traces l b p.B (reflect l y₁)) (h₂ : Traces l b q.B (reflect l y₂)) :
    Scaled l R (fun i => (reflect l y₁ - reflect l y₂) i / 2)
      (m.read y₁ - m.read y₂) := by
  obtain ⟨C,hC⟩ := h₁.slope L hb
  obtain ⟨D,hD⟩ := h₂.slope L hb
  let E := max m.cost (max C D)
  have he : m.cost ≤ E := le_max_left _ _
  have hc : C ≤ E := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd : D ≤ E := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨|254*E|+1,by positivity,?_⟩
  filter_upwards [hC,hD,m.estimates L,L.nu_tendsto.eventually
    (eventually_ge_atTop (2*E))] with i hi hj h hl
  have hn := nu_pos (L.valid i)
  have he' : Exterior (nu (l i)) (power (l i)) R (m.ratio i)
      (m.horizon i) (m.decay i) E :=
    ⟨m.radius,h.modes.trans (div_le_div_of_nonneg_right he hn.le),
      h.horizon.trans he,h.decaying.trans he⟩
  obtain ⟨f,hf,hg⟩ := zero_depth hn hl (dispersion (L.valid i)) he'
    (hi.trans hc) (hj.trans hd)
  refine ⟨f,hf.trans (div_le_div_of_nonneg_right ?_ hn.le),hg.trans ?_⟩
  · exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  · simp only [Pi.sub_apply,reflect]
    ring

/-- Two slopes at the first discrepancy are either read directly in vacuum
or propagated through the same positive-depth layer. The datum R is the
dimensionless radius of the discrepancy in both cases. -/
inductive Measurement (l : ℕ → ℕ) (R : ℝ) (y₁ y₂ : ℕ → ℝ) :
    (ℕ → ℝ) → (ℕ → ℝ) → Prop
  | surface (m : Modes l R) : Measurement l R y₁ y₂ (m.read y₁) (m.read y₂)
  | mantle {S b k : ℝ} {K : ℝ → ℝ} {z₁ z₂ : ℕ → ℝ}
      (m : Modes l S) (A : Layer K b k) (radius : R = S * exp (-b))
      (h₁ : Propagates l K b (fun i => (1 + reflect l y₁ i)/2) z₁)
      (h₂ : Propagates l K b (fun i => (1 + reflect l y₂ i)/2) z₂) :
      Measurement l R y₁ y₂ (m.read z₁) (m.read z₂)

theorem Measurement.positive (h : Measurement l R y₁ y₂ Y₁ Y₂) : 0 < R := by
  cases h with
  | surface m => exact m.radius
  | mantle m _ e _ _ => rw [e]; exact mul_pos m.radius (exp_pos _)

theorem Measurement.scale {p q : Fluid.Profile b} (h : Measurement l R y₁ y₂ Y₁ Y₂)
    (L : Degrees l) (hb : 0 < b) (h₁ : Traces l b p.B (reflect l y₁))
    (h₂ : Traces l b q.B (reflect l y₂)) :
    Scaled l R (fun i => (reflect l y₁ - reflect l y₂) i / 2) (Y₁ - Y₂) := by
  cases h with
  | surface m => exact at_surface L m hb h₁ h₂
  | mantle m A e h₃ h₄ =>
    have aux (r : ℝ) (hr : |r| ≤ 1) : |2*((1+r)/2)-1| ≤ 2 := by
      rw [show 2*((1+r)/2)-1 = r by ring]
      linarith
    have hg := across L m A h₃ h₄ ((h₁.bound hb).mono fun _ hi => aux _ hi)
      ((h₂.bound hb).mono fun _ hi => aux _ hi)
    rw [e]
    convert hg using 1
    ext i
    simp only [Pi.sub_apply]
    ring

/-- The measured slope is an unambiguous function of the inner datum. -/
def outward (l : ℕ → ℕ) (A : Layer K b k) (c : ℕ → ℝ) (i : ℕ) :=
  A.surfaceSlope (nu (l i)) (c i)

theorem propagates_outward (l : ℕ → ℕ) (A : Layer K b k) (c : ℕ → ℝ) :
    Propagates l K b c (outward l A c) := by
  apply Eventually.of_forall
  intro i
  obtain ⟨X,V,h⟩ := A.exists_solution (nu (l i)) (c i)
  exact ⟨X,V,h,h.surfaceSlope_eq A⟩

theorem measure_mantle (m : Modes l R) (A : Layer K b k) (y₁ y₂ : ℕ → ℝ) :
    Measurement l (R*exp (-b)) y₁ y₂
      (m.read (outward l A (fun i => (1 + reflect l y₁ i)/2)))
      (m.read (outward l A (fun i => (1 + reflect l y₂ i)/2))) :=
  .mantle m A rfl (propagates_outward _ _ _) (propagates_outward _ _ _)

theorem Measurement.swap (h : Measurement l R y₁ y₂ Y₁ Y₂) :
    Measurement l R y₂ y₁ Y₂ Y₁ := by
  cases h with
  | surface m => exact .surface m
  | mantle m A e h₁ h₂ => exact .mantle m A e h₂ h₁

end TidalCamouflage
