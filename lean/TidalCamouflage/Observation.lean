import TidalCamouflage.Kernel
import TidalCamouflage.Background
import TidalCamouflage.Ordered

/-!
The density, the measured reflection and the exterior observable use different
coordinates. This file connects them without assuming a support theorem or
an additive error estimate for an arbitrarily small, signed Love difference.
-/

noncomputable section
namespace TidalCamouflage

open MeasureTheory Set Real Filter Sampling
open scoped Topology

/-- A trace at the outer end of an inward collar. No condition couples
the terminal data of different frequencies. -/
def Trace (a τ : ℝ) (B : ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ U, Kernel.Flow a τ B U ∧ U 0 = r

/-- The measured degree sequence admits the indicated reflection traces on
arbitrarily short collars. The threshold may depend on the collar. -/
def Traces (l : ℕ → ℕ) (b : ℝ) (B : ℝ → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → a < b → ∀ᶠ i in atTop, Trace a (rate (l i)) B (r i)

variable {a b M t τ : ℝ} {B B₁ B₂ g : ℝ → ℝ} {l : ℕ → ℕ}
    {r₁ r₂ Y : ℕ → ℝ}

theorem Trace.bound {r : ℝ} (h : Trace a τ B r) (ha : 0 ≤ a) : |r| ≤ 1 := by
  obtain ⟨U,hU,rfl⟩ := h
  exact hU.bound _ (left_mem_Icc.mpr ha)

theorem Traces.bound {r : ℕ → ℝ} (h : Traces l b B r) (hb : 0 < b) :
    ∀ᶠ i in atTop, |r i| ≤ 1 :=
  (h _ (half_pos hb) (half_lt_self hb)).mono fun _ hi => hi.bound (half_pos hb).le

theorem difference_bound (hb : 0 < b) (h₁ : Traces l b B₁ r₁)
    (h₂ : Traces l b B₂ r₂) : ∀ᶠ i in atTop, |(r₁ - r₂) i| ≤ 2 := by
  filter_upwards [h₁.bound hb, h₂.bound hb] with i hi hj
  exact (abs_sub _ _).trans ((add_le_add hi hj).trans (by norm_num))

/-- The Laplace approximation on a single collar is valid simultaneously
for all admissible frequencies, including finite selections. -/
theorem observation (s : Kernel.Scale a M) (h₁ : Kernel.Profile a M B₁)
    (h₂ : Kernel.Profile a M B₂) (c : Kernel.Contrast a M B₁ B₂ g) :
    ∃ F : ℝ → ℝ, IntervalIntegrable F volume 0 a ∧ (∀ t, |F t| ≤ 2*M) ∧
      (∀ t ∈ Icc 0 a, |F t - g t| ≤ 4*M*Kernel.mass g t) ∧
      ∀ τ r u : ℝ, 0 ≤ τ → Trace a τ B₁ r → Trace a τ B₂ u →
        |r - u - sample a F τ| ≤ 8 * exp (-τ*a) := by
  obtain ⟨F,hm,hf,hg,he⟩ := Kernel.representation s h₁ h₂ c
  refine ⟨F,Kernel.intBounded s.pos.le hm (fun x _ => hf x),hf,hg,?_⟩
  rintro τ _ _ hτ ⟨U,hU,rfl⟩ ⟨V,hV,rfl⟩
  exact he τ U V hτ hU hV

/-- The unknown primitive is controlled by the absolute density contrast. -/
theorem primitive_bound (s : Kernel.Scale a M) (h : Kernel.Contrast a M B₁ B₂ g)
    {F : ℝ → ℝ} (hf : IntervalIntegrable F volume 0 a)
    (he : ∀ x ∈ Icc 0 a, |F x - g x| ≤ 4*M*Kernel.mass g x)
    (ht : 0 ≤ t) (ha : t ≤ a) :
    |∫ x in (0)..t, F x| ≤ (1+4*M*t)*Kernel.mass g t := by
  have hi := hf.mono_set (c := 0) (d := t) (by
    rw [uIcc_of_le ht, uIcc_of_le s.pos.le]
    exact Icc_subset_Icc_right ha)
  have hj := h.subinterval le_rfl ht ha
  have hr : IntervalIntegrable (fun x => |g x| + 4*M*Kernel.mass g t) volume 0 t :=
    hj.add intervalIntegrable_const
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_integral_norm ht |>.trans ?_
  refine le_trans (intervalIntegral.integral_mono_on ht hi.norm hr ?_) ?_
  · intro x hx
    rw [Real.norm_eq_abs, add_comm |g x|]
    apply sub_le_iff_le_add.mp
    refine (abs_sub_abs_le_abs_sub _ _).trans ((he _ ⟨hx.1,hx.2.trans ha⟩).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) s.nonneg)
    exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Eventually.of_forall fun x => abs_nonneg (g x)) hj
  · rw [intervalIntegral.integral_add hj intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    unfold Kernel.mass
    exact le_of_eq (by ring)

/-- A quantitative lower bound on the weighted density contrast from a
finite set of noisy measurements. The last two terms account respectively
for the finite resolution and for noise plus unknown terminal data. -/
theorem finite_density_test (L : Degrees l) (s : Kernel.Scale a M)
    (h₁ : Kernel.Profile a M B₁) (h₂ : Kernel.Profile a M B₂)
    (c : Kernel.Contrast a M B₁ B₂ g) (ht : 0 ≤ t) (ha : t ≤ a)
    (I : Finset ℕ) (data σ : ℕ → ℝ)
    (hdata : ∀ i ∈ I, ∃ r u : ℝ, Trace a (rate (l i)) B₁ r ∧
       Trace a (rate (l i)) B₂ u ∧ |data i - (r - u)| ≤ σ i) :
    |∑ i ∈ I, weight (rate ∘ l) I i * data i| ≤
       (1+4*M*t) * Kernel.mass g t +
       2*M * √((center (rate ∘ l) I - t)^2 + variance (rate ∘ l) I) +
       ∑ i ∈ I, |weight (rate ∘ l) I i| * (σ i + 8 * exp (-rate (l i)*a)) := by
  obtain ⟨F,hF,hb,hg,he⟩ := observation s h₁ h₂ c
  have hc := finite_certificate L.spaced.strictMono.injective L.rate_pos I ht ha
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) s.nonneg) hF (fun x _ => hb x) data
    (fun i => σ i + 8 * exp (-rate (l i)*a)) (by
      intro i hi
      obtain ⟨r,u,hr,hu,hσ⟩ := hdata i hi
      exact (abs_sub_le _ (r-u) _).trans (add_le_add hσ (he _ _ _ (L.rate_pos i).le hr hu)))
  rw [abs_sub_comm] at hc
  rw [add_assoc]
  apply sub_le_iff_le_add'.mp
  exact (sub_le_sub_left (primitive_bound s c hF hg ht ha) _).trans
    ((abs_sub_abs_le_abs_sub _ _).trans hc)

namespace Fluid

variable {p q : Profile b}

theorem signal (L : Degrees l) (hb : 0 < b) (h₀ : p.U 0 = q.U 0)
    (h₁ : Traces l b p.B r₁) (h₂ : Traces l b q.B r₂) :
    ∃ a M : ℝ, a < b ∧ Kernel.Scale a M ∧ ∃ F : ℝ → ℝ,
      IntervalIntegrable F volume 0 a ∧ (∀ t, |F t| ≤ 2*M) ∧
      (∀ t ∈ Icc 0 a, |F t - source p q t| ≤ 4*M*Kernel.mass (source p q) t) ∧
      ∀ᶠ i in atTop, |(r₁-r₂) i - sample a F (rate (l i))| ≤ 8*exp (-rate (l i)*a) := by
  obtain ⟨a,M,hab,s,b₁,b₂,c⟩ := local_comparison p q hb h₀
  obtain ⟨F,hF,hb,hg,he⟩ := observation s b₁ b₂ c
  refine ⟨a,M,hab,s,F,hF,hb,hg,?_⟩
  filter_upwards [h₁ a s.pos hab, h₂ a s.pos hab] with i hi hj
  exact he _ _ _ (L.rate_pos i).le hi hj

/-- Sign changes arbitrarily near the outer edge are permitted. -/
theorem signed_edge (L : Degrees l) (hd : Divergent l)
    (hb : 0 < b) (h₀ : p.U 0 = q.U 0)
    (hs : StartsAtZero b (p.density - q.density))
    (h₁ : Traces l b p.B r₁) (h₂ : Traces l b q.B r₂)
    {R : ℝ} (hR : 0 < R) (H : Transmitted l R (r₁-r₂) Y) :
    Filter.limsup (root l Y) atTop = R := by
  obtain ⟨a,M,hab,s,F,hF,hb',hg,he⟩ := signal L hb h₀ h₁ h₂
  have hm := s.nonneg
  have hi := (source_integrable p q ⟨s.pos.le,hab.le⟩).norm
  simp only [Real.norm_eq_abs] at hi
  have hstart := startsAtZero_of_volterra (source_starts p q hab.le hs)
    hi hF (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hm) hg
  exact signed_radius L hd H hR (difference_bound hb h₁ h₂) s.pos
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hm) (by norm_num : (0:ℝ) ≤ 8)
    hF (fun t _ => hb' t) hstart he

/-- With one sign, the Laplace integral of the physical density contrast
is a relative approximation even on arbitrarily sparse degree sequences. -/
theorem positive_edge (L : Degrees l) (hb : 0 < b) (h₀ : p.U 0 = q.U 0)
    (hs : StartsAtZero b (p.density - q.density))
    (ho : ∀ᵐ x : ℝ, x ∈ Icc 0 b → q.density x ≤ p.density x)
    (h₁ : Traces l b p.B r₁) (h₂ : Traces l b q.B r₂) :
    ∃ a C : ℝ, a < b ∧ 0 < C ∧ PositiveEdge a (source p q) ∧
      ∀ᶠ i in atTop, |(r₁-r₂) i - sample a (source p q) (rate (l i))| ≤
        C / rate (l i) * sample a (source p q) (rate (l i)) := by
  obtain ⟨a,M,hab,s,F,hF,_,hg,he⟩ := signal L hb h₀ h₁ h₂
  have hm := s.nonneg
  have hpos : PositiveEdge a (source p q) := by
    refine ⟨s.pos,source_integrable p q ⟨s.pos.le,hab.le⟩,?_,source_starts p q hab.le hs⟩
    filter_upwards [ho] with x hox hx
    have hx' := Icc_subset_Icc_right hab.le hx
    exact mul_nonneg (p.weight_pos x hx').le (sub_nonneg.mpr (hox hx'))
  exact ⟨a,4*M+1,hab,by positivity,hpos,
    hpos.relative L (by positivity : 0 ≤ 4*M) hF hg he⟩

end Fluid

end TidalCamouflage
