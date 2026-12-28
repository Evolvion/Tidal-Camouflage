import TidalCamouflage.KernelDifference
import TidalCamouflage.KernelEstimate
import TidalCamouflage.KernelFlow

/-!
# Local Laplace representation with a support-preserving difference

This is the Volterra argument of Section 5. The kernel `F` is selected
before the frequency or the two flows. In particular no analytic continuation
or regular dependence of terminal data on the frequency is required.

* `solve` constructs the bounded Borel fixed point of the kernel equation.
* `solution_diff` controls its profile dependence by the integrated contrast.
* `residual` controls the exponentially small terminal and truncation errors.
* `Flow.of_slope` supplies the integral equation from an absolutely continuous
  nonnegative slope solving its differential equation almost everywhere.
-/
open MeasureTheory Set Filter Topology

noncomputable section
namespace TidalCamouflage.Kernel

variable {a M : ℝ} {B : ℝ → ℝ} {A A₁ A₂ : Plane → ℝ}

variable {B₁ B₂ g : ℝ → ℝ}

/-- The two-profile Volterra representation with an explicit scale and
terminal-error constant. Only local integrability of the absolute contrast is
needed. The argument also allows non-Borel representatives of the contrast. -/
theorem representation (s : Scale a M) (b₁ : Profile a M B₁) (b₂ : Profile a M B₂)
    (c : Contrast a M B₁ B₂ g) :
    ∃ F : ℝ → ℝ, Measurable F ∧ (∀ t, |F t| ≤ 2*M) ∧
      (∀ t ∈ Icc 0 a, |F t - g t| ≤ 4*M*(∫ u in (0)..t, |g u|)) ∧
      ∀ (τ : ℝ) (R₁ R₂ : ℝ → ℝ), 0 ≤ τ → Flow a τ B₁ R₁ → Flow a τ B₂ R₂ →
        |R₁ 0 - R₂ 0 - (∫ t in (0)..a, Real.exp (-τ*t) * F t)| ≤ 8 * Real.exp (-τ*a) := by
  obtain ⟨A₁,h₁⟩ := solve s b₁
  obtain ⟨A₂,h₂⟩ := solve s b₂
  let F := fun t => A₁ (0,t) - A₂ (0,t)
  have hm₁ := h₁.meas
  have hm₂ := h₂.meas
  refine ⟨F,by unfold F; fun_prop,?_,?_,?_⟩
  · intro t
    exact (abs_sub _ _).trans ((add_le_add (h₁.bound _) (h₂.bound _)).trans_eq (by ring))
  · intro t ht
    have hp : (0,t) ∈ triangle a := ⟨le_rfl,ht.1,by simpa using ht.2⟩
    simpa only [zero_add, F, mass] using solution_diff s b₁ b₂ c h₁ h₂ hp
  · intro τ R₁ R₂ hτ r₁ r₂
    have hz : (0:ℝ) ∈ Icc 0 a := ⟨le_rfl,s.pos.le⟩
    have he₁ := residual s b₁ h₁ hτ r₁ 0 hz
    have he₂ := residual s b₂ h₂ hτ r₂ 0 hz
    rw [sub_zero] at he₁ he₂
    have he : (∫ t in (0)..a, Real.exp (-τ*t) * F t) =
        transform A₁ τ 0 a - transform A₂ τ 0 a := by
      unfold transform
      rw [← intervalIntegral.integral_sub (h₁.weighted_int hτ 0 le_rfl s.pos.le)
        (h₂.weighted_int hτ 0 le_rfl s.pos.le)]
      simp only [F, w, mul_sub]
    rw [he, show R₁ 0 - R₂ 0 - (transform A₁ τ 0 a - transform A₂ τ 0 a) =
      (R₁ 0 - transform A₁ τ 0 a) - (R₂ 0 - transform A₂ τ 0 a) by ring]
    exact (abs_sub _ _).trans ((add_le_add he₁ he₂).trans_eq (by unfold w; ring))

/-- Explicit-hypothesis form for two bounded Borel profiles on a common collar. -/
theorem localRepresentation (ha : 0 < a) (hm : 1 ≤ M) (hs : 4*a*M ≤ 1)
    (hm₁ : Measurable B₁) (hm₂ : Measurable B₂) (_hg : Measurable g)
    (hi : IntervalIntegrable (fun t => |g t|) volume 0 a)
    (h₁ : ∀ t ∈ Icc 0 a, |B₁ t| ≤ M/2) (h₂ : ∀ t ∈ Icc 0 a, |B₂ t| ≤ M/2)
    (hc : ∀ t ∈ Icc 0 a, |B₂ t - B₁ t - g t| ≤ M * (∫ u in (0)..t, |g u|)) :
    ∃ F : ℝ → ℝ, Measurable F ∧ (∀ t, |F t| ≤ 2*M) ∧
      (∀ t ∈ Icc 0 a, |F t - g t| ≤ 4*M*(∫ u in (0)..t, |g u|)) ∧
      ∀ (τ : ℝ) (R₁ R₂ : ℝ → ℝ), 0 ≤ τ → Flow a τ B₁ R₁ → Flow a τ B₂ R₂ →
        |R₁ 0 - R₂ 0 - (∫ t in (0)..a, Real.exp (-τ*t) * F t)| ≤ 8 * Real.exp (-τ*a) :=
  representation ⟨ha,hm,hs⟩ ⟨hm₁,h₁⟩ ⟨hm₂,h₂⟩ ⟨hi,hc⟩

end TidalCamouflage.Kernel
