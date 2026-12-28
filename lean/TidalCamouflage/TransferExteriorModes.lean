import TidalCamouflage.TransferExteriorDecay

/-!
# Exterior Wronskian from two normalized solutions

The independent variable here is `x = log(s/s_R)`. Divide the physical Schrödinger
solutions by their asymptotic coefficients `√M (s_R/M)^{±n/2}`, respectively,
so their leading terms are `exp(±n x/2)` with unit coefficient. The resulting
Wronskian is `n`. Only value asymptotics are imposed at the infinite end.
-/

noncomputable section
namespace TidalCamouflage.Transfer

open Set Filter Topology Real

/-- Two solutions of the same vacuum Schrödinger equation, together with
a one-sided exponential potential bound. The prime variables are derivatives. -/
structure Vacuum (V P P' Q Q' : ℝ → ℝ) (n C : ℝ) : Prop where
  envelope : ∀ x : ℝ, 0 ≤ x → 0 ≤ V x ∧ V x ≤ C * exp (-(2 * x))
  growing : ∀ x : ℝ, 0 ≤ x → HasDerivAt P (P' x) x ∧
    HasDerivAt P' (((n / 2)^2 + V x) * P x) x
  decaying : ∀ x : ℝ, 0 ≤ x → HasDerivAt Q (Q' x) x ∧
    HasDerivAt Q' (((n / 2)^2 + V x) * Q x) x
  leadingP : Tendsto (fun x => exp (-(n / 2 * x)) * P x) atTop (𝓝 1)
  leadingQ : Tendsto (fun x => exp (n / 2 * x) * Q x) atTop (𝓝 1)

variable {V P P' Q Q' : ℝ → ℝ} {n C : ℝ}

theorem Vacuum.decay (h : Vacuum V P P' Q Q' n C) :
    Decay V (fun x => exp (n / 2 * x) * Q x)
      (fun x => exp (n / 2 * x) * (Q' x + n / 2 * Q x)) n C := by
  refine ⟨h.envelope, ?_, h.leadingQ⟩
  intro x hx
  obtain ⟨dq, dq'⟩ := h.decaying x hx
  have he := ((hasDerivAt_id' x).const_mul (n / 2)).exp
  exact ⟨(he.fun_mul dq).congr_deriv (by ring),
    (he.fun_mul (dq'.fun_add (dq.const_mul (n / 2)))).congr_deriv (by ring)⟩

private theorem Vacuum.constant (h : Vacuum V P P' Q Q' n C) (x : ℝ) (hx : 0 ≤ x) :
    P' x * Q x - P x * Q' x = P' 0 * Q 0 - P 0 * Q' 0 := by
  let W := fun z => P' z * Q z - P z * Q' z
  have hd (z : ℝ) (hz : 0 ≤ z) : HasDerivAt W 0 z := by
    obtain ⟨dp, dp'⟩ := h.growing z hz
    obtain ⟨dq, dq'⟩ := h.decaying z hz
    exact ((dp'.fun_mul dq).fun_sub (dp.fun_mul dq')).congr_deriv (by ring)
  have hc : ContinuousOn W (Ici 0) := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hf : DifferentiableOn ℝ W (interior (Ici 0)) :=
    fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt
  have hi := monotoneOn_of_deriv_nonneg (convex_Ici 0) hc hf
    (fun z hz => (hd z (interior_subset hz)).deriv.ge)
  have ha := antitoneOn_of_deriv_nonpos (convex_Ici 0) hc hf
    (fun z hz => (hd z (interior_subset hz)).deriv.le)
  exact le_antisymm (ha (mem_Ici.mpr le_rfl) hx hx) (hi (mem_Ici.mpr le_rfl) hx hx)

/-- The large-degree Wronskian follows from the equations and the two
normalizations at infinity. No asymptotics of differentiated modes are inputs. -/
theorem Vacuum.wronskian (h : Vacuum V P P' Q Q' n C) (hn : 0 < n) (hC : 0 ≤ C)
    (hl : C ≤ n) : P' 0 * Q 0 - P 0 * Q' 0 = n := by
  let W := P' 0 * Q 0 - P 0 * Q' 0
  let A := fun x => exp (-(n / 2 * x)) * P x
  let u := fun x => exp (n / 2 * x) * Q x
  let v := fun x => exp (n / 2 * x) * (Q' x + n / 2 * Q x)
  let dA := fun x => (W + A x * v x - n * A x * u x) / u x
  have hv : Tendsto v atTop (𝓝 0) := h.decay.derivative_limit hn hC hl
  have hu : Tendsto u atTop (𝓝 1) := h.leadingQ
  have ha : Tendsto A atTop (𝓝 1) := h.leadingP
  have hd : Tendsto dA atTop (𝓝 (W - n)) := by
    have := (((ha.mul hv).const_add W).sub ((ha.const_mul n).mul hu)).div hu one_ne_zero
    simpa only [one_mul, mul_one, add_zero, div_one, dA, Pi.div_def] using this
  have he : ∀ᶠ x in atTop, HasDerivAt A (dA x) x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), hu.eventually_ne one_ne_zero] with x hx hux
    have dp := (h.growing x hx).1
    have dw := (((hasDerivAt_id' x).const_mul (n / 2)).neg.exp).fun_mul dp
    refine dw.congr_deriv ?_
    rw [show dA x = (W + A x * v x - n * A x * u x) / u x from rfl, eq_div_iff hux]
    unfold W A v u
    rw [← h.constant x hx]
    simp only [Pi.neg_apply, exp_neg]
    field_simp
    ring
  exact sub_eq_zero.mp (derivative_limit_zero he ha hd)

/-- Endpoint bounds in the surface-based coordinate. -/
theorem Vacuum.endpoint (h : Vacuum V P P' Q Q' n C) (hn : 0 < n) (hC : 0 ≤ C)
    (hl : C ≤ n) :
    |Q' 0 + n / 2 * Q 0| ≤ 2 * C / (n + 2) ∧ |Q 0 - 1| ≤ C / (n + 2) := by
  simpa only [mul_zero, exp_zero, neg_zero, one_mul, mul_one] using
    h.decay.estimate hn hC hl 0 le_rfl

end TidalCamouflage.Transfer
