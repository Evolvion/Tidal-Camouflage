import TidalCamouflage.TransferODE
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniform estimates at the normalized decaying end

Write `x=log(s/s_R) ≥ 0`. After removing the leading decay of the vacuum mode,
the amplitude tends to one and its derivative satisfies `v' = n v + V u`.
The argument below uses only this value normalization at infinity. No asymptotic
assumption on the derivative, or sign assumption on the solution, is needed.
-/

noncomputable section
namespace TidalCamouflage.Transfer

open Set Filter Topology Real

variable {u v V : ℝ → ℝ} {a L C M n : ℝ}

/-- The potential envelope includes the Schwarzschild order-two potential. -/
structure Decay (V u v : ℝ → ℝ) (n C : ℝ) : Prop where
  envelope : ∀ x : ℝ, 0 ≤ x → 0 ≤ V x ∧ V x ≤ C * exp (-(2 * x))
  ode : ∀ x : ℝ, 0 ≤ x → HasDerivAt u (v x) x ∧ HasDerivAt v (n * v x + V x * u x) x
  limit : Tendsto u atTop (𝓝 1)

private theorem increasing {f df : ℝ → ℝ} (hd : ∀ x, a ≤ x → HasDerivAt f (df x) x)
    (hp : ∀ x, a ≤ x → 0 ≤ df x) : MonotoneOn f (Ici a) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici a)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact hp x (interior_subset hx)

/-- A bounded amplitude rules out a strictly positive lower bound for
its derivative on any final segment. -/
private theorem not_linear (h : ∀ x, a ≤ x → HasDerivAt u (v x) x)
    (hb : ∀ x, a ≤ x → |u x| ≤ M) (hl : ∀ x, a ≤ x → L ≤ v x) : L ≤ 0 := by
  by_contra! hL
  have hd (x : ℝ) (hx : a ≤ x) : HasDerivAt (fun t => u t - L * t) (v x - L) x := by
    simpa only [mul_one] using (h x hx).fun_sub ((hasDerivAt_id' x).const_mul L)
  have hm := increasing hd (fun t ht => sub_nonneg.mpr (hl t ht))
  have hM := (abs_nonneg _).trans (hb a le_rfl)
  let t := a + (2 * M + 1) / L
  have ht : a ≤ t := le_add_of_nonneg_right (by positivity)
  have hu : u a - L * a ≤ u t - L * t := hm (mem_Ici.mpr le_rfl) ht ht
  have he : L * t = L * a + (2 * M + 1) := by
    unfold t
    rw [mul_add, mul_div_cancel₀ _ hL.ne']
  linarith [(abs_le.mp (hb a le_rfl)).1, (abs_le.mp (hb t ht)).2]

private theorem weighted_upper (hn : 0 < n) (hC : 0 ≤ C)
    (ho : ∀ x, 0 ≤ x → HasDerivAt u (v x) x ∧ HasDerivAt v (n * v x + V x * u x) x)
    (hV : ∀ x, 0 ≤ x → 0 ≤ V x ∧ V x ≤ C * exp (-(2 * x)))
    (hb : ∀ x, 0 ≤ x → |u x| ≤ M) (x : ℝ) (hx : 0 ≤ x) :
    v x ≤ C * M / (n + 2) * exp (-(2 * x)) := by
  let G := fun z => exp (-(n * z)) * v z - C * M / (n + 2) * exp (-((n + 2) * z))
  have hM := (abs_nonneg _).trans (hb 0 le_rfl)
  have hE (z : ℝ) : exp (-((n + 2) * z)) = exp (-(n * z)) * exp (-(2 * z)) := by
    rw [← exp_add]
    congr 1
    ring
  have hd (z : ℝ) (hz : 0 ≤ z) : HasDerivAt G
      (exp (-(n * z)) * (V z * u z + C * M * exp (-(2 * z)))) z := by
    have d := (((hasDerivAt_id' z).const_mul n).neg.exp).fun_mul (ho z hz).2
    have e := (((hasDerivAt_id' z).const_mul (n + 2)).neg.exp).const_mul (C * M / (n + 2))
    refine (d.fun_sub e).congr_deriv ?_
    simp only [Pi.neg_apply, hE, mul_one]
    field_simp
    ring
  have hm : MonotoneOn G (Ici 0) := by
    refine increasing hd ?_
    intro z hz
    refine mul_nonneg (exp_pos _).le ?_
    have hp := mul_le_mul (hV z hz).2 (hb z hz) (abs_nonneg _) (by positivity)
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs (u z)) (hV z hz).1]
  have hg : G x ≤ 0 := by
    by_contra! h
    have hv (z : ℝ) (hz : x ≤ z) : G x ≤ v z := by
      have hz' := hx.trans hz
      have hu := hm hx hz' hz
      have hw : G x ≤ exp (-(n * z)) * v z :=
        hu.trans (sub_le_self _ (by positivity))
      have hp := pos_of_mul_pos_right (h.trans_le hw) (exp_pos _).le
      exact hw.trans (mul_le_of_le_one_left hp.le (exp_le_one_iff.mpr (by nlinarith)))
    exact h.not_ge (not_linear (fun z hz => (ho z (hx.trans hz)).1)
      (fun z hz => hb z (hx.trans hz)) hv)
  unfold G at hg
  rw [hE, sub_nonpos] at hg
  apply le_of_mul_le_mul_left _ (exp_pos (-(n * x)))
  linarith

private theorem from_derivative (ho : ∀ x, 0 ≤ x → HasDerivAt u (v x) x)
    (hlim : Tendsto u atTop (𝓝 L)) (hv : ∀ x, 0 ≤ x → -v x ≤ C * exp (-(2 * x)))
    (x : ℝ) (hx : 0 ≤ x) : u x - L ≤ C / 2 * exp (-(2 * x)) := by
  let G := fun z => u z - C / 2 * exp (-(2 * z))
  have hd (z : ℝ) (hz : 0 ≤ z) : HasDerivAt G (v z + C * exp (-(2 * z))) z := by
    refine ((ho z hz).fun_sub
      ((((hasDerivAt_id' z).const_mul 2).neg.exp).const_mul (C / 2))).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hm := increasing hd (fun z hz => by linarith [hv z hz])
  have he : Tendsto (fun z : ℝ => exp (-(2 * z))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hg : Tendsto G atTop (𝓝 L) := by
    simpa only [mul_zero, sub_zero] using hlim.sub (he.const_mul (C / 2))
  have ht : G x ≤ L := by
    apply ge_of_tendsto hg
    filter_upwards [eventually_ge_atTop x] with z hz
    exact hm hx (hx.trans hz) hz
  unfold G at ht
  linarith

private theorem Decay.bounded (h : Decay V u v n C) :
    BddAbove ((fun x => |u x|) '' Ici 0) := by
  obtain ⟨a, ha⟩ := eventually_atTop.1
    ((h.limit.abs.eventually (gt_mem_nhds (show |(1 : ℝ)| < 2 by norm_num))).and
      (eventually_ge_atTop (0 : ℝ)))
  have hp := (ha a le_rfl).2
  have hc : ContinuousOn u (Icc 0 a) :=
    fun x hx => (h.ode x hx.1).1.continuousAt.continuousWithinAt
  obtain ⟨t, _, ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hp) hc.abs
  refine ⟨max |u t| 2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases le_total x a with hxa | hax
  · exact (ht (show x ∈ Icc 0 a from ⟨hx, hxa⟩)).trans (le_max_left _ _)
  · exact (ha x hax).1.le.trans (le_max_right _ _)

private theorem Decay.amplitudes (h : Decay V u v n C) (hn : 0 < n) (hC : 0 ≤ C)
    (hb : ∀ x, 0 ≤ x → |u x| ≤ M) (x : ℝ) (hx : 0 ≤ x) :
    |v x| ≤ C * M / (n + 2) * exp (-(2 * x)) ∧
    |u x - 1| ≤ C * M / (n + 2) / 2 * exp (-(2 * x)) := by
  have hm (t : ℝ) (ht : 0 ≤ t) : |(-u) t| ≤ M := by simpa using hb t ht
  have ho (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (-u) ((-v) t) t ∧ HasDerivAt (-v) (n * (-v) t + V t * (-u) t) t := by
    refine ⟨(h.ode t ht).1.neg, (h.ode t ht).2.neg.congr_deriv ?_⟩
    simp only [Pi.neg_apply]
    ring
  have hp := weighted_upper hn hC h.ode h.envelope hb
  have hq := weighted_upper hn hC ho h.envelope hm
  have hl := from_derivative (fun t ht => (h.ode t ht).1) h.limit hq x hx
  have hu := from_derivative (fun t ht => (ho t ht).1) h.limit.neg
    (C := C * M / (n + 2)) (fun t ht => by simpa using hp t ht) x hx
  simp only [Pi.neg_apply] at hq hu
  rw [abs_le, abs_le]
  exact ⟨⟨by linarith [hq x hx], hp x hx⟩, by linarith, hl⟩

/-- Uniform amplitude and derivative estimates. The constants are independent
of both the degree and the unknown supremum of the normalized mode. -/
theorem Decay.estimate (h : Decay V u v n C) (hn : 0 < n) (hC : 0 ≤ C)
    (hl : C ≤ n) (x : ℝ) (hx : 0 ≤ x) :
    |v x| ≤ 2 * C / (n + 2) * exp (-(2 * x)) ∧
    |u x - 1| ≤ C / (n + 2) * exp (-(2 * x)) := by
  let S := (fun t => |u t|) '' Ici 0
  have hb (t : ℝ) (ht : 0 ≤ t) : |u t| ≤ sSup S :=
    le_csSup h.bounded ⟨t,ht,rfl⟩
  have hp := (abs_nonneg _).trans (hb 0 le_rfl)
  have he : C * sSup S / (n + 2) ≤ sSup S := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hs : sSup S ≤ 1 + sSup S / 2 := by
    refine csSup_le (s := S) ⟨|u 0|, 0, mem_Ici.mpr le_rfl, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have hu := (h.amplitudes hn hC hb t ht).2
    have ht' : 0 ≤ t := ht
    have hu' := hu.trans (mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (by linarith)))
    have hw := abs_sub_le (u t) 1 0
    rw [sub_zero, sub_zero, abs_one] at hw
    change |u t| ≤ _
    linarith
  have hu (t : ℝ) (ht : 0 ≤ t) : |u t| ≤ 2 := (hb t ht).trans (by linarith)
  obtain ⟨ha,hb'⟩ := h.amplitudes hn hC hu x hx
  rw [mul_comm C] at ha
  rw [show C * 2 / (n + 2) / 2 = C / (n + 2) by ring] at hb'
  exact ⟨ha, hb'⟩

theorem Decay.derivative_limit (h : Decay V u v n C) (hn : 0 < n) (hC : 0 ≤ C)
    (hl : C ≤ n) : Tendsto v atTop (𝓝 0) := by
  have he : Tendsto (fun z : ℝ => exp (-(2 * z))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hg : Tendsto (fun x => 2 * C / (n + 2) * exp (-(2 * x))) atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul (2 * C / (n + 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [neg_zero] using hg.neg) hg ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (abs_le.mp (h.estimate hn hC hl x hx).1).1
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (abs_le.mp (h.estimate hn hC hl x hx).1).2

private theorem derivative_limit_nonpos (ho : ∀ᶠ x in atTop, HasDerivAt u (v x) x)
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 L)) : L ≤ 0 := by
  by_contra! h
  have ht := hu.abs.eventually (gt_mem_nhds (show |a| < |a| + 1 by linarith))
  have hl := hv.eventually (lt_mem_nhds (show L / 2 < L by linarith))
  obtain ⟨r, hr⟩ := eventually_atTop.1 (ho.and (ht.and hl))
  have hh : L / 2 ≤ 0 := not_linear (a := r) (u := u) (v := v) (M := |a| + 1)
    (fun x hx => (hr x hx).1) (fun x hx => (hr x hx).2.1.le) (fun x hx => (hr x hx).2.2.le)
  linarith

/-- If a convergent amplitude has a convergent derivative on a tail, that
derivative tends to zero. This fixes the vacuum Wronskian from values alone. -/
theorem derivative_limit_zero (ho : ∀ᶠ x in atTop, HasDerivAt u (v x) x)
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 L)) : L = 0 := by
  have h₁ := derivative_limit_nonpos ho hu hv
  have h₂ := derivative_limit_nonpos (u := -u) (v := -v)
    (ho.mono fun _ h => h.neg) hu.neg hv.neg
  linarith

end TidalCamouflage.Transfer
