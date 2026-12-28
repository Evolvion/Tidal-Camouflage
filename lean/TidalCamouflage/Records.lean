import TidalCamouflage.FiniteRadius

/-!
The maximum of the finite lower bounds is monotone and converges to the
true radius. No sign hypothesis is needed when the reciprocal degree
sum diverges. With one sign, any increasing degree sequence suffices.
-/

noncomputable section
namespace TidalCamouflage

open MeasureTheory Set Real Filter Transfer
open scoped Topology

variable {l : ℕ → ℕ} {a b R S : ℝ} {Y : ℕ → ℝ} {s t : Star l R b a}
    {m : Modes l R}

theorem Modes.width_upper (L : Degrees l) (m : Modes l R) :
    ∀ᶠ i in atTop, m.width i ≤ 4 * R ^ power (l i) := by
  filter_upwards [m.estimates L,L.nu_tendsto.eventually
    (eventually_ge_atTop (2*m.cost))] with i h he
  have hn := nu_pos (L.valid i)
  have hP := (abs_le.mp h.modes)
  have hQ := (abs_le.mp h.decaying)
  have hH := (abs_le.mp h.horizon)
  have hb : m.cost/nu (l i) ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith)
  have hR := pow_pos m.radius (power (l i))
  have hq : 0 < -m.decay i := by linarith
  have hh : 0 < m.horizon i-m.decay i := by linarith
  have hp := (div_le_iff₀ hR).mp (show m.ratio i/R^power (l i) ≤ 2 by linarith)
  unfold width vacuumWidth
  rw [div_le_iff₀ hq]
  calc
    _ ≤ (2*R^power (l i))/2 * (m.horizon i-m.decay i) :=
      mul_le_mul_of_nonneg_right (by gcongr) hh.le
    _ ≤ _ := by
      have he' : m.horizon i-m.decay i ≤ 4*(-m.decay i) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left he' hR.le]

theorem Degrees.power_rate (L : Degrees l) :
    Tendsto (fun i => (power (l i):ℝ) * (rate (l i))⁻¹) atTop (𝓝 1) := by
  have hc : Tendsto (fun i => (1:ℝ) + 3 / rate (l i)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (3:ℝ))).div_atTop L.rate_tendsto)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
  · intro i
    have hr : 0 < rate (l i) := L.rate_pos i
    simpa only [one_mul,← div_eq_mul_inv] using (one_le_div hr).mpr (rate_le_power (L.valid i))
  · intro i
    have hr : 0 < rate (l i) := L.rate_pos i
    have h : (power (l i) : ℝ) ≤ rate (l i)+3 := by
      unfold rate at *
      nlinarith [dispersion (L.valid i)]
    dsimp only
    rw [← div_eq_mul_inv]
    field_simp
    linarith

/-- Largest inferred lower radius among samples 0 through n inclusive. -/
def running (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n+1 => max (running f n) (f (n+1))

theorem running_mono (f : ℕ → ℝ) : Monotone (running f) :=
  monotone_nat_of_le_succ fun i => by rw [running]; exact le_max_left _ _

theorem running_entry (f : ℕ → ℝ) (i : ℕ) : f i ≤ running f i := by
  cases i with
  | zero => exact le_rfl
  | succ i => rw [running]; exact le_max_right _ _

theorem running_bound {f : ℕ → ℝ} (h : ∀ i, f i ≤ S) (n : ℕ) : running f n ≤ S := by
  induction n with
  | zero => exact h 0
  | succ n ih => rw [running]; exact max_le ih (h _)

theorem Modes.test_limit (L : Degrees l) (m : Modes l R) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun i => R * ((z ^ power (l i)) / (4 * R ^ power (l i))) ^
      (rate (l i))⁻¹) atTop (𝓝 z) := by
  have hR := m.radius
  have ht := tendsto_inv_atTop_zero.comp L.rate_tendsto
  have hp := ((tendsto_const_nhds (x := z / R)).rpow L.power_rate (Or.inl (by positivity)))
  have hq := ((tendsto_const_nhds (x := (4:ℝ))).rpow ht (Or.inl (by norm_num)))
  have hv := (hp.div hq (by norm_num)).const_mul R
  rw [Real.rpow_one,Real.rpow_zero,div_one,mul_div_cancel₀ _ hR.ne'] at hv
  apply hv.congr'
  apply Eventually.of_forall
  intro i
  simp only [Function.comp_apply,Pi.div_apply]
  rw [Real.rpow_natCast_mul (by positivity),← Real.div_rpow (by positivity) (by positivity),
    div_pow,div_div,mul_comm (R ^ power (l i)) (4:ℝ)]

/-- A limsup of raw roots suffices to make the lower bounds converge
after taking the successive maxima. -/
theorem running_limit (L : Degrees l) (m : Modes l R) (hS : 0 < S)
    (hs : ∀ i, m.signs i) (h : ∀ i, m.lower i (Y i) 0 ≤ S)
    (he : ∀ z : ℝ, 0 < z → z < S → ∃ᶠ i in atTop, z < root l Y i) :
    Tendsto (running (fun i => m.lower i (Y i) 0)) atTop (𝓝 S) := by
  refine tendsto_order.mpr ⟨?_,fun y hy => Eventually.of_forall fun i =>
    (running_bound h i).trans_lt hy⟩
  intro x hx
  obtain ⟨z,hz,hz'⟩ := exists_between (max_lt hx hS)
  obtain ⟨hxz,hzp⟩ := max_lt_iff.mp hz
  have hf := he z hzp hz'
  obtain ⟨i,hi,hu,ht⟩ := (hf.and_eventually ((m.width_upper L).and
    ((m.test_limit L hzp).eventually (lt_mem_nhds hxz)))).exists
  have hn : power (l i) ≠ 0 := by unfold power; omega
  have hy : z ^ power (l i) ≤ |Y i| := by
    rw [← Real.rpow_inv_natCast_pow (abs_nonneg (Y i)) hn]
    exact pow_le_pow_left₀ hzp.le hi.le _
  have hR := m.radius
  have hh : x < m.lower i (Y i) 0 := by
    apply lt_of_lt_of_le ht
    apply mul_le_mul_of_nonneg_left _ hR.le
    rw [sub_zero,max_eq_right (abs_nonneg _)]
    have hr : 0 < rate (l i) := L.rate_pos i
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div₀ (abs_nonneg _) hy (Modes.width_pos (hs i)) hu) (by positivity)
  filter_upwards [eventually_ge_atTop i] with j hj
  exact hh.trans_le ((running_entry (fun i => m.lower i (Y i) 0) i).trans (running_mono _ hj))

/-- Finite data give one-sided information. Exact successive maxima
converge even when signs alternate, provided the reciprocal sum diverges.
An ordered edge allows any increasing sequence instead. -/
theorem radius_from_below (L : Degrees l) (m : Modes l R) (hb : 0 ≤ b) (ha : 0 < a)
    (s t : Star l R b a) (h₀ : s.outer.U 0 = t.outer.U 0)
    (he : ∀ᵐ r : ℝ, R * exp (-b) < r → s.density r = t.density r)
    (hr : Radius.Reaches (R*exp (-b)) s.density t.density)
    (hs : ∀ i, m.signs i) (h₁ : ∀ i, 0 ≤ s.slope i) (h₂ : ∀ i, 0 ≤ t.slope i)
    (hseq : Divergent l ∨ (∀ᵐ z : ℝ, z ∈ Icc 0 a → t.inner.density z ≤ s.inner.density z) ∨
      (∀ᵐ z : ℝ, z ∈ Icc 0 a → s.inner.density z ≤ t.inner.density z)) :
    let estimates := fun i => m.lower i (s.love m i - t.love m i) 0
    Monotone (running estimates) ∧ (∀ n, running estimates n ≤ R*exp (-b)) ∧
      Tendsto (running estimates) atTop (𝓝 (R*exp (-b))) := by
  intro estimates
  have hc : ∀ i, estimates i ≤ R*exp (-b) := fun i =>
    finite_radius L m hb h₀ he (hs i) (h₁ i) (h₂ i) (by simp)
  refine ⟨running_mono _,running_bound hc,
    running_limit L m (Y := s.love m - t.love m) (mul_pos m.radius (exp_pos _)) hs hc ?_⟩
  have h := radius_recovery L m hb ha s t h₀ he hr
  have hl := hseq.elim h.1 fun ho => (h.2 ho).limsup_eq
  intro z _ hz'
  by_contra hn
  rw [not_frequently] at hn
  have hu := isCoboundedUnder_le_of_eventually_le atTop
    (f := root l (s.love m-t.love m)) (x := 0)
    (Eventually.of_forall fun i => by unfold root; positivity)
  exact hz'.not_ge (hl ▸ limsup_le_of_le hu (hn.mono fun _ hi => le_of_not_gt hi))

/-- Clipping an absolute error bar still recovers the edge provided
the total error grows at a strictly smaller exponential rate. -/
theorem clipped_exceeds (L : Degrees l) {data σ : ℕ → ℝ} {r : ℝ}
    (he : Filter.limsup (root l Y) atTop = S)
    (herr : ∀ i, |data i-Y i| ≤ σ i) (hr : r < S)
    (hσ : ∀ᶠ i in atTop, root l σ i ≤ r) {z : ℝ} (hz : 0 < z) (hs : z < S) :
    ∃ᶠ i in atTop, z < root l (fun i => max 0 (|data i|-σ i)) i := by
  by_contra hn
  rw [not_frequently] at hn
  let d := max z r
  have hd : 0 < d := hz.trans_le (le_max_left _ _)
  have hdS : d < S := max_lt hs hr
  have ht := tendsto_inv_atTop_zero.comp L.power_tendsto
  have hc : Tendsto (fun i => d * (3:ℝ) ^ (power (l i) : ℝ)⁻¹) atTop (𝓝 d) := by
    simpa using (tendsto_const_nhds (x := d)).mul
      ((tendsto_const_nhds (x := (3:ℝ))).rpow ht (Or.inl (by norm_num)))
  obtain ⟨w,hdw,hwS⟩ := exists_between hdS
  have hu := isCoboundedUnder_le_of_eventually_le atTop
    (f := root l Y) (x := 0) (Eventually.of_forall fun i => by unfold root; positivity)
  have hbound : ∀ᶠ i in atTop, root l Y i ≤ w := by
    filter_upwards [hn,hσ,hc.eventually (gt_mem_nhds hdw)] with i hi hσi hci
    have hp : power (l i) ≠ 0 := by unfold power; omega
    have bound (X : ℕ → ℝ) (hx : root l X i ≤ d) : |X i| ≤ d ^ power (l i) := by
      rw [← Real.rpow_inv_natCast_pow (abs_nonneg (X i)) hp]
      exact pow_le_pow_left₀ (by unfold root; positivity) hx _
    have ha := bound (fun j => max 0 (|data j|-σ j)) ((le_of_not_gt hi).trans (le_max_left _ _))
    have hb := bound σ (hσi.trans (le_max_right _ _))
    have he' := herr i
    rw [abs_sub_comm] at he'
    have hsub := (abs_sub_abs_le_abs_sub _ _).trans he'
    have hY : |Y i| ≤ d ^ power (l i) * 3 := by
      have ht' : |data i|-σ i ≤ d ^ power (l i) :=
        (le_max_right _ _).trans ((le_abs_self _).trans ha)
      linarith [le_abs_self (σ i)]
    apply le_trans _ hci.le
    unfold root
    convert Real.rpow_le_rpow (abs_nonneg (Y i)) hY
      (show 0 ≤ (power (l i) : ℝ)⁻¹ by positivity) using 1
    rw [Real.mul_rpow (by positivity) (by norm_num),Real.pow_rpow_inv_natCast hd.le hp]
  exact hwS.not_ge (he ▸ limsup_le_of_le hu hbound)

/-- The measured lower radii converge from below under a strict exponential
separation between the noise and signal scales. The errors need not be
relative, and neither the true differences nor the data need be nonzero. -/
theorem noisy_radius_from_below (L : Degrees l) (m : Modes l R) (hb : 0 ≤ b) (ha : 0 < a)
    (s t : Star l R b a) (h₀ : s.outer.U 0 = t.outer.U 0)
    (he : ∀ᵐ r : ℝ, R * exp (-b) < r → s.density r = t.density r)
    (hr : Radius.Reaches (R*exp (-b)) s.density t.density)
    (hs : ∀ i, m.signs i) (h₁ : ∀ i, 0 ≤ s.slope i) (h₂ : ∀ i, 0 ≤ t.slope i)
    (hseq : Divergent l ∨ (∀ᵐ z : ℝ, z ∈ Icc 0 a → t.inner.density z ≤ s.inner.density z) ∨
      (∀ᵐ z : ℝ, z ∈ Icc 0 a → s.inner.density z ≤ t.inner.density z))
    (data σ : ℕ → ℝ) (herr : ∀ i, |data i-(s.love m i-t.love m i)| ≤ σ i)
    {r : ℝ} (hsmall : r < R*exp (-b)) (hσ : ∀ᶠ i in atTop, root l σ i ≤ r) :
    let estimates := fun i => m.lower i (data i) (σ i)
    Monotone (running estimates) ∧ (∀ n, running estimates n ≤ R*exp (-b)) ∧
      Tendsto (running estimates) atTop (𝓝 (R*exp (-b))) := by
  intro estimates
  have hc : ∀ i, estimates i ≤ R*exp (-b) := fun i =>
    finite_radius L m hb h₀ he (hs i) (h₁ i) (h₂ i) (herr i)
  have h := radius_recovery L m hb ha s t h₀ he hr
  have hl := hseq.elim h.1 fun ho => (h.2 ho).limsup_eq
  let V := fun i => max 0 (|data i| - σ i)
  have hv : (fun i => m.lower i (V i) 0) = estimates := by
    funext i
    have hV : 0 ≤ V i := le_max_left _ _
    simp only [Modes.lower,sub_zero,abs_of_nonneg hV,max_eq_right hV]
    rfl
  refine ⟨running_mono _,running_bound hc,?_⟩
  rw [← hv]
  exact running_limit L m (mul_pos m.radius (exp_pos _)) hs
    (by rw [← hv] at hc; exact hc)
    (fun _ hz hz' => clipped_exceeds L hl (data := data) herr hsmall hσ hz hz')

end TidalCamouflage
