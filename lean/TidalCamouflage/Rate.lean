import TidalCamouflage.Support
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Recover an isotropic radius from an observable contrast with the
multiplicative error of the transmission law. Multiplicative errors
are kept outside signed, potentially vanishing data.
-/

noncomputable section
namespace TidalCamouflage

open Real Filter
open scoped Topology

/-- The measured degree is ℓ, the exterior power is 2ℓ+1 and the
positive Laplace rate is 2ν. -/
def nu (l : ℕ) : ℝ := √(((l : ℝ)-1)*(l+2))
def power (l : ℕ) : ℕ := 2*l+1
def rate (l : ℕ) : ℝ := 2*nu l

/-- A list of distinct measured angular degrees. -/
structure Degrees (l : ℕ → ℕ) : Prop where
  valid : ∀ i, 2 ≤ l i
  increasing : StrictMono l

/-- The summability test is only needed for sign-indefinite differences. -/
def Divergent (l : ℕ → ℕ) : Prop := ¬ Summable fun i => (l i : ℝ)⁻¹

variable {l : ℕ → ℕ} {a b : ℕ}

theorem nu_sq (h : 2 ≤ a) : nu a ^ 2 = ((a:ℝ)-1)*(a+2) := by
  have ha : (2:ℝ) ≤ a := by exact_mod_cast h
  exact sq_sqrt (mul_nonneg (by linarith) (by linarith))

theorem nu_pos (h : 2 ≤ a) : 0 < nu a := by
  have ha : (2:ℝ) ≤ a := by exact_mod_cast h
  exact Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))

theorem dispersion (h : 2 ≤ a) : (power a : ℝ)^2 = 4*nu a^2 + 9 := by
  rw [nu_sq h, power]
  push_cast
  ring

theorem rate_le_power (h : 2 ≤ a) : rate a ≤ (power a : ℝ) := by
  have hx : (0:ℝ) ≤ power a := by positivity
  unfold rate
  nlinarith [dispersion h, nu_pos h]

theorem nu_gap (ha : 2 ≤ a) (hab : a < b) :
    ((b-a : ℕ):ℝ) ≤ nu b - nu a := by
  have hb : 2 ≤ b := ha.trans hab.le
  have h : (a:ℝ) < b := by exact_mod_cast hab
  have h₀ : nu a ≤ (a:ℝ) + 1/2 := by nlinarith [nu_sq ha, nu_pos ha]
  rw [Nat.cast_sub hab.le, le_sub_iff_add_le]
  have h₁ : ((b:ℝ)-a+nu a)^2 ≤ nu b^2 := by
    nlinarith [nu_sq ha, nu_sq hb, mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr h₀)]
  nlinarith [nu_pos hb, nu_pos ha]

theorem Degrees.spaced (L : Degrees l) : Sampling.Spaced (rate ∘ l) := by
  intro i j hij
  have hr : j-i ≤ l j - l i := by
    have hadd (m : ℕ) : l i + m ≤ l (i + m) := by
      induction m with
      | zero => simp
      | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (L.increasing (by omega)))
    have := hadd (j-i)
    rw [show i+(j-i)=j by omega] at this
    omega
  have hc : ((j-i : ℕ) : ℝ) ≤ ((l j-l i : ℕ) : ℝ) := by exact_mod_cast hr
  have hn := nu_gap (L.valid i) (L.increasing hij)
  simp only [Function.comp_apply, rate]
  linarith [(show 0 ≤ ((j-i : ℕ) : ℝ) by positivity)]

theorem Degrees.rate_pos (L : Degrees l) (i : ℕ) : 0 < (rate ∘ l) i :=
  mul_pos (by norm_num) (nu_pos (L.valid i))

theorem Degrees.rate_tendsto (L : Degrees l) : Tendsto (rate ∘ l) atTop atTop :=
  L.spaced.tendsto L.rate_pos

theorem Degrees.nu_tendsto (L : Degrees l) : Tendsto (fun i => nu (l i)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [L.rate_tendsto.eventually (eventually_ge_atTop (2*b))] with i hi
  simp only [Function.comp_apply, rate] at hi
  linarith

theorem Degrees.power_tendsto (L : Degrees l) :
    Tendsto (fun i => (power (l i) : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun i => rate_le_power (L.valid i)) L.rate_tendsto

theorem Degrees.rate_divergent (L : Degrees l) (h : Divergent l) :
    ¬ Summable fun i => ((rate ∘ l) i)⁻¹ := by
  intro H
  refine h (Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (H.mul_left 3))
  intro i
  have h₁ : (2:ℝ) ≤ l i := by exact_mod_cast L.valid i
  have h₂ : (0:ℝ) < l i := by linarith
  have h₃ := L.rate_pos i
  have h₄ : (rate ∘ l) i ≤ 3 * (l i : ℝ) := by
    apply (rate_le_power (L.valid i)).trans
    unfold power
    push_cast
    linarith
  field_simp
  linarith

theorem even_degrees : Degrees (fun i => 2*(i+1)) :=
  ⟨by intro i; omega, by intro i j h; dsimp; omega⟩

theorem even_divergent : Divergent (fun i => 2*(i+1)) := by
  intro h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine (h.mul_left (2:ℝ)).congr ?_
  intro n
  push_cast
  field_simp

/-- The measured root uses an absolute value, including at a zero of a
signed contrast. -/
def root (l : ℕ → ℕ) (Y : ℕ → ℝ) (i : ℕ) : ℝ :=
  |Y i| ^ (power (l i) : ℝ)⁻¹

/-- At sufficiently large degrees the transmission factor multiplying
the difference of the *reflections* is between 1/4 and 1. Its leading
value is 1/2, since the transfer uses c = (1+R)/2. -/
def Transmitted (l : ℕ → ℕ) (R : ℝ) (X Y : ℕ → ℝ) : Prop :=
  ∀ᶠ i in atTop, ∃ f ∈ Set.Icc (1/4:ℝ) 1, Y i = R ^ power (l i) * X i * f

variable {R : ℝ} {X Y : ℕ → ℝ}

theorem Transmitted.upper (H : Transmitted l R X Y) (L : Degrees l)
    (hR : 0 < R) (hX : ∀ᶠ i in atTop, |X i| ≤ 2) {y : ℝ} (hy : R < y) :
    ∀ᶠ i in atTop, root l Y i < y := by
  have ht := tendsto_inv_atTop_zero.comp L.power_tendsto
  have hc : Tendsto (fun i => R * (2:ℝ) ^ (power (l i) : ℝ)⁻¹) atTop (𝓝 R) := by
    simpa using (tendsto_const_nhds (x := R)).mul
      ((tendsto_const_nhds (x := (2:ℝ))).rpow ht (Or.inl (by norm_num)))
  filter_upwards [H,hX,hc.eventually (gt_mem_nhds hy)] with i hi hb he
  obtain ⟨f,⟨hf,hu⟩,hv⟩ := hi
  refine lt_of_le_of_lt ?_ he
  have hn : power (l i) ≠ 0 := by unfold power; omega
  unfold root
  rw [hv, abs_mul, abs_mul, abs_pow, abs_of_pos hR, abs_of_pos (show 0 < f by linarith),
    mul_assoc, Real.mul_rpow (by positivity) (by positivity), Real.pow_rpow_inv_natCast hR.le hn]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (by nlinarith [abs_nonneg (X i)]) (by positivity)) hR.le

theorem root_lower (L : Degrees l) (hR : 0 < R) {d f : ℝ} {i : ℕ} (hd : 0 < d)
    (hf : 1/4 ≤ f) (hy : Y i = R ^ power (l i) * X i * f)
    (hx : 4 * exp (-d * rate (l i)) ≤ |X i|) :
    R * exp (-d) ≤ root l Y i := by
  have hn : power (l i) ≠ 0 := by unfold power; omega
  have he : exp (-d) ^ power (l i) ≤ exp (-d*rate (l i)) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    nlinarith [rate_le_power (L.valid i)]
  have he' : exp (-d) ^ power (l i) ≤ |X i| * f := by
    nlinarith [abs_nonneg (X i)]
  rw [← Real.pow_rpow_inv_natCast (show 0 ≤ R * exp (-d) by positivity) hn, root]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  rw [mul_pow,hy,abs_mul,abs_mul,abs_pow,abs_of_pos hR,abs_of_pos (show 0 < f by linarith),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left he' (by positivity)

theorem Transmitted.limsup (H : Transmitted l R X Y) (L : Degrees l)
    (hR : 0 < R) (hb : ∀ᶠ i in atTop, |X i| ≤ 2)
    (hl : ∀ d : ℝ, 0 < d → ∃ᶠ i in atTop, 4 * exp (-d * rate (l i)) ≤ |X i|) :
    Filter.limsup (root l Y) atTop = R := by
  have hB := isBoundedUnder_of_eventually_le
    ((H.upper L hR hb (show R < R + 1 by linarith)).mono fun _ hv => hv.le)
  have hc := isCoboundedUnder_le_of_eventually_le atTop
    (f := root l Y) (x := 0) (Eventually.of_forall fun i => by unfold root; positivity)
  refine le_antisymm ((limsup_le_iff hc hB).mpr fun _ hy => H.upper L hR hb hy) ?_
  have hlim : Tendsto (fun d : ℝ => R * exp (-d)) (𝓝[>] 0) (𝓝 R) := by
    have hcont : Continuous fun d : ℝ => R * exp (-d) := by fun_prop
    simpa using (hcont.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with d hd
  refine le_limsup_of_frequently_le (((hl d hd).and_eventually H).mono ?_) hB
  rintro i ⟨hx,f,hf,hy⟩
  exact root_lower L hR hd hf.1 hy hx

theorem Transmitted.tendsto (H : Transmitted l R X Y) (L : Degrees l)
    (hR : 0 < R) (hb : ∀ᶠ i in atTop, |X i| ≤ 2)
    (hl : ∀ d : ℝ, 0 < d → ∀ᶠ i in atTop, 4 * exp (-d * rate (l i)) ≤ |X i|) :
    Tendsto (root l Y) atTop (𝓝 R) := by
  refine tendsto_order.mpr ⟨?_, fun _ hy => H.upper L hR hb hy⟩
  intro y hy
  have hlim : Tendsto (fun d : ℝ => R * exp (-d)) (𝓝[>] 0) (𝓝 R) := by
    have hcont : Continuous fun d : ℝ => R * exp (-d) := by fun_prop
    simpa using (hcont.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hdy⟩ := (hpos.and (hlim.eventually (lt_mem_nhds hy))).exists
  filter_upwards [hl d hd,H] with i hx hi
  obtain ⟨f,hf,he⟩ := hi
  exact lt_of_lt_of_le hdy (root_lower L hR hd hf.1 he hx)

/-- The signed local kernel may be contaminated by an arbitrary
exponentially small terminal contribution. -/
theorem signed_radius (L : Degrees l) (hdiv : Divergent l)
    (H : Transmitted l R X Y) (hR : 0 < R)
    (hb : ∀ᶠ i in atTop, |X i| ≤ 2)
    {a C E : ℝ} {F : ℝ → ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hf : IntervalIntegrable F MeasureTheory.volume 0 a)
    (hF : ∀ x ∈ Set.Icc 0 a, |F x| ≤ C) (hstart : Sampling.StartsAtZero a F)
    (he : ∀ᶠ i in atTop, |X i - Sampling.sample a F (rate (l i))| ≤ E * exp (-rate (l i)*a)) :
    Filter.limsup (root l Y) atTop = R := by
  apply H.limsup L hR hb
  intro d hd
  have hm := Sampling.local_support L.rate_pos L.spaced (L.rate_divergent hdiv) ha hf hC hF
    hstart (show 0 ≤ 4 + E by linarith) (lt_min hd ha)
  refine (hm.and_eventually he).mono ?_
  rintro i ⟨hi,herr⟩
  let r := rate (l i)
  have hr : 0 < r := L.rate_pos i
  have h₁ : exp (-d*r) ≤ exp (-min d a*r) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left d a])
  have h₂ : exp (-r*a) ≤ exp (-min d a*r) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right d a])
  have h₃ : |Sampling.sample a F r| ≤ |X i| + |X i - Sampling.sample a F r| := by
    simpa only [sub_sub_cancel] using abs_sub (X i) (X i - Sampling.sample a F r)
  change (4+E) * exp (-min d a*r) < |Sampling.sample a F r| at hi
  change |X i - Sampling.sample a F r| ≤ E * exp (-r*a) at herr
  change 4 * exp (-d*r) ≤ _
  nlinarith

end TidalCamouflage
