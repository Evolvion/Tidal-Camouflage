import TidalCamouflage.Gap

/-!
Theorem 2. The normalized change from a clamped inner edge lies in a
sharp universal interval. Its size relative to the measured Love number
is exponentially small at every rate below the mantle thickness.
-/

noncomputable section
namespace TidalCamouflage

open MeasureTheory Set Real Filter Sampling Transfer Interface
open scoped Topology

variable {l : ℕ → ℕ} {R b k : ℝ} {K : ℝ → ℝ} {c : ℕ → ℝ}
    {m : Modes l R} {A : Layer K b k}

def effect (m : Modes l R) (A : Layer K b k) (c : ℕ → ℝ) (i : ℕ) :=
  (response m A c i - response m A 0 i) / (R * exp (-b)) ^ power (l i)

def Band (l : ℕ → ℕ) (Z : ℕ → ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ i in atTop, -D / nu (l i) ≤ Z i ∧ Z i ≤ 1 + D / nu (l i)

theorem effect_error (L : Degrees l) (m : Modes l R) (A : Layer K b k)
    (hc : ∀ᶠ i in atTop, |2*c i-1| ≤ 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop, |effect m A c i - c i| ≤ B / nu (l i) := by
  have hc' : ∀ᶠ i in atTop, |2*(0 : ℕ → ℝ) i-1| ≤ 2 :=
    Eventually.of_forall fun _ => by norm_num
  obtain ⟨B,hB,he⟩ := across L m A (propagates_outward l A c)
    (propagates_outward l A 0) hc hc'
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [he,hc] with i hi h
  obtain ⟨f,hf,hy⟩ := hi
  have hp := m.radius
  have hb : |c i| ≤ 2 := by rw [abs_le]; constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]
  have hid : effect m A c i - c i = c i*(f-1) := by
    simp only [Pi.sub_apply,Pi.zero_apply,sub_zero] at hy
    unfold effect response
    rw [hy]
    field_simp
  rw [hid,abs_mul,mul_div_assoc]
  exact mul_le_mul hb hf (abs_nonneg _) (by norm_num)

theorem effect_band (L : Degrees l) (m : Modes l R) (A : Layer K b k)
    {C : ℝ} (hC : 0 < C) (hc : ∀ᶠ i in atTop, |2*c i-1| ≤ 1+C/nu (l i))
    (h₂ : ∀ᶠ i in atTop, |2*c i-1| ≤ 2) : Band l (effect m A c) := by
  obtain ⟨B,hB,he⟩ := effect_error L m A h₂
  refine ⟨C/2+B,by positivity,?_⟩
  filter_upwards [he,hc] with i hi h
  rw [neg_div,add_div,div_right_comm C 2]
  constructor <;> linarith [(abs_le.mp hi).1,(abs_le.mp hi).2,(abs_le.mp h).1,(abs_le.mp h).2]

/-- The clamped response is a relative reference without any assumption on
the order to which the density vanishes at the surface. -/
theorem relative_effect (L : Degrees l) (S : Surface m A)
    (h : Band l (effect m A c)) (d : ℝ) (hd : d < b) :
    ∀ᶠ i in atTop, |response m A c i / response m A 0 i - 1| ≤
      exp (-d * rate (l i)) := by
  obtain ⟨B,hB,he⟩ := h
  have hR := m.radius
  filter_upwards [he,L.nu_tendsto.eventually (eventually_ge_atTop B),
    S.visible L clamped_bounded (b-d) (sub_pos.mpr hd) 2 (by norm_num)] with i hi hn hv
  have hp := lt_of_lt_of_le (by positivity) hv
  have hν := nu_pos (L.valid i)
  have hc : |effect m A c i| ≤ 2 := by
    rw [abs_le]
    rw [neg_div] at hi
    constructor <;> linarith [hi.1,hi.2,(div_le_one hν).mpr hn]
  rw [effect,abs_div,abs_of_pos (by positivity : 0 < (R*exp (-b))^power (l i))] at hc
  rw [← div_self hp.ne',← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply ((div_le_iff₀ (by positivity)).mp hc).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (exp_pos _).le)
  rw [mul_pow,← exp_nat_mul]
  have hw : (power (l i) : ℝ)* -b ≤ -b * rate (l i) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonpos_left (rate_le_power (L.valid i)) (neg_nonpos.mpr A.depth.le)
  calc
    _ ≤ 2 * (R ^ power (l i) * exp (-b * rate (l i))) := by gcongr
    _ = _ := by
      rw [show -b * rate (l i) = -d*rate (l i) + -(b-d)*rate (l i) by ring,exp_add]
      ring

/-- All conclusions for a single interface and its entire line of reduced
boundary data. The constant in the final bound is independent of degree. -/
theorem core_theorem {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : ℝ → Matrix (Option κ) (Option κ) ℝ}
    {P : ℝ → Matrix ι (Option κ) ℝ} {Y : ℕ → Matrix ι ι ℝ}
    (L : Degrees l) (S : Surface m A) (hs : ∀ᶠ t in atTop, (M t).IsSymm)
    (hM : ∀ i j, RatAtTop (fun t => M t i j))
    (hP : ∀ i j, RatAtTop (fun t => P t i j))
    (hy : CoreGrowth atTop (fun i => nu (l i)) Y) :
    ∃ c : ℕ → ℝ,
      (∀ᶠ i in atTop, BoundaryLine (M (nu (l i)^2)) (P (nu (l i)^2)) (Y i) (nu (l i)) (c i)) ∧
      (∀ᶠ i in atTop, 0 < response m A c i) ∧
      Tendsto (root l (response m A c)) atTop (𝓝 R) ∧ Band l (effect m A c) ∧
      ∀ d : ℝ, d < b → ∀ᶠ i in atTop, |response m A c i / response m A 0 i - 1| ≤
        exp (-d * rate (l i)) := by
  obtain ⟨C,hC,c,hc⟩ := reflection_on_sequence hs hM hP L.nu_tendsto hy
  have h₂ := hc.mono fun _ hi => hi.2.2
  obtain ⟨hp,hr⟩ := S.law L (c := c) ⟨2,h₂⟩
  have hb := effect_band L m A hC (hc.mono fun _ hi => hi.2.1) h₂
  exact ⟨c,hc.mono fun _ hi => hi.1,hp,hr,hb,relative_effect L S hb⟩

/-- Every point of the limiting band is attained for this same mantle
and exterior. This realizes the normalized Love contrast itself. -/
theorem sharp_band (L : Degrees l) (m : Modes l R) (A : Layer K b k)
    {d : ℝ} (hd : d ∈ Icc (0:ℝ) 1) :
    ∃ (m₀ : ℝ → ℝ) (p : ℝ) (c : ℕ → ℝ),
      RatAtTop m₀ ∧ CoreGrowth atTop (fun i => nu (l i)) (fun i => scalar (nu (l i))) ∧
      (∀ᶠ i in atTop, BoundaryLine (stiffness (m₀ (nu (l i)^2))) (coupling p)
        (scalar (nu (l i))) (nu (l i)) (c i)) ∧ Tendsto (effect m A c) atTop (𝓝 d) := by
  obtain ⟨m₀,p,c,hr,hg,ht,he⟩ := sharp_interval L.nu_tendsto hd
  refine ⟨m₀,p,c,hr,hg,he,?_⟩
  have hc : ∀ᶠ i in atTop, |2*c i-1| ≤ 2 := by
    filter_upwards [ht.eventually (lt_mem_nhds (show -(1/2:ℝ) < d by linarith [hd.1])),
      ht.eventually (gt_mem_nhds (show d < 3/2 by linarith [hd.2]))] with i hl hu
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨B,hB,h⟩ := effect_error L m A hc
  have hlim : Tendsto (fun i => B / nu (l i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop L.nu_tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun i => c i - B / nu (l i)) atTop (𝓝 d) by simpa using ht.sub hlim)
    (show Tendsto (fun i => c i + B / nu (l i)) atTop (𝓝 d) by simpa using ht.add hlim)
  · filter_upwards [h] with i hi
    linarith [(abs_le.mp hi).1]
  · filter_upwards [h] with i hi
    linarith [(abs_le.mp hi).2]

end TidalCamouflage
