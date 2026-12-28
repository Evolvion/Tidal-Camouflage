import TidalCamouflage.InterfaceReflection

/-!
# Rational reflection matrix at infinity

A rational selection of the reference solutions suffices even with a
nontrivial kernel. The reflection matrix converges entrywise at rate 1/ν,
with a symmetric orthogonal limit. The regularizing imaginary two-copy
problem in InterfaceProjection is used only via its real energy estimate.
-/

open Filter Matrix Polynomial
open scoped Topology

noncomputable section
namespace TidalCamouflage.Interface

theorem RatAtTop.comp_sq {f : ℝ → ℝ} (hf : RatAtTop f) :
    RatAtTop (fun ν => f (ν^2)) := by
  obtain ⟨p, q, hq, he⟩ := hf
  have ht := tendsto_pow_atTop (α := ℝ) (by decide : (2 : ℕ) ≠ 0)
  refine ⟨p.comp (X^2), q.comp (X^2), ?_, ?_⟩
  · intro hn
    obtain ⟨x, hx⟩ := (ht.eventually (q.eventually_atTop_not_isRoot hq)).exists
    apply hx
    have e := congrArg (eval x) hn
    simpa [eval_comp] using e
  · filter_upwards [ht.eventually he] with ν h
    simpa [eval_comp] using h

theorem RatAtTop.limit {f : ℝ → ℝ} (hf : RatAtTop f)
    (hb : ∀ᶠ ν in atTop, (f ν)^2 ≤ 2) :
    ∃ a : ℝ, Tendsto f atTop (𝓝 a) := by
  obtain ⟨p, q, hq, he⟩ := hf
  rcases lt_trichotomy p.degree q.degree with h | h | h
  · exact ⟨_, (p.div_tendsto_atTop_zero_of_degree_lt q h).congr' (EventuallyEq.symm he)⟩
  · exact ⟨_, (p.div_tendsto_atTop_leadingCoeff_div_of_degree_eq q h).congr'
      (EventuallyEq.symm he)⟩
  have hg := p.abs_div_tendsto_atTop_atTop_of_degree_gt q h hq
  obtain ⟨ν, h₁, h₂, h₃⟩ := (hb.and (he.and (hg.eventually (eventually_gt_atTop 2)))).exists
  rw [← h₂] at h₃
  exfalso
  nlinarith only [h₁, h₃, sq_abs (f ν)]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {M : ℝ → Matrix κ κ ℝ} {U : ℝ → Matrix ι κ ℝ}

/-- Select a rational output column by solving the real reference equations. -/
theorem rational_output
    (hs : ∀ᶠ t in atTop, (M t).IsSymm)
    (hM : ∀ i j, RatAtTop (fun t => M t i j))
    (hU : ∀ i j, RatAtTop (fun t => U t i j)) (f : ι → ℝ) :
    ∃ g : ℝ → ι → ℝ, (∀ i, RatAtTop (fun ν => g ν i)) ∧
      ∀ᶠ ν in atTop, Reflects (M (ν^2)) (U (ν^2)) ν f (g ν) := by
  let S := fun ν => reference (M (ν^2)) (U (ν^2)) ν
  let b := fun (ν : ℝ) => (2*ν) • ((U (ν^2))ᵀ *ᵥ f)
  have hg (i j : κ) : RatAtTop (fun t => ((U t)ᵀ * U t) i j) :=
    RatAtTop.sum (x := fun t k => U t k i * U t k j) Finset.univ
      fun k => (hU k i).mul (hU k j)
  have hS (i j) : RatAtTop (fun ν => S ν i j) :=
    (hM i j).comp_sq.add (RatAtTop.variable_t.mul (hg i j).comp_sq)
  have hb (i) : RatAtTop (fun ν => b ν i) :=
    ((RatAtTop.const 2).mul RatAtTop.variable_t).mul
      (RatAtTop.dot (x := fun ν j => U (ν^2) j i) (y := fun _ => f)
        (fun j => (hU j i).comp_sq) (fun _ => RatAtTop.const _))
  obtain ⟨_, _, he⟩ := reference_bound hs hM hU
  have hr : ∀ᶠ ν in atTop, ∃ z, S ν *ᵥ z = b ν := by
    filter_upwards [he] with ν h
    obtain ⟨g, ⟨h₁, _⟩, _⟩ := h f
    obtain ⟨z, _, hz⟩ := (reflects_iff ..).mp h₁
    exact ⟨z, hz⟩
  obtain ⟨z, hz, hz'⟩ := solveMatrix S b hS hb hr
  refine ⟨fun ν => U (ν^2) *ᵥ z ν - f, fun i => ?_, ?_⟩
  · exact (RatAtTop.dot (x := fun ν => U (ν^2) i) (y := z)
      (fun j => (hU i j).comp_sq) hz).sub (RatAtTop.const _)
  filter_upwards [hz'] with ν h
  exact (reflects_iff ..).mpr ⟨z ν, (add_sub_cancel _ _).symm, h⟩

theorem rational_reference
    (hs : ∀ᶠ t in atTop, (M t).IsSymm)
    (hM : ∀ i j, RatAtTop (fun t => M t i j))
    (hU : ∀ i j, RatAtTop (fun t => U t i j)) :
    ∃ Q : ℝ → Matrix ι ι ℝ, (∀ i j, RatAtTop (fun ν => Q ν i j)) ∧
      ∀ᶠ ν in atTop, (Q ν).IsSymm ∧ ∀ f g,
        Reflects (M (ν^2)) (U (ν^2)) ν f g ↔ g = Q ν *ᵥ f := by
  classical
  choose q hq hr using fun i => rational_output hs hM hU (Pi.single i 1)
  let Q := fun ν => Matrix.of fun i => q i ν
  refine ⟨Q, hq, ?_⟩
  obtain ⟨_, _, he⟩ := reference_bound hs hM hU
  have ht := tendsto_pow_atTop (α := ℝ) (by decide : (2 : ℕ) ≠ 0)
  filter_upwards [eventually_all.mpr hr, he, ht.eventually hs, eventually_gt_atTop 0]
    with ν h₁ h₂ h₃ h₄
  have eq (f g) (h : Reflects (M (ν^2)) (U (ν^2)) ν f g) : g = Q ν *ᵥ f := by
    ext i
    have e := reflection_reciprocity h₃ h₄ (h₁ i) h
    rw [single_dotProduct, one_mul] at e
    exact e
  constructor
  · ext i j
    have e := reflection_reciprocity h₃ h₄ (h₁ i) (h₁ j)
    rw [single_dotProduct, one_mul, dotProduct_single, mul_one] at e
    exact e
  intro f g
  refine ⟨eq f g, ?_⟩
  rintro rfl
  obtain ⟨g, ⟨h, _⟩, _⟩ := h₂ f
  rwa [← eq _ _ h]


theorem squared_norm_gap {M : Matrix κ κ ℝ} {U : Matrix ι κ ℝ}
    {ν C : ℝ} (hn : 0 < ν)
    (hp : ∀ a b, Port M U a b →
      ν^2 * |a ⬝ᵥ b| ≤ C * (ν^2 * (a ⬝ᵥ a) + b ⬝ᵥ b))
    {f g : ι → ℝ} (h : Reflects M U ν f g) :
    |f ⬝ᵥ f - g ⬝ᵥ g| ≤ (2*C/ν) * (f ⬝ᵥ f + g ⬝ᵥ g) := by
  have he := hp _ _ h
  have h₀ : (f+g) ⬝ᵥ (ν • (f-g)) = ν * (f ⬝ᵥ f - g ⬝ᵥ g) := by
    rw [dotProduct_smul, smul_eq_mul, add_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_comm g f]
    ring
  rw [h₀, abs_mul, abs_of_pos hn] at he
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    dotProduct_smul, smul_dotProduct, smul_eq_mul] at he
  rw [div_mul_eq_mul_div, le_div_iff₀ hn]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  linarith only [he]

theorem limit_isometry {Q : ℝ → Matrix ι ι ℝ} {L : Matrix ι ι ℝ}
    (hQ : ∀ i j, Tendsto (fun ν => Q ν i j) atTop (𝓝 (L i j))) {C : ℝ}
    (hgap : ∀ᶠ ν in atTop, ∀ f, |f ⬝ᵥ f - Q ν *ᵥ f ⬝ᵥ Q ν *ᵥ f| ≤
      (2*C/ν) * (f ⬝ᵥ f + Q ν *ᵥ f ⬝ᵥ Q ν *ᵥ f)) (f : ι → ℝ) :
    L *ᵥ f ⬝ᵥ L *ᵥ f = f ⬝ᵥ f := by
  have hm (i) : Tendsto (fun ν => (Q ν *ᵥ f) i) atTop (𝓝 ((L *ᵥ f) i)) :=
    tendsto_finsetSum (f := fun j ν => Q ν i j * f j) Finset.univ
      fun j _ => (hQ i j).mul_const (f j)
  have he : Tendsto (fun ν => Q ν *ᵥ f ⬝ᵥ Q ν *ᵥ f) atTop (𝓝 (L *ᵥ f ⬝ᵥ L *ᵥ f)) :=
    tendsto_finsetSum (f := fun j ν => (Q ν *ᵥ f) j * (Q ν *ᵥ f) j) Finset.univ
      fun j _ => (hm j).mul (hm j)
  have h₀ : Tendsto (fun ν : ℝ => 2*C / ν) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hle := le_of_tendsto_of_tendsto (he.const_sub (f ⬝ᵥ f)).abs
    (h₀.mul (he.const_add (f ⬝ᵥ f))) (hgap.mono fun _ h => h f)
  rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at hle
  exact hle.symm

theorem orthogonal_of_isometry [DecidableEq ι] {L : Matrix ι ι ℝ}
    (h : ∀ f, L *ᵥ f ⬝ᵥ L *ᵥ f = f ⬝ᵥ f) : Lᵀ * L = 1 := by
  have he (f g) : L *ᵥ f ⬝ᵥ L *ᵥ g = f ⬝ᵥ g := by
    have e := h (f+g)
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, add_dotProduct,
      dotProduct_add, dotProduct_add, dotProduct_comm g f, dotProduct_comm (L *ᵥ g) (L *ᵥ f)]
      at e
    linarith only [h f, h g, e]
  apply Matrix.ext_of_mulVec_single
  intro i
  ext j
  have e := he (Pi.single j 1) (Pi.single i 1)
  rw [← pull_dot, single_dotProduct, one_mul, single_dotProduct, one_mul, mulVec_mulVec] at e
  rw [one_mulVec]
  exact e

/-- Full rational high-frequency conclusion of the reflection proof.
The matrix Q represents all input/output pairs even in the singular case.
Its limit is orthogonal and the entrywise error is O(1/ν). -/
theorem orthogonal_limit [DecidableEq ι]
    (hs : ∀ᶠ t in atTop, (M t).IsSymm)
    (hM : ∀ i j, RatAtTop (fun t => M t i j))
    (hU : ∀ i j, RatAtTop (fun t => U t i j)) :
    ∃ (Q : ℝ → Matrix ι ι ℝ) (L : Matrix ι ι ℝ),
      (∀ i j, RatAtTop (fun ν => Q ν i j)) ∧ L.IsSymm ∧ Lᵀ * L = 1 ∧
      (∀ i j, ∃ D > (0 : ℝ), ∀ᶠ ν in atTop, ν * |Q ν i j - L i j| ≤ D) ∧
      ∀ᶠ ν in atTop, (Q ν).IsSymm ∧ ∀ f g,
        Reflects (M (ν^2)) (U (ν^2)) ν f g ↔ g = Q ν *ᵥ f := by
  obtain ⟨Q, hQ, hr⟩ := rational_reference hs hM hU
  obtain ⟨C, hc, hp⟩ := port_estimate hs hM hU
  have ht := tendsto_pow_atTop (α := ℝ) (by decide : (2 : ℕ) ≠ 0)
  have hb (i j) : ∀ᶠ ν in atTop, (Q ν i j)^2 ≤ 2 := by
    filter_upwards [hr, ht.eventually hp, eventually_ge_atTop (8*C)] with ν he he' hn
    have hν : 0 < ν := by linarith
    have hw := reflects_bound hc (by linarith : 4*C ≤ ν) he'
      ((he.2 (Pi.single j 1) _).mpr rfl)
    have hle := (sq_le_dot _ i).trans hw
    rw [mulVec_apply, dotProduct_single, mul_one, single_dotProduct, Pi.single_eq_same,
      one_mul, mul_one] at hle
    exact hle.trans (by linarith only [(div_le_one hν).mpr hn])
  choose a ha using fun i j => (hQ i j).limit (hb i j)
  let L : Matrix ι ι ℝ := Matrix.of a
  refine ⟨Q, L, hQ, ?_, ?_, ?_, hr⟩
  · ext i j
    exact tendsto_nhds_unique_of_eventuallyEq (ha j i) (ha i j)
      (hr.mono fun _ h => congrFun (congrFun h.1.eq i) j)
  · apply orthogonal_of_isometry
    apply limit_isometry (Q := Q) (C := C) ha
    filter_upwards [hr, ht.eventually hp, eventually_gt_atTop 0] with ν he he' hn
    intro f
    exact squared_norm_gap hn he' ((he.2 f _).mpr rfl)
  · intro i j
    apply ((hQ i j).sub (RatAtTop.const (L i j))).rate
    simpa [L] using (ha i j).sub_const (L i j)

end TidalCamouflage.Interface
