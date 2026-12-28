import TidalCamouflage.InterfaceCore

/-!
Sharpness at both growth thresholds and realization of the entire limiting
interval. The examples below use the same matrix relation as the main theorem.
-/

open Filter Matrix
open scoped Topology

noncomputable section
namespace TidalCamouflage.Interface

variable {α : Type*} {l : Filter α} {ν y : α → ℝ}

/-- The one-dimensional response. -/
def scalar (r : ℝ) : Matrix Unit Unit ℝ := Matrix.of fun _ _ => r

def stiffness (m : ℝ) : Matrix (Option Empty) (Option Empty) ℝ := Matrix.of fun _ _ => m

def coupling (p : ℝ) : Matrix Unit (Option Empty) ℝ := Matrix.of fun _ _ => p

theorem scalar_law (m p r a ξ : ℝ) :
    Allowed (stiffness m) (coupling p) (scalar r) a ξ ↔ ξ = (m+p^2*r)*a := by
  constructor
  · rintro ⟨z, rfl, h⟩
    have e := congrFun h none
    simp [mulVec, dotProduct, stiffness, coupling, scalar,
      Matrix.mul_apply] at e
    change (m+p*r*p)*z none = ξ at e
    linarith
  · intro h
    refine ⟨fun _ => a, rfl, ?_⟩
    ext j
    cases j with
    | none =>
      simp [mulVec, dotProduct, stiffness, coupling, scalar,
        Matrix.mul_apply]
      linarith
    | some j => exact isEmptyElim j

def cross : Matrix (Option Unit) (Option Unit) ℝ :=
  Matrix.of fun i j => i.elim (j.elim 0 (fun _ => 1)) (fun _ => j.elim 1 (fun _ => -1))

def auxiliary : Matrix Unit (Option Unit) ℝ :=
  Matrix.of fun _ j => j.elim 0 (fun _ => 1)

theorem cross_symm : cross.IsSymm := by
  ext i j
  cases i <;> cases j <;> rfl

theorem auxiliary_law (r a ξ : ℝ) :
    Allowed cross auxiliary (scalar r) a ξ ↔ a+(r-1)*ξ = 0 := by
  constructor
  · rintro ⟨z, rfl, h⟩
    have e := congrFun h none
    have f := congrFun h (some ())
    simp [mulVec, dotProduct, Fintype.sum_option, cross, auxiliary, scalar,
      Matrix.mul_apply] at e f
    subst ξ
    linarith
  · intro h
    refine ⟨pack a (fun _ => ξ), rfl, ?_⟩
    ext i
    cases i <;> simp [mulVec, dotProduct, Fintype.sum_option, cross, auxiliary, scalar,
      Matrix.mul_apply, pack]
    linarith

/-- At the lower threshold the unloaded auxiliary inverse can be singular.
The relation itself is still well-defined. -/
theorem vertical_law (a ξ : ℝ) : Allowed cross auxiliary (scalar 1) a ξ ↔ a = 0 := by
  simp [auxiliary_law]

theorem upper_target (t y a ξ : ℝ) :
    Allowed (stiffness (-t)) (coupling 1) (scalar (t+y)) a ξ ↔ ξ = y*a := by
  rw [scalar_law]
  ring_nf

theorem lower_target {y : ℝ} (hy : y ≠ 0) (a ξ : ℝ) :
    Allowed cross auxiliary (scalar (1-1/y)) a ξ ↔ ξ = y*a := by
  rw [auxiliary_law]
  field_simp
  constructor <;> intro h <;> linarith

/-- Both counterexamples track an arbitrary target of the tuned slope's order.
The laws are positive eventually, with Y/t → 1 and Y → 1 respectively. -/
theorem tuned_counterexamples (hν : Tendsto ν l atTop)
    (hy : Tendsto (fun i => y i / ν i) l (𝓝 (-1))) :
    Tendsto (fun i => ((ν i)^2+y i)/(ν i)^2) l (𝓝 1) ∧
    Tendsto (fun i => 1-1/y i) l (𝓝 1) ∧
    ∀ᶠ i in l, 0 < (ν i)^2+y i ∧ 0 < 1-1/y i ∧
      ∀ a ξ, (Allowed (stiffness (-(ν i)^2)) (coupling 1)
        (scalar ((ν i)^2+y i)) a ξ ↔ ξ = y i*a) ∧
        (Allowed cross auxiliary (scalar (1-1/y i)) a ξ ↔ ξ = y i*a) := by
  have ht : Tendsto (fun i => ((ν i)^2+y i)/(ν i)^2) l (𝓝 1) := by
    have h := (hy.div_atTop hν).const_add 1
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [hν.eventually (eventually_gt_atTop 0)] with i hi
    field_simp
  have h₀ : Tendsto (fun i => 1-1/y i) l (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hν).div hy
      (by norm_num : (-1 : ℝ) ≠ 0)
    have h' := h.const_sub (1 : ℝ)
    simp only [zero_div, sub_zero] at h'
    apply h'.congr'
    filter_upwards [hν.eventually (eventually_gt_atTop 0)] with i hi
    change 1 - (1/ν i)/(y i/ν i) = _
    rw [div_div_div_cancel_right₀ hi.ne']
  refine ⟨ht, h₀, ?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds zero_lt_one),
    h₀.eventually (lt_mem_nhds zero_lt_one), hy.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
    hν.eventually (eventually_gt_atTop 0)] with i h₁ h₂ h₃ h₄
  have h₅ : y i < 0 := by simpa using (div_lt_iff₀ h₄).mp h₃
  have h₆ : 0 < (ν i)^2+y i := by simpa using (lt_div_iff₀ (sq_pos_of_pos h₄)).mp h₁
  exact ⟨h₆, h₂,
    fun a ξ => ⟨upper_target _ _ a ξ, lower_target h₅.ne a ξ⟩⟩


theorem scalar_growth (hν : Tendsto ν l atTop) :
    CoreGrowth l ν (fun i => scalar (ν i)) := by
  have he (r : ℝ) (u : Unit → ℝ) : u ⬝ᵥ scalar r *ᵥ u = r * (u ⬝ᵥ u) := by
    simp [dotProduct, mulVec, scalar]
    ring
  constructor
  · exact Eventually.of_forall fun _ => by ext; rfl
  · intro C _
    filter_upwards [hν.eventually (eventually_ge_atTop C)] with i hi
    intro u
    rw [he]
    exact mul_le_mul_of_nonneg_right hi (dot_nonneg _)
  · intro C hc
    filter_upwards [hν.eventually (eventually_ge_atTop C)] with i hi
    intro u
    rw [he, ← mul_assoc, sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hi (hc.le.trans hi)) (dot_nonneg _)

theorem scalar_line {ν m p c : ℝ} (hc : 0 < c) (he : (m+p^2*ν)*c = ν*(1-c)) :
    BoundaryLine (stiffness m) (coupling p) (scalar ν) ν c := by
  intro a ξ
  rw [scalar_law]
  constructor
  · intro h
    refine ⟨a/c, (div_mul_cancel₀ _ hc.ne').symm, ?_⟩
    rw [mul_assoc, ← he, h]
    field_simp
  · rintro ⟨s, rfl, rfl⟩
    rw [mul_assoc, ← he]
    ring

/-- Every limiting value in the predicted interval occurs with a single
scalar response and no auxiliary variables. The zero endpoint uses M₀=t. -/
theorem sharp_interval (hν : Tendsto ν l atTop) {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (m : ℝ → ℝ) (p : ℝ) (c : α → ℝ),
      RatAtTop m ∧ CoreGrowth l ν (fun i => scalar (ν i)) ∧ Tendsto c l (𝓝 d) ∧
        ∀ᶠ i in l, BoundaryLine (stiffness (m ((ν i)^2))) (coupling p)
          (scalar (ν i)) (ν i) (c i) := by
  rcases hd.1.eq_or_lt with h | h
  · subst d
    refine ⟨id, 0, fun i => 1/(1+ν i), RatAtTop.variable_t, scalar_growth hν,
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ hν), ?_⟩
    filter_upwards [hν.eventually (eventually_gt_atTop 0)] with i hi
    apply scalar_line (by positivity)
    dsimp only [id]
    field_simp
    ring
  refine ⟨fun _ => 0, Real.sqrt ((1-d)/d), fun _ => d, RatAtTop.const _,
    scalar_growth hν, tendsto_const_nhds, Eventually.of_forall fun i => ?_⟩
  apply scalar_line h
  rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hd.2) h.le)]
  field_simp
  ring

end TidalCamouflage.Interface
