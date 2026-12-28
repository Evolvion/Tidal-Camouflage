import TidalCamouflage.InterfaceCore

/-!
# The reference reflection, including singular matrices

These lemmas recover the full unloaded reference map from the real port
estimate. No rank condition is imposed on the auxiliary matching law.
-/

open Filter Matrix

noncomputable section
namespace TidalCamouflage.Interface

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {M : Matrix κ κ ℝ} {U : Matrix ι κ ℝ} {ν C : ℝ}

/-- The exact reflection relation, before imposing a physical core. -/
def Reflects (M : Matrix κ κ ℝ) (U : Matrix ι κ ℝ) (ν : ℝ)
    (f g : ι → ℝ) : Prop := Port M U (f+g) (ν • (f-g))

def reference (M : Matrix κ κ ℝ) (U : Matrix ι κ ℝ) (ν : ℝ) :=
  M + ν • (Uᵀ * U)

omit [Fintype κ] in
theorem reference_symm (hM : M.IsSymm) (U : Matrix ι κ ℝ) (ν : ℝ) :
    (reference M U ν).IsSymm := by
  apply hM.add
  rw [IsSymm, transpose_smul, transpose_mul, transpose_transpose]

theorem reference_zero {z : κ → ℝ} (hz : reference M U ν *ᵥ z = 0) :
    M *ᵥ z = Uᵀ *ᵥ ((-ν) • (U *ᵥ z)) := by
  rw [reference, add_mulVec, smul_mulVec, ← mulVec_mulVec] at hz
  rw [mulVec_smul, neg_smul]
  exact eq_neg_of_add_eq_zero_left hz

theorem kernel_invisible (hc : 0 < C) (hn : 4*C ≤ ν)
    (hp : ∀ a b, Port M U a b →
      ν^2 * |a ⬝ᵥ b| ≤ C * (ν^2 * (a ⬝ᵥ a) + b ⬝ᵥ b)) (z : κ → ℝ) :
    reference M U ν *ᵥ z = 0 ↔ U *ᵥ z = 0 ∧ M *ᵥ z = 0 := by
  constructor
  · intro hz
    have hm := reference_zero hz
    have h := hp (U *ᵥ z) ((-ν) • (U *ᵥ z)) ⟨z, rfl, hm⟩
    have hν : 0 < ν := by linarith
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, abs_mul, abs_neg,
      abs_of_pos hν, abs_of_nonneg (dot_nonneg _)] at h
    have hu : U *ᵥ z = 0 := by
      apply dot_zero
      apply le_of_mul_le_mul_left _ (show 0 < ν^2 * (ν-2*C) from
        mul_pos (sq_pos_of_pos hν) (by linarith))
      linarith only [h]
    exact ⟨hu, by simpa [hu] using hm⟩
  · rintro ⟨hu, hm⟩
    rw [reference, add_mulVec, smul_mulVec, ← mulVec_mulVec, hu, hm]
    simp

theorem reflects_iff (f g : ι → ℝ) :
    Reflects M U ν f g ↔ ∃ z, U *ᵥ z = f+g ∧
      reference M U ν *ᵥ z = (2*ν) • (Uᵀ *ᵥ f) := by
  unfold Reflects Port
  apply exists_congr
  intro z
  apply and_congr_right
  intro hz
  rw [reference, add_mulVec, smul_mulVec, ← mulVec_mulVec, hz, mulVec_add,
    mulVec_smul, mulVec_sub, ← eq_sub_iff_add_eq, two_mul, add_smul, smul_add, smul_sub]
  abel_nf

theorem reflects_exists (hM : M.IsSymm)
    (hk : ∀ z, reference M U ν *ᵥ z = 0 ↔ U *ᵥ z = 0 ∧ M *ᵥ z = 0)
    (f : ι → ℝ) : ∃ g, Reflects M U ν f g := by
  have hr : ∃ z, reference M U ν *ᵥ z = (2*ν) • (Uᵀ *ᵥ f) := by
    apply range_test
    intro d hd
    have hz : reference M U ν *ᵥ d = 0 := by
      apply dot_zero
      exact le_of_eq ((symm_dot (reference_symm hM U ν) _ _).trans (hd _))
    rw [dotProduct_smul, pull_dot, ((hk d).mp hz).1, zero_dotProduct, smul_zero]
  obtain ⟨z, hz⟩ := hr
  exact ⟨U *ᵥ z - f, (reflects_iff ..).mpr ⟨z, (add_sub_cancel _ _).symm, hz⟩⟩

theorem reflects_unique
    (hk : ∀ z, reference M U ν *ᵥ z = 0 ↔ U *ᵥ z = 0 ∧ M *ᵥ z = 0)
    {f g g' : ι → ℝ} (h : Reflects M U ν f g) (h' : Reflects M U ν f g') : g = g' := by
  obtain ⟨z, hz, hr⟩ := (reflects_iff ..).mp h
  obtain ⟨z', hz', hr'⟩ := (reflects_iff ..).mp h'
  have he : reference M U ν *ᵥ (z-z') = 0 := by rw [mulVec_sub, hr, hr', sub_self]
  have hu := ((hk _).mp he).1
  rw [mulVec_sub, hz, hz', sub_eq_zero, add_right_inj] at hu
  exact hu

theorem reflects_bound (hc : 0 < C) (hn : 4*C ≤ ν)
    (hp : ∀ a b, Port M U a b →
      ν^2 * |a ⬝ᵥ b| ≤ C * (ν^2 * (a ⬝ᵥ a) + b ⬝ᵥ b))
    {f g : ι → ℝ} (h : Reflects M U ν f g) :
    g ⬝ᵥ g ≤ (1 + 8*C/ν) * (f ⬝ᵥ f) := by
  have he := (mul_le_mul_of_nonneg_left (neg_le_abs _) (sq_nonneg ν)).trans
    (hp _ _ h)
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, dotProduct_comm g f] at he
  apply wave_bound hc hn (dot_nonneg _)
  have hn' : 0 < ν := by linarith
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn')
  linarith only [he]


theorem reflection_reciprocity (hM : M.IsSymm) (hn : 0 < ν)
    {f g f' g' : ι → ℝ} (h : Reflects M U ν f g) (h' : Reflects M U ν f' g') :
    f ⬝ᵥ g' = g ⬝ᵥ f' := by
  have he := Port.reciprocal h h' hM
  rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    mul_right_inj' hn.ne'] at he
  simp only [add_dotProduct, dotProduct_sub, dotProduct_comm f' f, dotProduct_comm f' g,
    dotProduct_comm g' f, dotProduct_comm g' g] at he
  linarith only [he]

/-- Every input has a unique reflected output. The norm estimate is in
squared Euclidean norm and holds simultaneously for all incident traces. -/
theorem reference_bound
    {M : ℝ → Matrix κ κ ℝ} {U : ℝ → Matrix ι κ ℝ}
    (hs : ∀ᶠ t in atTop, (M t).IsSymm)
    (hM : ∀ i j, RatAtTop (fun t => M t i j))
    (hU : ∀ i j, RatAtTop (fun t => U t i j)) :
    ∃ C > (0 : ℝ), ∀ᶠ ν in atTop, ∀ f, ∃! g,
      Reflects (M (ν^2)) (U (ν^2)) ν f g ∧
        g ⬝ᵥ g ≤ (1+C/ν) * (f ⬝ᵥ f) := by
  obtain ⟨C, hc, hp⟩ := port_estimate hs hM hU
  have ht := tendsto_pow_atTop (α := ℝ) (by decide : (2 : ℕ) ≠ 0)
  refine ⟨8*C, by positivity, ?_⟩
  filter_upwards [ht.eventually hs, ht.eventually hp, eventually_ge_atTop (4*C)]
    with ν hs' hp' hn
  intro f
  have hk := kernel_invisible hc hn hp'
  obtain ⟨g, hg⟩ := reflects_exists hs' hk f
  exact ⟨g, ⟨hg, reflects_bound hc hn hp' hg⟩, fun _ h => reflects_unique hk h.1 hg⟩
