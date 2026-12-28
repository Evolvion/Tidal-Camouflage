import TidalCamouflage.InterfaceRational
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Matrix.Block

/-!
# A real two-copy estimate for rational reciprocal interfaces

With t = ν², the unloaded port relation consists of x = U z, M z = Uᵀ w.
We avoid selecting a nonsingular auxiliary minor or extending the core to
negative frequencies. Solve instead two copies of the relation with data
(Xᵢ,eᵢ+Vᵢ), (Vᵢ,−t Xᵢ). This is a weighted orthogonal projection of (0,eᵢ).
The port traces Xᵢ are rational and their squares are bounded by 1/t.
The resulting bound on the whole relation controls the reference reflection.
-/

open Filter Matrix

noncomputable section
namespace TidalCamouflage.Interface

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem dot_nonneg (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem sq_le_dot (x : ι → ℝ) (i : ι) : x i ^ 2 ≤ x ⬝ᵥ x := by
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem dot_zero {x : ι → ℝ} (h : x ⬝ᵥ x ≤ 0) : x = 0 := by
  funext i
  exact eq_zero_of_pow_eq_zero (le_antisymm ((sq_le_dot x i).trans h) (sq_nonneg _))

/-- The range test in ordinary real coordinates, also for singular matrices. -/
theorem range_test (A : Matrix ι κ ℝ) (b : ι → ℝ)
    (h : ∀ d, (∀ x, d ⬝ᵥ A *ᵥ x = 0) → d ⬝ᵥ b = 0) :
    ∃ x, A *ᵥ x = b := by
  classical
  by_contra hb
  have hn : b ∉ A.mulVecLin.range := hb
  obtain ⟨f, hf, hr⟩ := Submodule.exists_le_ker_of_notMem hn
  let d := fun i => f (Pi.single i 1)
  have he (v : ι → ℝ) : d ⬝ᵥ v = f v := by
    have hex : v = ∑ i, v i • (Pi.single i 1 : ι → ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hex, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [d, mul_comm]
  apply hf
  rw [← he]
  exact h d fun x => (he _).trans (hr (LinearMap.mem_range_self A.mulVecLin x))

theorem symm_dot {M : Matrix ι ι ℝ} (hM : M.IsSymm) (u v : ι → ℝ) :
    u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]

theorem pull_dot (U : Matrix ι κ ℝ) (u : κ → ℝ) (v : ι → ℝ) :
    u ⬝ᵥ Uᵀ *ᵥ v = U *ᵥ u ⬝ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem dot_elim (d : ι ⊕ κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    d ⬝ᵥ Sum.elim u v = (d ∘ Sum.inl) ⬝ᵥ u + (d ∘ Sum.inr) ⬝ᵥ v := by
  rw [dotProduct, Fintype.sum_sum_type]
  rfl

/-- Symplectically reciprocal trace and flux data. -/
def Port (M : Matrix κ κ ℝ) (U : Matrix ι κ ℝ) (x w : ι → ℝ) : Prop :=
  ∃ z, U *ᵥ z = x ∧ M *ᵥ z = Uᵀ *ᵥ w

theorem Port.reciprocal {M : Matrix κ κ ℝ} {U : Matrix ι κ ℝ}
    {x w y v : ι → ℝ} (h : Port M U x w) (g : Port M U y v) (hs : M.IsSymm) :
    x ⬝ᵥ v = y ⬝ᵥ w := by
  obtain ⟨z, rfl, hz⟩ := h
  obtain ⟨z', rfl, hz'⟩ := g
  rw [← pull_dot, ← hz', ← pull_dot, ← hz, symm_dot hs]

/-- Real block system. Its null space is harmless because every left
null vector is invisible to both copies of the port. -/
def pairMatrix (t : ℝ) (M : Matrix κ κ ℝ) (U : Matrix ι κ ℝ) :
    Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ :=
  fromBlocks M (-(Uᵀ * U)) (t • (Uᵀ * U)) M

theorem pair_solvable {t : ℝ} (ht : 0 < t)
    {M : Matrix κ κ ℝ} (hM : M.IsSymm) (U : Matrix ι κ ℝ) (e : ι → ℝ) :
    ∃ z, pairMatrix t M U *ᵥ z = Sum.elim (Uᵀ *ᵥ e) 0 := by
  apply range_test
  intro d hd
  let u := d ∘ Sum.inl
  let v := d ∘ Sum.inr
  have h := hd (Sum.elim v (-u))
  rw [pairMatrix, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    dot_elim, neg_mulVec, mulVec_neg, neg_neg, smul_mulVec, mulVec_neg,
    dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_neg,
    ← mulVec_mulVec, ← mulVec_mulVec, pull_dot, pull_dot, symm_dot hM u v] at h
  have hz : U *ᵥ u = 0 := dot_zero (by
    change (U *ᵥ (d ∘ Sum.inl)) ⬝ᵥ _ ≤ 0
    linarith only [h, mul_nonneg ht.le (dot_nonneg (U *ᵥ v))])
  rw [dot_elim, pull_dot, hz, zero_dotProduct, dotProduct_zero, add_zero]

theorem port_pair {t : ℝ} {M : Matrix κ κ ℝ} {U : Matrix ι κ ℝ}
    {z : κ ⊕ κ → ℝ} {e : ι → ℝ}
    (h : pairMatrix t M U *ᵥ z = Sum.elim (Uᵀ *ᵥ e) 0) :
    let x := U *ᵥ (z ∘ Sum.inl)
    let v := U *ᵥ (z ∘ Sum.inr)
    Port M U x (e + v) ∧ Port M U v ((-t) • x) := by
  rw [pairMatrix, fromBlocks_mulVec, neg_mulVec, smul_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec] at h
  have h₁ := congrArg (fun y => y ∘ Sum.inl) h
  have h₂ := congrArg (fun y => y ∘ Sum.inr) h
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at h₁ h₂
  refine ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩⟩
  · rw [mulVec_add]
    exact sub_eq_iff_eq_add.mp h₁
  · rw [mulVec_smul, neg_smul]
    exact eq_neg_of_add_eq_zero_right h₂


section Pair

variable {M : ℝ → Matrix κ κ ℝ} {U : ℝ → Matrix ι κ ℝ}

theorem rational_pair
    (hs : ∀ᶠ t in atTop, (M t).IsSymm)
    (hM : ∀ i j, RatAtTop (fun t => M t i j))
    (hU : ∀ i j, RatAtTop (fun t => U t i j))
    (e : ι → ℝ) :
    ∃ x v : ℝ → ι → ℝ, (∀ j, RatAtTop (fun t => x t j)) ∧
      ∀ᶠ t in atTop, Port (M t) (U t) (x t) (e + v t) ∧
        Port (M t) (U t) (v t) ((-t) • x t) := by
  let A := fun t => pairMatrix t (M t) (U t)
  let b := fun t => Sum.elim ((U t)ᵀ *ᵥ e) (0 : κ → ℝ)
  have hg (i j : κ) : RatAtTop (fun t => ((U t)ᵀ * U t) i j) :=
    RatAtTop.sum (x := fun t k => U t k i * U t k j) Finset.univ
      fun k => (hU k i).mul (hU k j)
  have hA (i j) : RatAtTop (fun t => A t i j) := by
    cases i <;> cases j
    · exact hM _ _
    · rename_i i j
      change RatAtTop (fun t => -(((U t)ᵀ * U t) i j))
      simpa only [zero_sub] using (RatAtTop.const 0).sub (hg i j)
    · exact RatAtTop.variable_t.mul (hg _ _)
    · exact hM _ _
  have hb (i) : RatAtTop (fun t => b t i) := by
    cases i with
    | inl i =>
      exact RatAtTop.dot (x := fun t j => U t j i) (y := fun _ => e)
        (fun j => hU j i) (fun j => RatAtTop.const _)
    | inr _ => exact RatAtTop.const 0
  have he : ∀ᶠ t in atTop, ∃ z, A t *ᵥ z = b t := by
    filter_upwards [hs, eventually_gt_atTop 0] with t hs ht
    exact pair_solvable ht hs _ _
  obtain ⟨z, hz, hz'⟩ := solveMatrix A b hA hb he
  refine ⟨fun t => U t *ᵥ (z t ∘ Sum.inl), fun t => U t *ᵥ (z t ∘ Sum.inr),
    fun j => ?_, hz'.mono fun _ ht => port_pair ht⟩
  exact RatAtTop.dot (x := fun t => U t j) (y := fun t => z t ∘ Sum.inl)
    (hU j) (fun k => hz _)

end Pair

section Estimate

variable [DecidableEq ι]

theorem projected_bound {t : ℝ} (ht : 0 < t)
    {M : Matrix κ κ ℝ} (hs : M.IsSymm) {U : Matrix ι κ ℝ}
    {x v : ι → ℝ} {i : ι} (h : Port M U x (Pi.single i 1 + v))
    (g : Port M U v ((-t) • x)) (j : ι) :
    t * (x j)^2 ≤ 1 := by
  have e := h.reciprocal g hs
  rw [dotProduct_smul, smul_eq_mul, dotProduct_add, dotProduct_single, mul_one] at e
  nlinarith only [e, mul_le_mul_of_nonneg_left (sq_le_dot x j) ht.le, sq_le_dot v i,
    sq_nonneg (v i + 1/2)]

theorem pair_symmetric {t : ℝ}
    {M : Matrix κ κ ℝ} (hs : M.IsSymm) {U : Matrix ι κ ℝ}
    {x v : ι → ι → ℝ}
    (h : ∀ i, Port M U (x i) (Pi.single i 1 + v i) ∧
      Port M U (v i) ((-t) • x i)) (i j : ι) : v i j = v j i := by
  have h₁ := (h i).2.reciprocal (h j).1 hs
  have h₂ := (h j).2.reciprocal (h i).1 hs
  simp only [dotProduct_add, dotProduct_single, mul_one, dotProduct_smul, smul_eq_mul] at h₁ h₂
  rw [dotProduct_comm (x i), dotProduct_comm (v j)] at h₂
  linarith only [h₁, h₂]

/-- From the projected coordinate vectors to an identity on the whole relation. -/
theorem projection_identity {t : ℝ}
    {M : Matrix κ κ ℝ} (hs : M.IsSymm) {U : Matrix ι κ ℝ}
    {x v : ι → ι → ℝ}
    (h : ∀ i, Port M U (x i) (Pi.single i 1 + v i) ∧
      Port M U (v i) ((-t) • x i))
    {a b : ι → ℝ} (hab : Port M U a b) :
    a ⬝ᵥ b = (∑ i, b i * (x i ⬝ᵥ b)) + t * (∑ i, a i * (a ⬝ᵥ x i)) := by
  have h₁ (i : ι) : x i ⬝ᵥ b = a i + a ⬝ᵥ v i := by
    rw [(h i).1.reciprocal hab hs, dotProduct_add, dotProduct_single, mul_one]
  have h₂ (i : ι) : v i ⬝ᵥ b = -t * (a ⬝ᵥ x i) := by
    rw [(h i).2.reciprocal hab hs, dotProduct_smul, smul_eq_mul]
  have h₃ : (∑ i, b i * (a ⬝ᵥ v i)) = ∑ i, a i * (v i ⬝ᵥ b) := by
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [pair_symmetric hs h j i]
      ring
  simp only [h₁, mul_add, Finset.sum_add_distrib, h₃, h₂]
  rw [dotProduct_comm a b, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end Estimate


/-- Bounding the two quadratic forms in the projection identity. -/
theorem sum_bound {t : ℝ} (ht : 0 < t)
    {x C : ι → ι → ℝ} (hc : ∀ i j, 0 < C i j)
    (hx : ∀ i j, t * |x i j| ≤ C i j) (a : ι → ℝ) :
    t * |∑ i, a i * (x i ⬝ᵥ a)| ≤ (∑ i, ∑ j, C i j) * (a ⬝ᵥ a) := by
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ht.le).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [dotProduct, Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ht.le).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have h : |a i| * |a j| ≤ a ⬝ᵥ a := by
    nlinarith only [sq_le_dot a i, sq_le_dot a j, sq_nonneg (|a i| - |a j|),
      sq_abs (a i), sq_abs (a j)]
  rw [abs_mul, abs_mul]
  calc
    _ = t * |x i j| * (|a i| * |a j|) := by ring
    _ ≤ _ := mul_le_mul (hx i j) h (by positivity) (hc i j).le

/-- Uniform real-frequency estimate. M and U may have dependent columns
and M need not be positive or invertible. No assumptions on the core occur. -/
theorem port_estimate
    {M : ℝ → Matrix κ κ ℝ} {U : ℝ → Matrix ι κ ℝ}
    (hs : ∀ᶠ t in atTop, (M t).IsSymm)
    (hM : ∀ i j, RatAtTop (fun t => M t i j))
    (hU : ∀ i j, RatAtTop (fun t => U t i j)) :
    ∃ C > (0 : ℝ), ∀ᶠ t in atTop, ∀ a b, Port (M t) (U t) a b →
      t * |a ⬝ᵥ b| ≤ C * (t * (a ⬝ᵥ a) + b ⬝ᵥ b) := by
  classical
  choose x v hr hp using fun i => rational_pair hs hM hU (Pi.single i 1)
  have he (i j) : ∀ᶠ t in atTop, t * (x i t j)^2 ≤ 1 := by
    filter_upwards [hp i, hs, eventually_gt_atTop 0] with t h₁ h₂ h₃
    exact projected_bound h₃ h₂ h₁.1 h₁.2 j
  choose C hc hC using fun i j => (hr i j).decay (he i j)
  let K := ∑ i, ∑ j, C i j
  have hk : 0 ≤ K := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => (hc i j).le
  refine ⟨K + 1, by positivity, ?_⟩
  filter_upwards [eventually_all.mpr hp, hs, eventually_gt_atTop 0,
    eventually_all.mpr (fun i => eventually_all.mpr (hC i))] with t h h₁ ht hx
  intro a b hab
  rw [projection_identity h₁ h hab]
  have ha := sum_bound ht hc (x := fun i => x i t) hx a
  have hb := sum_bound ht hc (x := fun i => x i t) hx b
  simp only [dotProduct_comm (x _ t) a] at ha
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) ht.le).trans ?_
  rw [abs_mul, abs_of_pos ht]
  calc
    _ ≤ K * (t * (a ⬝ᵥ a) + b ⬝ᵥ b) := by
      dsimp only [K]
      linarith only [mul_le_mul_of_nonneg_left ha ht.le, hb]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1)
      (add_nonneg (mul_nonneg ht.le (dot_nonneg _)) (dot_nonneg _))

end TidalCamouflage.Interface
