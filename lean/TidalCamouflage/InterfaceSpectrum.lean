import TidalCamouflage.InterfaceCore
import Mathlib.Analysis.Matrix.Spectrum

/-! Spectral formulation of the two growth assumptions in Section 4. -/

open Filter Matrix
open scoped Topology

noncomputable section
namespace TidalCamouflage.Interface

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

theorem rayleigh_expansion {Y : Matrix ι ι ℝ} (h : Y.IsHermitian) (u : ι → ℝ) :
    ∃ v : ι → ℝ, u ⬝ᵥ u = ∑ j, (v j)^2 ∧
      u ⬝ᵥ Y *ᵥ u = ∑ j, h.eigenvalues j * (v j)^2 := by
  let O : Matrix ι ι ℝ := h.eigenvectorUnitary
  have ho : O * Oᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact h.eigenvectorUnitary.property.2
  have hd : Y = O * diagonal h.eigenvalues * Oᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using h.spectral_theorem
  let v := Oᵀ *ᵥ u
  have hv : u ⬝ᵥ u = v ⬝ᵥ v := by
    dsimp only [v]
    rw [← pull_dot Oᵀ, transpose_transpose, mulVec_mulVec, ho, one_mulVec]
  refine ⟨v, by simpa only [dotProduct, sq] using hv, ?_⟩
  have he : u ⬝ᵥ Y *ᵥ u = v ⬝ᵥ (diagonal h.eigenvalues *ᵥ v) := by
    calc
      _ = u ⬝ᵥ (O * diagonal h.eigenvalues * Oᵀ) *ᵥ u := congrArg (fun A => u ⬝ᵥ A *ᵥ u) hd
      _ = _ := by rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  rw [he, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by rw [mulVec_diagonal]; ring

/-- The order bounds can be imposed only at sufficiently large degrees,
and include all eigenvalues counted with multiplicity. -/
theorem CoreGrowth.of_bounds {l : Filter α} {ν lo hi : α → ℝ}
    {Y : α → Matrix ι ι ℝ} (hν : Tendsto ν l atTop)
    (hlo : Tendsto lo l atTop)
    (hhi : Tendsto (fun i => hi i / (ν i)^2) l (𝓝 0))
    (h : ∀ᶠ i in l, ∃ hY : (Y i).IsHermitian,
      ∀ j, lo i ≤ hY.eigenvalues j ∧ hY.eigenvalues j ≤ hi i) :
    CoreGrowth l ν Y := by
  constructor
  · exact h.mono fun _ ⟨hy, _⟩ => hy.isSymm
  · intro C _
    filter_upwards [h, hlo.eventually (eventually_ge_atTop C)] with i hi hc
    obtain ⟨hy, he⟩ := hi
    intro u
    obtain ⟨v, e, f⟩ := rayleigh_expansion hy u
    rw [e, f, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hc.trans (he j).1) (sq_nonneg _)
  · intro C hc
    filter_upwards [h, hν.eventually (eventually_gt_atTop 0),
      hhi.eventually (gt_mem_nhds (show 0 < 1 / C by positivity))]
      with i hi' hn he
    obtain ⟨hy, hv⟩ := hi'
    have hC : C * hi i ≤ (ν i)^2 := by
      have h₀ : hi i / (ν i)^2 < 1 / C := he
      rw [div_lt_div_iff₀ (sq_pos_of_pos hn) hc] at h₀
      linarith
    intro u
    obtain ⟨v, e, f⟩ := rayleigh_expansion hy u
    rw [e, f, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hv j).2 hc.le).trans hC) (sq_nonneg _)

/-- The literal min/max hypotheses of the manuscript. -/
theorem CoreGrowth.of_extrema [Nonempty ι] {l : Filter α} {ν : α → ℝ}
    {Y : α → Matrix ι ι ℝ} (hs : ∀ i, (Y i).IsHermitian)
    (hν : Tendsto ν l atTop)
    (hl : Tendsto (fun i => Finset.univ.inf' Finset.univ_nonempty (hs i).eigenvalues) l atTop)
    (hu : Tendsto (fun i =>
      Finset.univ.sup' Finset.univ_nonempty (hs i).eigenvalues / (ν i)^2) l (𝓝 0)) :
    CoreGrowth l ν Y := by
  apply CoreGrowth.of_bounds (hi := fun i =>
    Finset.univ.sup' Finset.univ_nonempty (hs i).eigenvalues) hν hl hu
  exact Eventually.of_forall fun i => ⟨hs i, fun j =>
    ⟨Finset.inf'_le _ (Finset.mem_univ _), Finset.le_sup' _ (Finset.mem_univ _)⟩⟩

end TidalCamouflage.Interface
