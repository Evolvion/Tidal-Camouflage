import TidalCamouflage.Transmission

/-!
Theorem 1 at the first discrepancy. All radii are divided by the common
mass. The hypotheses on the two fluids are local to the comparison sphere.
The common layer may have zero thickness.
-/

noncomputable section
namespace TidalCamouflage

open MeasureTheory Set Real Filter Sampling
open scoped Topology

variable {l : ℕ → ℕ} {R b : ℝ} {p q : Fluid.Profile b}
    {X Y Y₁ Y₂ y₁ y₂ : ℕ → ℝ}

/-- The signed root law on any divergent subsequence of angular degrees. -/
theorem first_difference (L : Degrees l) (hd : Divergent l)
    (hb : 0 < b) (h₀ : p.U 0 = q.U 0)
    (hs : StartsAtZero b (p.density - q.density))
    (h₁ : Slopes l b p.B y₁) (h₂ : Slopes l b q.B y₂)
    (H : Measurement l R y₁ y₂ Y₁ Y₂) :
    Filter.limsup (root l (Y₁ - Y₂)) atTop = R :=
  Fluid.signed_edge L hd hb h₀ hs (h₁.traces L) (h₂.traces L) H.positive
    ((H.scale L hb (h₁.traces L) (h₂.traces L)).half L)

/-- In particular, even degrees recover the same edge with no sign condition. -/
theorem even_first_difference
    (hb : 0 < b) (h₀ : p.U 0 = q.U 0)
    (hs : StartsAtZero b (p.density - q.density))
    (h₁ : Slopes (fun i => 2*(i+1)) b p.B y₁)
    (h₂ : Slopes (fun i => 2*(i+1)) b q.B y₂)
    (H : Measurement (fun i => 2*(i+1)) R y₁ y₂ Y₁ Y₂) :
    Filter.limsup (root (fun i => 2*(i+1)) (Y₁ - Y₂)) atTop = R :=
  first_difference even_degrees even_divergent hb h₀ hs h₁ h₂ H

/-- Composition of multiplicative errors in the mantle and at the edge.
The output is in the physical normalization, with an explicit factor 2. -/
theorem Scaled.relative {a C : ℝ} {g : ℝ → ℝ} (L : Degrees l) (hR : 0 < R)
    (S : Scaled l R (fun i => X i / 2) Y) (hg : PositiveEdge a g) (hc : 0 < C)
    (he : ∀ᶠ i in atTop, |X i - sample a g (rate (l i))| ≤
      C / rate (l i) * sample a g (rate (l i))) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ i in atTop,
      |2*Y i/R^power (l i) - sample a g (rate (l i))| ≤
      D / nu (l i) * sample a g (rate (l i)) := by
  obtain ⟨B,hB,hu⟩ := S.uniform L
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [he,hu] with i hi hu'
  obtain ⟨f,⟨hf,hf'⟩,hb,hy⟩ := hu'
  have hn := nu_pos (L.valid i)
  have hg' := hg.sample_pos (L.rate_pos i)
  simp only [Function.comp_apply] at hg'
  let z := sample a g (rate (l i))
  have hz : 0 < z := hg'
  have hid : 2*Y i/R^power (l i) - z = f*(X i-z)+(f-1)*z := by
    rw [hy]
    field_simp
    ring
  change |2*Y i/R^power (l i) - z| ≤ (C+B)/nu (l i)*z
  rw [hid]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hz,abs_of_pos (show 0 < f by linarith)]
  refine (add_le_add (mul_le_mul hf' hi (abs_nonneg _) (by norm_num))
      (mul_le_mul_of_nonneg_right hb hz.le)).trans ?_
  unfold z rate
  exact le_of_eq (by ring)

/-- For an ordered contrast one obtains a relative formula, including its
sign and leading coefficient, without imposing a density power law. -/
theorem ordered_first_difference (L : Degrees l)
    (hb : 0 < b) (h₀ : p.U 0 = q.U 0)
    (hs : StartsAtZero b (p.density - q.density))
    (ho : ∀ᵐ x : ℝ, x ∈ Icc 0 b → q.density x ≤ p.density x)
    (h₁ : Slopes l b p.B y₁) (h₂ : Slopes l b q.B y₂)
    (H : Measurement l R y₁ y₂ Y₁ Y₂) :
    Tendsto (root l (Y₁ - Y₂)) atTop (𝓝 R) ∧
    (∀ᶠ i in atTop, Y₂ i < Y₁ i) ∧
    ∃ a D : ℝ, a < b ∧ PositiveEdge a (Fluid.source p q) ∧ 0 < D ∧
      ∀ᶠ i in atTop, |2*(Y₁ i - Y₂ i)/R^power (l i) -
        sample a (Fluid.source p q) (rate (l i))| ≤
        D / nu (l i) * sample a (Fluid.source p q) (rate (l i)) := by
  have t₁ := h₁.traces L
  have t₂ := h₂.traces L
  obtain ⟨a,C,hab,hc,hg,he⟩ := Fluid.positive_edge L hb h₀ hs ho t₁ t₂
  have S := H.scale L hb t₁ t₂
  have hR := H.positive
  obtain ⟨D,hD,hr⟩ := S.relative L hR hg hc he
  refine ⟨ordered_radius L hg (S.half L) hR (difference_bound hb t₁ t₂) he,
    ?_,a,D,hab,hg,hD,hr⟩
  filter_upwards [hg.visible L he (by norm_num : (0:ℝ) < 1) 1, S.half L] with i hi ht
  obtain ⟨f,⟨hf,_⟩,hy⟩ := ht
  have hx := lt_of_lt_of_le (by positivity) hi
  have hp : 0 < f := by linarith
  apply sub_pos.mp
  rw [← Pi.sub_apply,hy]
  exact mul_pos (mul_pos (pow_pos hR _) hx) hp

/-- Either orientation of the density ordering gives an ordinary limit. -/
theorem one_sign_first_difference (L : Degrees l)
    (hb : 0 < b) (h₀ : p.U 0 = q.U 0)
    (hs : StartsAtZero b (p.density - q.density))
    (ho : (∀ᵐ x : ℝ, x ∈ Icc 0 b → q.density x ≤ p.density x) ∨
          (∀ᵐ x : ℝ, x ∈ Icc 0 b → p.density x ≤ q.density x))
    (h₁ : Slopes l b p.B y₁) (h₂ : Slopes l b q.B y₂)
    (H : Measurement l R y₁ y₂ Y₁ Y₂) :
    Tendsto (root l (Y₁ - Y₂)) atTop (𝓝 R) := by
  rcases ho with h | h
  · exact (ordered_first_difference L hb h₀ hs h h₁ h₂ H).1
  have hs' : StartsAtZero b (q.density - p.density) := by
    intro t ht ht'
    simpa only [Pi.sub_apply, abs_sub_comm (q.density _) (p.density _)] using hs t ht ht'
  have he : root l (Y₁ - Y₂) = root l (Y₂ - Y₁) := by
    ext i
    simp only [root,Pi.sub_apply,abs_sub_comm (Y₁ i) (Y₂ i)]
  rw [he]
  exact (ordered_first_difference L hb h₀.symm hs' h h₂ h₁ H.swap).1

end TidalCamouflage
