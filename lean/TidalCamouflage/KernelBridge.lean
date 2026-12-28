import TidalCamouflage.KernelBridgeBound
import TidalCamouflage.KernelBridgeProfile
import TidalCamouflage.TransferBounds

/-!
# From a transfer layer to the local inverse formula

A fixed inner reflection bound `d` gives one explicit threshold on the entire
outer interval `[b-a,b]`. At and above it the column yields the bounded
Riccati flow used in Section 5. The clamped column has `d = 1`.

* `transferFlow` gives the flow and the slope bounds on the whole interval.
* `clampedFlow` specializes the result to the clamped column at the surface.
* `collarProfile` supplies one Borel coefficient if only essential bounds are
  given. Apply `Flow.congr_ae` to change the coefficient to that representative.
* `Flow.slope` derives a slope bound independently from the local kernel.
-/

noncomputable section
namespace TidalCamouflage.Kernel

open MeasureTheory Set Filter Topology

variable {a b k ν c d M τ : ℝ} {K X V B R : ℝ → ℝ}

/-- Upper envelope for `Transfer.error x k d` over `b-a ≤ x ≤ b`. -/
def collarError (a b k d : ℝ) := k*d + 3*b*k^2 + d/(b-a) + 3*k

lemma collarError_le {x : ℝ} (hab : a < b) (hd : 0 ≤ d)
    (hx : x ∈ Icc (b-a) b) : Transfer.error x k d ≤ collarError a b k d := by
  unfold Transfer.error collarError
  have he := div_le_div_of_nonneg_left hd (sub_pos.mpr hab) hx.1
  linarith [mul_le_mul_of_nonneg_right hx.2 (sq_nonneg k)]

/-- Restricting the transfer equation to an initial segment leaves its inner
datum unchanged. -/
lemma initialSegment {x : ℝ} (L : Transfer.Layer K b k) (h : Transfer.Solution K ν b c X V)
    (hx : 0 < x) (hxb : x ≤ b) :
    Transfer.Layer K x k ∧ Transfer.Solution K ν x c X V := by
  have hs : uIcc 0 x ⊆ uIcc 0 b := by
    rw [uIcc_of_le hx.le,uIcc_of_le L.depth.le]
    exact Icc_subset_Icc le_rfl hxb
  exact ⟨⟨hx,L.nonneg,L.integrable.mono_set hs,L.bound.mono fun _ ht h' => ht (hs h')⟩,
    ⟨h.acX.mono hs,h.acV.mono hs,h.startX,h.startV,h.ode.mono fun _ ht h' => ht (hs h')⟩⟩

theorem collarSlope (L : Transfer.Layer K b k) (hab : a < b)
    (hν : 0 < ν) (h : Transfer.Solution K ν b c X V)
    (hc : |2*c-1| ≤ d) (hl : 2*collarError a b k d ≤ ν) :
    ∀ x ∈ Icc (b-a) b, 0 < X x ∧ 0 ≤ V x ∧ |ν*V x/X x - ν| ≤ 2*collarError a b k d := by
  intro x hx
  obtain ⟨L',h'⟩ := initialSegment L h ((sub_pos.mpr hab).trans_le hx.1) hx.2
  have hd := (abs_nonneg _).trans hc
  have he := collarError_le (k := k) hab hd hx
  obtain ⟨hx',hy⟩ := h'.slope L' hν hc (by linarith)
  refine ⟨hx',?_,hy.trans (by linarith)⟩
  have hpos : 0 ≤ ν*V x/X x := by linarith [(abs_le.mp hy).1]
  rw [le_div_iff₀ hx',zero_mul] at hpos
  exact nonneg_of_mul_nonneg_right hpos hν

/-- Every bounded family of inner reflections yields a flow on a common
outer collar. The exact identification includes both endpoints. -/
theorem transferFlow (L : Transfer.Layer K b k) (ha : 0 < a) (hab : a < b)
    (hν : 0 < ν) (h : Transfer.Solution K ν b c X V)
    (hc : |2*c-1| ≤ d) (hl : 2*collarError a b k d ≤ ν) :
    ∃ R, Flow a (2*ν) (fun z => K (b-z)/2) R ∧
      (∀ z ∈ Icc 0 a, R z = 2*(ν/(ν+ν*V (b-z)/X (b-z)))-1) ∧
      (∀ x ∈ Icc (b-a) b, 0 < X x ∧ 0 ≤ V x ∧
        |ν*V x/X x - ν| ≤ 2*collarError a b k d) := by
  have hs := collarSlope L hab hν h hc hl
  obtain ⟨R,hr,he⟩ := transferFlowOfPositive ha.le hab.le hν h
    (fun x hx => ⟨(hs x hx).1,(hs x hx).2.1⟩)
  exact ⟨R,hr,he,hs⟩

/-- Surface statement for the clamped mantle. The error in the slope uses
the full mantle length, whereas the threshold guarantees positivity even
at the inner end of the short interval. -/
theorem clampedFlow (L : Transfer.Layer K b k) (ha : 0 < a) (hab : a < b)
    (hν : 0 < ν) (h : Transfer.Solution K ν b 0 X V)
    (hl : 2*collarError a b k 1 ≤ ν) :
    ∃ R, Flow a (2*ν) (fun z => K (b-z)/2) R ∧
      R 0 = 2*(ν/(ν+ν*V b/X b))-1 ∧ 0 < X b ∧
      |ν*V b/X b - ν| ≤ 2*Transfer.error b k 1 := by
  have hc : |2*(0:ℝ)-1| ≤ 1 := by norm_num
  obtain ⟨R,hr,he,_⟩ := transferFlow L ha hab hν h hc hl
  have hb : b ∈ Icc (b-a) b := ⟨sub_le_self _ ha.le,le_rfl⟩
  have herr := collarError_le (k := k) hab zero_le_one hb
  refine ⟨R,hr,?_,h.slope L hν hc (by linarith)⟩
  simpa only [sub_zero] using he 0 ⟨le_rfl,ha.le⟩

/-- One high-order threshold works for every solution at a given degree. -/
theorem eventually_clampedFlow {ι : Type*} {l : Filter ι} {freq : ι → ℝ}
    (L : Transfer.Layer K b k) (ha : 0 < a) (hab : a < b)
    (hf : Tendsto freq l atTop) :
    ∀ᶠ i in l, ∀ X V : ℝ → ℝ, Transfer.Solution K (freq i) b 0 X V →
      ∃ R, Flow a (2*freq i) (fun z => K (b-z)/2) R ∧
        R 0 = 2*(freq i/(freq i+freq i*V b/X b))-1 ∧ 0 < X b ∧
        |freq i*V b/X b - freq i| ≤ 2*Transfer.error b k 1 := by
  filter_upwards [hf.eventually (eventually_gt_atTop 0),
    hf.eventually (eventually_ge_atTop (2*collarError a b k 1))] with i hi hlarge
  exact fun _ _ h => clampedFlow L ha hab hi h hlarge

end TidalCamouflage.Kernel
