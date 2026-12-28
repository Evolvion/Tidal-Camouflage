import TidalCamouflage.TransferODE
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc

/-!
# Well-posed mantle transmission

A single Picard contraction on the entire mantle suffices, even at large
angular order. The path metric discounts values by `exp(-2 (|ν|+k) x)`.
Only the coefficient's essential bound enters the comparison of derivatives.
The conclusions concern the physical interval, since the functions in
`Solution` are represented by extensions to the real line.
-/

noncomputable section
namespace TidalCamouflage.Transfer

open Set Filter MeasureTheory Real
open scoped NNReal

variable {K X V : ℝ → ℝ} {ν b k c : ℝ}

private abbrev Path (b : ℝ) := C(Icc (0 : ℝ) b, ℝ × ℝ)

private structure Trajectory (b : ℝ) where
  X : ℝ → ℝ
  V : ℝ → ℝ
  acX : AbsolutelyContinuousOnInterval X 0 b
  acV : AbsolutelyContinuousOnInterval V 0 b

private def record (r : ℝ) (s : Trajectory b) : Path b where
  toFun x := (exp (-(r * x)) * s.X x, exp (-(r * x)) * s.V x)
  continuous_toFun := by
    have hc (f : ℝ → ℝ) (ha : AbsolutelyContinuousOnInterval f 0 b) :
        Continuous (fun x : Icc (0 : ℝ) b => f x) :=
      continuousOn_iff_continuous_domRestrict.mp (ha.continuousOn.mono Icc_subset_uIcc)
    have h₁ := hc s.X s.acX
    have h₂ := hc s.V s.acV
    exact (Continuous.mul (by fun_prop) h₁).prodMk (Continuous.mul (by fun_prop) h₂)

private def readout (hb : 0 ≤ b) (r : ℝ) (f : Path b) (x : ℝ) : ℝ × ℝ :=
  (exp (r * x) * (f (projIcc 0 b hb x)).1, exp (r * x) * (f (projIcc 0 b hb x)).2)

private theorem readout_continuous (hb : 0 ≤ b) (r : ℝ) (f : Path b) :
    Continuous (readout hb r f) := by
  have hc := f.continuous.comp (continuous_projIcc (h := hb))
  exact (Continuous.mul (by fun_prop) hc.fst).prodMk (Continuous.mul (by fun_prop) hc.snd)

private theorem readout_record (hb : 0 ≤ b) (r : ℝ) (s : Trajectory b)
    {x : ℝ} (hx : x ∈ uIcc 0 b) :
    readout hb r (record r s) x = (s.X x, s.V x) := by
  rw [uIcc_of_le hb] at hx
  simp only [readout, projIcc_of_mem _ hx, record, ContinuousMap.coe_mk, ← mul_assoc,
    ← exp_add, add_neg_cancel, exp_zero, one_mul]

private theorem readout_bound (hb : 0 ≤ b) (r : ℝ) (f g : Path b) (x : ℝ) :
    |(readout hb r f x).1 - (readout hb r g x).1| ≤ exp (r * x) * dist f g ∧
    |(readout hb r f x).2 - (readout hb r g x).2| ≤ exp (r * x) * dist f g := by
  have ht := ContinuousMap.dist_apply_le_dist (f := f) (g := g) (projIcc 0 b hb x)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at ht
  simp only [readout, ← mul_sub, abs_mul, abs_of_pos (exp_pos _)]
  exact ⟨mul_le_mul_of_nonneg_left ht.1 (exp_pos _).le,
    mul_le_mul_of_nonneg_left ht.2 (exp_pos _).le⟩

/-- A Picard update from the discounted path f. -/
private structure Update (L : Layer K b k) (ν c : ℝ) (f : Path b) (s : Trajectory b) : Prop where
  startX : s.X 0 = c
  startV : s.V 0 = 1 - c
  ode : ∀ᵐ x, x ∈ uIcc 0 b →
    let z := readout L.depth.le (2 * (|ν| + k)) f x
    HasDerivAt s.X (ν * z.2) x ∧ HasDerivAt s.V (ν * z.1 + K x * z.2) x

private theorem update_exists (L : Layer K b k) (ν c : ℝ) (f : Path b) :
    ∃ s, Update L ν c f s := by
  let z := readout L.depth.le (2 * (|ν| + k)) f
  have hz : Continuous z := readout_continuous _ _ _
  let F := fun x => ν * (z x).2
  let G := fun x => ν * (z x).1 + K x * (z x).2
  have hi : IntervalIntegrable F volume 0 b := (continuous_const.mul hz.snd).intervalIntegrable _ _
  have hj : IntervalIntegrable G volume 0 b :=
    ((continuous_const.mul hz.fst).intervalIntegrable _ _).add
      (L.integrable.mul_continuousOn hz.snd.continuousOn)
  have hc (a : ℝ) : AbsolutelyContinuousOnInterval (fun _ => a) 0 b := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    fun_prop
  let s : Trajectory b := ⟨fun x => c + ∫ t in (0 : ℝ)..x, F t,
    fun x => 1 - c + ∫ t in (0 : ℝ)..x, G t,
    (hc c).add (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc),
    (hc (1 - c)).add (hj.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)⟩
  refine ⟨s, by simp [s], by simp [s], ?_⟩
  filter_upwards [hi.ae_hasDerivAt_integral, hj.ae_hasDerivAt_integral] with x p q
  intro hx
  exact ⟨(p hx 0 left_mem_uIcc).const_add c, (q hx 0 left_mem_uIcc).const_add (1 - c)⟩

private theorem component_distance {f g : ℝ → ℝ} {D m : ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 b) (hg : AbsolutelyContinuousOnInterval g 0 b)
    (h₀ : f 0 = g 0) (hD : 0 ≤ D)
    (hd : ∀ᵐ t, t ∈ uIcc 0 b →
      |deriv f t - deriv g t| ≤ m * (exp (2 * m * t) * D))
    {x : ℝ} (hx : x ∈ Icc 0 b) :
    dist (exp (-(2 * m * x)) * f x) (exp (-(2 * m * x)) * g x) ≤ 1 / 2 * D := by
  let W := fun z => exp (2 * m * z) * (1 / 2 * D)
  have hw : AbsolutelyContinuousOnInterval W 0 x := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    unfold W
    fun_prop
  have hs : uIcc 0 x ⊆ uIcc 0 b := by
    rw [uIcc_of_le hx.1, uIcc_of_le (hx.1.trans hx.2)]
    exact Icc_subset_Icc_right hx.2
  have hu := (hf.sub hg).mono hs
  have ht : |(f - g) x - (f - g) 0| ≤ W x - W 0 := by
    rw [← hu.integral_deriv_eq_sub, ← hw.integral_deriv_eq_sub]
    apply (intervalIntegral.abs_integral_le_integral_abs hx.1).trans
    apply intervalIntegral.integral_mono_ae_restrict hx.1
      hu.intervalIntegrable_deriv.abs hw.intervalIntegrable_deriv
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hd, hf.ae_differentiableAt, hg.ae_differentiableAt] with t p q r
    intro ht
    have hu' := hs (Icc_subset_uIcc ht)
    have dw : HasDerivAt W (m * (exp (2 * m * t) * D)) t := by
      refine ((((hasDerivAt_id' t).const_mul (2 * m)).exp).mul_const (1 / 2 * D)).congr_deriv ?_
      ring
    rw [deriv_sub (q hu') (r hu'), dw.deriv]
    exact p hu'
  rw [Pi.sub_apply, Pi.sub_apply, h₀, sub_self, sub_zero] at ht
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (exp_pos _), exp_neg,
    inv_mul_le_iff₀ (exp_pos _)]
  exact ht.trans (sub_le_self _ (by unfold W; positivity))

private theorem update_contract {L : Layer K b k} {f g : Path b} {s t : Trajectory b}
    (hs : Update L ν c f s) (ht : Update L ν c g t) :
    dist (record (2 * (|ν| + k)) s) (record (2 * (|ν| + k)) t) ≤ 1 / 2 * dist f g := by
  have hk := L.nonneg
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro x
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · refine component_distance s.acX t.acX (hs.startX.trans ht.startX.symm)
      dist_nonneg ?_ x.property
    filter_upwards [hs.ode, ht.ode] with z p q
    intro hz
    rw [(p hz).1.deriv, (q hz).1.deriv, ← mul_sub, abs_mul]
    exact mul_le_mul (le_add_of_nonneg_right hk)
      (readout_bound L.depth.le (2 * (|ν| + k)) f g z).2
      (abs_nonneg _) (by positivity)
  · refine component_distance s.acV t.acV (hs.startV.trans ht.startV.symm)
      dist_nonneg ?_ x.property
    filter_upwards [hs.ode, ht.ode, L.bound] with z p q r
    intro hz
    rw [(p hz).2.deriv, (q hz).2.deriv, add_sub_add_comm, ← mul_sub, ← mul_sub, add_mul]
    obtain ⟨h₁,h₂⟩ := readout_bound L.depth.le (2 * (|ν| + k)) f g z
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
      (mul_le_mul (r hz) h₂ (abs_nonneg _) hk)

/-- A fixed point of the integral update is exactly a solution of the
absolutely continuous initial value problem. -/
private theorem update_self (L : Layer K b k) (ν c : ℝ) (s : Trajectory b) :
    Update L ν c (record (2 * (|ν| + k)) s) s ↔ Solution K ν b c s.X s.V := by
  constructor
  · intro h
    refine ⟨s.acX, s.acV, h.startX, h.startV, ?_⟩
    filter_upwards [h.ode] with x p
    intro hx
    simpa only [readout_record L.depth.le _ s hx] using p hx
  · intro h
    refine ⟨h.startX, h.startV, ?_⟩
    filter_upwards [h.ode] with x p
    intro hx
    rw [readout_record L.depth.le _ s hx]
    exact p hx

/-- Existence for every real frequency and every normalized datum.
There is no smallness condition on the mantle thickness or coefficient. -/
theorem Layer.exists_solution (L : Layer K b k) (ν c : ℝ) :
    ∃ X V, Solution K ν b c X V := by
  choose T hT using update_exists L ν c
  let A := fun f => record (2 * (|ν| + k)) (T f)
  have hc : ContractingWith (1 / 2 : ℝ≥0) A := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro f g
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      update_contract (hT f) (hT g)
  let f := ContractingWith.fixedPoint A hc
  have hf : record (2 * (|ν| + k)) (T f) = f := hc.fixedPoint_isFixedPt
  refine ⟨_, _, (update_self L ν c (T f)).mp ?_⟩
  rw [hf]
  exact hT f

/-- Solutions are unique on the whole closed physical interval, including
the two traces at each density jump. Values of their chosen extensions
outside that interval are immaterial. -/
theorem Solution.unique {Y W : ℝ → ℝ} (L : Layer K b k)
    (h : Solution K ν b c X V) (g : Solution K ν b c Y W) :
    EqOn X Y (Icc 0 b) ∧ EqOn V W (Icc 0 b) := by
  let s : Trajectory b := ⟨X,V,h.acX,h.acV⟩
  let t : Trajectory b := ⟨Y,W,g.acX,g.acV⟩
  let r := 2 * (|ν| + k)
  have hd := update_contract ((update_self L ν c s).mpr h) ((update_self L ν c t).mpr g)
  have he : record r s = record r t := by
    apply dist_le_zero.mp
    unfold r
    linarith
  have hu (x : ℝ) (hx : x ∈ Icc 0 b) : (X x, V x) = (Y x, W x) := by
    exact (readout_record L.depth.le r s (Icc_subset_uIcc hx)).symm.trans
      ((congrArg (fun f => readout L.depth.le r f x) he).trans
        (readout_record L.depth.le r t (Icc_subset_uIcc hx)))
  exact ⟨fun x hx => congrArg Prod.fst (hu x hx), fun x hx => congrArg Prod.snd (hu x hx)⟩

/-- The layer determines a unique output pair at the outer edge, for each
input pair `(c,1-c)`. In particular both fundamental columns are well defined. -/
theorem Layer.exists_unique_output (L : Layer K b k) (ν c : ℝ) :
    ∃! p : ℝ × ℝ, ∃ X V, Solution K ν b c X V ∧ (X b,V b) = p := by
  obtain ⟨X,V,h⟩ := L.exists_solution ν c
  refine ⟨(X b,V b), ⟨X,V,h,rfl⟩, ?_⟩
  rintro _ ⟨Y,W,g,rfl⟩
  obtain ⟨hx,hv⟩ := g.unique L h
  exact Prod.ext (hx (right_mem_Icc.mpr L.depth.le)) (hv (right_mem_Icc.mpr L.depth.le))

end TidalCamouflage.Transfer
