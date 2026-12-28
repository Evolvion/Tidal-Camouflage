import TidalCamouflage.InterfaceProjection

/-!
# Closing the core

Core growth is stated through the Rayleigh quotients. The core need only be
prescribed along the physical sequence.
-/

open Filter Matrix

noncomputable section
namespace TidalCamouflage.Interface
variable {ι κ α : Type*} [Fintype ι] [Fintype κ]

/-- λmin → ∞ and λmax = o(ν²), in basis-independent form. -/
structure CoreGrowth (l : Filter α) (ν : α → ℝ) (Y : α → Matrix ι ι ℝ) : Prop where
  symm : ∀ᶠ i in l, (Y i).IsSymm
  lower : ∀ C : ℝ, 0 < C → ∀ᶠ i in l, ∀ u, C * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Y i *ᵥ u)
  upper : ∀ C : ℝ, 0 < C → ∀ᶠ i in l, ∀ u, C * (u ⬝ᵥ (Y i *ᵥ u)) ≤ (ν i)^2 * (u ⬝ᵥ u)

theorem CoreGrowth.absorb {l : Filter α} {ν : α → ℝ} {Y : α → Matrix ι ι ℝ}
    (h : CoreGrowth l ν Y) (hν : Tendsto ν l atTop) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ i in l, ∀ u, C * ((ν i)^2 * (u ⬝ᵥ u) + (Y i *ᵥ u) ⬝ᵥ Y i *ᵥ u) ≤
      (ν i)^2 * (u ⬝ᵥ Y i *ᵥ u) := by
  have hc' : 0 < 2 * C := by positivity
  filter_upwards [h.symm, h.lower _ hc', h.upper _ hc', hν.eventually (eventually_gt_atTop 0)]
    with i hs hl hu hn
  intro u
  let t := (ν i)^2
  let v := Y i *ᵥ u
  let k := 2 * C
  have ht : 0 < t := sq_pos_of_pos hn
  have hk : 0 < k := hc'
  have hp : ∀ w, 0 ≤ w ⬝ᵥ Y i *ᵥ w :=
    fun w => (mul_nonneg hc'.le (dot_nonneg _)).trans (hl w)
  have he := hp (t • u - k • v)
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, smul_dotProduct,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at he
  rw [symm_dot hs u v] at he
  have ha : k * (v ⬝ᵥ v) ≤ t * (u ⬝ᵥ v) := by
    have hu' : k * (v ⬝ᵥ Y i *ᵥ v) ≤ t * (v ⬝ᵥ v) := hu v
    apply le_of_mul_le_mul_left _ ht
    change 0 ≤ t * (t * (u ⬝ᵥ v) - k * (v ⬝ᵥ v)) -
      k * (t * (v ⬝ᵥ v) - k * (v ⬝ᵥ Y i *ᵥ v)) at he
    linarith only [he, mul_le_mul_of_nonneg_left hu' hk.le]
  dsimp only [v, k, t] at ha
  linarith only [ha, mul_le_mul_of_nonneg_left (hl u) (sq_nonneg (ν i))]

/-- States are indexed by Option κ. The mantle trace is the none coordinate.
Auxiliary values at the some coordinates may remain undetermined. -/
def Allowed (M : Matrix (Option κ) (Option κ) ℝ) (P : Matrix ι (Option κ) ℝ)
    (Y : Matrix ι ι ℝ) (a ξ : ℝ) : Prop :=
  ∃ z, z none = a ∧ (M + Pᵀ * Y * P) *ᵥ z = fun j => j.elim ξ (fun _ => 0)

def pack (a : ℝ) (u : ι → ℝ) : Option ι → ℝ := fun i => i.elim a u

theorem dot_pack (a b : ℝ) (u v : ι → ℝ) :
    pack a u ⬝ᵥ pack b v = a*b + u ⬝ᵥ v := by
  rw [dotProduct, Fintype.sum_option]
  rfl

theorem dot_pack_zero (z : Option κ → ℝ) (a : ℝ) :
    z ⬝ᵥ pack a 0 = z none * a := by
  rw [dotProduct, Fintype.sum_option]
  simp [pack]

/-- Stack the scalar trace above the core traces. -/
def stacked (P : Matrix ι (Option κ) ℝ) : Matrix (Option ι) (Option κ) ℝ :=
  Matrix.of fun i => i.elim (pack 1 0) (fun j => P j)

omit [Fintype ι] in
theorem stacked_apply (P : Matrix ι (Option κ) ℝ) (z : Option κ → ℝ) :
    stacked P *ᵥ z = pack (z none) (P *ᵥ z) := by
  ext i
  cases i with
  | none =>
    change pack 1 0 ⬝ᵥ z = z none
    rw [dotProduct_comm, dot_pack_zero, mul_one]
  | some _ => rfl

omit [Fintype κ] in
theorem stacked_pull (P : Matrix ι (Option κ) ℝ) (ξ : ℝ) (v : ι → ℝ) :
    (stacked P)ᵀ *ᵥ pack ξ (-v) = pack ξ 0 - Pᵀ *ᵥ v := by
  ext i
  rw [mulVec_apply, dotProduct, Fintype.sum_option, Pi.sub_apply, mulVec_apply, dotProduct]
  cases i <;> simp [Matrix.row, stacked, pack, Finset.sum_neg_distrib, sub_eq_add_neg]


section Law

variable {M : Matrix (Option κ) (Option κ) ℝ} {P : Matrix ι (Option κ) ℝ}
  {Y : Matrix ι ι ℝ}

theorem Allowed.toPort {a ξ : ℝ} (h : Allowed M P Y a ξ) :
    ∃ u, Port M (stacked P) (pack a u) (pack ξ (-(Y *ᵥ u))) := by
  obtain ⟨z, rfl, hz⟩ := h
  refine ⟨P *ᵥ z, z, stacked_apply _ _, ?_⟩
  rw [stacked_pull, eq_sub_iff_add_eq, mulVec_mulVec, mulVec_mulVec, ← add_mulVec]
  exact hz

omit [Fintype κ] in
theorem loaded_symm (hM : M.IsSymm) (P : Matrix ι (Option κ) ℝ) (hY : Y.IsSymm) :
    (M + Pᵀ * Y * P).IsSymm := by
  apply hM.add
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, hY.eq, transpose_transpose, Matrix.mul_assoc]

theorem Allowed.scale {a ξ : ℝ} (h : Allowed M P Y a ξ) (s : ℝ) :
    Allowed M P Y (s * a) (s * ξ) := by
  obtain ⟨z, rfl, hz⟩ := h
  refine ⟨s • z, rfl, ?_⟩
  rw [mulVec_smul, hz]
  ext i
  cases i <;> simp

theorem Allowed.uniqueLine {a ξ b η : ℝ} (h : Allowed M P Y a ξ) (g : Allowed M P Y b η)
    (hM : M.IsSymm) (hY : Y.IsSymm) : a * η = b * ξ := by
  obtain ⟨z, rfl, hz⟩ := h
  obtain ⟨w, rfl, hw⟩ := g
  have he := symm_dot (loaded_symm hM P hY) z w
  rw [hz, hw] at he
  change z ⬝ᵥ pack η 0 = w ⬝ᵥ pack ξ 0 at he
  rwa [dot_pack_zero, dot_pack_zero] at he

/-- Symmetry gives a nontrivial line without assuming any auxiliary inverse. -/
theorem exists_allowed (hM : M.IsSymm) (P : Matrix ι (Option κ) ℝ) (hY : Y.IsSymm) :
    ∃ a ξ, Allowed M P Y a ξ ∧ (a ≠ 0 ∨ ξ ≠ 0) := by
  let H := M + Pᵀ * Y * P
  by_cases h : ∃ z, H *ᵥ z = 0 ∧ z none ≠ 0
  · obtain ⟨z, hz, hn⟩ := h
    refine ⟨z none, 0, ⟨z, rfl, ?_⟩, Or.inl hn⟩
    change H *ᵥ z = _
    rw [hz]
    ext i
    cases i <;> rfl
  have hr : ∃ z, H *ᵥ z = pack 1 0 := by
    apply range_test
    intro d hd
    have h₀ : H *ᵥ d = 0 := by
      apply dot_zero
      exact le_of_eq ((symm_dot (loaded_symm hM P hY) _ _).trans (hd _))
    rw [dot_pack_zero, mul_one]
    exact by_contra fun hn => h ⟨d, h₀, hn⟩
  obtain ⟨z, hz⟩ := hr
  exact ⟨z none, 1, ⟨z, rfl, hz⟩, Or.inr one_ne_zero⟩

end Law


/-- Energy comparison used for both the full reference map and the scalar line. -/
theorem wave_bound {ν C u v : ℝ} (hc : 0 < C) (hn : 4*C ≤ ν) (hu : 0 ≤ u)
    (h : ν * (v-u) ≤ 2*C * (v+u)) :
    v ≤ (1 + 8*C/ν) * u := by
  have hp : 0 < ν := by linarith
  apply le_of_mul_le_mul_left _ hp
  rcases le_total v u with huv | huv
  · rw [← mul_assoc, mul_add, mul_one, mul_div_cancel₀ _ hp.ne']
    linarith only [mul_le_mul_of_nonneg_left huv hp.le, mul_nonneg hc.le hu]
  rw [← mul_assoc, mul_add, mul_one, mul_div_cancel₀ _ hp.ne']
  linarith only [h, mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr huv)]

section Line

variable {M : Matrix (Option κ) (Option κ) ℝ} {P : Matrix ι (Option κ) ℝ}
  {Y : Matrix ι ι ℝ} {C ν : ℝ}

/-- The line in the normalized coordinates of the transmission lemma. -/
def BoundaryLine (M : Matrix (Option κ) (Option κ) ℝ) (P : Matrix ι (Option κ) ℝ)
    (Y : Matrix ι ι ℝ) (ν c : ℝ) : Prop :=
  ∀ a ξ, Allowed M P Y a ξ ↔ ∃ s : ℝ, a = s*c ∧ ξ = s*ν*(1-c)

theorem BoundaryLine.coordinate {a ξ c : ℝ} (h : BoundaryLine M P Y ν c)
    (hn : 0 < ν) (ha : Allowed M P Y a ξ) (hne : a ≠ 0 ∨ ξ ≠ 0) :
    ν*a + ξ ≠ 0 ∧ ν*a / (ν*a+ξ) = c := by
  obtain ⟨s, rfl, rfl⟩ := (h a ξ).mp ha
  have hs : s ≠ 0 := by
    rintro rfl
    simp at hne
  rw [show ν*(s*c)+s*ν*(1-c) = s*ν by ring]
  exact ⟨mul_ne_zero hs hn.ne', (div_eq_iff (mul_ne_zero hs hn.ne')).mpr (by ring)⟩

theorem BoundaryLine.unique {c c' : ℝ} (h : BoundaryLine M P Y ν c)
    (h' : BoundaryLine M P Y ν c') (hn : 0 < ν) : c = c' := by
  have hg := (h c (ν*(1-c))).mpr ⟨1, by ring, by ring⟩
  have he : c ≠ 0 ∨ ν*(1-c) ≠ 0 := by
    by_cases hz : c = 0
    · exact Or.inr (by simpa [hz] using hn.ne')
    exact Or.inl hz
  exact (h.coordinate hn hg he).2.symm.trans (h'.coordinate hn hg he).2

/-- At one frequency an energy bound excludes the singular normalization
and controls every nontrivial scalar trace, including vertical lines. -/
theorem line_of_energy (hM : M.IsSymm) (hY : Y.IsSymm) (hc : 0 < C) (hn : 4*C ≤ ν)
    (he : ∀ a ξ, Allowed M P Y a ξ → -(ν^2 * (a*ξ)) ≤ C * (ν^2*(a*a)+ξ*ξ)) :
    ∃ c, |2*c-1| ≤ 1 + 4*C/ν ∧ BoundaryLine M P Y ν c := by
  have hp : 0 < ν := by linarith
  obtain ⟨a, ξ, ha, hne⟩ := exists_allowed hM P hY
  have hd : ν*a + ξ ≠ 0 := by
    intro hz
    have hg : ξ = -(ν*a) := by linarith
    subst ξ
    have hna : a ≠ 0 := by
      rintro rfl
      simp at hne
    have hpos : 0 < (ν - 2*C) * ν^2 * a^2 :=
      mul_pos (mul_pos (by linarith) (sq_pos_of_pos hp)) (sq_pos_of_ne_zero hna)
    linarith only [hpos, he _ _ ha]
  let c := ν*a/(ν*a+ξ)
  have hg : Allowed M P Y c (ν*(1-c)) := by
    have h₀ := ha.scale (ν/(ν*a+ξ))
    convert h₀ using 1 <;> dsimp only [c] <;> field_simp
    ring
  refine ⟨c, ?_, ?_⟩
  · have hw : ν * ((2*c-1)^2-1) ≤ 2*C * ((2*c-1)^2+1) := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
      linarith only [he _ _ hg]
    have hb := wave_bound hc hn zero_le_one hw
    rw [mul_one, show 8*C/ν = 2*(4*C/ν) by ring] at hb
    linarith only [hb, sq_nonneg (|2*c-1|-1), sq_abs (2*c-1)]
  intro b η
  constructor
  · intro hb
    have h := hb.uniqueLine hg hM hY
    refine ⟨(ν*b + η)/ν, ?_, ?_⟩
    · field_simp
      linarith only [h]
    · rw [div_mul_cancel₀ _ hp.ne']
      linarith only [h]
  · rintro ⟨s, rfl, rfl⟩
    rw [mul_assoc]
    exact hg.scale s

theorem close_port (hM : M.IsSymm) (hY : Y.IsSymm) (hc : 0 < C) (hn : 4*C ≤ ν)
    (hp : ∀ a b, Port M (stacked P) a b →
      ν^2 * |a ⬝ᵥ b| ≤ C * (ν^2 * (a ⬝ᵥ a) + b ⬝ᵥ b))
    (hy : ∀ u, C * (ν^2 * (u ⬝ᵥ u) + (Y *ᵥ u) ⬝ᵥ Y *ᵥ u) ≤ ν^2 * (u ⬝ᵥ Y *ᵥ u)) :
    ∃ c, |2*c-1| ≤ 1 + 4*C/ν ∧ BoundaryLine M P Y ν c := by
  apply line_of_energy hM hY hc hn
  intro a ξ ha
  obtain ⟨u, hu⟩ := ha.toPort
  have e := (mul_le_mul_of_nonneg_left (neg_le_abs _) (sq_nonneg ν)).trans (hp _ _ hu)
  simp only [dot_pack, dotProduct_neg, neg_dotProduct, neg_neg] at e
  linarith only [e, hy u]

end Line


/-- Section 4. A single bound independent of the degree and the core controls
the whole allowed line at all sufficiently large frequencies. The threshold
may depend on how quickly the spectral assumptions take effect. -/
theorem reflection {M : ℝ → Matrix (Option κ) (Option κ) ℝ}
    {P : ℝ → Matrix ι (Option κ) ℝ}
    (hs : ∀ᶠ t in atTop, (M t).IsSymm)
    (hM : ∀ i j, RatAtTop (fun t => M t i j))
    (hP : ∀ i j, RatAtTop (fun t => P t i j)) :
    ∃ C > (0 : ℝ), ∀ {l : Filter α} {ν : α → ℝ} {Y : α → Matrix ι ι ℝ},
      Tendsto ν l atTop → CoreGrowth l ν Y →
      ∀ᶠ i in l, ∃ c, |2*c-1| ≤ 1 + C/ν i ∧
        BoundaryLine (M ((ν i)^2)) (P ((ν i)^2)) (Y i) (ν i) c := by
  have hU (i j) : RatAtTop (fun t => stacked (P t) i j) := by
    cases i
    · exact RatAtTop.const _
    · exact hP _ _
  obtain ⟨C, hc, hp⟩ := port_estimate hs hM (U := fun t => stacked (P t)) hU
  refine ⟨4*C, by positivity, ?_⟩
  intro l ν Y hν hy
  have ht : Tendsto (fun i => (ν i)^2) l atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hν
  filter_upwards [ht.eventually hs, ht.eventually hp, hy.symm, hy.absorb hν hc,
    hν.eventually (eventually_ge_atTop (4*C))] with i h₁ h₂ h₃ h₄ h₅
  exact close_port h₁ h₃ hc h₅ h₂ h₄

end TidalCamouflage.Interface
