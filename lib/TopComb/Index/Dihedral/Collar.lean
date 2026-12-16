module

public import TopComb.Obstruction.DegreeCalculus

@[expose] public section

/-!
# The collar identity for a cell between two walls

Let a cell be parametrized by a chart `χ : ℝ × W → X` on `(a, b) × B` (an angle `α ∈ (a, b)` and
a bounded open set `B` of a finite-dimensional space `W`), and let `Φ : ℝ → X → ℝ × W` be a
homotopy, read in coordinates of the target. The **collar map** on `(a − 1, b + 1) × B` is
`A(α, w) = Φ(t(α), χ(clamp α, w))`, where `t(α)` is the distance of `α` to `[a, b]` and
`clamp α` its nearest point there. It is `Φ 0 ∘ χ` on the cell and runs through the homotopy on
the two slabs over the walls `α = a` and `α = b`.

If `Φ 1` has no zeros on the closed cell, `Φ t` has none on the corner `χ([a, b] × ∂B)` for
`t ∈ [0, 1]`, and `Φ 0` has none on the two walls, then moving the time to `1` shows that the
collar map has degree `0`, and additivity (`TopComb.brouwerDegree_eq_add`) splits it
(`collar_identity`):

`deg(Φ 0 ∘ χ, (a, b) × B) + deg(slabLo, (a − 1, a) × B) + deg(slabHi, (b, b + 1) × B) = 0`,

with `slabLo(α, w) = Φ(a − α, χ(a, w))` and `slabHi(α, w) = Φ(α − b, χ(b, w))`.

If `Φ 1` is only known to have no zeros on the two walls (`CollarHypRel`), the same argument
moves the time of the collar map to `1` and gives the **relative collar identity**
(`collar_identity_rel`):

`deg(Φ 0 ∘ χ, (a, b) × B) + deg(slabLo) + deg(slabHi) = deg(Φ 1 ∘ χ, (a, b) × B)`.

A slab splits further along a hypersurface of the wall where the homotopy has no zeros
(`brouwerDegree_slab_split`), and pieces exchanged by a symmetry have equal degrees up to sign
(`TopComb.brouwerDegree_image_of_equivariant`).
-/

noncomputable section

open Set Topology TauCeti

namespace TopComb.Dihedral

variable {W X : Type*} [NormedAddCommGroup W] [TopologicalSpace X]

/-- The distance of `α` to `[a, b]`. -/
def timeOf (a b α : ℝ) : ℝ := max 0 (max (a - α) (α - b))

/-- The nearest point of `[a, b]` to `α`. -/
def clampA (a b α : ℝ) : ℝ := max a (min b α)

/-- The collar map `A(α, w) = Φ(t(α), χ(clamp α, w))`. -/
def collarMap (Φ : ℝ → X → ℝ × W) (χ : ℝ × W → X) (a b : ℝ) (u : ℝ × W) : ℝ × W :=
  Φ (timeOf a b u.1) (χ (clampA a b u.1, u.2))

/-- The homotopy on the slab over the wall `α = a`. -/
def slabLo (Φ : ℝ → X → ℝ × W) (χ : ℝ × W → X) (a : ℝ) (u : ℝ × W) : ℝ × W :=
  Φ (a - u.1) (χ (a, u.2))

/-- The homotopy on the slab over the wall `α = b`. -/
def slabHi (Φ : ℝ → X → ℝ × W) (χ : ℝ × W → X) (b : ℝ) (u : ℝ × W) : ℝ × W :=
  Φ (u.1 - b) (χ (b, u.2))

/-- The hypotheses of the collar identity. -/
structure CollarHyp (Φ : ℝ → X → ℝ × W) (χ : ℝ × W → X) (a b : ℝ) (B : Set W) : Prop where
  lt : a < b
  isOpen : IsOpen B
  isBounded : Bornology.IsBounded B
  continuous : Continuous fun p : ℝ × X => Φ p.1 p.2
  continuous_chart : Continuous χ
  one : ∀ α ∈ Icc a b, ∀ w ∈ closure B, Φ 1 (χ (α, w)) ≠ 0
  corner : ∀ t ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc a b, ∀ w ∈ frontier B, Φ t (χ (α, w)) ≠ 0
  wallLo : ∀ w ∈ closure B, Φ 0 (χ (a, w)) ≠ 0
  wallHi : ∀ w ∈ closure B, Φ 0 (χ (b, w)) ≠ 0

/-- The hypotheses of the relative collar identity: those of `CollarHyp`, with `Φ 1` nonzero
only on the two walls. -/
structure CollarHypRel (Φ : ℝ → X → ℝ × W) (χ : ℝ × W → X) (a b : ℝ) (B : Set W) : Prop where
  lt : a < b
  isOpen : IsOpen B
  isBounded : Bornology.IsBounded B
  continuous : Continuous fun p : ℝ × X => Φ p.1 p.2
  continuous_chart : Continuous χ
  oneLo : ∀ w ∈ closure B, Φ 1 (χ (a, w)) ≠ 0
  oneHi : ∀ w ∈ closure B, Φ 1 (χ (b, w)) ≠ 0
  corner : ∀ t ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc a b, ∀ w ∈ frontier B, Φ t (χ (α, w)) ≠ 0
  wallLo : ∀ w ∈ closure B, Φ 0 (χ (a, w)) ≠ 0
  wallHi : ∀ w ∈ closure B, Φ 0 (χ (b, w)) ≠ 0

theorem CollarHyp.toRel {Φ : ℝ → X → ℝ × W} {χ : ℝ × W → X} {a b : ℝ} {B : Set W}
    (h : CollarHyp Φ χ a b B) : CollarHypRel Φ χ a b B :=
  ⟨h.lt, h.isOpen, h.isBounded, h.continuous, h.continuous_chart,
    fun w hw => h.one a ⟨le_rfl, h.lt.le⟩ w hw, fun w hw => h.one b ⟨h.lt.le, le_rfl⟩ w hw,
    h.corner, h.wallLo, h.wallHi⟩

theorem continuous_timeOf (a b : ℝ) : Continuous (timeOf a b) := by
  unfold timeOf; fun_prop

theorem continuous_clampA (a b : ℝ) : Continuous (clampA a b) := by
  unfold clampA; fun_prop

theorem clampA_mem {a b : ℝ} (hab : a ≤ b) (α : ℝ) : clampA a b α ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

theorem timeOf_nonneg (a b α : ℝ) : 0 ≤ timeOf a b α := le_max_left _ _

theorem timeOf_of_mem {a b α : ℝ} (h : α ∈ Icc a b) : timeOf a b α = 0 := by
  unfold timeOf; rw [max_eq_left]; exact max_le (by linarith [h.1]) (by linarith [h.2])

theorem clampA_of_mem {a b α : ℝ} (h : α ∈ Icc a b) : clampA a b α = α := by
  unfold clampA; rw [min_eq_right h.2, max_eq_right h.1]

theorem timeOf_of_le {a b α : ℝ} (hab : a ≤ b) (h : α ≤ a) : timeOf a b α = a - α := by
  unfold timeOf
  rw [max_eq_left (by linarith : α - b ≤ a - α), max_eq_right (by linarith)]

theorem timeOf_of_ge {a b α : ℝ} (hab : a ≤ b) (h : b ≤ α) : timeOf a b α = α - b := by
  unfold timeOf
  rw [max_eq_right (by linarith : a - α ≤ α - b), max_eq_right (by linarith)]

theorem clampA_of_le {a b α : ℝ} (_hab : a ≤ b) (h : α ≤ a) : clampA a b α = a := by
  unfold clampA; rw [min_eq_right (by linarith), max_eq_left h]

theorem clampA_of_ge {a b α : ℝ} (_hab : a ≤ b) (h : b ≤ α) : clampA a b α = b := by
  unfold clampA; rw [min_eq_left h, max_eq_right _hab]

theorem timeOf_le_one {a b α : ℝ} (_hab : a ≤ b) (h : α ∈ Icc (a - 1) (b + 1)) :
    timeOf a b α ≤ 1 :=
  max_le zero_le_one (max_le (by linarith [h.1]) (by linarith [h.2]))

theorem timeOf_lt_one {a b α : ℝ} (_hab : a ≤ b) (h : α ∈ Ioo (a - 1) (b + 1)) :
    timeOf a b α < 1 :=
  max_lt zero_lt_one (max_lt (by linarith [h.1]) (by linarith [h.2]))

theorem timeOf_eq_one {a b α : ℝ} (hab : a ≤ b) (h : α = a - 1 ∨ α = b + 1) :
    timeOf a b α = 1 := by
  rcases h with rfl | rfl
  · rw [timeOf_of_le hab (by linarith)]; ring
  · rw [timeOf_of_ge hab (by linarith)]; ring

variable {Φ : ℝ → X → ℝ × W} {χ : ℝ × W → X} {a b : ℝ} {B : Set W}

theorem CollarHypRel.continuous_comp (h : CollarHypRel Φ χ a b B) {f : ℝ × W → ℝ}
    {g : ℝ × W → ℝ × W} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun u => Φ (f u) (χ (g u)) :=
  h.continuous.comp (hf.prodMk (h.continuous_chart.comp hg))

theorem CollarHypRel.continuous_collarMap (h : CollarHypRel Φ χ a b B) :
    Continuous (collarMap Φ χ a b) :=
  h.continuous_comp ((continuous_timeOf a b).comp continuous_fst)
    (((continuous_clampA a b).comp continuous_fst).prodMk continuous_snd)

theorem CollarHyp.continuous_comp (h : CollarHyp Φ χ a b B) {f : ℝ × W → ℝ}
    {g : ℝ × W → ℝ × W} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun u => Φ (f u) (χ (g u)) :=
  h.toRel.continuous_comp hf hg

theorem CollarHyp.continuous_collarMap (h : CollarHyp Φ χ a b B) :
    Continuous (collarMap Φ χ a b) :=
  h.toRel.continuous_collarMap

/-- The collar domain `(a − 1, b + 1) × B`. -/
def colDom (a b : ℝ) (B : Set W) : Set (ℝ × W) := Ioo (a - 1) (b + 1) ×ˢ B

theorem closure_Ioo_prod {c d : ℝ} (hcd : c < d) (B : Set W) :
    closure (Ioo c d ×ˢ B) = Icc c d ×ˢ closure B := by
  rw [closure_prod_eq, closure_Ioo hcd.ne]

theorem frontier_Ioo_prod {c d : ℝ} (hcd : c < d) {B : Set W} (u : ℝ × W)
    (hu : u ∈ frontier (Ioo c d ×ˢ B)) :
    (u.1 ∈ Icc c d ∧ u.2 ∈ frontier B) ∨ ((u.1 = c ∨ u.1 = d) ∧ u.2 ∈ closure B) := by
  rw [frontier_prod_eq, closure_Ioo hcd.ne, frontier_Ioo hcd] at hu
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

theorem isBounded_Ioo_prod {c d : ℝ} {B : Set W} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (Ioo c d ×ˢ B) :=
  Metric.isBounded_Ioo c d |>.prod hB

variable [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Zero sets in the closure of a bounded set avoiding the frontier are compact. -/
theorem isCompact_zeros_of_closure {f : ℝ × W → ℝ × W} {Ω : Set (ℝ × W)} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hf : ContinuousOn f (closure Ω))
    (hfr : ∀ u ∈ frontier Ω, f u ≠ 0) : IsCompact {u ∈ Ω | f u = 0} :=
  isCompact_zeros_of_notMem_image_frontier hΩ hbdd hf fun ⟨u, hu, h0⟩ => hfr u hu h0

/-- The collar map has degree `0`: the time can be moved to `1`, where there are no zeros. -/
theorem brouwerDegree_collarMap_eq_zero (h : CollarHyp Φ χ a b B) :
    brouwerDegree (collarMap Φ χ a b) (colDom a b B) 0 = 0 := by
  have hab : a - 1 < b + 1 := by linarith [h.lt]
  let K : ℝ × (ℝ × W) → ℝ × W := fun p =>
    Φ (min 1 (p.1 + timeOf a b p.2.1)) (χ (clampA a b p.2.1, p.2.2))
  have hK : Continuous K := h.continuous.comp
    ((continuous_const.min (continuous_fst.add ((continuous_timeOf a b).comp
      (continuous_fst.comp continuous_snd)))).prodMk (h.continuous_chart.comp
      (((continuous_clampA a b).comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))))
  have h0 : EqOn (collarMap Φ χ a b) (fun u => K (0, u)) (colDom a b B) := by
    intro u hu
    simp only [collarMap, K, zero_add]
    rw [min_eq_right (timeOf_le_one h.lt.le (Ioo_subset_Icc_self hu.1))]
  rw [brouwerDegree_congr_on h0]
  unfold colDom
  rw [brouwerDegree_eq_of_homotopyOn (isOpen_Ioo.prod h.isOpen)
    (isBounded_Ioo_prod h.isBounded) hK.continuousOn ?_]
  · refine brouwerDegree_eq_zero_of_forall_ne fun u hu => ?_
    simp only [K, min_eq_left (by linarith [timeOf_nonneg a b u.1] :
      (1 : ℝ) ≤ 1 + timeOf a b u.1)]
    exact h.one _ (clampA_mem h.lt.le _) _ (subset_closure hu.2)
  · intro t ht u hu
    rcases frontier_Ioo_prod hab u hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h.corner _ ⟨le_min zero_le_one (add_nonneg ht.1 (timeOf_nonneg _ _ _)),
        min_le_left _ _⟩ _ (clampA_mem h.lt.le _) _ h2
    · simp only [K, timeOf_eq_one h.lt.le h1,
        min_eq_left (by linarith [ht.1] : (1 : ℝ) ≤ t + 1)]
      exact h.one _ (clampA_mem h.lt.le _) _ h2

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
/-- Zeros of the collar map in the closed collar domain lie in the open domain and off the two
walls. -/
theorem collarMap_ne_zero (h : CollarHypRel Φ χ a b B) {u : ℝ × W}
    (hu : u ∈ Icc (a - 1) (b + 1) ×ˢ closure B)
    (hz : collarMap Φ χ a b u = 0) :
    u ∈ colDom a b B ∧ u.1 ≠ a ∧ u.1 ≠ b := by
  obtain ⟨h1, h2⟩ := hu
  have ht := timeOf_le_one h.lt.le h1
  have hcl := clampA_mem h.lt.le u.1
  have hw : u.2 ∈ B := by
    by_contra hw
    exact h.corner _ ⟨timeOf_nonneg _ _ _, ht⟩ _ hcl _ ⟨h2, by rwa [h.isOpen.interior_eq]⟩ hz
  refine ⟨⟨⟨?_, ?_⟩, hw⟩, ?_, ?_⟩
  · rcases h1.1.lt_or_eq with h1' | h1'
    · exact h1'
    · exfalso; apply h.oneLo _ h2
      rw [← clampA_of_le h.lt.le (by linarith : u.1 ≤ a),
        ← timeOf_eq_one h.lt.le (Or.inl h1'.symm)]
      exact hz
  · rcases h1.2.lt_or_eq with h1' | h1'
    · exact h1'
    · exfalso; apply h.oneHi _ h2
      rw [← clampA_of_ge h.lt.le (by linarith : b ≤ u.1), ← timeOf_eq_one h.lt.le (Or.inr h1')]
      exact hz
  · intro hua
    apply h.wallLo _ h2
    have := hz
    simp only [collarMap, hua, timeOf_of_mem ⟨le_rfl, h.lt.le⟩,
      clampA_of_mem ⟨le_rfl, h.lt.le⟩] at this
    exact this
  · intro hub
    apply h.wallHi _ h2
    have := hz
    simp only [collarMap, hub, timeOf_of_mem ⟨h.lt.le, le_rfl⟩,
      clampA_of_mem ⟨h.lt.le, le_rfl⟩] at this
    exact this

/-- The degree of the collar map is the degree of `Φ 0 ∘ χ` on the cell plus the degrees of the
two slab homotopies. -/
theorem brouwerDegree_collarMap_eq_add (h : CollarHypRel Φ χ a b B) :
    brouwerDegree (collarMap Φ χ a b) (colDom a b B) 0 =
      brouwerDegree (fun u => Φ 0 (χ u)) (Ioo a b ×ˢ B) 0 +
        brouwerDegree (slabLo Φ χ a) (Ioo (a - 1) a ×ˢ B) 0 +
        brouwerDegree (slabHi Φ χ b) (Ioo b (b + 1) ×ˢ B) 0 := by
  have hab : a - 1 < b + 1 := by linarith [h.lt]
  have hD : IsOpen (colDom a b B) := isOpen_Ioo.prod h.isOpen
  have hA := h.continuous_collarMap
  have hKc : IsCompact {u ∈ colDom a b B | collarMap Φ χ a b u = 0} := by
    refine isCompact_zeros_of_closure hD (isBounded_Ioo_prod h.isBounded) hA.continuousOn
      fun u hu hz => ?_
    have hfr : u ∈ closure (colDom a b B) \ colDom a b B := by rwa [← hD.frontier_eq]
    have hu' : u ∈ Icc (a - 1) (b + 1) ×ˢ closure B := by
      rw [← closure_Ioo_prod hab]; exact hfr.1
    exact hfr.2 (collarMap_ne_zero h hu' hz).1
  have hzero : ∀ u ∈ colDom a b B, collarMap Φ χ a b u = 0 →
      u.1 ≠ a ∧ u.1 ≠ b := fun u hu hz =>
    (collarMap_ne_zero h ⟨Ioo_subset_Icc_self hu.1, subset_closure hu.2⟩ hz).2
  -- the cell and the union of the two slabs
  let S : Set (ℝ × W) := (Ioo (a - 1) a ∪ Ioo b (b + 1)) ×ˢ B
  have hS : IsOpen S := (isOpen_Ioo.union isOpen_Ioo).prod h.isOpen
  have h1 := brouwerDegree_eq_add (p := 0) hD (isOpen_Ioo.prod h.isOpen) hS
    (prod_mono (Ioo_subset_Ioo (by linarith) (by linarith)) subset_rfl :
      Ioo a b ×ˢ B ⊆ colDom a b B)
    (prod_mono (union_subset (Ioo_subset_Ioo le_rfl (by linarith [h.lt]))
      (Ioo_subset_Ioo (by linarith [h.lt]) le_rfl)) subset_rfl) hA.continuousOn hKc
    (fun u hu hz => by
      obtain ⟨hua, hub⟩ := hzero u hu hz
      rcases lt_or_gt_of_ne hua with h1 | h1
      · exact Or.inr ⟨Or.inl ⟨hu.1.1, h1⟩, hu.2⟩
      · rcases lt_or_gt_of_ne hub with h2 | h2
        · exact Or.inl ⟨⟨h1, h2⟩, hu.2⟩
        · exact Or.inr ⟨Or.inr ⟨h2, hu.1.2⟩, hu.2⟩)
    (fun u hu hu' _ => by
      rcases hu'.1 with h' | h'
      · linarith [hu.1.1, h'.2]
      · linarith [hu.1.2, h'.1])
  have hKS : IsCompact {u ∈ S | collarMap Φ χ a b u = 0} := by
    convert hKc.inter_right (isOpen_Ioo.preimage continuous_fst :
      IsOpen ((Prod.fst : ℝ × W → ℝ) ⁻¹' Ioo a b)).isClosed_compl using 1
    ext u
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_preimage, S, colDom, mem_prod,
      mem_union, mem_Ioo]
    constructor
    · rintro ⟨⟨h' | h', hB⟩, hz⟩
      · exact ⟨⟨⟨⟨h'.1, by linarith [h'.2, h.lt]⟩, hB⟩, hz⟩, fun hc => by linarith [hc.1, h'.2]⟩
      · exact ⟨⟨⟨⟨by linarith [h'.1, h.lt], h'.2⟩, hB⟩, hz⟩, fun hc => by linarith [hc.2, h'.1]⟩
    · rintro ⟨⟨⟨hI, hB⟩, hz⟩, hc⟩
      obtain ⟨hua, hub⟩ := hzero u ⟨hI, hB⟩ hz
      refine ⟨⟨?_, hB⟩, hz⟩
      by_cases h1 : u.1 < a
      · exact Or.inl ⟨hI.1, h1⟩
      · by_cases h2 : u.1 < b
        · exact absurd ⟨lt_of_le_of_ne (not_lt.1 h1) (Ne.symm hua), h2⟩ hc
        · exact Or.inr ⟨lt_of_le_of_ne (not_lt.1 h2) (Ne.symm hub), hI.2⟩
  have h2 := brouwerDegree_eq_add (p := 0) hS (isOpen_Ioo.prod h.isOpen)
    (isOpen_Ioo.prod h.isOpen) (prod_mono subset_union_left subset_rfl)
    (prod_mono subset_union_right subset_rfl) (hA.continuousOn) hKS
    (fun u hu _ => by
      rcases hu.1 with h' | h'
      · exact Or.inl ⟨h', hu.2⟩
      · exact Or.inr ⟨h', hu.2⟩)
    (fun u hu hu' _ => by linarith [hu.1.2, hu'.1.1, h.lt])
  have e0 : brouwerDegree (collarMap Φ χ a b) (Ioo a b ×ˢ B) 0 =
      brouwerDegree (fun u => Φ 0 (χ u)) (Ioo a b ×ˢ B) 0 := by
    refine brouwerDegree_congr_on fun u hu => ?_
    have hm : u.1 ∈ Icc a b := Ioo_subset_Icc_self hu.1
    simp [collarMap, timeOf_of_mem hm, clampA_of_mem hm]
  have e1 : brouwerDegree (collarMap Φ χ a b) (Ioo (a - 1) a ×ˢ B) 0 =
      brouwerDegree (slabLo Φ χ a) (Ioo (a - 1) a ×ˢ B) 0 := by
    refine brouwerDegree_congr_on fun u hu => ?_
    simp [collarMap, slabLo, timeOf_of_le h.lt.le hu.1.2.le, clampA_of_le h.lt.le hu.1.2.le]
  have e2 : brouwerDegree (collarMap Φ χ a b) (Ioo b (b + 1) ×ˢ B) 0 =
      brouwerDegree (slabHi Φ χ b) (Ioo b (b + 1) ×ˢ B) 0 := by
    refine brouwerDegree_congr_on fun u hu => ?_
    simp [collarMap, slabHi, timeOf_of_ge h.lt.le hu.1.1.le, clampA_of_ge h.lt.le hu.1.1.le]
  rw [← e0, ← e1, ← e2, add_assoc, ← h2, ← h1]

/-- **The collar identity**: the degree of `Φ 0 ∘ χ` on the cell plus the degrees of the two
slab homotopies is `0`. -/
theorem collar_identity (h : CollarHyp Φ χ a b B) :
    brouwerDegree (fun u => Φ 0 (χ u)) (Ioo a b ×ˢ B) 0 +
      brouwerDegree (slabLo Φ χ a) (Ioo (a - 1) a ×ˢ B) 0 +
      brouwerDegree (slabHi Φ χ b) (Ioo b (b + 1) ×ˢ B) 0 = 0 := by
  rw [← brouwerDegree_collarMap_eq_add h.toRel]
  exact brouwerDegree_collarMap_eq_zero h

/-- Moving the time of the collar map to `1`: its degree is that of `Φ 1 ∘ χ` on the cell, as
`Φ 1` has no zeros on the walls. -/
theorem brouwerDegree_collarMap_eq_one (h : CollarHypRel Φ χ a b B) :
    brouwerDegree (collarMap Φ χ a b) (colDom a b B) 0 =
      brouwerDegree (fun u => Φ 1 (χ u)) (Ioo a b ×ˢ B) 0 := by
  have hab : a - 1 < b + 1 := by linarith [h.lt]
  have hD : IsOpen (Ioo (a - 1) (b + 1) ×ˢ B) := isOpen_Ioo.prod h.isOpen
  have hDb : Bornology.IsBounded (Ioo (a - 1) (b + 1) ×ˢ B) := isBounded_Ioo_prod h.isBounded
  let K : ℝ × (ℝ × W) → ℝ × W := fun p =>
    Φ (max p.1 (timeOf a b p.2.1)) (χ (clampA a b p.2.1, p.2.2))
  have hK : Continuous K := h.continuous.comp
    ((continuous_fst.max ((continuous_timeOf a b).comp
      (continuous_fst.comp continuous_snd))).prodMk (h.continuous_chart.comp
      (((continuous_clampA a b).comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))))
  let A₁ : ℝ × W → ℝ × W := fun u => Φ 1 (χ (clampA a b u.1, u.2))
  have hA₁ : Continuous A₁ := h.continuous_comp continuous_const
    (((continuous_clampA a b).comp continuous_fst).prodMk continuous_snd)
  have h0 : EqOn (collarMap Φ χ a b) (fun u => K (0, u)) (Ioo (a - 1) (b + 1) ×ˢ B) :=
    fun u _ => by simp only [collarMap, K, max_eq_right (timeOf_nonneg a b u.1)]
  have h1 : EqOn (fun u => K (1, u)) A₁ (Ioo (a - 1) (b + 1) ×ˢ B) := fun u hu => by
    simp only [K, A₁, max_eq_left (timeOf_le_one h.lt.le (Ioo_subset_Icc_self hu.1))]
  have hwall : ∀ u : ℝ × W, u.2 ∈ closure B → u.1 ∉ Ioo a b → A₁ u ≠ 0 := by
    intro u hw hu
    rcases le_or_gt u.1 a with hle | hlt
    · simp only [A₁, clampA_of_le h.lt.le hle]; exact h.oneLo _ hw
    · have hge : b ≤ u.1 := not_lt.1 fun hb => hu ⟨hlt, hb⟩
      simp only [A₁, clampA_of_ge h.lt.le hge]; exact h.oneHi _ hw
  show brouwerDegree _ (Ioo (a - 1) (b + 1) ×ˢ B) 0 = _
  rw [brouwerDegree_congr_on h0, brouwerDegree_eq_of_homotopyOn hD hDb hK.continuousOn ?_,
    brouwerDegree_congr_on h1]
  · rw [← brouwerDegree_subset_of_zeros_subset (isOpen_Ioo.prod h.isOpen) hD
      (prod_mono (Ioo_subset_Ioo (by linarith : a - 1 ≤ a) (by linarith : b ≤ b + 1))
        subset_rfl) hDb
      hA₁.continuousOn fun u hu hz => ?_]
    · refine brouwerDegree_congr_on fun u hu => ?_
      simp only [A₁, clampA_of_mem (Ioo_subset_Icc_self hu.1)]
    · rw [closure_Ioo_prod hab] at hu
      by_cases hα : u.1 ∈ Ioo a b
      · refine ⟨hα, ?_⟩
        by_contra hw
        exact h.corner 1 ⟨zero_le_one, le_rfl⟩ _ (clampA_mem h.lt.le _) _
          ⟨hu.2, by rwa [h.isOpen.interior_eq]⟩ hz
      · exact absurd hz (hwall u hu.2 hα)
  · intro t ht u hu
    rcases frontier_Ioo_prod hab u hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h.corner _ ⟨le_max_of_le_left ht.1, max_le ht.2 (timeOf_le_one h.lt.le h1)⟩ _
        (clampA_mem h.lt.le _) _ h2
    · have hK1 : K (t, u) = A₁ u := by
        simp only [K, A₁, timeOf_eq_one h.lt.le h1, max_eq_right ht.2]
      rw [hK1]
      refine hwall u h2 fun hα => ?_
      rcases h1 with h1 | h1 <;> rw [h1] at hα <;> linarith [hα.1, hα.2, h.lt]

/-- **The relative collar identity**: if `Φ 1` has no zeros on the two walls, the degree of
`Φ 0 ∘ χ` on the cell plus the degrees of the two slab homotopies is the degree of `Φ 1 ∘ χ` on
the cell. -/
theorem collar_identity_rel (h : CollarHypRel Φ χ a b B) :
    brouwerDegree (fun u => Φ 0 (χ u)) (Ioo a b ×ˢ B) 0 +
      brouwerDegree (slabLo Φ χ a) (Ioo (a - 1) a ×ˢ B) 0 +
      brouwerDegree (slabHi Φ χ b) (Ioo b (b + 1) ×ˢ B) 0 =
      brouwerDegree (fun u => Φ 1 (χ u)) (Ioo a b ×ˢ B) 0 := by
  rw [← brouwerDegree_collarMap_eq_add h, brouwerDegree_collarMap_eq_one h]

/-! ### Splitting and pairing the slabs -/

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
/-- The slab homotopy over the wall `α = b` has no zeros on the frontier of the slab. -/
theorem slabHi_ne_zero_of_frontier (h : CollarHypRel Φ χ a b B) {u : ℝ × W}
    (hu : u ∈ frontier (Ioo b (b + 1) ×ˢ B)) : slabHi Φ χ b u ≠ 0 := by
  rcases frontier_Ioo_prod (by linarith : b < b + 1) u hu with ⟨h1, h2⟩ | ⟨h1 | h1, h2⟩
  · exact h.corner _ ⟨by linarith [h1.1], by linarith [h1.2]⟩ _ ⟨h.lt.le, le_rfl⟩ _ h2
  · simp only [slabHi, h1, sub_self]; exact h.wallHi _ h2
  · simp only [slabHi, h1, add_sub_cancel_left]; exact h.oneHi _ h2

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
/-- The slab homotopy over the wall `α = a` has no zeros on the frontier of the slab. -/
theorem slabLo_ne_zero_of_frontier (h : CollarHypRel Φ χ a b B) {u : ℝ × W}
    (hu : u ∈ frontier (Ioo (a - 1) a ×ˢ B)) : slabLo Φ χ a u ≠ 0 := by
  rcases frontier_Ioo_prod (by linarith : a - 1 < a) u hu with ⟨h1, h2⟩ | ⟨h1 | h1, h2⟩
  · exact h.corner _ ⟨by linarith [h1.2], by linarith [h1.1]⟩ _ ⟨le_rfl, h.lt.le⟩ _ h2
  · simp only [slabLo, h1, sub_sub_cancel]; exact h.oneLo _ h2
  · simp only [slabLo, h1, sub_self]; exact h.wallLo _ h2

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
theorem CollarHypRel.continuous_slabHi (h : CollarHypRel Φ χ a b B) :
    Continuous (slabHi Φ χ b) :=
  h.continuous_comp (continuous_fst.sub continuous_const)
    (continuous_const.prodMk continuous_snd)

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
theorem CollarHypRel.continuous_slabLo (h : CollarHypRel Φ χ a b B) :
    Continuous (slabLo Φ χ a) :=
  h.continuous_comp (continuous_const.sub continuous_fst)
    (continuous_const.prodMk continuous_snd)

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
theorem CollarHyp.continuous_slabHi (h : CollarHyp Φ χ a b B) : Continuous (slabHi Φ χ b) :=
  h.toRel.continuous_slabHi

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
theorem CollarHyp.continuous_slabLo (h : CollarHyp Φ χ a b B) : Continuous (slabLo Φ χ a) :=
  h.toRel.continuous_slabLo

/-- **Splitting a slab** along a part of the wall where the homotopy has no zeros. -/
theorem brouwerDegree_slab_split {S : ℝ × W → ℝ × W} {c d : ℝ}
    (hB : IsOpen B) (hBb : Bornology.IsBounded B) {P₁ P₂ : Set W} (hP₁ : IsOpen P₁)
    (hP₂ : IsOpen P₂) (h₁ : P₁ ⊆ B) (h₂ : P₂ ⊆ B) (hdisj : Disjoint P₁ P₂)
    (hS : Continuous S) (hfr : ∀ u ∈ frontier (Ioo c d ×ˢ B), S u ≠ 0)
    (hsep : ∀ u ∈ Ioo c d ×ˢ B, u.2 ∉ P₁ → u.2 ∉ P₂ → S u ≠ 0) :
    brouwerDegree S (Ioo c d ×ˢ B) 0 =
      brouwerDegree S (Ioo c d ×ˢ P₁) 0 + brouwerDegree S (Ioo c d ×ˢ P₂) 0 := by
  refine brouwerDegree_eq_add (isOpen_Ioo.prod hB) (isOpen_Ioo.prod hP₁) (isOpen_Ioo.prod hP₂)
    (prod_mono subset_rfl h₁) (prod_mono subset_rfl h₂) hS.continuousOn
    (isCompact_zeros_of_closure (isOpen_Ioo.prod hB) (isBounded_Ioo_prod hBb)
      hS.continuousOn hfr) (fun u hu hz => ?_) (fun u hu hu' _ =>
        hdisj.ne_of_mem hu.2 hu'.2 rfl)
  by_contra hn
  simp only [mem_union, mem_prod, not_or, not_and] at hn
  exact hsep u hu (hn.1 hu.1) (hn.2 hu.1) hz

/-- **Pairing two pieces of a slab**: if a symmetry `σ` of the wall exchanges `P` and `σ P` and
intertwines the slab homotopy with a linear automorphism `T` of the target, the two pieces have
degrees `d` and `± d`, so the slab has even degree. -/
theorem even_of_slab_pair {S : ℝ × W → ℝ × W} {c d : ℝ} {P : Set W} (σ : W ≃L[ℝ] W)
    (T : (ℝ × W) ≃L[ℝ] (ℝ × W))
    (hsplit : brouwerDegree S (Ioo c d ×ˢ B) 0 =
      brouwerDegree S (Ioo c d ×ˢ P) 0 + brouwerDegree S (Ioo c d ×ˢ (σ '' P)) 0)
    (heq : ∀ u ∈ Ioo c d ×ˢ P, S (u.1, σ u.2) = T (S u)) :
    Even (brouwerDegree S (Ioo c d ×ˢ B) 0) := by
  let σ' : (ℝ × W) ≃L[ℝ] (ℝ × W) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr σ
  have himg : σ' '' (Ioo c d ×ˢ P) = Ioo c d ×ˢ (σ '' P) := by
    ext ⟨α, w⟩
    simp only [σ', mem_image, mem_prod, Prod.exists, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.coe_refl', id_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨α', w', ⟨hα, hw⟩, rfl, rfl⟩; exact ⟨hα, w', hw, rfl⟩
    · rintro ⟨hα, w', hw, rfl⟩; exact ⟨α, w', ⟨hα, hw⟩, rfl, rfl⟩
  have hp := brouwerDegree_image_of_equivariant_eq σ' T (A := S) (P := Ioo c d ×ˢ P)
    (fun u hu => by simpa [σ'] using heq u hu)
  rw [himg] at hp
  rw [hsplit]
  rcases hp with hp | hp <;> rw [hp]
  · exact ⟨_, rfl⟩
  · exact ⟨0, by ring⟩

end TopComb.Dihedral
