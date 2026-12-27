module

public import TopComb.Incidences.CrossingNumbers
public import TopComb.Incidences.StraightLine

@[expose] public section

/-!
# Crossings of straight-line drawings, and the crossing number of `K₅`

* `TopComb.Incidences.crossingCount_segmentDrawing`: in a straight-line drawing of a simple graph
  two edges have at most one crossing, so the number of crossings is the number of pairs of edges
  that cross. `TopComb.Incidences.graphCrossingNumber_le_segmentDrawing`: this number is an upper
  bound for the crossing number.
* `TopComb.Incidences.graphCrossingNumber_completeGraph_five`: **the crossing number of the complete
  graph `K₅` is `1`.** The drawing has the vertices `(0, 0)`, `(6, 0)`, `(0, 6)`, `(1, 1)`,
  `(1, 2)`. The same holds for the other two crossing numbers
  (`TopComb.Incidences.independentCrossingNumber_completeGraph_five`,
  `TopComb.Incidences.pairCrossingNumber_completeGraph_five`).
-/

noncomputable section

open Set Topology unitInterval

namespace TopComb.Incidences

section Segments

variable {V X : Type*} [AddCommGroup X] [Module ℝ X] {G : SimpleGraph V} {p : V → X}

/-- Two open segments with two different common points, of which none contains an end of the other,
have the same ends. -/
theorem eq_or_eq_of_mem_openSegment {a b c d x y : X} (hx : x ∈ openSegment ℝ a b)
    (hy : y ∈ openSegment ℝ a b) (hx' : x ∈ openSegment ℝ c d) (hy' : y ∈ openSegment ℝ c d)
    (hxy : x ≠ y) (ha : a ∉ openSegment ℝ c d) (hb : b ∉ openSegment ℝ c d)
    (hc : c ∉ openSegment ℝ a b) (hd : d ∉ openSegment ℝ a b) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [openSegment_eq_image_lineMap] at *
  obtain ⟨t₁, ht₁, rfl⟩ := hx
  obtain ⟨t₂, ht₂, rfl⟩ := hy
  obtain ⟨s₁, hs₁, h₁⟩ := hx'
  obtain ⟨s₂, hs₂, h₂⟩ := hy'
  simp only [AffineMap.lineMap_apply_module'] at *
  have ht : t₂ - t₁ ≠ 0 := fun h => hxy (by rw [sub_eq_zero.1 h])
  have hs : s₂ - s₁ ≠ 0 := fun h => hxy (by rw [← h₁, ← h₂, sub_eq_zero.1 h])
  -- the ends of the second segment on the line of the first
  set r : ℝ := (t₂ - t₁) / (s₂ - s₁) with hr
  have hr0 : r ≠ 0 := div_ne_zero ht hs
  have h₃ : d - c = r • (b - a) := by
    have h : (s₂ - s₁) • (d - c) = (t₂ - t₁) • (b - a) := by
      rw [sub_smul, sub_smul, ← add_sub_add_right_eq_sub _ _ c, h₁, h₂, add_sub_add_right_eq_sub]
    rw [hr, div_eq_inv_mul, mul_smul, ← h, inv_smul_smul₀ hs]
  have h₄ : c = (t₁ - s₁ * r) • (b - a) + a := by
    have : c = s₁ • (d - c) + c - s₁ • (d - c) := by abel
    rw [this, h₁, h₃, smul_smul, sub_smul]
    abel
  have h₅ : d = (t₁ - s₁ * r + r) • (b - a) + a := by
    rw [add_smul, ← h₃, add_right_comm, ← h₄]
    abel
  have h₆ : ¬ ((0 : ℝ) < t₁ - s₁ * r ∧ t₁ - s₁ * r < 1) := fun h => hc ⟨_, h, h₄.symm⟩
  have h₇ : ¬ ((0 : ℝ) < t₁ - s₁ * r + r ∧ t₁ - s₁ * r + r < 1) := fun h => hd ⟨_, h, h₅.symm⟩
  -- the ends of the first segment on the line of the second
  have h₈ (u : ℝ) : ((u - (t₁ - s₁ * r)) / r) • (d - c) + c = u • (b - a) + a := by
    rw [h₃, smul_smul, div_mul_cancel₀ _ hr0]
    nth_rw 1 [h₄]
    rw [← add_assoc, ← add_smul, sub_add_cancel]
  have h₉ : ¬ (0 < (0 - (t₁ - s₁ * r)) / r ∧ (0 - (t₁ - s₁ * r)) / r < 1) := fun h =>
    ha ⟨_, h, by rw [AffineMap.lineMap_apply_module', h₈, zero_smul, zero_add]⟩
  have h₁₀ : ¬ (0 < (1 - (t₁ - s₁ * r)) / r ∧ (1 - (t₁ - s₁ * r)) / r < 1) := fun h =>
    hb ⟨_, h, by rw [AffineMap.lineMap_apply_module', h₈, one_smul, sub_add_cancel]⟩
  have ht1 := ht₁.1
  have ht2 := ht₁.2
  have hs1 := hs₁.1
  have hs2 := hs₁.2
  rcases lt_or_gt_of_ne hr0 with hr' | hr'
  · right
    have hneg {u : ℝ} (h1 : u < 0) (h2 : r < u) : 0 < u / r ∧ u / r < 1 :=
      ⟨div_pos_of_neg_of_neg h1 hr', (div_lt_one_of_neg hr').2 h2⟩
    have h1 : t₁ - s₁ * r = 1 := by
      have h1 : 0 < t₁ - s₁ * r := by nlinarith
      have h2 : t₁ - s₁ * r + r < 1 := by nlinarith
      have h3 : 1 ≤ t₁ - s₁ * r := not_lt.1 fun h => h₆ ⟨h1, h⟩
      refine le_antisymm (not_lt.1 fun h => h₁₀ (hneg (by linarith) (by linarith))) h3
    have h2 : t₁ - s₁ * r + r = 0 := by
      have h2 : t₁ - s₁ * r + r < 1 := by nlinarith
      have h3 : t₁ - s₁ * r + r ≤ 0 := not_lt.1 fun h => h₇ ⟨h, h2⟩
      refine le_antisymm h3 (not_lt.1 fun h => h₉ (hneg (by linarith) (by linarith)))
    exact ⟨by rw [h₅, h2, zero_smul, zero_add], by rw [h₄, h1, one_smul, sub_add_cancel]⟩
  · left
    rw [div_pos_iff_of_pos_right hr', div_lt_iff₀ hr'] at h₉ h₁₀
    have h1 : t₁ - s₁ * r = 0 := by
      have h1 : t₁ - s₁ * r < 1 := by nlinarith
      have h2 : 0 < t₁ - s₁ * r + r := by nlinarith
      have h3 : t₁ - s₁ * r ≤ 0 := not_lt.1 fun h => h₆ ⟨h, h1⟩
      refine le_antisymm h3 (not_lt.1 fun h => h₉ ⟨by linarith, by linarith⟩)
    have h2 : t₁ - s₁ * r + r = 1 := by
      have h2 : 0 < t₁ - s₁ * r + r := by nlinarith
      have h3 : 1 ≤ t₁ - s₁ * r + r := not_lt.1 fun h => h₇ ⟨h2, h⟩
      refine le_antisymm (not_lt.1 fun h => h₁₀ ⟨by linarith, by linarith⟩) h3
    exact ⟨by rw [h₄, h1, zero_smul, zero_add], by rw [h₅, h2, one_smul, sub_add_cancel]⟩

variable [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
  {hp : Function.Injective p} {hv : AvoidsVertices G p}

/-- Two different edges of a straight-line drawing have at most one crossing. -/
theorem subsingleton_inter_segmentDrawing {e e' : G.edgeSet} (h : e ≠ e') :
    ((segmentDrawing G p hp hv).interior e ∩
      (segmentDrawing G p hp hv).interior e').Subsingleton := by
  obtain ⟨e, he⟩ := e
  obtain ⟨e', he'⟩ := e'
  induction e using Sym2.ind with | _ a b => ?_
  induction e' using Sym2.ind with | _ c d => ?_
  rw [interior_segmentDrawing rfl, interior_segmentDrawing rfl]
  intro x hx y hy
  by_contra hxy
  refine h (Subtype.ext (Sym2.eq_iff.2 ?_))
  rcases eq_or_eq_of_mem_openSegment hx.1 hy.1 hx.2 hy.2 hxy (hv _ _ _ he') (hv _ _ _ he')
    (hv _ _ _ he) (hv _ _ _ he) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hp h1, hp h2⟩
  · exact Or.inr ⟨hp h1, hp h2⟩

/-- **The number of crossings of a straight-line drawing is the number of pairs of edges that
cross.** -/
theorem crossingCount_segmentDrawing : (segmentDrawing G p hp hv).crossingCount =
    (segmentDrawing G p hp hv).crossingPairs.encard :=
  CrossingDrawing.crossingCount_eq_encard fun _ _ => subsingleton_inter_segmentDrawing

/-- **The crossing number of a simple graph is at most the number of pairs of edges that cross in a
straight-line drawing.** -/
theorem graphCrossingNumber_le_segmentDrawing (h : X ≃ₜ ℂ) :
    graphCrossingNumber G ≤ (segmentDrawing G p hp hv).crossingPairs.encard :=
  crossingCount_segmentDrawing (hp := hp) (hv := hv) ▸ crossingNumber_le h _

end Segments

/-! ### The crossing number of `K₅` -/

namespace CompleteGraphFive

/-- The vertices of the drawing of `K₅`. -/
def pt : Fin 5 → ℤ × ℤ := ![(0, 0), (6, 0), (0, 6), (1, 1), (1, 2)]

/-- Twice the oriented area of the triangle `i j k`. -/
def area (i j k : Fin 5) : ℤ :=
  ((pt j).1 - (pt i).1) * ((pt k).2 - (pt i).2) - ((pt j).2 - (pt i).2) * ((pt k).1 - (pt i).1)

/-- The points in the complex plane. -/
def point (i : Fin 5) : ℂ := ⟨(pt i).1, (pt i).2⟩

/-- The affine function that vanishes on the line through the points `i` and `j`. -/
def lineForm (i j : Fin 5) (z : ℂ) : ℝ :=
  ((pt j).1 - (pt i).1) * (z.im - (pt i).2) - ((pt j).2 - (pt i).2) * (z.re - (pt i).1)

theorem lineForm_point (i j k : Fin 5) : lineForm i j (point k) = area i j k := by
  simp [lineForm, point, area]

theorem exists_lineForm_eq {i j k l : Fin 5} {z : ℂ} (hz : z ∈ openSegment ℝ (point k) (point l)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, lineForm i j z = (1 - t) * area i j k + t * area i j l := by
  rw [openSegment_eq_image] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  refine ⟨t, ht, ?_⟩
  rw [← lineForm_point, ← lineForm_point]
  simp only [lineForm, Complex.add_im, Complex.smul_im, Complex.add_re, Complex.smul_re,
    smul_eq_mul]
  ring

theorem lineForm_eq_zero {i j : Fin 5} {z : ℂ} (hz : z ∈ openSegment ℝ (point i) (point j)) :
    lineForm i j z = 0 := by
  obtain ⟨t, -, h⟩ := exists_lineForm_eq (i := i) (j := j) hz
  have h1 : area i j i = 0 := by simp [area]
  have h2 : area i j j = 0 := by simp only [area]; ring
  rw [h, h1, h2]
  simp

theorem area_ne_zero : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → area i j k ≠ 0 := by decide

theorem point_injective : Function.Injective point := fun i j h => by
  have h1 : (pt i).1 = (pt j).1 := Int.cast_injective (α := ℝ) (congrArg Complex.re h)
  have h2 : (pt i).2 = (pt j).2 := Int.cast_injective (α := ℝ) (congrArg Complex.im h)
  have h3 : ∀ i j : Fin 5, pt i = pt j → i = j := by decide
  exact h3 i j (Prod.ext h1 h2)

theorem avoidsVertices : AvoidsVertices (⊤ : SimpleGraph (Fin 5)) point := by
  intro i j k hij hk
  have h : area i j k = 0 := by
    have := lineForm_eq_zero hk
    rw [lineForm_point] at this
    exact_mod_cast this
  by_cases hki : i = k
  · exact hij (point_injective (hki ▸ left_mem_openSegment_iff.1 (hki ▸ hk)))
  · by_cases hkj : j = k
    · exact hij (point_injective (hkj ▸ right_mem_openSegment_iff.1 (hkj ▸ hk)))
    · exact area_ne_zero i j k hij hki hkj h

/-- If the points `k`, `l` lie on one side of the line `i j`, the segments do not cross. -/
theorem disjoint_of_area {i j k l : Fin 5} (h : 0 < area i j k * area i j l) :
    Disjoint (openSegment ℝ (point i) (point j)) (openSegment ℝ (point k) (point l)) := by
  refine disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨t, ht, h1⟩ := exists_lineForm_eq (i := i) (j := j) hz'
  rw [lineForm_eq_zero hz] at h1
  have h0 : (0 : ℝ) < area i j k * area i j l := by exact_mod_cast h
  have ht0 := ht.1
  have ht1 : 0 < 1 - t := sub_pos.2 ht.2
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h0 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · have := mul_pos ht1 h2
    have := mul_pos ht0 h3
    linarith
  · have := mul_neg_of_pos_of_neg ht1 h2
    have := mul_neg_of_pos_of_neg ht0 h3
    linarith

theorem area_cases : ∀ i j k l : Fin 5, i ≠ k → i ≠ l → j ≠ k → j ≠ l → i ≠ j → k ≠ l →
    0 < area i j k * area i j l ∨ 0 < area k l i * area k l j ∨
      s(s(i, j), s(k, l)) = s(s(0, 4), s(2, 3)) := by decide +kernel

theorem encard_crossingPairs_le_one :
    (segmentDrawing (⊤ : SimpleGraph (Fin 5)) point point_injective
      avoidsVertices).crossingPairs.encard ≤ 1 := by
  rw [← (Sym2.map.injective Subtype.val_injective).encard_image, ← encard_singleton
    (s(s(0, 4), s(2, 3)) : Sym2 (Sym2 (Fin 5)))]
  refine encard_le_encard ?_
  rintro _ ⟨z, hz, rfl⟩
  induction z using Sym2.ind with | _ e e' => ?_
  have hd := isProper_segmentDrawing e e' hz
  obtain ⟨e, he⟩ := e
  obtain ⟨e', he'⟩ := e'
  induction e using Sym2.ind with | _ i j => ?_
  induction e' using Sym2.ind with | _ k l => ?_
  obtain ⟨-, x, hx, hx'⟩ := hz
  rw [interior_segmentDrawing rfl] at hx hx'
  have h1 := hd i (Sym2.mem_mk_left _ _)
  have h2 := hd j (Sym2.mem_mk_right _ _)
  simp only [Sym2.mem_iff, not_or] at h1 h2
  rcases area_cases i j k l h1.1 h1.2 h2.1 h2.2 he he' with h | h | h
  · exact (disjoint_left.1 (disjoint_of_area h) hx hx').elim
  · exact (disjoint_left.1 (disjoint_of_area h) hx' hx).elim
  · exact h

end CompleteGraphFive

open CompleteGraphFive

/-- The independent crossing number of `K₅` is `1`. -/
theorem independentCrossingNumber_completeGraph_five : independentCrossingNumber
    (Subtype.val : (⊤ : SimpleGraph (Fin 5)).edgeSet → Sym2 (Fin 5)) = 1 := by
  refine le_antisymm ((independentCrossingNumber_le_crossingNumber _).trans
    ((graphCrossingNumber_le_segmentDrawing (hp := point_injective) (hv := avoidsVertices)
      (Homeomorph.refl ℂ)).trans encard_crossingPairs_le_one)) ?_
  have h1 := card_add_six_le_add_independentCrossingNumber
    (ends := (Subtype.val : (⊤ : SimpleGraph (Fin 5)).edgeSet → Sym2 (Fin 5)))
    Subtype.val_injective (fun e => SimpleGraph.not_isDiag_of_mem_edgeSet _ e.2) (by simp)
  have h2 : Nat.card (⊤ : SimpleGraph (Fin 5)).edgeSet = 10 := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    rfl
  rw [h2, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  by_contra! h3
  rw [Order.lt_one_iff] at h3
  rw [h3] at h1
  norm_num at h1

/-- **The crossing number of the complete graph `K₅` is `1`.** -/
theorem graphCrossingNumber_completeGraph_five :
    graphCrossingNumber (⊤ : SimpleGraph (Fin 5)) = 1 :=
  le_antisymm ((graphCrossingNumber_le_segmentDrawing (hp := point_injective)
    (hv := avoidsVertices) (Homeomorph.refl ℂ)).trans encard_crossingPairs_le_one)
    (independentCrossingNumber_completeGraph_five.symm.trans_le
      (independentCrossingNumber_le_crossingNumber _))

/-- The pairwise crossing number of `K₅` is `1`. -/
theorem pairCrossingNumber_completeGraph_five : pairCrossingNumber
    (Subtype.val : (⊤ : SimpleGraph (Fin 5)).edgeSet → Sym2 (Fin 5)) = 1 :=
  le_antisymm ((pairCrossingNumber_le_crossingNumber _).trans_eq
      graphCrossingNumber_completeGraph_five)
    (independentCrossingNumber_completeGraph_five.symm.trans_le
      (independentCrossingNumber_le_pairCrossingNumber _))

end TopComb.Incidences
