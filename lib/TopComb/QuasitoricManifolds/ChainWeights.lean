module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import TopComb.CohenMacaulay.Homology
public import TopComb.QuasitoricManifolds.Space

/-!
# Weights on chains and the cubical cone

Let `X` be a finite poset that is isomorphic, with the reversed order, to the poset of the faces of
a simplicial complex `K` with the empty face; the isomorphism is `s`. The points of the realization
of the order complex of `X` are the weights `w : X → ℝ` of total weight `1` whose support is a
chain. They correspond to the points of the cube `[0, 1]^ι` for which the coordinates smaller than
`1` form a face of `K`: the coordinate `i` of the point for `w` is the total weight of all `x` with
`i ∉ s x`. In the other direction, for a point `r` of the cube the weight of `x` is the length of
the set of all `t ∈ [0, 1)` such that `s x` is the set of all `i` with `r i ≤ t`.

## Main results

* `TopComb.QuasitoricManifolds.chainWeights`: the weights on chains.
* `TopComb.QuasitoricManifolds.chainWeightsHomeomorph`: the homeomorphism to
  `TopComb.QuasitoricManifolds.orbitCube`.
-/

@[expose] public section

open Set MeasureTheory

namespace TopComb.QuasitoricManifolds

/-- The weights of total weight `1` on a finite poset whose support is a chain; these are the points
of the realization of the order complex. -/
def chainWeights (X : Type*) [Fintype X] [PartialOrder X] : Set (X → ℝ) :=
  {w | (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1 ∧ ∀ x y, w x ≠ 0 → w y ≠ 0 → x ≤ y ∨ y ≤ x}

variable {X ι : Type*} [Fintype X] [PartialOrder X] {w : X → ℝ}

theorem chainWeights.le_one (hw : w ∈ chainWeights X) (x : X) : w x ≤ 1 :=
  hw.2.1 ▸ Finset.single_le_sum (fun y _ => hw.1 y) (Finset.mem_univ x)

theorem isCompact_chainWeights : IsCompact (chainWeights X) := by
  refine (isCompact_univ_pi fun _ : X => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun w hw x _ => ⟨hw.1 x, chainWeights.le_one hw x⟩
  have h : chainWeights X = (⋂ x, {w | 0 ≤ w x}) ∩ ({w | ∑ x, w x = 1} ∩
      ⋂ x, ⋂ y, ⋂ _ : ¬ (x ≤ y ∨ y ≤ x), {w | w x * w y = 0}) := by
    ext w
    simp only [chainWeights, mem_ofPred_eq, mem_inter_iff, mem_iInter, mul_eq_zero]
    refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x y => ?_
    tauto
  rw [h]
  refine (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
    ((isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const).inter
      (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply x).mul (continuous_apply y)) continuous_const))

variable [Fintype ι] (s : X → Finset ι)

/-- The coordinate `i` is the total weight of all `x` with `i ∉ s x`. -/
noncomputable def levelMap (w : X → ℝ) (i : ι) : ℝ :=
  open scoped Classical in ∑ x with i ∉ s x, w x

/-- The set of all `i` with `r i ≤ t`. -/
noncomputable def level (r : ι → ℝ) (t : ℝ) : Finset ι := {i | r i ≤ t}

@[simp] theorem mem_level {r : ι → ℝ} {t : ℝ} {i : ι} : i ∈ level r t ↔ r i ≤ t := by
  simp [level]

/-- The length of the set of all `t ∈ [0, 1)` with `level r t = s x`. -/
noncomputable def levelWeight (r : ι → ℝ) (x : X) : ℝ :=
  (volume.restrict (Ico (0 : ℝ) 1)).real (level r ⁻¹' {s x})

theorem measurableSet_level (r : ι → ℝ) (σ : Finset ι) : MeasurableSet (level r ⁻¹' {σ}) := by
  have h : level r ⁻¹' {σ} = ⋂ i, {t | r i ≤ t ↔ i ∈ σ} := by
    ext t
    simp only [mem_preimage, mem_singleton_iff, Finset.ext_iff, mem_level, mem_iInter,
      mem_ofPred_eq]
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ∈ σ
  · simp only [hi, iff_true]
    exact measurableSet_Ici
  · simp only [hi, iff_false, not_le]
    exact measurableSet_Iio

variable {s}

omit [Fintype X] [PartialOrder X] in
/-- The sum of the lengths of the levels in a finite set. -/
theorem sum_levelWeight (hs : Function.Injective s) (r : ι → ℝ) (T : Finset X) :
    ∑ x ∈ T, levelWeight s r x =
      (volume.restrict (Ico (0 : ℝ) 1)).real {t | ∃ x ∈ T, level r t = s x} := by
  classical
  have h := sum_measureReal_preimage_singleton (μ := volume.restrict (Ico (0 : ℝ) 1))
    (T.image s) (f := level r) fun σ _ => measurableSet_level r σ
  rw [Finset.sum_image fun x _ y _ h => hs h] at h
  refine h.trans (congrArg _ ?_)
  ext t
  simp [eq_comm]

/-- The weights are determined by the coordinates. -/
theorem levelWeight_levelMap (hs : ∀ x y, x ≤ y ↔ s y ⊆ s x) (hw : w ∈ chainWeights X) :
    levelWeight s (levelMap s w) = w := by
  classical
  have hinj : Function.Injective s := fun x y h =>
    le_antisymm ((hs x y).2 h.symm.subset) ((hs y x).2 h.subset)
  have hle (x : X) : w x ≤ levelWeight s (levelMap s w) x := by
    by_cases hx : w x = 0
    · rw [hx]
      exact measureReal_nonneg
    let A := ∑ y with x < y, w y
    have hA : 0 ≤ A := Finset.sum_nonneg fun y _ => hw.1 y
    have hAx : A + w x = ∑ y with x ≤ y, w y := by
      rw [add_comm, ← Finset.sum_insert (by simp)]
      refine Finset.sum_congr (Finset.ext fun y => ?_) fun _ _ => rfl
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        le_iff_eq_or_lt, eq_comm]
    have hA1 : A + w x ≤ 1 := by
      rw [hAx, ← hw.2.1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hw.1 y
    have hsub : Ico A (A + w x) ⊆ level (levelMap s w) ⁻¹' {s x} ∩ Ico 0 1 := by
      refine fun t ht => ⟨?_, hA.trans ht.1, ht.2.trans_le hA1⟩
      rw [mem_preimage, mem_singleton_iff]
      ext i
      rw [mem_level]
      constructor
      · intro h
        by_contra hi
        refine (ht.2.trans_le ?_).not_ge h
        rw [hAx]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hw.1 y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact fun h => hi ((hs x y).1 hy h)
      · intro hi
        refine le_trans ?_ ht.1
        rw [levelMap, ← Finset.sum_filter_ne_zero]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hw.1 y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rcases hw.2.2 x y hx hy.2 with h | h
        · exact lt_of_le_of_ne h fun h => hy.1 (h ▸ hi)
        · exact absurd ((hs y x).1 h hi) hy.1
    rw [levelWeight, measureReal_restrict_apply (measurableSet_level _ _)]
    refine le_trans ?_ (measureReal_mono hsub ((measure_mono inter_subset_right).trans_lt
      measure_Ico_lt_top).ne)
    rw [Real.volume_real_Ico_of_le (by linarith [hw.1 x])]
    linarith
  have hsum : ∑ x, levelWeight s (levelMap s w) x ≤ ∑ x, w x := by
    rw [sum_levelWeight hinj, hw.2.1]
    refine (measureReal_mono (subset_univ _)).trans ?_
    simp
  funext x
  exact ((Finset.sum_eq_sum_iff_of_le fun y _ => hle y).1
    (le_antisymm (Finset.sum_le_sum fun y _ => hle y) hsum) x (Finset.mem_univ x)).symm

variable {K : PreAbstractSimplicialComplex ι}

/-- The levels of a point of the cube are faces. -/
theorem level_mem_augFaces {r : ι → ℝ} (hr : r ∈ orbitCube K) {t : ℝ} (ht : t < 1) :
    level r t ∈ augFaces K := by
  obtain ⟨-, σ, hσ, h⟩ := hr
  have h1 : level r t ⊆ σ := fun i hi => by
    by_contra hcon
    exact absurd (h i hcon ▸ mem_level.1 hi) ht.not_ge
  rcases (level r t).eq_empty_or_nonempty with h2 | h2
  · exact .inl h2
  · rcases hσ with rfl | hσ
    · exact absurd (Finset.subset_empty.1 h1) h2.ne_empty
    · exact .inr (K.isRelLowerSet_faces hσ |>.2 h1 h2)

/-- Every point of the cube is the image of weights on a chain. -/
theorem levelWeight_mem (hs : ∀ x y, x ≤ y ↔ s y ⊆ s x) (hK : range s = augFaces K) {r : ι → ℝ}
    (hr : r ∈ orbitCube K) :
    levelWeight s r ∈ chainWeights X ∧ levelMap s (levelWeight s r) = r := by
  classical
  have hinj : Function.Injective s := fun x y h =>
    le_antisymm ((hs x y).2 h.symm.subset) ((hs y x).2 h.subset)
  have hlev {t : ℝ} (ht : t < 1) : ∃ x, s x = level r t :=
    hK.symm.subset (level_mem_augFaces hr ht)
  refine ⟨⟨fun x => measureReal_nonneg, ?_, fun x y hx hy => ?_⟩, ?_⟩
  · rw [sum_levelWeight hinj, measureReal_restrict_apply']
    · have h : {t | ∃ x ∈ Finset.univ, level r t = s x} ∩ Ico (0 : ℝ) 1 = Ico 0 1 :=
        inter_eq_right.2 fun t ht => (hlev ht.2).imp fun x hx => ⟨Finset.mem_univ x, hx.symm⟩
      rw [h, Real.volume_real_Ico_of_le zero_le_one, sub_zero]
    · exact measurableSet_Ico
  · have hne {x : X} (hx : levelWeight s r x ≠ 0) : ∃ t, level r t = s x := by
      by_contra! hcon
      refine hx ?_
      rw [levelWeight, show level r ⁻¹' {s x} = ∅ from
        eq_empty_of_forall_notMem fun t ht => hcon t ht, measureReal_empty]
    obtain ⟨t, ht⟩ := hne hx
    obtain ⟨u, hu⟩ := hne hy
    rw [hs, hs, ← ht, ← hu]
    refine (le_total t u).symm.imp (fun h i hi => ?_) fun h i hi => ?_
    all_goals exact mem_level.2 ((mem_level.1 hi).trans h)
  · funext i
    rw [levelMap, sum_levelWeight hinj, measureReal_restrict_apply' measurableSet_Ico]
    have h : {t | ∃ x ∈ Finset.univ.filter (fun x => i ∉ s x), level r t = s x} ∩ Ico (0 : ℝ) 1 =
        Ico 0 (r i) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_inter_iff, mem_ofPred_eq,
        mem_Ico]
      constructor
      · rintro ⟨⟨x, hx, h⟩, h0, -⟩
        exact ⟨h0, not_le.1 fun hi => hx (h ▸ mem_level.2 hi)⟩
      · rintro ⟨h0, h1⟩
        have ht : t < 1 := h1.trans_le (hr.1 i).2
        obtain ⟨x, hx⟩ := hlev ht
        exact ⟨⟨x, fun hi => h1.not_ge (mem_level.1 (hx ▸ hi)), hx.symm⟩, h0, ht⟩
    rw [h, Real.volume_real_Ico_of_le (hr.1 i).1, sub_zero]

omit [Fintype ι] in
/-- The coordinates of weights on a chain form a point of the cube. -/
theorem levelMap_mem (hs : ∀ x y, x ≤ y ↔ s y ⊆ s x) (hK : range s = augFaces K)
    (hw : w ∈ chainWeights X) : levelMap s w ∈ orbitCube K := by
  classical
  refine ⟨fun i => ⟨Finset.sum_nonneg fun x _ => hw.1 x, ?_⟩, ?_⟩
  · rw [← hw.2.1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hw.1 x
  · have hne : (Finset.univ.filter fun x => w x ≠ 0).Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
      have h1 := hw.2.1
      rw [Finset.sum_eq_zero fun x hx => not_not.1 (hcon hx)] at h1
      exact zero_ne_one h1
    obtain ⟨x, hx⟩ := Finset.exists_minimal hne
    refine ⟨s x, hK ▸ mem_range_self x, fun i hi => ?_⟩
    rw [levelMap, ← hw.2.1]
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    by_contra hwy
    have hx0 : w x ≠ 0 := (Finset.mem_filter.1 hx.1).2
    have hxy : x ≤ y := (hw.2.2 x y hx0 hwy).elim id fun h =>
      hx.2 (Finset.mem_filter.2 ⟨Finset.mem_univ y, hwy⟩) h
    refine hy (Finset.mem_filter.2 ⟨Finset.mem_univ y, fun h => hi ((hs x y).1 hxy h)⟩)

/-- **The cubical cone and the order complex of the faces**: the weights on the chains of `X`
correspond to the points of the cube for which the coordinates smaller than `1` form a face. -/
noncomputable def chainWeightsHomeomorph (hs : ∀ x y, x ≤ y ↔ s y ⊆ s x)
    (hK : range s = augFaces K) : chainWeights X ≃ₜ orbitCube K :=
  have : CompactSpace (chainWeights X) := isCompact_iff_compactSpace.1 isCompact_chainWeights
  Continuous.homeoOfEquivCompactToT2 (f :=
    { toFun w := ⟨levelMap s w, levelMap_mem hs hK w.2⟩
      invFun r := ⟨levelWeight s r, (levelWeight_mem hs hK r.2).1⟩
      left_inv w := Subtype.ext (levelWeight_levelMap hs w.2)
      right_inv r := Subtype.ext (levelWeight_mem hs hK r.2).2 })
    (Continuous.subtype_mk (continuous_pi fun _ => continuous_finsetSum _ fun x _ =>
      (continuous_apply x).comp continuous_subtype_val) _)

theorem chainWeightsHomeomorph_apply (hs : ∀ x y, x ≤ y ↔ s y ⊆ s x)
    (hK : range s = augFaces K) (w : chainWeights X) (i : ι) [DecidablePred fun x => i ∉ s x] :
    (chainWeightsHomeomorph hs hK w).1 i = ∑ x with i ∉ s x, w.1 x :=
  Finset.sum_congr (Finset.ext fun x => by simp) fun _ _ => rfl

end TopComb.QuasitoricManifolds
