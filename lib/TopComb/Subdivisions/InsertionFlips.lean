module

public import TopComb.Subdivisions.Flips

/-!
# Flips that insert a point

Let `T` be a triangulation of a configuration of different points and let `p` be a label that `T`
does not use. The point `a p` lies in the relative interior of a unique simplex `F` of `T`.

* `insertPoint`: the subdivision with the cells `G` that do not contain `F` and the cells `G ∪ {p}`
  for the simplices `G` of `T` that contain `F`.
* `exists_isFlip_insert`: there is a flip from `T` to a triangulation that uses `p` and all labels
  that `T` uses. In the plane this is the subdivision of a triangle, or of the two triangles at an
  edge.
* `exists_reflTransGen_isFlip_full`: from every triangulation one comes by flips to a triangulation
  that uses all points.

These results hold in every dimension.

## References

* J. De Loera, J. Rambau, F. Santos, *Triangulations. Structures for algorithms and applications*.
-/

@[expose] public section

open Finset
open Set (range)

namespace TopComb.Subdivisions

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a : ι → E} {u : ι → ℝ} {F : Finset ι} {p : ι}

namespace Subdivision

variable {T : Subdivision a}

/-- Two cells whose relative interiors have a common point are equal; here for a family of sets that
are compared with the cells of a subdivision. -/
private theorem disjoint_of_cells {C D G H : Finset ι} (hG : G ∈ T.cells) (hH : H ∈ T.cells)
    (hGH : G ≠ H)
    (hC : ∀ x w, IsRep a w x → (∀ i, w i ≠ 0 ↔ i ∈ C) → ∃ w', IsRep a w' x ∧ ∀ i, w' i ≠ 0 ↔ i ∈ G)
    (hD : ∀ x w, IsRep a w x → (∀ i, w i ≠ 0 ↔ i ∈ D) → ∃ w', IsRep a w' x ∧ ∀ i, w' i ≠ 0 ↔ i ∈ H) :
    Disjoint (intrinsicInterior ℝ (convexHull ℝ (a '' (C : Set ι))))
      (intrinsicInterior ℝ (convexHull ℝ (a '' (D : Set ι)))) := by
  refine Set.disjoint_left.2 fun x hx hx' => hGH ?_
  obtain ⟨w, hw, hwC⟩ := mem_intrinsicInterior_convexHull_iff.1 hx
  obtain ⟨v, hv, hvD⟩ := mem_intrinsicInterior_convexHull_iff.1 hx'
  obtain ⟨w', hw', hwG⟩ := hC x w hw hwC
  obtain ⟨v', hv', hvH⟩ := hD x v hv hvD
  exact eq_of_pos hG hH hw' hwG hv' hvH

variable [DecidableEq ι]

/-- **Insertion of a point into the cells of a triangulation.** The point `a p` lies in the relative
interior of the cell `F`, and `p` belongs to no cell. -/
def insertPoint (T : Subdivision a) (hu : IsRep a u (a p)) (huF : ∀ i, u i ≠ 0 ↔ i ∈ F)
    (hp : ∀ C ∈ T.cells, p ∉ C) : Subdivision a where
  cells := {C | (C ∈ T.cells ∧ ¬F ⊆ C) ∨ ∃ G ∈ T.cells, F ⊆ G ∧ C = insert p G}
  nonempty := by
    rintro C (h | ⟨G, -, -, rfl⟩)
    · exact T.nonempty h.1
    · exact insert_nonempty _ _
  mem_of_isCellFace := by
    rintro C G' (⟨hC, hFC⟩ | ⟨G, hG, hFG, rfl⟩) hface hne
    · exact .inl ⟨T.mem_of_isCellFace hC hface hne, fun h => hFC (h.trans hface.subset)⟩
    · obtain ⟨ℓ, hℓ, hG'⟩ := hface
      have hℓp : ℓ (a p) = ∑ i, u i * ℓ (a i) := hu.affineMap_eq ℓ
      have hterm (i : ι) : 0 ≤ u i * ℓ (a i) := by
        by_cases hi : u i = 0
        · simp [hi]
        · exact mul_nonneg (hu.nonneg i) (hℓ i (mem_insert_of_mem (hFG ((huF i).1 hi))))
      by_cases hp' : p ∈ G'
      · have h0 := ((hG' p).1 hp').2
        rw [hℓp] at h0
        have hF : F ⊆ G' := fun i hi => (hG' i).2 ⟨mem_insert_of_mem (hFG hi),
          (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun i _ => hterm i).1 h0 i
              (mem_univ i))).resolve_left
            ((huF i).2 hi)⟩
        have hpF : p ∉ F := fun h => hp G hG (hFG h)
        have hF' : F ⊆ G'.erase p := fun i hi => mem_erase.2 ⟨fun h => hpF (h ▸ hi), hF hi⟩
        refine .inr ⟨G'.erase p, T.mem_of_isCellFace hG ⟨ℓ, fun i hi => hℓ i (mem_insert_of_mem hi),
          fun i => ?_⟩ ?_, hF', (insert_erase hp').symm⟩
        · rw [mem_erase, hG', mem_insert]
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h2.resolve_left h1, h3⟩
          · rintro ⟨h1, h2⟩
            exact ⟨fun h => hp G hG (h ▸ h1), .inr h1, h2⟩
        · obtain ⟨i, hi⟩ := hu.exists_ne_zero
          exact ⟨i, hF' ((huF i).1 hi)⟩
      · refine .inl ⟨T.mem_of_isCellFace hG ⟨ℓ, fun i hi => hℓ i (mem_insert_of_mem hi),
            fun i => ?_⟩ hne,
          fun hF => hp' ((hG' p).2 ⟨mem_insert_self _ _, ?_⟩)⟩
        · rw [hG', mem_insert]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1.resolve_left ?_, h2⟩
            rintro rfl
            exact hp' ((hG' i).2 ⟨mem_insert.2 h1, h2⟩)
          · rintro ⟨h1, h2⟩
            exact ⟨.inr h1, h2⟩
        · rw [hℓp]
          refine sum_eq_zero fun i _ => ?_
          by_cases hi : u i = 0
          · simp [hi]
          · rw [((hG' i).1 (hF ((huF i).1 hi))).2, mul_zero]
  exists_mem := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := T.exists_mem hx
    by_cases hF : F ⊆ C
    · exact ⟨insert p C, .inr ⟨C, hC, hF, rfl⟩,
        convexHull_mono (Set.image_mono (coe_subset.2 (subset_insert p C))) hxC⟩
    · exact ⟨C, .inl ⟨hC, hF⟩, hxC⟩
  disjoint := by
    have key (C : Finset ι) (hC : (C ∈ T.cells ∧ ¬F ⊆ C) ∨ ∃ G ∈ T.cells, F ⊆ G ∧ C = insert p G) :
        ∃ G ∈ T.cells, ((C = G ∧ ¬F ⊆ G) ∨ (C = insert p G ∧ F ⊆ G)) ∧ ∀ x w, IsRep a w x →
          (∀ i, w i ≠ 0 ↔ i ∈ C) → ∃ w', IsRep a w' x ∧ ∀ i, w' i ≠ 0 ↔ i ∈ G := by
      rcases hC with ⟨hC, hFC⟩ | ⟨G, hG, hFG, rfl⟩
      · exact ⟨C, hC, .inl ⟨rfl, hFC⟩, fun x w hw hwC => ⟨w, hw, hwC⟩⟩
      · refine ⟨G, hG, .inr ⟨rfl, hFG⟩, fun x w hw hwC => ?_⟩
        have hpG := hp G hG
        have hup : u p = 0 := not_not.1 fun h => hpG (hFG ((huF p).1 h))
        refine ⟨fun i => (if i = p then 0 else w i) + w p * u i, ⟨fun i => ?_, ?_, ?_⟩, fun i => ?_⟩
        · refine add_nonneg ?_ (mul_nonneg (hw.nonneg p) (hu.nonneg i))
          split_ifs
          · exact le_rfl
          · exact hw.nonneg i
        · rw [sum_add_distrib, ← mul_sum, hu.sum_eq, mul_one, ← hw.sum_eq,
            ← add_sum_erase univ w (mem_univ p), ← add_sum_erase univ _ (mem_univ p), ite_eq_left rfl,
            zero_add, add_comm]
          congr 1
          exact sum_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi)
        · simp_rw [add_smul, mul_smul]
          rw [sum_add_distrib, ← smul_sum, hu.sum_smul, ← hw.sum_smul,
            ← add_sum_erase univ (fun i => w i • a i) (mem_univ p), ← add_sum_erase univ _ (mem_univ p),
            ite_eq_left rfl, zero_smul, zero_add, add_comm]
          congr 1
          exact sum_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi)]
        · have hwp : 0 < w p := lt_of_le_of_ne (hw.nonneg p) ((hwC p).2 (mem_insert_self _ _)).symm
          change (if i = p then 0 else w i) + w p * u i ≠ 0 ↔ i ∈ G
          constructor
          · intro h
            by_contra hi
            have h1 : u i = 0 := not_not.1 fun h => hi (hFG ((huF i).1 h))
            rw [h1, mul_zero, add_zero] at h
            split_ifs at h with hip
            · exact h rfl
            · exact ((mem_insert.1 ((hwC i).1 h)).resolve_left hip |> hi)
          · intro hi
            have hip : i ≠ p := fun h => hpG (h ▸ hi)
            rw [ite_eq_right hip]
            exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hw.nonneg i)
              ((hwC i).2 (mem_insert_of_mem hi)).symm) (mul_nonneg hwp.le (hu.nonneg i))).ne'
    intro C D hC hD hCD
    obtain ⟨G, hG, hCG, h1⟩ := key C hC
    obtain ⟨H, hH, hDH, h2⟩ := key D hD
    refine disjoint_of_cells hG hH ?_ h1 h2
    rintro rfl
    refine hCD ?_
    rcases hCG with h | h <;> rcases hDH with h' | h'
    · exact h.1.trans h'.1.symm
    · exact (h.2 h'.2).elim
    · exact (h'.2 h.2).elim
    · exact h.1.trans h'.1.symm

theorem mem_insertPoint {hu : IsRep a u (a p)} {huF : ∀ i, u i ≠ 0 ↔ i ∈ F} {hp : ∀ C ∈ T.cells, p ∉ C}
    {C : Finset ι} : C ∈ (T.insertPoint hu huF hp).cells ↔
      (C ∈ T.cells ∧ ¬F ⊆ C) ∨ ∃ G ∈ T.cells, F ⊆ G ∧ C = insert p G := Iff.rfl

theorem le_insertPoint {hu : IsRep a u (a p)} {huF : ∀ i, u i ≠ 0 ↔ i ∈ F} {hp : ∀ C ∈ T.cells, p ∉ C} :
    T ≤ T.insertPoint hu huF hp := by
  intro C hC
  by_cases hF : F ⊆ C
  · exact ⟨insert p C, .inr ⟨C, hC, hF, rfl⟩, subset_insert _ _⟩
  · exact ⟨C, .inl ⟨hC, hF⟩, subset_rfl⟩

/-- The subdivision after the insertion of a point is an almost triangulation. -/
theorem isAlmostTriangulation_insertPoint (hT : T.IsTriangulation) (hF : F ∈ T.cells)
    {hu : IsRep a u (a p)} {huF : ∀ i, u i ≠ 0 ↔ i ∈ F} {hp : ∀ C ∈ T.cells, p ∉ C} :
    (T.insertPoint hu huF hp).IsAlmostTriangulation (Pi.single p 1 - u) := by
  have hup : u p = 0 := not_not.1 fun h => hp F hF ((huF p).1 h)
  have hz : ∑ i, (Pi.single p 1 - u : ι → ℝ) i = 0 := by simp [hu.sum_eq]
  have hz' : ∑ i, (Pi.single p 1 - u : ι → ℝ) i • a i = 0 := by
    simp [sub_smul, hu.sum_smul, Pi.single_apply]
  refine ⟨fun h => ?_, ⟨insert p F, .inr ⟨F, hF, subset_rfl, rfl⟩, hz, hz', fun i hi => ?_⟩, ?_⟩
  · have := congrFun h p
    simp [hup] at this
  · by_contra h
    rw [mem_insert, not_or] at h
    refine hi ?_
    have h1 : u i = 0 := not_not.1 fun h' => h.2 ((huF i).1 h')
    simp [h.1, h1]
  · intro C y hC hy
    refine ⟨y p, ?_⟩
    have key (G : Finset ι) (hG : G ∈ T.cells) (h : ∀ i, (y - y p •
        (Pi.single p 1 - u) : ι → ℝ) i ≠ 0 → i ∈ G) :
        y = y p • (Pi.single p 1 - u) := by
      refine sub_eq_zero.1 (affineIndependent_cell_iff.1 (hT G hG) _ ⟨?_, ?_, h⟩)
      · simp only [Pi.sub_apply, Pi.smul_apply, sum_sub_distrib, ← smul_sum]
        rw [hy.1, ← sum_sub_distrib]
        have : ∑ i, ((Pi.single p 1 : ι → ℝ) i - u i) = 0 := hz
        rw [this, smul_zero, sub_zero]
      · have h1 : ∑ i, (y - y p • (Pi.single p 1 - u) : ι → ℝ) i • a i =
            ∑ i, y i • a i - y p • ∑ i, (Pi.single p 1 - u : ι → ℝ) i • a i := by
          rw [smul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [Pi.sub_apply, sub_smul, Pi.smul_apply, smul_assoc]
        rw [h1, hy.2.1, hz', smul_zero, sub_zero]
    rcases hC with ⟨hC, -⟩ | ⟨G, hG, hFG, rfl⟩
    · have h0 : y p = 0 := not_not.1 fun h => hp C hC (hy.2.2 p h)
      refine key C hC fun i hi => hy.2.2 i ?_
      simpa [h0] using hi
    · refine key G hG fun i hi => ?_
      by_contra hiG
      refine hi ?_
      have h1 : u i = 0 := not_not.1 fun h => hiG (hFG ((huF i).1 h))
      by_cases hip : i = p
      · subst hip
        simp [hup]
      · have h2 : y i = 0 := not_not.1 fun h => hiG ((mem_insert.1 (hy.2.2 i h)).resolve_left hip)
        simp [h1, h2, hip]

end Subdivision

open Subdivision

/-- **A flip that inserts a point**: if the triangulation `T` does not use the label `p`, there is a
flip to a triangulation that uses `p` and all labels that `T` uses. -/
theorem exists_isFlip_insert (ha : Function.Injective a) {T : Subdivision a} (hT : T.IsTriangulation)
    (hp : {p} ∉ T.cells) : ∃ T' : Subdivision a, IsFlip T T' ∧ {p} ∈ T'.cells ∧
      ∀ q, {q} ∈ T.cells → {q} ∈ T'.cells := by
  classical
  have hp' (C : Finset ι) (hC : C ∈ T.cells) (h : p ∈ C) : False :=
    hp (hT.mem_of_subset hC (singleton_subset_iff.2 h) (singleton_nonempty p))
  obtain ⟨C, hC, hpC⟩ := T.exists_mem (subset_convexHull ℝ _ (Set.mem_range_self p))
  obtain ⟨F, u, hF, hu, huF⟩ := exists_carrier hpC
  have hne : F.Nonempty := by
    obtain ⟨i, hi⟩ := hu.exists_ne_zero
    exact ⟨i, (huF i).1 hi⟩
  have hFT := T.mem_of_isCellFace hC hF hne
  have hpF : p ∉ F := hp' F hFT
  -- the simplex `F` is not a vertex
  have hF2 (q : ι) : ∃ i ∈ F, i ≠ q := by
    by_contra H
    push Not at H
    obtain ⟨i, hi⟩ := hne
    have hFq : ∀ j, j ≠ i → u j = 0 := fun j hj => not_not.1 fun h =>
      hj ((H j ((huF j).1 h)).trans (H i hi).symm)
    have h1 : u i = 1 := by rw [← hu.sum_eq, Fintype.sum_eq_single i hFq]
    have h2 : a p = a i := by
      rw [← hu.sum_smul, Fintype.sum_eq_single i fun j hj => by rw [hFq j hj, zero_smul], h1, one_smul]
    exact hpF (ha h2 ▸ hi)
  let S := T.insertPoint hu huF hp'
  set z : ι → ℝ := Pi.single p 1 - u with hz
  have hS : S.IsAlmostTriangulation z := isAlmostTriangulation_insertPoint hT hFT
  have hup : u p = 0 := not_not.1 fun h => hpF ((huF p).1 h)
  have hneg (i : ι) (hi : i ∈ F) : z i < 0 := by
    have h1 : i ≠ p := fun h => hpF (h ▸ hi)
    have h2 := lt_of_le_of_ne (hu.nonneg i) ((huF i).2 hi).symm
    simp [hz, h1, h2]
  have hTS := hS.isTriangulation_le_iff.1 ⟨hT, le_insertPoint⟩
  have hTz : T = S.refineBy z := by
    refine hTS.resolve_right fun h => ?_
    rw [h, hS.mem_refineBy_neg_iff] at hFT
    obtain ⟨-, -, i, hi, hiF⟩ := hFT
    have h1 : u i = 0 := not_not.1 fun h => hiF ((huF i).1 h)
    rw [hz, Pi.sub_apply, h1, sub_zero] at hi
    exact hi.not_ge ((isRep_single a p).nonneg i)
  refine ⟨S.refineBy (-z), ⟨S, z, hS, hTz, rfl⟩, ?_, fun q hq => ?_⟩
  · obtain ⟨i, hi, hip⟩ := hF2 p
    exact hS.mem_refineBy_neg_iff.2 ⟨singleton_nonempty p, ⟨insert p F, .inr ⟨F, hFT, subset_rfl, rfl⟩,
      singleton_subset_iff.2 (mem_insert_self _ _)⟩, i, hneg i hi, by simpa using hip⟩
  · obtain ⟨i, hi, hiq⟩ := hF2 q
    obtain ⟨D, hD, hqD⟩ := (le_insertPoint : T ≤ S) _ hq
    exact hS.mem_refineBy_neg_iff.2 ⟨singleton_nonempty q, ⟨D, hD, hqD⟩, i, hneg i hi,
        by simpa using hiq⟩

/-- **Every triangulation is connected by flips to a triangulation that uses all points.** -/
theorem exists_reflTransGen_isFlip_full (ha : Function.Injective a) {T : Subdivision a}
    (hT : T.IsTriangulation) : ∃ T' : Subdivision a, Relation.ReflTransGen IsFlip T T' ∧
      T'.IsTriangulation ∧ ∀ p, {p} ∈ T'.cells := by
  classical
  induction hn : #(univ.filter fun p => {p} ∉ T.cells) using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    by_cases hfull : ∀ p, {p} ∈ T.cells
    · exact ⟨T, .refl, hT, hfull⟩
    push Not at hfull
    obtain ⟨p, hp⟩ := hfull
    obtain ⟨T', hTT', hpT', hq⟩ := exists_isFlip_insert ha hT hp
    obtain ⟨T'', h1, h2, h3⟩ := ih _ (by
      rw [← hn]
      refine card_lt_card (Finset.ssubset_iff_of_subset (fun q hq' => ?_) |>.2 ⟨p, by simpa using hp,
        by simpa using hpT'⟩)
      rw [mem_filter] at hq' ⊢
      exact ⟨mem_univ q, fun h => hq'.2 (hq q h)⟩) hTT'.symm.isTriangulation rfl
    exact ⟨T'', .head hTT' h1, h2, h3⟩

end TopComb.Subdivisions
