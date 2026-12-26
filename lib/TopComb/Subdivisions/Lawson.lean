module

public import TopComb.Subdivisions.Delaunay
public import TopComb.Subdivisions.InsertionFlips
public import TopComb.Subdivisions.PlanarFlips

/-!
# The triangulations of a planar point set are connected by flips

* `reflTransGen_isFlip_planar`: **the theorem of Lawson**. Any two triangulations of a configuration
  of different points that span the plane are connected by a sequence of flips. The triangulations
  need not use all points, and the points may be in special position.
* `mergeFacet`: the subdivision that is obtained from a triangulation if two simplices with a common
  facet are replaced by their union.
* `exists_isFlip_of_not_isLocallyRegular`: if the local criterion for regularity does not hold,
  there is a flip that lowers the linear interpolation of the heights.

The proof chooses heights close to the squares of the norms such that the regular subdivision `T₀`
is a triangulation. By insertions of points every triangulation is connected to one that uses all
points, and from there flips that lower the interpolation of the heights lead to `T₀`.

## References

* C. Lawson, *Transforming triangulations* (1972).
* J. De Loera, J. Rambau, F. Santos, *Triangulations. Structures for algorithms and applications*.
-/

@[expose] public section

open Finset Module Topology
open Set (range)

namespace TopComb.Subdivisions

section Interpolation

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a : ι → E} {h z : ι → ℝ} {x : E}

namespace Subdivision

variable {S T : Subdivision a} {C F G : Finset ι} {r s : ι}

/-! ### The interpolation of heights before and after a flip -/

/-- The support of the coordinates in a refinement lies in each cell of `S` that contains the point.
-/
private theorem coords_mem (S : Subdivision a) (hx : x ∈ convexHull ℝ (range a)) :
    ∃ B ∈ S.cells, ∀ T : Subdivision a, T ≤ S → ∀ i, T.coords x i ≠ 0 → i ∈ B := by
  obtain ⟨C, hC, hxC⟩ := S.exists_mem hx
  obtain ⟨B, w, hB, hw, hwB⟩ := exists_carrier hxC
  have hne : B.Nonempty := by
    obtain ⟨i, hi⟩ := hw.exists_ne_zero
    exact ⟨i, (hwB i).1 hi⟩
  have hBS := S.mem_of_isCellFace hC hB hne
  refine ⟨B, hBS, fun T hTS i hi => ?_⟩
  obtain ⟨D, hD, hxD⟩ := T.exists_mem_cells_coords hx
  obtain ⟨D', hD', hDD'⟩ := hTS D hD
  have h1 := T.isRep_coords hx
  exact (S.isCellFace_of_isRep hBS hD' hw hwB h1 fun i hi => hDD' (hxD i hi)).mem_of_isRep hw
    (fun i => (hwB i).1) h1 (fun i hi => hDD' (hxD i hi)) i hi

/-- **A flip changes the coordinates by nonnegative multiples of the circuit.** -/
theorem IsAlmostTriangulation.exists_coords_sub (hS : S.IsAlmostTriangulation z)
    (hx : x ∈ convexHull ℝ (range a)) :
    ∃ c : ℝ, 0 ≤ c ∧ (S.refineBy (-z)).coords x - (S.refineBy z).coords x = c • z := by
  obtain ⟨B, hB, hBT⟩ := coords_mem S hx
  have h1 := (S.refineBy (-z)).isRep_coords hx
  have h2 := (S.refineBy z).isRep_coords hx
  obtain ⟨c, hc⟩ := hS.eq_smul (y := (S.refineBy (-z)).coords x - (S.refineBy z).coords x) hB
    ⟨by simp [h1.sum_eq, h2.sum_eq], by simp [sub_smul, h1.sum_smul, h2.sum_smul], fun i hi => by
      by_contra h
      have h3 := not_not.1 (mt (hBT _ (S.refineBy_le (-z)) i) h)
      have h4 := not_not.1 (mt (hBT _ (S.refineBy_le z) i) h)
      exact hi (by simp [h3, h4])⟩
  refine ⟨c, ?_, hc⟩
  obtain ⟨D, hD, hxD⟩ := (S.refineBy z).exists_mem_cells_coords hx
  obtain ⟨-, -, i, hi, hiD⟩ := hS.mem_refineBy_self_iff.1 hD
  have h3 := not_not.1 (mt (hxD i) hiD)
  have h4 := congrFun hc i
  simp only [Pi.sub_apply, h3, sub_zero, Pi.smul_apply, smul_eq_mul] at h4
  have h5 := h1.nonneg i
  rw [h4] at h5
  exact nonneg_of_mul_nonneg_left h5 hi

/-- A flip lowers the interpolation of the heights if the heights are negative on the circuit. -/
theorem IsAlmostTriangulation.interpolation_lt (hS : S.IsAlmostTriangulation z)
    (hz : ∑ i, z i * h i < 0) : (∀ x ∈ convexHull ℝ (range a),
      (S.refineBy (-z)).interpolation h x ≤ (S.refineBy z).interpolation h x) ∧
      ∃ x ∈ convexHull ℝ (range a),
        (S.refineBy (-z)).interpolation h x < (S.refineBy z).interpolation h x := by
  have key {x : E} {c : ℝ} (hc : (S.refineBy (-z)).coords x - (S.refineBy z).coords x = c • z) :
      (S.refineBy (-z)).interpolation h x = (S.refineBy z).interpolation h x + c * ∑ i, z i * h i := by
    rw [← sub_eq_iff_eq_add', interpolation, interpolation, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have := congrFun hc i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← sub_mul, this, mul_assoc]
  constructor
  · intro x hx
    obtain ⟨c, hc0, hc⟩ := hS.exists_coords_sub hx
    rw [key hc]
    nlinarith
  · obtain ⟨j, hj⟩ := exists_pos_of_mem_dependences hS.mem_dependences hS.ne_zero
    obtain ⟨j', hj'⟩ := exists_pos_of_mem_dependences hS.neg.mem_dependences hS.neg.ne_zero
    have hj' : z j' < 0 := by simpa using hj'
    obtain ⟨C, hC, hzC⟩ := hS.exists_cell
    obtain ⟨x, w, w', hw, hw', hwz, hwz'⟩ := exists_radon hS.mem_dependences hS.ne_zero
    have hx := mem_convexHull_range_iff.2 ⟨w, hw⟩
    refine ⟨x, hx, ?_⟩
    obtain ⟨c, hc0, hc⟩ := hS.exists_coords_sub hx
    have h1 : ({i | 0 < z i} : Finset ι) ∈ (S.refineBy (-z)).cells :=
      hS.mem_refineBy_neg_iff.2 ⟨⟨j, by simpa using hj⟩,
        ⟨C, hC, fun i hi => hzC.2.2 i (by simp at hi; exact hi.ne')⟩, j', hj', by simp [hj'.le]⟩
    have h2 : ({i | z i < 0} : Finset ι) ∈ (S.refineBy z).cells :=
      hS.mem_refineBy_self_iff.2 ⟨⟨j', by simpa using hj'⟩,
        ⟨C, hC, fun i hi => hzC.2.2 i (by simp at hi; exact hi.ne)⟩, j, hj, by simp [hj.le]⟩
    have h3 := coords_eq hS.neg.isTriangulation_refineBy h1 hw fun i hi => by simpa using (hwz i).1 hi
    have h4 := coords_eq hS.isTriangulation_refineBy h2 hw' fun i hi => by simpa using (hwz' i).1 hi
    have h5 : c ≠ 0 := by
      rintro rfl
      have h6 := congrFun hc j
      have h7 : w' j = 0 := not_not.1 fun h => lt_asymm hj ((hwz' j).1 h)
      rw [Pi.sub_apply, h3, h4, h7, zero_smul, sub_zero] at h6
      exact (hwz j).2 hj h6
    rw [key hc]
    have := lt_of_le_of_ne hc0 h5.symm
    nlinarith

/-! ### The union of two simplices with a common facet -/

section Merge

variable [DecidableEq ι]

/-- **The union of two simplices with a common facet.** The simplices `F ∪ {r}` and `F ∪ {s}` of a
triangulation are the only ones that contain `F`, and the segment between the points of `r` and `s`
meets the relative interior of the convex hull of `F`. -/
def mergeFacet (T : Subdivision a) (hT : T.IsTriangulation) (hr : insert r F ∈ T.cells)
    (hs : insert s F ∈ T.cells) (hrF : r ∉ F) (hsF : s ∉ F) (hrs : r ≠ s)
    (hz : IsDependence a (insert s (insert r F)) z) (hzr : 0 < z r) (hzs : 0 < z s)
    (hzF : ∀ i ∈ F, z i < 0) (hF : ∀ C ∈ T.cells, F ⊆ C → C ⊆ insert s
        (insert r F)) : Subdivision a where
  cells := {C | (C ∈ T.cells ∧ ¬F ⊆ C) ∨ C = insert s (insert r F)}
  nonempty := by
    rintro C (h | rfl)
    · exact T.nonempty h.1
    · exact insert_nonempty _ _
  mem_of_isCellFace := by
    rintro C G (⟨hC, hFC⟩ | rfl) hface hne
    · exact .inl ⟨T.mem_of_isCellFace hC hface hne, fun h => hFC (h.trans hface.subset)⟩
    have hsub := hface.subset
    obtain ⟨ℓ, hℓ, hG⟩ := hface
    by_cases hall : G = insert s (insert r F)
    · exact .inr hall
    refine .inl ?_
    -- the values of `ℓ` at the points of the circuit
    have h0 : z s * ℓ (a s) + (z r * ℓ (a r) + ∑ i ∈ F, z i * ℓ (a i)) = 0 := by
      have h1 : ∑ i, z i * ℓ (a i) = 0 := hz.sum_mul_eq_zero fun i _ => rfl
      rw [← h1, ← sum_insert (f := fun i => z i * ℓ (a i)) hrF,
        ← sum_insert (f := fun i => z i * ℓ (a i)) (by simp [hrs.symm, hsF])]
      exact sum_subset (subset_univ _) fun i _ hi => by
        rw [not_not.1 (mt (hz.2.2 i) hi), zero_mul]
    have hℓs := hℓ s (mem_insert_self _ _)
    have hℓr := hℓ r (mem_insert_of_mem (mem_insert_self _ _))
    have hℓF (i : ι) (hi : i ∈ F) : 0 ≤ ℓ (a i) := hℓ i (mem_insert_of_mem (mem_insert_of_mem hi))
    have h2 : ∑ i ∈ F, z i * ℓ (a i) ≤ 0 :=
      sum_nonpos fun i hi => mul_nonpos_of_nonpos_of_nonneg (hzF i hi).le (hℓF i hi)
    have hzero (h : ∀ i ∈ insert s (insert r F), ℓ (a i) = 0) : False :=
      hall (hsub.antisymm fun i hi => (hG i).2 ⟨hi, h i hi⟩)
    have hFG : ¬F ⊆ G := fun hFG => by
      have h3 : ∑ i ∈ F, z i * ℓ (a i) = 0 :=
        sum_eq_zero fun i hi => by rw [((hG i).1 (hFG hi)).2, mul_zero]
      have h4 := mul_nonneg hzs.le hℓs
      have h5 := mul_nonneg hzr.le hℓr
      have h6 : ℓ (a s) = 0 := (mul_eq_zero.1 (show z s * ℓ (a s) = 0 by linarith)).resolve_left hzs.ne'
      have h7 : ℓ (a r) = 0 := (mul_eq_zero.1 (show z r * ℓ (a r) = 0 by linarith)).resolve_left hzr.ne'
      refine hzero fun i hi => ?_
      rcases mem_insert.1 hi with rfl | hi
      · exact h6
      rcases mem_insert.1 hi with rfl | hi
      · exact h7
      · exact ((hG i).1 (hFG hi)).2
    refine ⟨?_, hFG⟩
    by_cases hsG : s ∈ G
    · by_cases hrG : r ∈ G
      · refine (hzero fun i hi => ?_).elim
        have h6 := ((hG s).1 hsG).2
        have h7 := ((hG r).1 hrG).2
        rcases mem_insert.1 hi with rfl | hi
        · exact h6
        rcases mem_insert.1 hi with rfl | hi
        · exact h7
        rw [h6, h7, mul_zero, mul_zero, zero_add, zero_add] at h0
        exact (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonpos fun i hi =>
          mul_nonpos_of_nonpos_of_nonneg (hzF i hi).le (hℓF i hi)).1 h0 i hi)).resolve_left
              (hzF i hi).ne
      · refine hT.mem_of_subset hs (fun i hi => ?_) hne
        have := hsub hi
        rw [mem_insert, mem_insert] at this
        rw [mem_insert]
        rcases this with h | rfl | h
        · exact .inl h
        · exact (hrG hi).elim
        · exact .inr h
    · exact hT.mem_of_subset hr (fun i hi => (mem_insert.1 (hsub hi)).resolve_left
        fun h => hsG (h ▸ hi)) hne
  exists_mem := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := T.exists_mem hx
    by_cases h : F ⊆ C
    · exact ⟨_, .inr rfl, convexHull_mono (Set.image_mono (coe_subset.2 (hF C hC h))) hxC⟩
    · exact ⟨C, .inl ⟨hC, h⟩, hxC⟩
  disjoint := by
    have key (C : Finset ι) (hC : C ∈ T.cells) (hFC : ¬F ⊆ C) :
        Disjoint (intrinsicInterior ℝ (convexHull ℝ (a '' (C : Set ι))))
          (intrinsicInterior ℝ (convexHull ℝ (a '' ((insert s (insert r F) : Finset ι) : Set ι)))) := by
      refine Set.disjoint_left.2 fun x hx hx' => hFC ?_
      obtain ⟨v, hv, hvC⟩ := mem_intrinsicInterior_convexHull_iff.1 hx
      obtain ⟨w, hw, hwG⟩ := mem_intrinsicInterior_convexHull_iff.1 hx'
      set t := min (w r / z r) (w s / z s) with ht
      have ht0 : 0 ≤ t := le_min (div_nonneg (hw.nonneg r) hzr.le) (div_nonneg (hw.nonneg s) hzs.le)
      have htr : t * z r ≤ w r := (le_div_iff₀ hzr).1 (min_le_left _ _)
      have hts : t * z s ≤ w s := (le_div_iff₀ hzs).1 (min_le_right _ _)
      have hFpos (i : ι) (hi : i ∈ F) : 0 < w i - t * z i := by
        have h1 : 0 < w i := lt_of_le_of_ne (hw.nonneg i)
          ((hwG i).2 (mem_insert_of_mem (mem_insert_of_mem hi))).symm
        nlinarith [hzF i hi]
      have hout (i : ι) (hi : i ∉ insert s (insert r F)) : w i - t * z i = 0 := by
        rw [not_not.1 (mt (hwG i).1 hi), not_not.1 (mt (hz.2.2 i) hi), mul_zero, sub_zero]
      have hw' : IsRep a (fun i => w i - t * z i) x := by
        refine ⟨fun i => ?_, ?_, ?_⟩
        · by_cases hi : i ∈ insert s (insert r F)
          · rcases mem_insert.1 hi with rfl | hi
            · exact sub_nonneg.2 hts
            rcases mem_insert.1 hi with rfl | hi
            · exact sub_nonneg.2 htr
            · exact (hFpos i hi).le
          · exact (hout i hi).ge
        · rw [sum_sub_distrib, ← mul_sum, hz.1, hw.sum_eq, mul_zero, sub_zero]
        · simp_rw [sub_smul, mul_smul]
          rw [sum_sub_distrib, ← smul_sum, hz.2.1, hw.sum_smul, smul_zero, sub_zero]
      let D : Finset ι := univ.filter fun i => w i - t * z i ≠ 0
      have hFD : F ⊆ D := fun i hi => by simpa [D] using (hFpos i hi).ne'
      have hD : D ∈ T.cells := by
        have hne : D.Nonempty := by
          obtain ⟨i, hi⟩ := hw'.exists_ne_zero
          exact ⟨i, by simpa [D] using hi⟩
        have hDG (i : ι) (hi : i ∈ D) : i = s ∨ i = r ∨ i ∈ F := by
          by_contra h
          exact (mem_filter.1 hi).2 (hout i (by simpa using h))
        rcases min_choice (w r / z r) (w s / z s) with h | h
        · refine hT.mem_of_subset hs (fun i hi => ?_) hne
          rcases hDG i hi with h' | rfl | h'
          · exact mem_insert.2 (.inl h')
          · exact ((mem_filter.1 hi).2 (by rw [ht, h, div_mul_cancel₀ _ hzr.ne', sub_self])).elim
          · exact mem_insert_of_mem h'
        · refine hT.mem_of_subset hr (fun i hi => ?_) hne
          rcases hDG i hi with rfl | h' | h'
          · exact ((mem_filter.1 hi).2 (by rw [ht, h, div_mul_cancel₀ _ hzs.ne', sub_self])).elim
          · exact mem_insert.2 (.inl h')
          · exact mem_insert_of_mem h'
      exact eq_of_pos hC hD hv hvC hw' (fun i => by simp [D]) ▸ hFD
    rintro C D (⟨hC, hFC⟩ | rfl) (⟨hD, hFD⟩ | rfl) hCD
    · exact T.disjoint hC hD hCD
    · exact key C hC hFC
    · exact (key D hD hFD).symm
    · exact (hCD rfl).elim

variable {hT : T.IsTriangulation} {hr : insert r F ∈ T.cells}
    {hs : insert s F ∈ T.cells} {hrF : r ∉ F} {hsF : s ∉ F} {hrs : r ≠ s}
    {hz : IsDependence a (insert s (insert r F)) z} {hzr : 0 < z r} {hzs : 0 < z s}
    {hzF : ∀ i ∈ F, z i < 0} {hF : ∀ C ∈ T.cells, F ⊆ C → C ⊆ insert s (insert r F)}

theorem isAlmostTriangulation_mergeFacet :
    (T.mergeFacet hT hr hs hrF hsF hrs hz hzr hzs hzF hF).IsAlmostTriangulation z := by
  refine ⟨fun h => hzr.ne' (congrFun h r), ⟨_, .inr rfl, hz⟩, ?_⟩
  rintro C y (⟨hC, -⟩ | rfl) hy
  · exact ⟨0, by rw [affineIndependent_cell_iff.1 (hT C hC) y hy, zero_smul]⟩
  · refine ⟨y r / z r, sub_eq_zero.1 (affineIndependent_cell_iff.1 (hT _ hs) _
        ⟨?_, ?_, fun i hi => ?_⟩)⟩
    · simp [← mul_sum, hy.1, hz.1]
    · simp [sub_smul, mul_smul, ← smul_sum, hy.2.1, hz.2.1]
    · by_contra h
      rw [mem_insert, not_or] at h
      by_cases hir : i = r
      · subst hir
        exact hi (by simp [hzr.ne'])
      · have h1 : i ∉ insert s (insert r F) := by simp [h.1, h.2, hir]
        exact hi (by simp [not_not.1 (mt (hy.2.2 i) h1), not_not.1 (mt (hz.2.2 i) h1)])

theorem eq_refineBy_mergeFacet :
    T = (T.mergeFacet hT hr hs hrF hsF hrs hz hzr hzs hzF hF).refineBy z := by
  have hS := isAlmostTriangulation_mergeFacet (hT := hT) (hr := hr) (hs := hs) (hrF := hrF) (hsF := hsF)
    (hrs := hrs) (hz := hz) (hzr := hzr) (hzs := hzs) (hzF := hzF) (hF := hF)
  refine (hS.isTriangulation_le_iff.1 ⟨hT, fun C hC => ?_⟩).resolve_right fun h => ?_
  · by_cases h : F ⊆ C
    · exact ⟨_, .inr rfl, hF C hC h⟩
    · exact ⟨C, .inl ⟨hC, h⟩, subset_rfl⟩
  · have h1 := hr
    rw [h, hS.mem_refineBy_neg_iff] at h1
    obtain ⟨-, -, i, hi, hi'⟩ := h1
    rw [mem_insert, not_or] at hi'
    by_cases his : i = s
    · subst his
      exact lt_asymm hi hzs
    · exact hi.ne (not_not.1 fun h => by simpa [his, hi'.1, hi'.2] using hz.2.2 i h)

/-- **A flip that lowers the interpolation of the heights**, for a triangulation in the plane that
is not locally regular. The heights are such that all points are vertices of the regular
subdivision. -/
theorem exists_isFlip_of_not_isLocallyRegular (hd : finrank ℝ E = 2) (hT : T.IsTriangulation)
    (hh : ∀ i, {i} ∈ (regularSubdivision a h).cells) (hl : ¬T.IsLocallyRegular h) :
    ∃ T' : Subdivision a, IsFlip T T' ∧ (∀ i, {i} ∈ T.cells → {i} ∈ T'.cells) ∧
      (∀ x ∈ convexHull ℝ (range a), T'.interpolation h x ≤ T.interpolation h x) ∧
      ∃ x ∈ convexHull ℝ (range a), T'.interpolation h x < T.interpolation h x := by
  unfold IsLocallyRegular at hl
  push Not at hl
  obtain ⟨F, r, s, hF2, hrF, hsF, hrs, hr, hs, ℓ, hℓ, hlt⟩ := hl
  obtain ⟨z, hz, hzr, hzs⟩ := exists_dependence_pos hd hT hF2 hrF hsF hrs hr hs
  -- the heights are negative on the circuit
  have hneg : ∑ i, z i * h i < 0 := by
    have h1 : ∑ i, z i * ℓ (a i) = 0 := hz.sum_mul_eq_zero fun i _ => rfl
    rw [← h1]
    refine sum_lt_sum (fun i _ => ?_) ⟨s, mem_univ s, mul_lt_mul_of_pos_left hlt hzs⟩
    by_cases his : i = s
    · subst his
      exact mul_le_mul_of_nonneg_left hlt.le hzs.le
    by_cases hi : z i = 0
    · simp [hi]
    · rw [hℓ i ((mem_insert.1 (hz.2.2 i hi)).resolve_left his)]
  -- the points of `r` and `s` lie on different sides of the edge, in convex position
  have hzF : ∀ i ∈ F, z i < 0 := by
    by_contra H
    push Not at H
    obtain ⟨p, hpF, hp⟩ := H
    obtain ⟨q, hq⟩ : ∃ q, F.erase p = {q} := card_eq_one.1 (by rw [card_erase_of_mem hpF, hF2])
    have hnn (i : ι) (hi : i ≠ q) : 0 ≤ z i := by
      by_cases hi0 : z i = 0
      · exact hi0.ge
      have := hz.2.2 i hi0
      rw [mem_insert, mem_insert] at this
      rcases this with rfl | rfl | hiF
      · exact hzs.le
      · exact hzr.le
      · by_cases hip : i = p
        · exact hip ▸ hp
        · exact (hi (mem_singleton.1 (hq ▸ mem_erase.2 ⟨hip, hiF⟩))).elim
    have hqF : q ∈ F := mem_of_mem_erase (hq ▸ mem_singleton_self q)
    have hsum := add_sum_erase univ z (mem_univ q)
    rw [hz.1] at hsum
    have hrq : r ≠ q := fun h => hrF (h ▸ hqF)
    have hzq : z q < 0 := by
      have : 0 < ∑ i ∈ univ.erase q, z i := sum_pos' (fun i hi => hnn i (ne_of_mem_erase hi))
        ⟨r, mem_erase.2 ⟨hrq, mem_univ r⟩, hzr⟩
      linarith
    -- the point of `q` is a convex combination of the others
    set m := -z q with hm
    have hm0 : 0 < m := by linarith
    have hw : IsRep a ((Pi.single q 1 : ι → ℝ) + m⁻¹ • z) (a q) := by
      refine ⟨fun i => ?_, ?_, ?_⟩
      · by_cases hi : i = q
        · subst hi
          have : z i = -m := by rw [hm, neg_neg]
          simp [this, hm0.ne']
        · have := hnn i hi
          simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hi, zero_add, smul_eq_mul]
          positivity
      · simp [sum_add_distrib, ← mul_sum, hz.1]
      · simp [add_smul, mul_smul, sum_add_distrib, ← smul_sum, hz.2.1, Pi.single_apply]
    obtain ⟨-, ℓ', hℓ', hq'⟩ := mem_regularSubdivision_iff.1 (hh q)
    have h2 := hw.le_cost (h := h) fun i _ => hℓ' i
    rw [(hq' q).1 (mem_singleton_self q)] at h2
    have h3 : ∑ i, ((Pi.single q 1 : ι → ℝ) + m⁻¹ • z) i * h i = h q + m⁻¹ * ∑ i, z i * h i := by
      simp [add_mul, sum_add_distrib, mul_sum, mul_assoc, Pi.single_apply]
    rw [h3] at h2
    have := mul_neg_of_pos_of_neg (inv_pos.2 hm0) hneg
    linarith
  have hthird : ∀ C ∈ T.cells, F ⊆ C → C ⊆ insert s (insert r F) := by
    intro C hC hFC t ht
    by_cases htF : t ∈ F
    · exact mem_insert_of_mem (mem_insert_of_mem htF)
    rcases eq_or_eq_of_common_edge hd hT hF2 hrF hsF htF hrs hr hs
      (hT.mem_of_subset hC (insert_subset ht hFC) (insert_nonempty _ _)) with rfl | rfl
    · exact mem_insert_of_mem (mem_insert_self _ _)
    · exact mem_insert_self _ _
  have hS := isAlmostTriangulation_mergeFacet (hT := hT) (hr := hr) (hs := hs) (hrF := hrF) (hsF := hsF)
    (hrs := hrs) (hz := hz) (hzr := hzr) (hzs := hzs) (hzF := hzF) (hF := hthird)
  have hTS := eq_refineBy_mergeFacet (hT := hT) (hr := hr) (hs := hs) (hrF := hrF) (hsF := hsF)
    (hrs := hrs) (hz := hz) (hzr := hzr) (hzs := hzs) (hzF := hzF) (hF := hthird)
  set S := T.mergeFacet hT hr hs hrF hsF hrs hz hzr hzs hzF hthird
  have hlow := hS.interpolation_lt hneg
  rw [← hTS] at hlow
  refine ⟨S.refineBy (-z), ⟨S, z, hS, hTS, rfl⟩, fun i hi => ?_, hlow⟩
  obtain ⟨D, hD, hiD⟩ := (hTS ▸ S.refineBy_le z : T ≤ S) _ hi
  obtain ⟨q, hqF, hqi⟩ : ∃ q ∈ F, q ≠ i := exists_mem_ne (by omega) i
  exact hS.mem_refineBy_neg_iff.2 ⟨singleton_nonempty i, ⟨D, hD, hiD⟩, q, hzF q hqF, by simpa using hqi⟩

end Merge

/-- **From a triangulation that uses all points flips lead to each regular triangulation that uses
all points**, for point configurations that span the plane. -/
theorem reflTransGen_isFlip_regularSubdivision (hd : finrank ℝ E = 2)
    (hspan : affineSpan ℝ (range a) = ⊤) (hh : ∀ i, {i} ∈ (regularSubdivision a h).cells)
    (hreg : (regularSubdivision a h).IsTriangulation) (hT : T.IsTriangulation)
        (hfull : ∀ i, {i} ∈ T.cells) :
    Relation.ReflTransGen IsFlip T (regularSubdivision a h) := by
  classical
  let R : Subdivision a → Subdivision a → Prop := fun T' T =>
    (∀ x ∈ convexHull ℝ (range a), T'.interpolation h x ≤ T.interpolation h x) ∧
      ∃ x ∈ convexHull ℝ (range a), T'.interpolation h x < T.interpolation h x
  have : IsTrans (Subdivision a) R := ⟨fun T₁ T₂ T₃ h₁ h₂ => ⟨fun x hx => (h₁.1 x hx).trans
      (h₂.1 x hx), by
    obtain ⟨x, hx, h3⟩ := h₁.2
    exact ⟨x, hx, h3.trans_le (h₂.1 x hx)⟩⟩⟩
  have : Std.Irrefl R := ⟨fun T h => by
    obtain ⟨x, -, h3⟩ := h.2
    exact lt_irrefl _ h3⟩
  have hwf : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  induction T using hwf.induction with
  | _ T ih =>
    by_cases hl : T.IsLocallyRegular h
    · rw [hreg.eq_of_le (le_regularSubdivision_of_isLocallyRegular hd hspan hT hfull hl)]
    · obtain ⟨T', hflip, hv, hlow⟩ := exists_isFlip_of_not_isLocallyRegular hd hT hh hl
      exact .head hflip (ih T' hlow hflip.symm.isTriangulation fun i => hv i (hfull i))

end Subdivision

end Interpolation

section Lawson

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : ι → E}

open Subdivision

/-- For different points every point is a vertex of the Delaunay subdivision. -/
theorem singleton_mem_delaunaySubdivision (ha : Function.Injective a) (i : ι) :
    {i} ∈ (delaunaySubdivision a).cells :=
  mem_delaunaySubdivision_iff.2 ⟨singleton_nonempty i, a i, 0, fun _ => dist_nonneg, fun j => by
    rw [mem_singleton, dist_eq_zero, ha.eq_iff]⟩

/-- **The theorem of Lawson**: any two triangulations of a configuration of different points that
span the plane are connected by flips. -/
theorem reflTransGen_isFlip_planar (hd : finrank ℝ E = 2) (ha : Function.Injective a)
    (hspan : affineSpan ℝ (range a) = ⊤) {T T' : Subdivision a} (hT : T.IsTriangulation)
    (hT' : T'.IsTriangulation) : Relation.ReflTransGen IsFlip T T' := by
  obtain ⟨h, hreg, hle⟩ : ∃ h, (regularSubdivision a h).IsTriangulation ∧
      regularSubdivision a h ≤ delaunaySubdivision a := by
    obtain ⟨U, hU, hUo, hmem⟩ := eventually_nhds_iff.1
      (eventually_regularSubdivision_le a fun i => ‖a i‖ ^ 2)
    obtain ⟨h, h1, h2⟩ := (dense_isTriangulation a).inter_open_nonempty U hUo ⟨_, hmem⟩
    exact ⟨h, h2, hU h h1⟩
  have hh (i : ι) := singleton_mem_of_le hle (singleton_mem_delaunaySubdivision ha i)
  have key {T : Subdivision a} (hT : T.IsTriangulation) :
      Relation.ReflTransGen IsFlip T (regularSubdivision a h) := by
    obtain ⟨T₁, h1, h2, h3⟩ := exists_reflTransGen_isFlip_full ha hT
    exact h1.trans (reflTransGen_isFlip_regularSubdivision hd hspan hh hreg h2 h3)
  have : Std.Symm (IsFlip (a := a)) := ⟨fun _ _ h => h.symm⟩
  exact (key hT).trans (Relation.ReflTransGen.stdSymm.symm _ _ (key hT'))

end Lawson

end TopComb.Subdivisions
