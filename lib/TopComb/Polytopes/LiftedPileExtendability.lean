module

public import TopComb.Polytopes.LiftedPileSideShellings

/-!
# A smaller polytope whose boundary is not extendably shellable

The lifted pile `P` of the `7 × 7 × 3` pile of cubes is a polytope of dimension four with `154`
facets: `147` cubes, the upper facet and six vertical facets.

* `TopComb.Polytopes.not_isExtendablyShellable_boundary_liftedPile_seven`: **the boundary of `P` is
  not extendably shellable.**

**Proof.** The upper facet, the lower vertical facet for the third direction, and the four vertical
facets for the first two directions form a partial shelling
(`TopComb.Polytopes.isShelling_upperFacet_sideFacets`). These facets play the role of the wall in
the pile of size `9 × 9 × 4`: a cube of `P` meets a vertical facet as the cube with the coordinates
shifted by one meets a cube of the wall. The intersection of a cube with the upper facet is a vertex
over a corner of the box, and it lies in a vertical facet. So the `49` cubes of the core can be
added in the same order, and no other facet can be added
(`TopComb.Polytopes.not_isExtendablyShellable_of_core`).

## References

* G. M. Ziegler, *Lectures on Polytopes*, Theorem 8.15(2).
-/

@[expose] public section

open Set Convex TopComb.CellShelling TopComb.Polytope TopComb.Polytopes.PileCodes

namespace TopComb.Polytopes

variable {z : Fin 3 → ℕ} {f : Fin 3 → ℝ → ℝ} (hz : ∀ i, 1 ≤ z i)
  (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2)) {k : Fin 3 → ℕ} {Y : CubeFace 3}

/-- The faces of a cube in a vertical facet. -/
theorem shiftedCube_le_sideFacet_iff (hk : ∀ i, 1 ≤ k i ∧ k i ≤ z i) (q : Fin 3 × Bool) :
    shiftedCube hz hf k Y ≤ sideFacet hz hf q ↔
      (q.2 = false ∧ Y q.1 = -1 ∧ k q.1 = 1) ∨ (q.2 = true ∧ Y q.1 = 1 ∧ k q.1 = z q.1) := by
  have h1 := hk q.1
  have key : shiftedCube hz hf k Y ≤ sideFacet hz hf q ↔
      ∀ n, ((n + 1 = k q.1 ∧ Y q.1 ≠ 1) ∨ (n = k q.1 ∧ Y q.1 ≠ -1)) → n = sideValue z q := by
    rw [← faceLabel_subset_iff hz hf]
    have hmem {m : Fin 3 → ℕ} := mem_faceLabel_shiftedCube hz hf hk (Y := Y) (m := m)
    have hpos : ∀ i, ∃ n, (n + 1 = k i ∧ Y i ≠ 1) ∨ (n = k i ∧ Y i ≠ -1) := fun i => by
      have := hk i
      by_cases h : Y i = 1
      · exact ⟨k i, .inr ⟨rfl, by rw [h]; decide⟩⟩
      · exact ⟨k i - 1, .inl ⟨by omega, h⟩⟩
    choose m₀ hm₀ using hpos
    constructor
    · intro h n hn
      have h2 : Function.update m₀ q.1 n ∈ faceLabel (shiftedCube hz hf k Y) := by
        refine hmem.2 fun i => ?_
        rcases eq_or_ne i q.1 with rfl | hi
        · rwa [Function.update_self]
        · rw [Function.update_of_ne hi]
          exact hm₀ i
      have h3 := ((mem_faceLabel_sideFacet hz hf).1 (h h2)).1
      rwa [Function.update_self] at h3
    · intro h m hm
      refine (mem_faceLabel_sideFacet hz hf).2 ⟨h _ (hmem.1 hm q.1), fun i => ?_⟩
      have h2 := hmem.1 hm i
      have h3 := hk i
      omega
  rw [key]
  obtain ⟨j, b⟩ := q
  have h2 := hz j
  change 1 ≤ k j ∧ k j ≤ z j at h1
  have hc : (-1 : SignType) ≠ 1 := by decide
  cases b
  · change (∀ n, _ → n = 0) ↔ _
    rcases SignType.trichotomy (Y j) with h | h | h
    · simp only [h]
      constructor
      · intro h'
        have := h' (k j - 1) (.inl ⟨by omega, hc⟩)
        exact .inl ⟨trivial, trivial, by omega⟩
      · rintro (⟨-, -, h3⟩ | ⟨h3, -⟩) n (h4 | h4)
        exacts [by omega, (h4.2 rfl).elim, by simp at h3, by simp at h3]
    · simp only [h]
      refine iff_of_false (fun h' => ?_) (by simp)
      have := h' (k j) (.inr ⟨rfl, by decide⟩)
      omega
    · simp only [h]
      refine iff_of_false (fun h' => ?_) (by simp [hc.symm])
      have := h' (k j) (.inr ⟨rfl, by decide⟩)
      omega
  · change (∀ n, _ → n = z j) ↔ _
    rcases SignType.trichotomy (Y j) with h | h | h
    · simp only [h]
      refine iff_of_false (fun h' => ?_) (by simp [hc])
      have := h' (k j - 1) (.inl ⟨by omega, hc⟩)
      omega
    · simp only [h]
      refine iff_of_false (fun h' => ?_) (by simp)
      have := h' (k j - 1) (.inl ⟨by omega, by decide⟩)
      omega
    · simp only [h]
      constructor
      · intro h'
        exact .inr ⟨trivial, trivial, h' (k j) (.inr ⟨rfl, by decide⟩)⟩
      · rintro (⟨h3, -⟩ | ⟨-, -, h3⟩) n (h4 | h4)
        exacts [by simp at h3, by simp at h3, (h4.2 rfl).elim, h4.1.trans h3]

/-- **A face of a cube in the upper facet** lies in a vertical facet for each direction. -/
theorem exists_sideFacet_of_le_upperFacet (hz2 : ∀ i, 2 ≤ z i) (hk : ∀ i, 1 ≤ k i ∧ k i ≤ z i)
    (h : shiftedCube hz hf k Y ≤ upperFacet hz hf) (i : Fin 3) :
    ∃ b, shiftedCube hz hf k Y ≤ sideFacet hz hf (i, b) := by
  have h1 := hk i
  have h2 := hz2 i
  have hpos : ∀ i, ∃ n, (n + 1 = k i ∧ Y i ≠ 1) ∨ (n = k i ∧ Y i ≠ -1) := fun i => by
    have := hk i
    by_cases h : Y i = 1
    · exact ⟨k i, .inr ⟨rfl, by rw [h]; decide⟩⟩
    · exact ⟨k i - 1, .inl ⟨by omega, h⟩⟩
  choose m₀ hm₀ using hpos
  have key : ∀ n, ((n + 1 = k i ∧ Y i ≠ 1) ∨ (n = k i ∧ Y i ≠ -1)) → n = 0 ∨ n = z i := by
    intro n hn
    have h3 : Function.update m₀ i n ∈ faceLabel (shiftedCube hz hf k Y) := by
      refine (mem_faceLabel_shiftedCube hz hf hk).2 fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact hm₀ j
    have h4 := (mem_faceLabel_upperFacet hz hf).1 ((faceLabel_subset_iff hz hf).2 h h3) i
    rwa [Function.update_self] at h4
  simp only [shiftedCube_le_sideFacet_iff hz hf hk]
  rcases SignType.trichotomy (Y i) with h3 | h3 | h3
  · have := key (k i - 1) (.inl ⟨by omega, by rw [h3]; decide⟩)
    exact ⟨false, .inl ⟨rfl, h3, by omega⟩⟩
  · have h4 := key (k i - 1) (.inl ⟨by omega, by rw [h3]; decide⟩)
    have h5 := key (k i) (.inr ⟨rfl, by rw [h3]; decide⟩)
    omega
  · have := key (k i) (.inr ⟨rfl, by rw [h3]; decide⟩)
    exact ⟨true, .inr ⟨rfl, h3, by omega⟩⟩

/-- The directions of the vertical facets of the wall. -/
def wallSides : List (Fin 3 × Bool) := [(2, false), (0, false), (0, true), (1, false), (1, true)]

/-- The faces of a cube that belong to the wall. -/
def IsWallFace (k : Fin 3 → ℕ) (Y : CubeFace 3) : Prop :=
  (Y 2 = -1 ∧ k 2 = 1) ∨ (Y 0 = -1 ∧ k 0 = 1) ∨ (Y 0 = 1 ∧ k 0 = 7) ∨ (Y 1 = -1 ∧ k 1 = 1) ∨
    (Y 1 = 1 ∧ k 1 = 7)

/-- **The neighbours in the wall** of the `9 × 9 × 4` pile. -/
theorem exists_neighbor_iff_isWallFace (hk : k ∈ interiorPositions) {j : Fin 3} {s : SignType} :
    (∃ m ∈ wallCodes, IsNeighbor k (fixCoord ⊤ j s) (decode m)) ↔
      IsWallFace k (fixCoord ⊤ j s) := by
  obtain ⟨h0, h1, h2⟩ := hk
  constructor
  · rintro ⟨m, hm, h⟩
    have h3 := (mem_wallCodes_iff m (lt_of_mem_wallCodes m hm)).1 hm
    have a0 := isNeighbor_iff_apply.1 (h 0)
    have a1 := isNeighbor_iff_apply.1 (h 1)
    have a2 := isNeighbor_iff_apply.1 (h 2)
    have d0 : decode m 0 = m % 9 := rfl
    have d1 : decode m 1 = m / 9 % 9 := rfl
    have d2 : decode m 2 = m / 81 := rfl
    rw [d0] at a0
    rw [d1] at a1
    rw [d2] at a2
    rcases h3 with h3 | h3 | h3 | h3 | h3
    · refine .inr (.inl ?_)
      rcases a0 with a0 | a0 | a0
      exacts [by omega, by omega, ⟨a0.1, by omega⟩]
    · refine .inr (.inr (.inl ?_))
      rcases a0 with a0 | a0 | a0
      exacts [by omega, ⟨a0.1, by omega⟩, by omega]
    · refine .inr (.inr (.inr (.inl ?_)))
      rcases a1 with a1 | a1 | a1
      exacts [by omega, by omega, ⟨a1.1, by omega⟩]
    · refine .inr (.inr (.inr (.inr ?_)))
      rcases a1 with a1 | a1 | a1
      exacts [by omega, ⟨a1.1, by omega⟩, by omega]
    · refine .inl ?_
      rcases a2 with a2 | a2 | a2
      exacts [by omega, by omega, ⟨a2.1, by omega⟩]
  · intro h
    have hj : ∀ i, i ≠ j → (fixCoord ⊤ j s : CubeFace 3) i = 0 := fun i hi => fixCoord_of_ne hi
    let k' : Fin 3 → ℕ := fun i => shift (k i) ((fixCoord ⊤ j s : CubeFace 3) i) - 1
    have hN : ∀ i, 1 ≤ k i → k' i + 1 = shift (k i) ((fixCoord ⊤ j s : CubeFace 3) i) := by
      intro i hi
      change shift (k i) _ - 1 + 1 = _
      rcases SignType.trichotomy ((fixCoord ⊤ j s : CubeFace 3) i) with h | h | h <;> rw [h]
      · rw [shift_neg_one]; omega
      · rw [shift_zero]; omega
      · rw [shift_one]; omega
    have hN0 := hN 0 h0.1
    have hN1 := hN 1 h1.1
    have hN2 := hN 2 h2.1
    have a0 := isNeighbor_iff_apply.1 hN0
    have a1 := isNeighbor_iff_apply.1 hN1
    have a2 := isNeighbor_iff_apply.1 hN2
    have e0 : k' 0 < 9 := by omega
    have e1 : k' 1 < 9 := by omega
    have hdec := decode_positionCode e0 e1
    have e2 : k' 2 ≤ 3 := by
      rcases eq_or_ne j 2 with rfl | h3
      · have h4 := hj 0 (by decide)
        have h5 := hj 1 (by decide)
        unfold IsWallFace at h
        rw [h4, h5] at h
        have hc1 : (0 : SignType) ≠ -1 := by decide
        have hc2 : (0 : SignType) ≠ 1 := by decide
        have hc3 : (-1 : SignType) ≠ 1 := by decide
        simp only [hc1, hc2, false_and, or_false] at h
        rw [h.1] at a2
        simp only [hc1.symm, hc3, false_and, false_or, true_and] at a2
        omega
      · have h4 := hj 2 h3.symm
        have hc1 : (0 : SignType) ≠ -1 := by decide
        have hc2 : (0 : SignType) ≠ 1 := by decide
        rw [h4] at a2
        simp only [hc1, hc2, false_and, or_false, true_and] at a2
        omega
    refine ⟨positionCode k', (mem_wallCodes_iff _ ?_).2 ?_, ?_⟩
    · change k' 0 + 9 * k' 1 + 81 * k' 2 < 324
      omega
    · have d0 : positionCode k' % 9 = k' 0 := congrFun hdec 0
      have d1 : positionCode k' / 9 % 9 = k' 1 := congrFun hdec 1
      have d2 : positionCode k' / 81 = k' 2 := congrFun hdec 2
      rw [d0, d1, d2]
      have hc : (-1 : SignType) ≠ 1 ∧ (0 : SignType) ≠ -1 ∧ (0 : SignType) ≠ 1 := by decide
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h] at a2
        simp only [hc.1, hc.2.1.symm, false_and, false_or, true_and] at a2
        omega
      · rw [h] at a0
        simp only [hc.1, hc.2.1.symm, false_and, false_or, true_and] at a0
        omega
      · rw [h] at a0
        simp only [hc.1.symm, hc.2.2.symm, false_and, false_or, or_false, true_and] at a0
        omega
      · rw [h] at a1
        simp only [hc.1, hc.2.1.symm, false_and, false_or, true_and] at a1
        omega
      · rw [h] at a1
        simp only [hc.1.symm, hc.2.2.symm, false_and, false_or, or_false, true_and] at a1
        omega
    · intro i
      rw [hdec]
      fin_cases i
      exacts [hN0, hN1, hN2]

section Seven

variable (hz' : z 0 = 7 ∧ z 1 = 7 ∧ z 2 = 3)
include hz'

theorem mem_interiorPositions_iff : k ∈ interiorPositions ↔ ∀ i, 1 ≤ k i ∧ k i ≤ z i := by
  obtain ⟨h0, h1, h2⟩ := hz'
  constructor
  · rintro ⟨a0, a1, a2⟩
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    exact ⟨by omega, by change 1 ≤ k 1 ∧ k 1 ≤ z 1; omega, by change 1 ≤ k 2 ∧ k 2 ≤ z 2; omega⟩
  · intro h
    have a0 := h 0
    have a1 := h 1
    have a2 := h 2
    rw [h0] at a0
    rw [h1] at a1
    rw [h2] at a2
    exact ⟨a0, a1, a2⟩

/-- **The common faces of a cube with the wall.** -/
theorem exists_le_iff_isWallFace (hk : k ∈ interiorPositions) :
    (∃ b ∈ upperFacet hz hf :: wallSides.map (sideFacet hz hf), shiftedCube hz hf k Y ≤ b) ↔
      IsWallFace k Y := by
  have hk' := (mem_interiorPositions_iff hz').1 hk
  have hz2 : ∀ i, 2 ≤ z i := by
    obtain ⟨h0, h1, h2⟩ := hz'
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    exact ⟨by omega, by change 2 ≤ z 1; omega, by change 2 ≤ z 2; omega⟩
  have hside (q : Fin 3 × Bool) := shiftedCube_le_sideFacet_iff hz hf hk' (Y := Y) q
  have hsides : (∃ q ∈ wallSides, shiftedCube hz hf k Y ≤ sideFacet hz hf q) ↔
      IsWallFace k Y := by
    simp only [wallSides, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, hside, hz'.1, hz'.2.1, IsWallFace]
    simp
  rw [← hsides]
  constructor
  · rintro ⟨b, hb, hle⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · obtain ⟨b, hb⟩ := exists_sideFacet_of_le_upperFacet hz hf hz2 hk' hle 0
      refine ⟨(0, b), ?_, hb⟩
      cases b <;> decide
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
      exact ⟨q, hq, hle⟩
  · rintro ⟨q, hq, hle⟩
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hq), hle⟩

/-- **The boundary of the lifted `7 × 7 × 3` pile is not extendably shellable** (G. M. Ziegler,
*Lectures on Polytopes*, Theorem 8.15(2)). Here `f` consists of functions that are strictly convex
on the natural numbers. -/
theorem not_isExtendablyShellable_boundary_liftedPile_seven
    (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2)) :
    ¬ IsExtendablyShellable (Iio (⊤ : FaceLattice (liftedPile z f))) := by
  have hz2 : ∀ i, 2 ≤ z i := by
    obtain ⟨h0, h1, h2⟩ := hz'
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    exact ⟨by omega, by change 2 ≤ z 1; omega, by change 2 ≤ z 2; omega⟩
  have hz : ∀ i, 1 ≤ z i := fun i => (by decide : 1 ≤ 2).trans (hz2 i)
  have := Fact.mk (isPolytope_liftedPile z f)
  have hd := affineDim_liftedPile_eq_four hz hf hz2
  have hbot : grade ℕ (⊥ : FaceLattice (liftedPile z f)) = 0 := faceRank_empty
  have hE := (isCubeFamily_shiftedCube hz hf).mono fun k hk => (mem_interiorPositions_iff hz').1 hk
  have hmax : ∀ k ∈ interiorPositions,
      Maximal (· ∈ Iio (⊤ : FaceLattice (liftedPile z f))) (cubeCell (shiftedCube hz hf) k) :=
    fun k hk => (maximal_boundary_iff_faceRank_eq_four hd).2
      (grade_cube_eq_four hbot (hE.isLowerSet_range k hk))
  have hcov {k : Fin 3 → ℕ} (hk : k ∈ interiorPositions) {Y : CubeFace 3} :=
    exists_le_iff_isWallFace hz hf hz' hk (Y := Y)
  set u₀ := upperFacet hz hf :: wallSides.map (sideFacet hz hf) with hu₀
  have hu₀max : ∀ a ∈ u₀, Maximal (· ∈ Iio ⊤) a := by
    intro a ha
    refine (maximal_boundary_iff_faceRank_eq_four hd).2 (faceRank_facet hz hf hz2 ?_)
    rcases List.mem_cons.1 ha with rfl | ha
    · exact isFacet_upperFacet hz hf hz2
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha
      exact isFacet_sideFacet hz hf hz2 q
  have hdisj : ∀ k ∈ interiorPositions, cubeCell (shiftedCube hz hf) k ∉ u₀ := by
    intro k hk h
    have h1 := (hcov hk (Y := ⊤)).1 ⟨_, h, le_rfl⟩
    have h2 : ∀ i, (⊤ : CubeFace 3) i = 0 := fun _ => rfl
    unfold IsWallFace at h1
    simp only [h2] at h1
    revert h1
    simp [show (0 : SignType) ≠ -1 by decide]
  have hcore {n : ℕ} (hn : n ∈ coreCodes) : decode n ∈ interiorPositions :=
    bounds_of_mem_coreCodes n hn
  have hs := isShelling_append_cubes (E := shiftedCube hz hf) (K := Iio ⊤) (u₀ := u₀)
    (u := wallCodes) steps_coreCodes (List.nodup_append.1 nodup_wallCodes_append_coreCodes).2.1
    (fun n hn => le_eight_of_mem_interiorPositions (hcore hn))
    (hE.mono (by rintro _ ⟨n, hn, rfl⟩; exact hcore hn))
    (fun n _ m _ h => by rw [← positionCode_decode n, h, positionCode_decode])
    (fun n hn => hmax _ (hcore hn)) hu₀max (fun n hn => hdisj _ (hcore hn))
    (isShelling_upperFacet_sideFacets hz hf hz2 wallSides (by decide))
    (fun h => by simp [wallCodes] at h)
    (fun n hn j s _ => (hcov (hcore hn)).trans
      (exists_neighbor_iff_isWallFace (hcore hn)).symm)
    (fun n hn Y _ h => by
      have h1 := (hcov (hcore hn)).1 h
      have key (i : Fin 3) (hi : Y i ≠ 0) (h2 : IsWallFace (decode n) (fixCoord ⊤ i (Y i))) :
          ∃ Z : CubeFace 3, Z ≠ ⊤ ∧ Y ≤ Z ∧
            ∃ m ∈ wallCodes, IsNeighbor (decode n) Z (decode m) := by
        refine ⟨fixCoord ⊤ i (Y i), fun h3 => hi ?_, fun j hj => ?_,
          (exists_neighbor_iff_isWallFace (hcore hn)).2 h2⟩
        · have h4 := congrFun h3 i
          rwa [fixCoord_self] at h4
        · rcases eq_or_ne j i with rfl | hji
          · rw [fixCoord_self]
          · exact (hj (fixCoord_of_ne hji)).elim
      have hself (i : Fin 3) : (fixCoord ⊤ i (Y i) : CubeFace 3) i = Y i := fixCoord_self
      have hc : (-1 : SignType) ≠ 0 ∧ (1 : SignType) ≠ 0 := by decide
      rcases h1 with h1 | h1 | h1 | h1 | h1
      · exact key 2 (h1.1 ▸ hc.1) (.inl ⟨(hself 2).trans h1.1, h1.2⟩)
      · exact key 0 (h1.1 ▸ hc.1) (.inr (.inl ⟨(hself 0).trans h1.1, h1.2⟩))
      · exact key 0 (h1.1 ▸ hc.2) (.inr (.inr (.inl ⟨(hself 0).trans h1.1, h1.2⟩)))
      · exact key 1 (h1.1 ▸ hc.1) (.inr (.inr (.inr (.inl ⟨(hself 1).trans h1.1, h1.2⟩))))
      · exact key 1 (h1.1 ▸ hc.2) (.inr (.inr (.inr (.inr ⟨(hself 1).trans h1.1, h1.2⟩)))))
  refine not_isExtendablyShellable_of_core hbot
    (fun a ha => (maximal_boundary_iff_faceRank_eq_four hd).1 ha)
    (fun r a a' b hr => eq_or_eq_of_faceRank_eq_three hd hr) hE hmax hu₀max hdisj
    (fun k hk j s _ h => (hcov hk).2 ((exists_neighbor_iff_isWallFace hk).1 h))
    (fun n hn h3 Y hY hY2 h => ?_) hs
  have h1 := (hcov (hcore hn)).1 h
  have h2 := (mem_coreCodes_top_iff n (by
    have := bounds_of_mem_coreCodes n hn
    omega) h3).1 hn
  have d0 : decode n 0 = n % 9 := rfl
  have d1 : decode n 1 = n / 9 % 9 := rfl
  have d2 : decode n 2 = n / 81 := rfl
  unfold IsWallFace at h1
  rw [d0, d1, d2] at h1
  omega

end Seven

end TopComb.Polytopes
