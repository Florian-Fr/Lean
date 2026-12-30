module

public import TopComb.GNumbers.CycleJoins

/-!
# Vertices whose links have one affine stress of degree two

Let `Δ` be a homology sphere of dimension four whose missing faces have at most three vertices. If
the link of a vertex `v` has `g_2 = 1`, then it is the join of a cycle `C` and the boundary of a
triangle `T`. This module contains the combinatorics of such vertices.

* `TopComb.GNumbers.IsCycleJoinTriangle.swap`: joins of the boundaries of two triangles.
* `TopComb.GNumbers.subset_of_forall_ridge`: sets of vertices that are closed under the passage to
  adjacent facets.
* `TopComb.GNumbers.IsCycleJoinTriangle.exists_isCycleJoinTriangle_link`: **if `u` is a vertex of
  the cycle `C` and the link of `u` also is a join of this type, then it is the join of a cycle and
  the boundary of the same triangle `T`.**
* `TopComb.GNumbers.subset_of_suspension`: a sphere of dimension four that contains the suspension
  of the join of the boundaries of two triangles has no other vertices.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TopComb.GTheorem TopComb.Pseudomanifold TopComb.TriangulatedSurfaces

namespace TopComb.GNumbers

/-! ### Cycles -/

section Cycles

variable {ι : Type*} [DecidableEq ι] {C : PreAbstractSimplicialComplex ι}

/-- The faces of a cycle have at most two elements. -/
theorem card_le_two_of_isCycleComplex (hC : IsCycleComplex C) {s : Finset ι} (hs : s ∈ C) :
    s.card ≤ 2 := by
  obtain ⟨m, c, -, hL⟩ := hC
  obtain ⟨-, j, hj⟩ := (hL s).1 hs
  exact (card_le_card hj).trans card_le_two

/-- A cycle that contains the three edges of a triangle has no other vertices. -/
theorem eq_of_isCycleComplex_of_triangle (hC : IsCycleComplex C) {x y z v : ι} (hxy : x ≠ y)
    (hyz : y ≠ z) (hxz : x ≠ z) (h1 : {x, y} ∈ C) (h2 : {y, z} ∈ C) (h3 : {x, z} ∈ C)
    (hv : {v} ∈ C) : v = x ∨ v = y ∨ v = z := by
  have key : ∀ u ∈ ({x, y, z} : Finset ι), ∀ v ∈ ({x, y, z} : Finset ι), {u, v} ∈ C := by
    have hx : {x} ∈ C := (C.isRelLowerSet_faces h1).2 (by simp) (by simp)
    have hy : {y} ∈ C := (C.isRelLowerSet_faces h2).2 (by simp) (by simp)
    have hz : {z} ∈ C := (C.isRelLowerSet_faces h2).2 (by simp) (by simp)
    have h1' := pair_comm x y ▸ h1
    have h2' := pair_comm y z ▸ h2
    have h3' := pair_comm x z ▸ h3
    simp only [mem_insert, mem_singleton]
    rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) <;> simpa
  simpa using ((mem_iff_ssubset_of_forall_pair_mem hC
    (card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩) key {v}).mp hv).2.subset

/-- The boundary of a triangle is a cycle. -/
theorem isCycleComplex_simplexBoundary {T : Finset ι} (hT : T.card = 3) :
    IsCycleComplex (PreAbstractSimplicialComplex.simplexBoundary T) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hT
  refine ⟨0, ![x, y, z], ?_, fun s => ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [PreAbstractSimplicialComplex.mem_simplexBoundary, and_congr_right_iff]
    intro hs
    constructor
    · intro h
      obtain ⟨w, hw, hws⟩ := exists_of_ssubset h
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · refine ⟨1, fun p hp => ?_⟩
        have := h.subset hp
        have hpw : p ≠ w := fun h => hws (h ▸ hp)
        simp_all
      · refine ⟨2, fun p hp => ?_⟩
        have := h.subset hp
        have hpw : p ≠ w := fun h => hws (h ▸ hp)
        simp_all
        tauto
      · refine ⟨0, fun p hp => ?_⟩
        have := h.subset hp
        have hpw : p ≠ w := fun h => hws (h ▸ hp)
        simp_all
    · rintro ⟨j, hj⟩
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hj.trans ?_, fun h => ?_⟩
      · fin_cases j <;> intro p <;> simp <;> tauto
      · have h1 := card_le_card hj
        rw [h] at h1
        have h2 : (insert x {y, z} : Finset ι).card = 3 := hT
        rw [h2] at h1
        have := h1.trans card_le_two
        omega

/-- A cycle with more than three vertices contains no triangle. -/
theorem notMem_of_three_lt_faceCount (hC : IsCycleComplex C) (h : 3 < C.faceCount 0) {x y z : ι}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (h1 : {x, y} ∈ C) (h2 : {y, z} ∈ C) :
    {x, z} ∉ C := by
  intro h3
  have h4 : Rigidity.vertices C ⊆ (({x, y, z} : Finset ι) : Set ι) := fun v hv => by
    simpa using eq_of_isCycleComplex_of_triangle hC hxy hyz hxz h1 h2 h3
      (Rigidity.mem_vertices.1 hv)
  have h5 := Set.ncard_le_ncard h4 (finite_toSet _)
  rw [Rigidity.ncard_vertices, Set.ncard_coe_finset] at h5
  have := card_le_three (a := x) (b := y) (c := z)
  omega

/-- A cycle has at least three vertices. -/
theorem three_le_faceCount_of_isCycleComplex [Finite ι] (hC : IsCycleComplex C) :
    3 ≤ C.faceCount 0 := by
  obtain ⟨v, hv⟩ := (isConnectedComplex_of_isCycleComplex hC).1
  obtain ⟨a, b, hab, hav, hbv, hiff⟩ := exists_pair_mem_iff hC hv
  have ha := (hiff a hav).mpr (.inl rfl)
  have hb := (hiff b hbv).mpr (.inr rfl)
  have h1 : (({v, a, b} : Finset ι) : Set ι) ⊆ Rigidity.vertices C := fun x hx => by
    rw [Rigidity.mem_vertices]
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hv
    · exact singleton_mem_right ha
    · exact singleton_mem_right hb
  have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
  rwa [Rigidity.ncard_vertices, Set.ncard_coe_finset,
    card_eq_three.mpr ⟨v, a, b, hav.symm, hbv.symm, hab, rfl⟩] at h2

/-- A cycle with two vertices that are not joined by an edge has more than three vertices. -/
theorem three_lt_faceCount_of_notMem [Finite ι] (hC : IsCycleComplex C) {v w : ι} (hv : {v} ∈ C)
    (hw : {w} ∈ C) (hvw : v ≠ w) (h : {v, w} ∉ C) : 3 < C.faceCount 0 := by
  obtain ⟨a, b, hab, hav, hbv, hiff⟩ := exists_pair_mem_iff hC hv
  have ha := (hiff a hav).mpr (.inl rfl)
  have hb := (hiff b hbv).mpr (.inr rfl)
  have haw : a ≠ w := fun h1 => h (h1 ▸ ha)
  have hbw : b ≠ w := fun h1 => h (h1 ▸ hb)
  have h1 : (({v, w, a, b} : Finset ι) : Set ι) ⊆ Rigidity.vertices C := fun x hx => by
    rw [Rigidity.mem_vertices]
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hv
    · exact hw
    · exact (C.isRelLowerSet_faces ha).2 (by simp) (by simp)
    · exact (C.isRelLowerSet_faces hb).2 (by simp) (by simp)
  have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
  rw [Rigidity.ncard_vertices, Set.ncard_coe_finset, card_insert_of_notMem,
    card_insert_of_notMem, card_pair hab] at h2
  · omega
  · simp [haw.symm, hbw.symm]
  · simp [hvw, hav.symm, hbv.symm]

end Cycles

/-! ### Joins of cycles and boundaries of triangles -/

section Joins

variable {ι : Type*} [DecidableEq ι] {K C : PreAbstractSimplicialComplex ι} {T : Finset ι}

namespace IsCycleJoinTriangle

variable (h : IsCycleJoinTriangle K C T)
include h

/-- **Joins of two triangles.** If the cycle has a missing face `M` with three vertices, then `K` is
the join of the boundaries of the triangles `T` and `M`, and these can be exchanged. -/
theorem swap {M : Finset ι} (hc : M.card = 3) (hd : Disjoint M T)
    (hM : Leray.IsMissingFace (augFaces C) M) :
    IsCycleJoinTriangle K (PreAbstractSimplicialComplex.simplexBoundary T) M := by
  have hT0 : T.Nonempty := card_pos.mp (by rw [h.card_eq]; omega)
  have hM0 : M.Nonempty := card_pos.mp (by omega)
  refine ⟨hc, isCycleComplex_simplexBoundary h.card_eq, fun s hs =>
    hd.symm.mono_left (PreAbstractSimplicialComplex.mem_simplexBoundary.mp hs).2.subset,
    fun s => ?_⟩
  have hiff := mem_iff_ssubset_of_forall_pair_mem h.isCycleComplex hc fun u hu v hv =>
    pair_mem_of_isMissingFace hM hc hu hv
  have h1 : s \ T ∈ augFaces C ↔ s \ T ⊂ M := by
    rcases (s \ T).eq_empty_or_nonempty with h2 | h2
    · rw [h2]
      exact iff_of_true (.inl rfl) (empty_ssubset.mpr hM0)
    · rw [mem_augFaces_of_nonempty h2, hiff, and_iff_right h2]
  have h1' : s \ M ∈ augFaces (PreAbstractSimplicialComplex.simplexBoundary T) ↔ s \ M ⊂ T := by
    rcases (s \ M).eq_empty_or_nonempty with h2 | h2
    · rw [h2]
      exact iff_of_true (.inl rfl) (empty_ssubset.mpr hT0)
    · rw [mem_augFaces_of_nonempty h2, PreAbstractSimplicialComplex.mem_simplexBoundary,
        and_iff_right h2]
  rw [h.mem_augFaces_iff, h1, h1']
  have key {A B : Finset ι} (hAB : Disjoint A B) :
      s \ B ⊂ A ↔ s ⊆ A ∪ B ∧ ¬ A ⊆ s := by
    rw [ssubset_iff_subset_not_subset]
    have h2 : s \ B ⊆ A ↔ s ⊆ A ∪ B := by
      rw [union_comm]
      exact sdiff_le_iff
    rw [h2, subset_sdiff]
    tauto
  rw [key hd, key hd.symm, union_comm]
  tauto

/-- The missing faces with three vertices: if `M` is not `T`, then the factors can be exchanged. -/
theorem eq_or_swap {M : Finset ι} (hc : M.card = 3) (hM : Leray.IsMissingFace (augFaces K) M) :
    M = T ∨ Disjoint M T ∧ Leray.IsMissingFace (augFaces C) M ∧
      IsCycleJoinTriangle K (PreAbstractSimplicialComplex.simplexBoundary T) M := by
  rcases h.isMissingFace_iff.mp hM with rfl | ⟨hd, hM⟩
  · exact .inl rfl
  · exact .inr ⟨hd, hM, h.swap hc hd hM⟩

end IsCycleJoinTriangle

end Joins

/-! ### Closed subcomplexes -/

section Closed

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {n : ℕ}

/-- **Sets of vertices of closed subcomplexes.** Let `K` be a normal pseudomanifold of dimension
`n` and `W` a set of vertices that contains a face with `n + 1` elements. If every face `r ⊆ W` with
`n` elements is contained in two faces `r ∪ {p}`, `r ∪ {q}` with `p, q ∈ W`, then all faces of `K`
are contained in `W`. -/
theorem subset_of_forall_ridge (hn : 1 ≤ n) (hK : IsNormalPseudomanifold K n)
    {W s₀ : Finset ι} (hs₀ : s₀ ∈ K) (hc : s₀.card = n + 1) (hW : s₀ ⊆ W)
    (h : ∀ r ⊆ W, r.card = n → r ∈ augFaces K → ∃ p ∈ W, ∃ q ∈ W, p ≠ q ∧ p ∉ r ∧ q ∉ r ∧
      insert p r ∈ K ∧ insert q r ∈ K) {s : Finset ι} (hs : s ∈ K) : s ⊆ W := by
  obtain ⟨t, ht, hst, htc⟩ := hK.isWeakPseudomanifold.isPure.exists_coface hs
  refine hst.trans ?_
  by_contra hne
  obtain ⟨⟨a, haK, hac⟩, ⟨b, hbK, hbc⟩, hab, ha, hb⟩ := exists_step_of_reflTransGen
    (p := fun a => a.1 ⊆ W)
    ((isPseudomanifold_iff.mp (Rigidity.isPseudomanifold_of_isNormalPseudomanifold hK)).2
      ⟨s₀, hs₀, hc⟩ ⟨t, ht, htc⟩) hW hne
  obtain ⟨hab, hnc⟩ := ridgeAdjacent_iff_card_inter.mp hab
  dsimp only at ha hb hab hnc
  have hr : a ∩ b ∈ augFaces K := augFaces_down _ (.inr haK) _ inter_subset_left
  obtain ⟨p, hp, q, hq, hpq, hpr, hqr, hpK, hqK⟩ := h _ (inter_subset_left.trans ha) hnc hr
  have hr' := (mem_augFaces_of_nonempty (card_pos.mp (by omega))).mp hr
  have hle := (hK.isWeakPseudomanifold.encard_incidentFacets_bounds
    (isRidge_iff.mpr ⟨hr', hnc⟩)).2
  have h3 : ({b, insert p (a ∩ b), insert q (a ∩ b)} : Set (Finset ι)) ⊆
      K.incidentFacets n (a ∩ b) := by
    rintro x (rfl | rfl | rfl)
    · exact mem_incidentFacets_iff.mpr ⟨hbK, inter_subset_right, hbc⟩
    · exact mem_incidentFacets_iff.mpr ⟨hpK, subset_insert _ _,
        by rw [card_insert_of_notMem hpr, hnc]⟩
    · exact mem_incidentFacets_iff.mpr ⟨hqK, subset_insert _ _,
        by rw [card_insert_of_notMem hqr, hnc]⟩
  have h4 := (Set.encard_le_encard h3).trans hle
  have hbW {x : ι} (hx : x ∈ W) : b ≠ insert x (a ∩ b) := fun h =>
    hb (h ▸ insert_subset hx (inter_subset_left.trans ha))
  have hpq' : insert p (a ∩ b) ≠ insert q (a ∩ b) := fun h => by
    have := h ▸ mem_insert_self p (a ∩ b)
    exact (mem_insert.mp this).elim hpq hpr
  rw [Set.encard_eq_three.mpr ⟨_, _, _, hbW hp, hbW hq, hpq', rfl⟩] at h4
  exact absurd h4 (by decide)

end Closed

/-! ### Links of vertices in complexes without large missing faces -/

section Links

variable {ι : Type*} [DecidableEq ι] {Δ C D : PreAbstractSimplicialComplex ι} {T T' : Finset ι}
  {u v : ι}

omit [DecidableEq ι] in
/-- If all missing faces have at most `m` vertices, then a set is a face as soon as all its nonempty
subsets with at most `m` elements are faces. -/
theorem mem_of_forall_card_le {m : ℕ}
    (hΔ : ∀ t, Leray.IsMissingFace (augFaces Δ) t → t.card ≤ m) {s : Finset ι} (hs : s.Nonempty)
    (h : ∀ t ⊆ s, t.Nonempty → t.card ≤ m → t ∈ Δ) : s ∈ Δ := by
  by_contra hs'
  obtain ⟨t, hts, ht⟩ := Leray.exists_isMissingFace_subset (S := augFaces Δ) (s := s)
    fun h1 => hs' ((mem_augFaces_of_nonempty hs).mp h1)
  have hne : t.Nonempty := nonempty_iff_ne_empty.mpr fun h1 => ht.1 (.inl h1)
  exact ht.1 (.inr (h t hts hne (hΔ t ht)))

theorem insert_mem_link_comm {s : Finset ι} (huv : u ≠ v) (hu : u ∉ s) (hv : v ∉ s) :
    insert u s ∈ link Δ {v} ↔ insert v s ∈ link Δ {u} := by
  rw [mem_link_singleton (insert_nonempty _ _), mem_link_singleton (insert_nonempty _ _),
    Finset.insert_comm u v s]
  simp [huv, huv.symm, hu, hv]

theorem insert_mem_of_mem_augFaces_link {s : Finset ι} (hv : {v} ∈ Δ)
    (hs : s ∈ augFaces (link Δ {v})) : insert v s ∈ Δ := by
  rcases hs with rfl | hs
  · exact hv
  · exact ((mem_link_singleton ((link Δ {v}).isRelLowerSet_faces hs).1).mp hs).2

theorem pair_mem_link_iff {a : ι} : {a} ∈ link Δ {v} ↔ a ≠ v ∧ {v, a} ∈ Δ := by
  rw [mem_link_singleton (singleton_nonempty a), mem_singleton, ne_comm]

theorem singleton_mem_of_mem_link {s : Finset ι} (hs : s ∈ link Δ {v}) : {v} ∈ Δ :=
  (Δ.isRelLowerSet_faces ((mem_link_singleton ((link Δ {v}).isRelLowerSet_faces hs).1).mp hs).2).2
    (singleton_subset_iff.mpr (mem_insert_self _ _)) (singleton_nonempty v)

namespace IsCycleJoinTriangle

section One

variable (h : IsCycleJoinTriangle (link Δ {v}) C T)
include h

theorem center_mem : {v} ∈ Δ := by
  obtain ⟨t, ht⟩ : T.Nonempty := card_pos.mp (by rw [h.card_eq]; omega)
  exact singleton_mem_of_mem_link (h.singleton_mem ht)

theorem center_notMem : v ∉ T := fun hv =>
  (pair_mem_link_iff.mp (h.singleton_mem hv)).1 rfl

/-- The triangle of the link of a vertex is not a face of the complex, if all missing faces have at
most three vertices. -/
theorem notMem_of_card_le (hΔ : ∀ t, Leray.IsMissingFace (augFaces Δ) t → t.card ≤ 3) :
    T ∉ Δ := fun hT => by
  refine h.notMem ((mem_link_singleton (card_pos.mp (by rw [h.card_eq]; omega))).mpr
    ⟨h.center_notMem, mem_of_forall_card_le hΔ (insert_nonempty _ _) fun t ht hne hc => ?_⟩)
  by_cases hv : v ∈ t
  · rw [← insert_erase hv]
    refine insert_mem_of_mem_augFaces_link h.center_mem (h.isMissingFace.2 _ ?_)
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_insert_iff.mp ht, fun h1 => ?_⟩
    have h2 := h.card_eq
    rw [← h1, card_erase_of_mem hv] at h2
    omega
  · exact (Δ.isRelLowerSet_faces hT).2 ((subset_insert_iff_of_notMem hv).mp ht) hne

end One

section Two

variable (hv : IsCycleJoinTriangle (link Δ {v}) C T) (hu : IsCycleJoinTriangle (link Δ {u}) D T')
  (huC : {u} ∈ C)
include hv huC

theorem ne_of_mem : u ≠ v := (pair_mem_link_iff.mp (hv.le huC)).1

/-- The triangle `T` of the link of `v` is a missing face of the link of each vertex `u` of the
cycle. -/
theorem isMissingFace_link (hΔ : ∀ t, Leray.IsMissingFace (augFaces Δ) t → t.card ≤ 3) :
    Leray.IsMissingFace (augFaces (link Δ {u})) T := by
  have hT0 : T.Nonempty := card_pos.mp (by rw [hv.card_eq]; omega)
  have huT := (hv.singleton_mem_iff.mp huC).2
  refine ⟨fun h1 => hv.notMem_of_card_le hΔ
    (mem_link.mp ((mem_augFaces_of_nonempty hT0).mp h1)).1, fun s hs => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact .inl rfl
  · refine .inr ((mem_link_singleton hne).mpr ⟨fun h1 => huT (hs.subset h1), ?_⟩)
    have h1 := hv.union_mem huC hs.subset hs.ne
    rw [singleton_union] at h1
    exact (mem_link.mp h1).1

include hu in
/-- **The links of the vertices of the cycle.** Let the link of `v` be the join of the cycle `C` and
the boundary of the triangle `T`, and let `u` be a vertex of `C` whose link also is a join of a
cycle and the boundary of a triangle. Then the link of `u` is the join of a cycle and the boundary
of the same triangle `T`. -/
theorem exists_isCycleJoinTriangle_link
    (hΔ : ∀ t, Leray.IsMissingFace (augFaces Δ) t → t.card ≤ 3) :
    ∃ D, IsCycleJoinTriangle (link Δ {u}) D T := by
  rcases hu.eq_or_swap hv.card_eq (hv.isMissingFace_link huC hΔ) with rfl | ⟨-, -, h⟩
  · exact ⟨D, hu⟩
  · exact ⟨_, h⟩

end Two

section Same

variable (hv : IsCycleJoinTriangle (link Δ {v}) C T) (hu : IsCycleJoinTriangle (link Δ {u}) D T)
  (huC : {u} ∈ C)
include hv hu huC

/-- The relation between `u` and `v` is symmetric. -/
theorem singleton_mem_symm : {v} ∈ D := by
  have h1 := pair_mem_link_iff.mp (hv.le huC)
  exact hu.singleton_mem_iff.mpr ⟨pair_mem_link_iff.mpr ⟨h1.1.symm, pair_comm v u ▸ h1.2⟩,
    hv.center_notMem⟩

/-- The neighbours of `u` in the cycle of `v` are the neighbours of `v` in the cycle of `u`. -/
theorem pair_mem_iff {p : ι} (hpT : p ∉ T) (hpu : p ≠ u) (hpv : p ≠ v) :
    {u, p} ∈ C ↔ {v, p} ∈ D := by
  have huT := (hv.singleton_mem_iff.mp huC).2
  have hvT := hv.center_notMem
  rw [hv.mem_of_disjoint (by simp [huT, hpT]), hu.mem_of_disjoint (by simp [hvT, hpT])]
  exact insert_mem_link_comm (hv.ne_of_mem huC) (by simpa using hpu.symm) (by simpa using hpv.symm)

end Same

end IsCycleJoinTriangle

/-- A set of three elements of `T ∪ T'` that contains neither `T` nor `T'` can be extended by two
elements to a set with this property. -/
theorem exists_insert_of_card_eq_three (hT : T.card = 3) (hT' : T'.card = 3) (hd : Disjoint T T')
    {r : Finset ι} (hr : r ⊆ T ∪ T') (hc : r.card = 3) (h : ¬ T ⊆ r) (h' : ¬ T' ⊆ r) :
    ∃ p ∈ T ∪ T', ∃ q ∈ T ∪ T', p ≠ q ∧ p ∉ r ∧ q ∉ r ∧ (¬ T ⊆ insert p r ∧ ¬ T' ⊆ insert p r) ∧
      ¬ T ⊆ insert q r ∧ ¬ T' ⊆ insert q r := by
  have key {A B : Finset ι} (hB : B.card = 3) (hd : Disjoint A B) (h : ¬ A ⊆ r)
      (h1 : (r ∩ B).card ≤ 1) : ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ p ∉ r ∧ q ∉ r ∧
        (¬ A ⊆ insert p r ∧ ¬ B ⊆ insert p r) ∧ ¬ A ⊆ insert q r ∧ ¬ B ⊆ insert q r := by
    have h2 : 1 < (B \ r).card := by
      have := card_sdiff_add_card_inter B r
      rw [inter_comm] at this
      omega
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp h2
    rw [mem_sdiff] at hp hq
    have hA {p : ι} (hp : p ∈ B) : ¬ A ⊆ insert p r := fun h3 =>
      h ((subset_insert_iff_of_notMem (disjoint_right.mp hd hp)).mp h3)
    refine ⟨p, hp.1, q, hq.1, hpq, hp.2, hq.2, ⟨hA hp.1, fun h3 => ?_⟩, hA hq.1, fun h3 => ?_⟩
    · exact (mem_insert.mp (h3 hq.1)).elim (fun h4 => hpq h4.symm) hq.2
    · exact (mem_insert.mp (h3 hp.1)).elim hpq hp.2
  have h1 : (r ∩ T).card + (r ∩ T').card = 3 := by
    rw [← card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, inter_eq_left.mpr hr, hc]
  rcases le_or_gt (r ∩ T').card 1 with h2 | h2
  · obtain ⟨p, hp, q, hq, h3⟩ := key hT' hd h h2
    exact ⟨p, mem_union_right _ hp, q, mem_union_right _ hq, h3⟩
  · obtain ⟨p, hp, q, hq, h3, h4, h5, h6, h7⟩ := key hT hd.symm h' (by omega)
    exact ⟨p, mem_union_left _ hp, q, mem_union_left _ hq, h3, h4, h5, h6.symm, h7.symm⟩

/-- **Suspensions of joins of two triangles.** Let `T` and `T'` be disjoint sets of three vertices
of a normal pseudomanifold `Δ` of dimension four that are not faces, and let `x`, `y` be two other
vertices, such that the link of `x` is a normal pseudomanifold. If the links of `x` and `y` contain
all subsets of `T ∪ T'` that contain neither `T` nor `T'`, then `Δ` has no other vertices. -/
theorem subset_of_suspension (hΔ : IsNormalPseudomanifold Δ 4) (hT : T.card = 3)
    (hT' : T'.card = 3) (hd : Disjoint T T') (hTΔ : T ∉ Δ) (hTΔ' : T' ∉ Δ) {x y : ι}
    (hx : x ∉ T ∪ T') (hy : y ∉ T ∪ T') (hxy : x ≠ y)
    (hlx : IsNormalPseudomanifold (link Δ {x}) 3)
    (h1 : ∀ s ⊆ T ∪ T', ¬ T ⊆ s → ¬ T' ⊆ s → insert x s ∈ Δ)
    (h2 : ∀ s ⊆ T ∪ T', ¬ T ⊆ s → ¬ T' ⊆ s → insert y s ∈ Δ) {s : Finset ι} (hs : s ∈ Δ) :
    s ⊆ insert x (insert y (T ∪ T')) := by
  have hT0 : T.Nonempty := card_pos.mp (by omega)
  have hT0' : T'.Nonempty := card_pos.mp (by omega)
  have hno {r : Finset ι} (hr : r ∈ augFaces Δ) : ¬ T ⊆ r ∧ ¬ T' ⊆ r := by
    rcases hr with rfl | hr
    · simp [hT0.ne_empty, hT0'.ne_empty]
    · exact ⟨fun h => hTΔ ((Δ.isRelLowerSet_faces hr).2 h hT0),
        fun h => hTΔ' ((Δ.isRelLowerSet_faces hr).2 h hT0')⟩
  -- A face with four vertices in the common part of the links.
  obtain ⟨t, ht⟩ := hT0
  obtain ⟨t', ht'⟩ := hT0'
  have hsub : T.erase t ∪ T'.erase t' ⊆ T ∪ T' :=
    union_subset_union (erase_subset _ _) (erase_subset _ _)
  have hcard : (T.erase t ∪ T'.erase t').card = 4 := by
    rw [card_union_of_disjoint (hd.mono (erase_subset _ _) (erase_subset _ _)),
      card_erase_of_mem ht, card_erase_of_mem ht', hT, hT']
  have hins : insert x (T.erase t ∪ T'.erase t') ∈ Δ := by
    refine h1 _ hsub (fun h => ?_) fun h => ?_
    · rcases mem_union.mp (h ht) with h3 | h3
      · exact notMem_erase t T h3
      · exact disjoint_left.mp hd ht (mem_of_mem_erase h3)
    · rcases mem_union.mp (h ht') with h3 | h3
      · exact disjoint_left.mp hd (mem_of_mem_erase h3) ht'
      · exact notMem_erase t' T' h3
  -- The link of `x` has no other vertices.
  have hlink {s : Finset ι} (hs : s ∈ link Δ {x}) : s ⊆ T ∪ T' := by
    refine subset_of_forall_ridge (by omega) hlx (s₀ := T.erase t ∪ T'.erase t')
      ((mem_link_singleton (card_pos.mp (by omega))).mpr ⟨fun h => hx (hsub h), hins⟩) hcard hsub
      (fun r hr hrc hrK => ?_) hs
    have hr0 : r.Nonempty := card_pos.mp (by omega)
    have hrΔ := (mem_link.mp ((mem_augFaces_of_nonempty hr0).mp hrK)).1
    obtain ⟨p, hp, q, hq, hpq, hpr, hqr, h3, h4⟩ :=
      exists_insert_of_card_eq_three hT hT' hd hr hrc (hno (.inr hrΔ)).1 (hno (.inr hrΔ)).2
    refine ⟨p, hp, q, hq, hpq, hpr, hqr, ?_, ?_⟩
    · exact (mem_link_singleton (insert_nonempty _ _)).mpr
        ⟨fun h => hx (insert_subset hp hr h), h1 _ (insert_subset hp hr) h3.1 h3.2⟩
    · exact (mem_link_singleton (insert_nonempty _ _)).mpr
        ⟨fun h => hx (insert_subset hq hr h), h1 _ (insert_subset hq hr) h4.1 h4.2⟩
  have hxyΔ : {x, y} ∉ Δ := fun h =>
    hy (hlink (pair_mem_link_iff.mpr ⟨hxy.symm, h⟩) (mem_singleton_self y))
  have hsubW : T ∪ T' ⊆ insert x (insert y (T ∪ T')) :=
    (subset_insert _ _).trans (subset_insert _ _)
  refine subset_of_forall_ridge (by omega) hΔ hins
    (by rw [card_insert_of_notMem fun h => hx (hsub h), hcard])
    (insert_subset (mem_insert_self _ _) (hsub.trans hsubW)) (fun r hr hrc hrK => ?_) hs
  have hrΔ := (mem_augFaces_of_nonempty (card_pos.mp (by omega))).mp hrK
  -- Faces with four vertices that contain `x` or `y`.
  have key {z : ι} (hz : z ∉ T ∪ T') (hzr : z ∈ r) (hr' : r.erase z ⊆ T ∪ T')
      (h3 : ∀ s ⊆ T ∪ T', ¬ T ⊆ s → ¬ T' ⊆ s → insert z s ∈ Δ) :
      ∃ p ∈ insert x (insert y (T ∪ T')), ∃ q ∈ insert x (insert y (T ∪ T')), p ≠ q ∧ p ∉ r ∧
        q ∉ r ∧ insert p r ∈ Δ ∧ insert q r ∈ Δ := by
    have hr'' := hno (augFaces_down _ hrK _ (erase_subset z r))
    obtain ⟨p, hp, q, hq, hpq, hpr, hqr, h4, h5⟩ := exists_insert_of_card_eq_three hT hT' hd hr'
      (by rw [card_erase_of_mem hzr, hrc]) hr''.1 hr''.2
    have hne {p : ι} (hp : p ∈ T ∪ T') : p ≠ z := fun h => hz (h ▸ hp)
    refine ⟨p, hsubW hp, q, hsubW hq, hpq, fun h => hpr (mem_erase.mpr ⟨hne hp, h⟩),
      fun h => hqr (mem_erase.mpr ⟨hne hq, h⟩), ?_, ?_⟩
    · rw [← insert_erase hzr, Finset.insert_comm]
      exact h3 _ (insert_subset hp hr') h4.1 h4.2
    · rw [← insert_erase hzr, Finset.insert_comm]
      exact h3 _ (insert_subset hq hr') h5.1 h5.2
  by_cases hxr : x ∈ r
  · have hyr : y ∉ r := fun h => hxyΔ ((Δ.isRelLowerSet_faces hrΔ).2
      (insert_subset hxr (singleton_subset_iff.mpr h)) (insert_nonempty _ _))
    exact key hx hxr (fun p hp => by
      have h3 := hr (mem_of_mem_erase hp)
      have h4 : p ≠ y := fun h => hyr (h ▸ mem_of_mem_erase hp)
      simp only [mem_insert] at h3
      exact (h3.resolve_left (ne_of_mem_erase hp)).resolve_left h4) h1
  · have hr1 : r ⊆ insert y (T ∪ T') := (subset_insert_iff_of_notMem hxr).mp hr
    by_cases hyr : y ∈ r
    · exact key hy hyr (subset_insert_iff.mp hr1) h2
    · have hr2 := (subset_insert_iff_of_notMem hyr).mp hr1
      exact ⟨x, mem_insert_self _ _, y, mem_insert_of_mem (mem_insert_self _ _), hxy, hxr, hyr,
        h1 r hr2 (hno hrK).1 (hno hrK).2, h2 r hr2 (hno hrK).1 (hno hrK).2⟩


end Links

end TopComb.GNumbers
