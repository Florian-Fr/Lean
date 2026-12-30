module

public import TopComb.GNumbers.MissingTriangles

/-!
# Joins of cycles and boundaries of triangles

* `TopComb.GNumbers.IsCycleJoinTriangle K C T`: the complex `K` is the join of the cycle `C` and the
  boundary of the triangle with the vertex set `T`. A set `σ` is a face of `K` or empty if and only
  if it does not contain `T` and `σ \ T` is a face of `C` or empty.
* `TopComb.GNumbers.IsCycleJoinTriangle.pair_mem`: the elements of `T` are joined to all vertices.
* `TopComb.GNumbers.IsCycleJoinTriangle.isMissingFace_iff`: **the missing faces** of `K` are `T` and
  the missing faces of `C` that are disjoint from `T`.
* `TopComb.GNumbers.IsCycleJoinTriangle.link_erase`: `C` is the link of each edge of the triangle.
* `TopComb.GNumbers.IsCycleJoinTriangle.exists_isMissingFace_of_faceCount_eq_three`: if `C` has
  three vertices, then `C` is the boundary of a triangle, whose vertex set is a missing face of `K`.
* `TopComb.GNumbers.IsCycleJoinTriangle.gNumber_two_eq_one`: **`g_2(K) = 1`**.

## References

* E. Nevo, E. Novinsky, *A characterization of simplicial polytopes with `g_2 = 1`*, J. Combin.
  Theory Ser. A 118 (2011), 387–395.
* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.GTheorem
  TopComb.Pseudomanifold TopComb.TriangulatedSurfaces

namespace TopComb.GNumbers

/-! ### Cycles -/

section Cycles

variable {ι : Type*} [DecidableEq ι] {C : PreAbstractSimplicialComplex ι}

/-- **Every vertex of a cycle has exactly two neighbours.** -/
theorem exists_pair_mem_iff (hC : IsCycleComplex C) {u : ι} (hu : {u} ∈ C) :
    ∃ a b, a ≠ b ∧ a ≠ u ∧ b ≠ u ∧ ∀ w, w ≠ u → ({u, w} ∈ C ↔ w = a ∨ w = b) := by
  obtain ⟨m, c, hc, hL⟩ := hC
  obtain ⟨j, rfl⟩ := (singleton_mem_of_cycle hL).mp hu
  have h1 : c (j + 1) ≠ c j := fun h => fin_ne_add_one j (hc h).symm
  have h2 : c (j - 1) ≠ c j := fun h => fin_ne_add_one (j - 1) (by
    rw [sub_add_cancel]
    exact hc h)
  refine ⟨c (j + 1), c (j - 1), fun h => fin_sub_one_ne_add_one j (hc h).symm, h1, h2,
    fun w hw => ?_⟩
  have h3 : {c j, w} ∈ C ↔ ({c j, w} : Finset ι) ∈ C.incidentFacets 1 {c j} := by
    rw [mem_incidentFacets_iff]
    exact ⟨fun h => ⟨h, by simp, Finset.card_pair hw.symm⟩, fun h => h.1⟩
  rw [h3, incidentFacets_of_cycle hc hL, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · have h4 : w ∈ ({c j, c (j + 1)} : Finset ι) := by rw [← h]; simp
      exact .inl (by simpa [hw] using h4)
    · have h4 : w ∈ ({c (j - 1), c j} : Finset ι) := by rw [← h]; simp
      exact .inr (by simpa [hw] using h4)
  · rintro (rfl | rfl)
    · exact .inl rfl
    · exact .inr (Finset.pair_comm _ _)

/-- **Triangles in cycles**: a cycle that contains all pairs of a set `S` of three elements is the
boundary of the triangle `S`. -/
theorem mem_iff_ssubset_of_forall_pair_mem (hC : IsCycleComplex C) {S : Finset ι}
    (hS : S.card = 3) (h : ∀ u ∈ S, ∀ v ∈ S, {u, v} ∈ C) (σ : Finset ι) :
    σ ∈ C ↔ σ.Nonempty ∧ σ ⊂ S := by
  have hpure := (isClosedWeakPseudomanifold_iff_encard.mp
    (isClosedWeakPseudomanifold_of_isCycleComplex hC)).1
  -- the neighbours of the elements of `S` are in `S`
  have h1 {u w : ι} (hu : u ∈ S) (hw : {u, w} ∈ C) : w ∈ S := by
    by_cases hwu : w = u
    · exact hwu ▸ hu
    obtain ⟨a, b, hab, hau, hbu, hiff⟩ := exists_pair_mem_iff hC
      (singleton_mem_left (h u hu u hu))
    have h2 : S.erase u ⊆ {a, b} := fun x hx => by
      obtain ⟨hxu, hxS⟩ := Finset.mem_erase.mp hx
      simpa using (hiff x hxu).mp (h u hu x hxS)
    have h3 := Finset.eq_of_subset_of_card_le h2 (by
      rw [Finset.card_erase_of_mem hu, hS]
      exact Finset.card_le_two)
    have h4 : w ∈ S.erase u := by
      rw [h3]
      simpa using (hiff w hwu).mp hw
    exact Finset.mem_of_mem_erase h4
  obtain ⟨u, hu⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have h2 {w : ι} (hw : {w} ∈ C) : w ∈ S := by
    have h3 := (isConnectedComplex_of_isCycleComplex hC).2 u w (singleton_mem_left (h u hu u hu)) hw
    clear hw
    induction h3 with
    | refl => exact hu
    | tail _ hbc ih => exact h1 ih hbc
  constructor
  · intro hσ
    have hne := (C.isRelLowerSet_faces hσ).1
    refine ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => h2 (face_mem_of_subset hσ
      (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)), fun h3 => ?_⟩⟩
    obtain ⟨τ, -, hστ, hτ⟩ := hpure.exists_coface hσ
    have := Finset.card_le_card hστ
    rw [h3, hS] at this
    omega
  · rintro ⟨hne, hσ⟩
    have h3 := Finset.card_lt_card hσ
    have h4 := Finset.card_pos.mpr hne
    rcases (by omega : σ.card = 1 ∨ σ.card = 2) with h5 | h5
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h5
      have hx := hσ.subset (Finset.mem_singleton_self x)
      simpa using h x hx x hx
    · obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.mp h5
      exact h x (hσ.subset (by simp)) y (hσ.subset (by simp))

/-- **Cycles with three vertices** are boundaries of triangles. -/
theorem exists_mem_iff_ssubset_of_faceCount_eq_three [Finite ι] (hC : IsCycleComplex C)
    (h : C.faceCount 0 = 3) :
    ∃ S : Finset ι, S.card = 3 ∧ ∀ σ, σ ∈ C ↔ σ.Nonempty ∧ σ ⊂ S := by
  have := Fintype.ofFinite ι
  rw [← card_vertexFinset] at h
  refine ⟨vertexFinset C, h, mem_iff_ssubset_of_forall_pair_mem hC h fun u hu v hv => ?_⟩
  by_cases hvu : v = u
  · simpa [hvu] using mem_vertexFinset.mp hu
  obtain ⟨a, b, hab, hau, hbu, hiff⟩ := exists_pair_mem_iff hC (mem_vertexFinset.mp hu)
  have h2 : {a, b} ⊆ (vertexFinset C).erase u := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    have hxu : x ≠ u := by
      rcases hx with rfl | rfl <;> assumption
    exact Finset.mem_erase.mpr ⟨hxu, mem_vertexFinset.mpr
      (singleton_mem_right ((hiff x hxu).mpr hx))⟩
  have h3 := Finset.eq_of_subset_of_card_le h2 (by
    rw [Finset.card_erase_of_mem hu, h, Finset.card_pair hab])
  have h4 : v ∈ ({a, b} : Finset ι) := h3 ▸ Finset.mem_erase.mpr ⟨hvu, hv⟩
  exact (hiff v hvu).mpr (by simpa using h4)

end Cycles

/-! ### Joins of cycles and boundaries of triangles -/

section Joins

variable {ι : Type*} [DecidableEq ι] {K C : PreAbstractSimplicialComplex ι} {T : Finset ι}

/-- The complex `K` is the **join of the cycle `C` and the boundary of the triangle** with the set
`T` of three vertices, none of them in `C`: a set `σ` is a face of `K` or empty if and only if it
does not contain `T` and `σ \ T` is a face of `C` or empty. -/
structure IsCycleJoinTriangle (K C : PreAbstractSimplicialComplex ι) (T : Finset ι) : Prop where
  card_eq : T.card = 3
  isCycleComplex : IsCycleComplex C
  disjoint : ∀ σ ∈ C, Disjoint σ T
  mem_augFaces_iff : ∀ σ, σ ∈ augFaces K ↔ ¬ T ⊆ σ ∧ σ \ T ∈ augFaces C

namespace IsCycleJoinTriangle

variable (h : IsCycleJoinTriangle K C T)
include h

theorem notMem : T ∉ K := fun hT => ((h.mem_augFaces_iff T).mp (.inr hT)).1 subset_rfl

/-- The faces of the join. -/
theorem mem_iff {σ : Finset ι} (hσ : σ.Nonempty) :
    σ ∈ K ↔ ¬ T ⊆ σ ∧ (σ ⊆ T ∨ σ \ T ∈ C) := by
  rw [← mem_augFaces_of_nonempty hσ, h.mem_augFaces_iff, mem_augFaces,
    Finset.sdiff_eq_empty_iff_subset]

/-- The cycle is a subcomplex. -/
theorem le : C ≤ K := fun σ hσ => by
  have hne := (C.isRelLowerSet_faces hσ).1
  have hd := h.disjoint σ hσ
  refine (h.mem_iff hne).mpr ⟨fun hT => ?_, .inr (by rwa [Finset.sdiff_eq_self_of_disjoint hd])⟩
  have h1 : T = ∅ := Finset.disjoint_self_iff_empty _ |>.mp (hd.mono_left hT)
  have := h.card_eq
  simp [h1] at this

/-- The faces of `K` that are disjoint from `T` are the faces of the cycle. -/
theorem mem_of_disjoint {σ : Finset ι} (hσ : Disjoint σ T) : σ ∈ C ↔ σ ∈ K := by
  refine ⟨fun hC => h.le hC, fun hK => ?_⟩
  have hne := (K.isRelLowerSet_faces hK).1
  rcases ((h.mem_iff hne).mp hK).2 with h1 | h1
  · exact absurd (Finset.disjoint_self_iff_empty _ |>.mp (hσ.mono_right h1)) hne.ne_empty
  · rwa [Finset.sdiff_eq_self_of_disjoint hσ] at h1

/-- The vertices of the cycle are the vertices of `K` that are not in `T`. -/
theorem singleton_mem_iff {v : ι} : {v} ∈ C ↔ {v} ∈ K ∧ v ∉ T := by
  constructor
  · exact fun hv => ⟨h.le hv, Finset.disjoint_singleton_left.mp (h.disjoint _ hv)⟩
  · exact fun hv => (h.mem_of_disjoint (Finset.disjoint_singleton_left.mpr hv.2)).mpr hv.1

/-- The union of a face of the cycle and a proper subset of `T` is a face. -/
theorem union_mem {σ τ : Finset ι} (hσ : σ ∈ C) (hτ : τ ⊆ T) (hne : τ ≠ T) : σ ∪ τ ∈ K := by
  have hd := h.disjoint σ hσ
  have h1 : (σ ∪ τ) \ T = σ := by
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hd,
      Finset.sdiff_eq_empty_iff_subset.mpr hτ, Finset.union_empty]
  refine (h.mem_iff ((C.isRelLowerSet_faces hσ).1.mono Finset.subset_union_left)).mpr
    ⟨fun hT => hne (hτ.antisymm fun t ht => ?_), .inr (h1.symm ▸ hσ)⟩
  exact (Finset.mem_union.mp (hT ht)).resolve_left fun h2 => Finset.disjoint_left.mp hd h2 ht

/-- The nonempty proper subsets of `T` are faces. -/
theorem mem_of_ssubset {τ : Finset ι} (hτ : τ ⊂ T) (hne : τ.Nonempty) : τ ∈ K :=
  (h.mem_iff hne).mpr ⟨hτ.not_subset, .inl hτ.subset⟩

/-- The elements of `T` are vertices. -/
theorem singleton_mem {t : ι} (ht : t ∈ T) : {t} ∈ K := by
  refine h.mem_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.singleton_subset_iff.mpr ht, fun h1 => ?_⟩) (Finset.singleton_nonempty t)
  have := h.card_eq
  rw [← h1, Finset.card_singleton] at this
  omega

/-- All pairs of elements of `T` are edges or vertices. -/
theorem pair_mem_of_mem {t t' : ι} (ht : t ∈ T) (ht' : t' ∈ T) : {t, t'} ∈ K := by
  refine h.mem_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.insert_subset ht (Finset.singleton_subset_iff.mpr ht'), fun h1 => ?_⟩)
    (Finset.insert_nonempty _ _)
  have h2 := h.card_eq
  have h3 := Finset.card_le_two (a := t) (b := t')
  rw [h1] at h3
  omega

/-- **Every element of `T` is joined to all vertices.** -/
theorem pair_mem {t v : ι} (ht : t ∈ T) (hv : {v} ∈ K) : {t, v} ∈ K := by
  by_cases hvT : v ∈ T
  · exact h.pair_mem_of_mem ht hvT
  · have h1 := h.union_mem (h.singleton_mem_iff.mpr ⟨hv, hvT⟩) (Finset.singleton_subset_iff.mpr ht)
      fun h1 => by
        have := h.card_eq
        rw [← h1, Finset.card_singleton] at this
        omega
    rwa [Finset.pair_comm]

/-- The set `T` is a missing face. -/
theorem isMissingFace : Leray.IsMissingFace (augFaces K) T := by
  refine ⟨fun hT => ((h.mem_augFaces_iff T).mp hT).1 subset_rfl, fun s hs => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact .inl rfl
  · exact .inr (h.mem_of_ssubset hs hne)

/-- **The missing faces** of `K` are `T` and the missing faces of the cycle that are disjoint from
`T`. -/
theorem isMissingFace_iff {M : Finset ι} : Leray.IsMissingFace (augFaces K) M ↔
    M = T ∨ Disjoint M T ∧ Leray.IsMissingFace (augFaces C) M := by
  have key {σ : Finset ι} (hσ : Disjoint σ T) : σ ∈ augFaces C ↔ σ ∈ augFaces K := by
    rw [mem_augFaces, mem_augFaces, h.mem_of_disjoint hσ]
  constructor
  · intro hM
    by_cases hT : T ⊆ M
    · refine .inl (by_contra fun hne => ?_)
      exact h.isMissingFace.1 (hM.2 T (Finset.ssubset_iff_subset_ne.mpr ⟨hT, Ne.symm hne⟩))
    · have h1 : M \ T ∉ augFaces C := fun h1 => hM.1 ((h.mem_augFaces_iff M).mpr ⟨hT, h1⟩)
      have h2 : Disjoint (M \ T) T := Finset.sdiff_disjoint
      have h3 : M \ T = M := by
        by_contra hne
        exact h1 ((key h2).mpr (hM.2 _ (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, hne⟩)))
      rw [h3] at h1 h2
      exact .inr ⟨h2, h1, fun s hs => (key (h2.mono_left hs.subset)).mpr (hM.2 s hs)⟩
  · rintro (rfl | ⟨hd, hM⟩)
    · exact h.isMissingFace
    · exact ⟨fun h1 => hM.1 ((key hd).mpr h1),
        fun s hs => (key (hd.mono_left hs.subset)).mp (hM.2 s hs)⟩

/-- The cycle is the link of each edge of the triangle. -/
theorem link_erase {t : ι} (ht : t ∈ T) : link K (T.erase t) = C := by
  have hne : T.erase t ≠ T := fun h1 => Finset.notMem_erase t T (h1.symm ▸ ht)
  ext σ
  constructor
  · intro hσ
    obtain ⟨hσK, hd, hU⟩ := mem_link.mp hσ
    have hU' := ((h.mem_iff (Finset.Nonempty.mono Finset.subset_union_left
      (K.isRelLowerSet_faces hσK).1)).mp hU).1
    have htσ : t ∉ σ := fun h1 => hU' fun x hx => by
      by_cases hxt : x = t
      · exact Finset.mem_union_left _ (hxt ▸ h1)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxt, hx⟩)
    refine (h.mem_of_disjoint (Finset.disjoint_left.mpr fun x hx hxT => ?_)).mpr hσK
    exact Finset.disjoint_left.mp hd hx (Finset.mem_erase.mpr ⟨fun h1 => htσ (h1 ▸ hx), hxT⟩)
  · exact fun hσ => mem_link.mpr ⟨h.le hσ, (h.disjoint σ hσ).mono_right (Finset.erase_subset _ _),
      h.union_mem hσ (Finset.erase_subset _ _) hne⟩

/-- **Missing faces with three vertices different from `T`**: such a set `S` is disjoint from `T`,
and the cycle is the boundary of the triangle `S`. -/
theorem mem_iff_ssubset_of_isMissingFace {S : Finset ι}
    (hS : Leray.IsMissingFace (augFaces K) S) (hc : S.card = 3) (hne : S ≠ T) :
    Disjoint S T ∧ ∀ σ, σ ∈ C ↔ σ.Nonempty ∧ σ ⊂ S := by
  obtain ⟨hd, hM⟩ := (h.isMissingFace_iff.mp hS).resolve_left hne
  exact ⟨hd, mem_iff_ssubset_of_forall_pair_mem h.isCycleComplex hc fun u hu v hv =>
    pair_mem_of_isMissingFace hM hc hu hv⟩

/-- If the cycle has three vertices, then its set of vertices is a missing face of `K`, and the
cycle is the boundary of a triangle. -/
theorem exists_isMissingFace_of_faceCount_eq_three [Finite ι] (h3 : C.faceCount 0 = 3) :
    ∃ S, S.card = 3 ∧ Disjoint S T ∧ Leray.IsMissingFace (augFaces K) S ∧
      ∀ σ, σ ∈ C ↔ σ.Nonempty ∧ σ ⊂ S := by
  obtain ⟨S, hS, hiff⟩ := exists_mem_iff_ssubset_of_faceCount_eq_three h.isCycleComplex h3
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun x hx => by
    refine (h.singleton_mem_iff.mp ((hiff {x}).mpr ⟨Finset.singleton_nonempty x, ?_⟩)).2
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hx, fun h1 => ?_⟩
    rw [← h1, Finset.card_singleton] at hS
    omega
  refine ⟨S, hS, hd, h.isMissingFace_iff.mpr (.inr ⟨hd, ?_, fun s hs => ?_⟩), hiff⟩
  · rw [mem_augFaces_of_nonempty hne, hiff]
    exact fun h1 => h1.2.ne rfl
  · rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact .inl rfl
    · exact .inr ((hiff s).mpr ⟨hsne, hs⟩)

/-- The numbers of vertices and edges of the join. -/
theorem faceCount_eq [Finite ι] :
    K.faceCount 0 = C.faceCount 0 + 3 ∧ K.faceCount 1 = 4 * C.faceCount 0 + 3 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨x, y, z, hxy, hxz, hyz, hT⟩ := Finset.card_eq_three.mp h.card_eq
  have hx : x ∈ T := by simp [hT]
  have hy : y ∈ T := by simp [hT]
  have hz : z ∈ T := by simp [hT]
  set V := vertexFinset C with hV
  have hVT {v : ι} (hv : v ∈ V) : v ∉ T := (h.singleton_mem_iff.mp (mem_vertexFinset.mp hv)).2
  have hzV : z ∉ V := fun h1 => hVT h1 hz
  have hyV : y ∉ insert z V := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hyz, fun h1 => hVT h1 hy⟩
  have hxV : x ∉ insert y (insert z V) := by
    rw [Finset.mem_insert, Finset.mem_insert, not_or, not_or]
    exact ⟨hxy, hxz, fun h1 => hVT h1 hx⟩
  have hKV : vertexFinset K = insert x (insert y (insert z V)) := by
    ext v
    simp only [Finset.mem_insert, hV, mem_vertexFinset, h.singleton_mem_iff]
    constructor
    · intro hv
      by_cases hvT : v ∈ T
      · rw [hT, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hvT
        tauto
      · exact .inr (.inr (.inr ⟨hv, hvT⟩))
    · rintro (rfl | rfl | rfl | hv)
      · exact h.singleton_mem hx
      · exact h.singleton_mem hy
      · exact h.singleton_mem hz
      · exact hv.1
  have hC : (edgesIn K V).card = V.card := by
    rw [hV, card_vertexFinset, ← Rigidity.faceCount_one_eq_faceCount_zero (Set.toFinite _)
      (isClosedWeakPseudomanifold_of_isCycleComplex h.isCycleComplex), ← card_edgesIn_vertexFinset]
    congr 1
    ext e
    rw [mem_edgesIn, mem_edgesIn]
    refine and_congr_right fun he => and_congr_right fun _ => (h.mem_of_disjoint ?_).symm
    exact Finset.disjoint_left.mpr fun v hv => hVT (he hv)
  have hsub {W : Finset ι} (hW : W ⊆ vertexFinset K) {t : ι} (ht : t ∈ T) :
      (W.filter fun u => {t, u} ∈ K) = W :=
    Finset.filter_eq_self.mpr fun u hu => h.pair_mem ht (mem_vertexFinset.mp (hW hu))
  have h1 : (vertexFinset K).card = V.card + 3 := by
    rw [hKV, Finset.card_insert_of_notMem hxV, Finset.card_insert_of_notMem hyV,
      Finset.card_insert_of_notMem hzV]
  refine ⟨by rw [← card_vertexFinset, h1, hV, card_vertexFinset], ?_⟩
  rw [← card_edgesIn_vertexFinset (K := K), hKV, card_edgesIn_insert hxV, card_edgesIn_insert hyV,
    card_edgesIn_insert hzV, hsub _ hx, hsub _ hy, hsub _ hz, hC, Finset.card_insert_of_notMem hyV,
    Finset.card_insert_of_notMem hzV, ← card_vertexFinset (K := C), ← hV]
  · ring
  · rw [hKV]
    exact (Finset.subset_insert _ _).trans ((Finset.subset_insert _ _).trans
      (Finset.subset_insert _ _))
  · rw [hKV]
    exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  · rw [hKV]
    exact Finset.subset_insert _ _

/-- **The join of a cycle and the boundary of a triangle has `g_2 = 1`.** -/
theorem gNumber_two_eq_one [Finite ι] : gNumber K 4 2 = 1 := by
  obtain ⟨h0, h1⟩ := h.faceCount_eq
  have h2 := gNumber_two (d := 3) K (by norm_num)
  norm_num [Nat.choose_two_right, h0, h1] at h2
  rw [h2]
  ring

end IsCycleJoinTriangle

end Joins

end TopComb.GNumbers
