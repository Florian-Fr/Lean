module

public import TopComb.ComplexClasses.ConstructibleSpheres
public import TopComb.FaceNumbers.PolytopeShelling
public import TopComb.LinkInequalities.HalfIntegralMatchings
public import TopComb.StellarMoves.FlagSpheres

/-!
# The graph of the nonedges of a flag sphere

The *nonedge graph* of a simplicial complex `K` has the vertices of `K` as vertices, and two
vertices are adjacent if they do not span an edge of `K`. It is the complement of the `1`-skeleton.

* `TopComb.LinkInequalities.HasAdjacentFacets`: pure complexes in which for each vertex of a facet
  another facet contains the other vertices of the facet. Homology spheres over a field and boundary
  complexes of simplicial polytopes have this property.
* `TopComb.LinkInequalities.exists_disjoint_facet`: **in a flag homology sphere there is for each
  facet a disjoint facet** (Lemma 4.2 in arXiv:1908.08727).
* `TopComb.LinkInequalities.exists_isHalfIntegralPerfectMatching_nonedgeGraph`: **the nonedge graph
  of a flag homology sphere has a half-integral perfect matching** (Theorem 1.7 there).
* `TopComb.LinkInequalities.exists_matching_and_odd_cycles`: equivalently, the vertices can be
  partitioned into a matching and odd cycles of the nonedge graph.
* `TopComb.LinkInequalities.HasAdjacentFacets.exists_perm_of_coloring`: the same holds for balanced
  complexes, whose vertices are colored such that the vertices of each facet have all colors.

## References

* M. Chudnovsky, E. Nevo, *Induced equators in flag spheres*, arXiv:1908.08727.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex

namespace TopComb.LinkInequalities

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- The type of the vertices of a complex. -/
abbrev Vertex (K : PreAbstractSimplicialComplex ι) : Type _ := {v : ι // {v} ∈ K}

/-- The **nonedge graph** of a complex: two vertices are adjacent if they do not span an edge. It is
the complement of the `1`-skeleton. -/
def nonedgeGraph [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) :
    SimpleGraph (Vertex K) where
  Adj u v := u ≠ v ∧ {u.1, v.1} ∉ K
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem nonedgeGraph_adj [DecidableEq ι] {u v : Vertex K} :
    (nonedgeGraph K).Adj u v ↔ u ≠ v ∧ {u.1, v.1} ∉ K := Iff.rfl

theorem finite_vertex (hK : K.faces.Finite) : Finite (Vertex K) :=
  (hK.preimage (f := fun v => ({v} : Finset ι)) singleton_injective.injOn).to_subtype

/-- The complex is pure of dimension `d`, and for each vertex `v` of a facet `σ` another facet
contains the vertices of `σ` other than `v`. -/
structure HasAdjacentFacets (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop where
  isPure : K.IsPure d
  exists_adjacent : ∀ σ ∈ K, #σ = d + 1 → ∀ v ∈ σ, ∃ τ ∈ K, #τ = d + 1 ∧ τ ≠ σ ∧
    ∀ w ∈ σ, w ≠ v → w ∈ τ

/-- Homology spheres over a field (Gorenstein* complexes) have adjacent facets. -/
theorem hasAdjacentFacets_of_isGorensteinStar {k : Type*} [Field k] [Finite ι] [DecidableEq ι]
    (hK : IsGorensteinStar k K d) : HasAdjacentFacets K d where
  isPure := hK.isPure
  exists_adjacent σ hσ hc v hv := by
    have h1 : σ.erase v ∈ augFaces K := by
      rcases (σ.erase v).eq_empty_or_nonempty with h | h
      · exact .inl h
      · exact .inr ((K.isRelLowerSet_faces hσ).2 (erase_subset _ _) h)
    have h2 := hK.encard_incidentFacets h1 (by rw [card_erase_of_mem hv, hc, Nat.add_sub_cancel])
    obtain ⟨τ, hτ, hne⟩ := Set.exists_ne_of_one_lt_encard (by rw [h2]; norm_num) σ
    obtain ⟨h3, h4, h5⟩ := mem_incidentFacets_iff.1 hτ
    exact ⟨τ, h3, h5, hne, fun w hw hwv => h4 (mem_erase.2 ⟨hwv, hw⟩)⟩

/-- Boundary complexes of simplicial polytopes have adjacent facets. -/
theorem hasAdjacentFacets_boundaryComplex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P) (hsimp : Polytope.IsSimplicial P)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d + 1) :
    HasAdjacentFacets (Polytope.boundaryComplex P) d where
  isPure := isPure_iff.2 fun σ hσ => by
    obtain ⟨-, τ, hτ⟩ := (FaceNumbers.mem_boundaryComplex_iff_exists_facet hP hsimp hd σ).1 hσ
    exact ⟨τ.1, τ.2.1, hτ, τ.2.2⟩
  exists_adjacent _ hσ hc _ hv := FaceNumbers.exists_adjacent_facet hP hsimp hd hσ hc hv

/-! ### Flag complexes -/

/-- **Disjoint facets.** In a flag complex with adjacent facets there is for each facet a facet that
is disjoint from it. -/
theorem HasAdjacentFacets.exists_disjoint_facet [DecidableEq ι] (hK : HasAdjacentFacets K d)
    (hflag : K.IsFlag) {σ : Finset ι} (hσ : σ ∈ K) (hc : #σ = d + 1) :
    ∃ τ ∈ K, #τ = d + 1 ∧ Disjoint σ τ := by
  -- take a facet with the least number of vertices in `σ`
  have hex : ∃ n, ∃ τ ∈ K, #τ = d + 1 ∧ #(σ ∩ τ) = n := ⟨_, σ, hσ, hc, rfl⟩
  classical
  obtain ⟨τ, hτ, hτc, hn⟩ := Nat.find_spec hex
  refine ⟨τ, hτ, hτc, ?_⟩
  by_contra hdis
  obtain ⟨v, hv⟩ : (σ ∩ τ).Nonempty := by
    rwa [disjoint_iff_inter_eq_empty, ← ne_eq, ← nonempty_iff_ne_empty] at hdis
  obtain ⟨hvσ, hvτ⟩ := mem_inter.1 hv
  obtain ⟨ρ, hρ, hρc, hne, hr⟩ := hK.exists_adjacent τ hτ hτc v hvτ
  have hvρ : v ∉ ρ := fun h => hne (eq_of_subset_of_card_le (fun w hw => by
    by_cases hwv : w = v
    · exact hwv ▸ h
    · exact hr w hw hwv) (by rw [hτc, hρc])).symm
  -- the new vertex is not in `σ`
  have hsub : σ ∩ ρ ⊆ (σ ∩ τ).erase v := by
    intro w hw
    obtain ⟨hwσ, hwρ⟩ := mem_inter.1 hw
    have hwv : w ≠ v := fun h => hvρ (h ▸ hwρ)
    refine mem_erase.2 ⟨hwv, mem_inter.2 ⟨hwσ, ?_⟩⟩
    by_contra hwτ
    have h1 : insert w τ ∈ K := by
      have hpair : ∀ x ∈ τ, {w, x} ∈ K := fun x hx => by
        by_cases hxv : x = v
        · exact (K.isRelLowerSet_faces hσ).2
            (insert_subset hwσ (singleton_subset_iff.2 (hxv ▸ hvσ))) (insert_nonempty _ _)
        · exact (K.isRelLowerSet_faces hρ).2
            (insert_subset hwρ (singleton_subset_iff.2 (hr x hx hxv))) (insert_nonempty _ _)
      refine StellarMoves.mem_of_forall_pair_mem hflag (insert_nonempty _ _) fun x hx y hy => ?_
      rcases mem_insert.1 hx with rfl | hx' <;> rcases mem_insert.1 hy with rfl | hy'
      · exact (K.isRelLowerSet_faces hσ).2 (by simpa using hwσ) (insert_nonempty _ _)
      · exact hpair y hy'
      · rw [pair_comm]
        exact hpair x hx'
      · exact (K.isRelLowerSet_faces hτ).2 (insert_subset hx' (singleton_subset_iff.2 hy'))
          (insert_nonempty _ _)
    have h2 := hK.isPure.card_le h1
    rw [card_insert_of_notMem hwτ, hτc] at h2
    omega
  have h1 := card_le_card hsub
  rw [card_erase_of_mem hv] at h1
  have h2 := card_pos.2 ⟨v, hv⟩
  exact Nat.find_min hex (m := #(σ ∩ ρ)) (by omega) ⟨ρ, hρ, hρc, rfl⟩

/-- In a flag complex with adjacent facets there is a permutation of the vertices such that no
vertex spans an edge with its image. -/
theorem HasAdjacentFacets.exists_perm_of_isFlag [DecidableEq ι] (hK : HasAdjacentFacets K d)
    (hflag : K.IsFlag) (hfin : K.faces.Finite) :
    ∃ τ : Equiv.Perm (Vertex K), ∀ v, (nonedgeGraph K).Adj v (τ v) := by
  classical
  have := finite_vertex hfin
  have := Fintype.ofFinite (Vertex K)
  rw [← exists_isHalfIntegralPerfectMatching_iff_perm,
    exists_isHalfIntegralPerfectMatching_iff_card_le]
  intro X
  set Y : Finset (Vertex K) := {v | v ∉ X ∧ ∀ w, (nonedgeGraph K).Adj v w → w ∈ X} with hY
  rcases Y.eq_empty_or_nonempty with h0 | h0
  · rw [h0]
    exact Nat.zero_le _
  have hsub : ∀ {σ : Finset ι}, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, {x, y} ∈ K := fun hσ x hx y hy =>
    (K.isRelLowerSet_faces hσ).2 (insert_subset hx (singleton_subset_iff.2 hy))
      (insert_nonempty _ _)
  -- the vertices of `Y` span edges with all vertices outside `X`
  have hedge : ∀ v ∈ Y, ∀ w : Vertex K, w ∉ X → {v.1, w.1} ∈ K := fun v hv w hw => by
    by_contra h
    refine hw ((mem_filter.1 hv).2.2 w ⟨fun h' => h ?_, h⟩)
    rw [← h', pair_eq_singleton]
    exact v.2
  have hYX : ∀ v ∈ Y, v ∉ X := fun v hv => (mem_filter.1 hv).2.1
  have hYK : Y.image Subtype.val ∈ K := by
    refine StellarMoves.mem_of_forall_pair_mem hflag (h0.image _) fun x hx y hy => ?_
    obtain ⟨x, hx', rfl⟩ := mem_image.1 hx
    obtain ⟨y, hy', rfl⟩ := mem_image.1 hy
    exact hedge x hx' y (hYX y hy')
  obtain ⟨σ, hσ, hYσ, hσc⟩ := isPure_iff.1 hK.isPure _ hYK
  obtain ⟨τ, hτ, hτc, hdis⟩ := hK.exists_disjoint_facet hflag hσ hσc
  have hτv : ∀ x ∈ τ, {x} ∈ K := fun x hx => by simpa using hsub hτ x hx x hx
  -- the vertices of `Y` and those of `τ` outside `X` span a face
  set Z := {x ∈ τ | x ∉ X.image Subtype.val} with hZ
  have hZX : ∀ x (hx : x ∈ Z), (⟨x, hτv x (mem_filter.1 hx).1⟩ : Vertex K) ∉ X := fun x hx h =>
    (mem_filter.1 hx).2 (mem_image.2 ⟨_, h, rfl⟩)
  have hYZ : Y.image Subtype.val ∪ Z ∈ K := by
    refine StellarMoves.mem_of_forall_pair_mem hflag ((h0.image _).mono subset_union_left)
      fun x hx y hy => ?_
    rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
    · exact hsub hYK x hx y hy
    · obtain ⟨x, hx', rfl⟩ := mem_image.1 hx
      exact hedge x hx' _ (hZX y hy)
    · obtain ⟨y, hy', rfl⟩ := mem_image.1 hy
      rw [pair_comm]
      exact hedge y hy' _ (hZX x hx)
    · exact hsub hτ x (mem_filter.1 hx).1 y (mem_filter.1 hy).1
  have h1 := hK.isPure.card_le hYZ
  rw [card_union_of_disjoint (hdis.mono hYσ (filter_subset _ _)),
    card_image_of_injective _ Subtype.val_injective] at h1
  have h2 := card_filter_add_card_filter_not (s := τ) fun x => x ∈ X.image Subtype.val
  have h3 : #{x ∈ τ | x ∈ X.image Subtype.val} ≤ #X :=
    (card_le_card fun x hx => (mem_filter.1 hx).2).trans card_image_le
  omega

/-- **Disjoint facets in flag homology spheres.** Let `K` be a flag homology sphere over a field and
let `σ` be a facet. Then there is a facet that is disjoint from `σ`. This is Lemma 4.2 in
M. Chudnovsky, E. Nevo, *Induced equators in flag spheres*, arXiv:1908.08727. -/
theorem exists_disjoint_facet {k : Type*} [Field k] [Finite ι] [DecidableEq ι]
    (hK : IsGorensteinStar k K d) (hflag : K.IsFlag) {σ : Finset ι} (hσ : σ ∈ K)
    (hc : #σ = d + 1) : ∃ τ ∈ K, #τ = d + 1 ∧ Disjoint σ τ :=
  (hasAdjacentFacets_of_isGorensteinStar hK).exists_disjoint_facet hflag hσ hc

/-- **The nonedge graph of a flag homology sphere has a half-integral perfect matching**: there is a
function on the pairs of vertices that span no edge, with values in `{0, 1/2, 1}`, such that the sum
over the pairs that contain a given vertex is `1`. This is Theorem 1.7 in M. Chudnovsky, E. Nevo,
*Induced equators in flag spheres*, arXiv:1908.08727. -/
theorem exists_isHalfIntegralPerfectMatching_nonedgeGraph {k : Type*} [Field k] [Finite ι]
    [DecidableEq ι] [Fintype (Vertex K)] (hK : IsGorensteinStar k K d) (hflag : K.IsFlag) :
    ∃ f, IsHalfIntegralPerfectMatching (nonedgeGraph K) f :=
  exists_isHalfIntegralPerfectMatching_iff_perm.2
    ((hasAdjacentFacets_of_isGorensteinStar hK).exists_perm_of_isFlag hflag (Set.toFinite _))

/-- **Matchings and odd cycles of nonedges.** The vertices of a flag homology sphere can be
partitioned into a matching and odd cycles of the nonedge graph: there is a permutation `τ` of the
vertices that moves each vertex to one with which it spans no edge, and whose cycles have length two
or odd length. This is the second form of Theorem 1.7 in M. Chudnovsky, E. Nevo, *Induced equators
in flag spheres*, arXiv:1908.08727. -/
theorem exists_matching_and_odd_cycles {k : Type*} [Field k] [Finite ι] [DecidableEq ι]
    (hK : IsGorensteinStar k K d) (hflag : K.IsFlag) :
    ∃ τ : Equiv.Perm (Vertex K), (∀ v, (nonedgeGraph K).Adj v (τ v)) ∧
      ∀ v, Function.minimalPeriod τ v = 2 ∨ Odd (Function.minimalPeriod τ v) :=
  have ⟨_, h⟩ := (hasAdjacentFacets_of_isGorensteinStar hK).exists_perm_of_isFlag hflag
    (Set.toFinite _)
  exists_perm_minimalPeriod h

/-! ### Balanced complexes -/

/-- In a complex with adjacent facets whose vertices are colored with `d + 1` colors such that the
vertices of each face have different colors there is for each vertex another one of the same color.
This is Observation 5.1 in M. Chudnovsky, E. Nevo, arXiv:1908.08727. -/
theorem HasAdjacentFacets.exists_ne_of_coloring (hK : HasAdjacentFacets K d) {t : ι → Fin (d + 1)}
    (ht : ∀ σ ∈ K, Set.InjOn t (σ : Set ι)) (v : Vertex K) :
    ∃ u : Vertex K, u ≠ v ∧ t u.1 = t v.1 := by
  classical
  obtain ⟨σ, hσ, hvσ, hσc⟩ := isPure_iff.1 hK.isPure _ v.2
  rw [singleton_subset_iff] at hvσ
  obtain ⟨τ, hτ, hτc, hne, hr⟩ := hK.exists_adjacent σ hσ hσc v.1 hvσ
  have h1 : τ.image t = univ := (card_eq_iff_eq_univ _).1 (by
    rw [card_image_of_injOn (ht τ hτ), hτc, Fintype.card_fin])
  obtain ⟨w, hw, hwt⟩ := mem_image.1 (h1 ▸ mem_univ (t v.1))
  have hwK : {w} ∈ K := (K.isRelLowerSet_faces hτ).2 (singleton_subset_iff.2 hw)
    (singleton_nonempty w)
  refine ⟨⟨w, hwK⟩, fun h => hne ?_, hwt⟩
  have hwv : w = v.1 := congrArg Subtype.val h
  refine (eq_of_subset_of_card_le (fun x hx => ?_) (by rw [hσc, hτc])).symm
  by_cases hxv : x = v.1
  · rw [hxv, ← hwv]
    exact hw
  · exact hr x hx hxv

/-- In a complex with adjacent facets whose vertices are colored with `d + 1` colors such that the
vertices of each face have different colors there is a permutation of the vertices such that no
vertex spans an edge with its image. -/
theorem HasAdjacentFacets.exists_perm_of_coloring [DecidableEq ι] (hK : HasAdjacentFacets K d)
    (hfin : K.faces.Finite) {t : ι → Fin (d + 1)} (ht : ∀ σ ∈ K, Set.InjOn t (σ : Set ι)) :
    ∃ τ : Equiv.Perm (Vertex K), ∀ v, (nonedgeGraph K).Adj v (τ v) := by
  classical
  have := finite_vertex hfin
  have := Fintype.ofFinite (Vertex K)
  rw [← exists_isHalfIntegralPerfectMatching_iff_perm,
    exists_isHalfIntegralPerfectMatching_iff_card_le]
  intro X
  have hadj : ∀ u v : Vertex K, u ≠ v → t u.1 = t v.1 → (nonedgeGraph K).Adj v u :=
    fun u v hne htuv => ⟨hne.symm, fun h => hne (Subtype.ext
      (ht _ h (by simp) (by simp) htuv))⟩
  choose f hf1 hf2 using hK.exists_ne_of_coloring ht
  refine card_le_card_of_injOn f (fun v hv => ?_) fun v hv w hw h => ?_
  · exact (mem_filter.1 hv).2.2 _ (hadj _ _ (hf1 v) (hf2 v))
  · by_contra hne
    have h1 : t v.1 = t w.1 := by rw [← hf2 v, ← hf2 w, h]
    exact (mem_filter.1 hw).2.1 ((mem_filter.1 hv).2.2 _ (hadj _ _ (Ne.symm hne) h1.symm))

end TopComb.LinkInequalities
