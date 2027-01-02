module

public import TopComb.Polytopes.LineShellingExistence
public import TopComb.Polytopes.PartialShellings
public import TopComb.Polytopes.SimpleForms
public import TopComb.Shelling.HamiltonCycles

/-!
# Hamilton cycles in face lattices of polytopes

Theorems 1, 5 and 7 and Corollaries 2 and 6 of arXiv:2609.19938. The face lattice of `P` is
`TopComb.Polytopes.FaceLattice P`, the set of all faces with the empty face `⊥` and the polytope
`P` as `⊤`; its cover graph is `SimpleGraph.hasse (FaceLattice P)`. A cycle through a vertex `x`
is a closed walk `p` at `x`; the two neighbors of `x` on the cycle are the second vertex `p.snd`
and the last but one vertex `p.penultimate`.

* `HamiltonFaceLattices.theorem_1`, `HamiltonFaceLattices.theorem_1_path`: simplicial polytopes.
* `HamiltonFaceLattices.corollary_2`: simple polytopes.
* `HamiltonFaceLattices.theorem_5`: perfect matchings from a shelling of the boundary.
* `HamiltonFaceLattices.corollary_6`, `HamiltonFaceLattices.corollary_6_prescribed`: polytopes with
  at most one facet that is not a simplex.
* `HamiltonFaceLattices.theorem_7`: reversible shellings with given first and last facets.
-/

@[expose] public section

open Set SimpleGraph Convex TopComb TopComb.Polytope TopComb.Polytopes TopComb.CellShelling

namespace HamiltonFaceLattices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **Theorem 7** (Bruggesser and Mani). Let `F` and `G` be two different facets of a polytope `P`.
There is a list of the facets of `P` with the first element `F` and the last element `G` that is a
shelling of the boundary of `P` in the given and in the reversed order. The paper assumes that the
dimension of `P` is at least two; this is not needed. -/
theorem theorem_7 (hP : IsPolytope P) {F G : FaceLattice P}
    (hF : IsFacet P F.1) (hG : IsFacet P G.1) (hFG : F ≠ G) :
    ∃ l : List (FaceLattice P), l.head? = some F ∧ l.getLast? = some G ∧
      IsShelling (Iio ⊤) l ∧ IsShelling (Iio ⊤) l.reverse := by
  obtain ⟨m, hm⟩ := exists_isShelling_first_last hP (hF.isCoatom hP).covBy_top
    (hG.isCoatom hP).covBy_top hFG
  exact ⟨_, rfl, List.getLast?_concat .., hm, (isShelling_boundary_reverse_iff hP).2 hm⟩

/-- The faces of a facet that is a simplex form a boolean lattice. -/
theorem isBooleanPoset_Iic (hP : IsPolytope P) {F : FaceLattice P} (hF : IsSimplex F.1) :
    IsBooleanPoset (Iic F) :=
  (isBooleanPoset_congr (iicFaceOrderIso hP F)).2
    ((isSimplex_iff_isBooleanPoset (hP.of_isFace F.2)).1 hF)

open scoped Classical in
/-- A Hamilton cycle in which the neighbors of `P` are `F` and `G`, if all coatoms of the face
lattice except possibly `G` are simplices. -/
theorem exists_isHamiltonianCycle_of_covBy (hP : IsPolytope P) {F G : FaceLattice P} (hF : F ⋖ ⊤)
    (hG : G ⋖ ⊤) (hFG : F ≠ G) (hs : ∀ H : FaceLattice P, H ⋖ ⊤ → H ≠ G → IsSimplex H.1) :
    ∃ p : (hasse (FaceLattice P)).Walk ⊤ ⊤, p.IsHamiltonianCycle ∧ p.snd = F ∧
      p.penultimate = G := by
  have := Fact.mk hP
  obtain ⟨m, hm⟩ := exists_isShelling_first_last hP hF hG hFG
  refine hm.exists_isHamiltonianCycle (isEulerianRank_faceRank hP) fun H hH => ?_
  refine isBooleanPoset_Iic hP (hs H (hm.mem_iff_covBy.1 (List.mem_append_left _ hH)) ?_)
  rintro rfl
  exact (List.nodup_append.1 hm.nodup).2.2 H hH H (List.mem_singleton_self H) rfl

open scoped Classical in
/-- **Theorem 1** (simplicial polytopes). Let `F` and `G` be two different facets of a simplicial
polytope `P`. The cover graph of the face lattice of `P` has a Hamilton cycle in which the two
neighbors of `P` are `F` and `G`. -/
theorem theorem_1 (hP : IsPolytope P) (hs : IsSimplicial P) {F G : FaceLattice P}
    (hF : IsFacet P F.1) (hG : IsFacet P G.1) (hFG : F ≠ G) :
    ∃ p : (hasse (FaceLattice P)).Walk ⊤ ⊤, p.IsHamiltonianCycle ∧ p.snd = F ∧
      p.penultimate = G :=
  exists_isHamiltonianCycle_of_covBy hP (hF.isCoatom hP).covBy_top (hG.isCoatom hP).covBy_top hFG
    fun H hH _ => (isSimplicial_iff_isSimplex hP).1 hs H.1 H.2 fun h => hH.ne (Subtype.ext h)

/-- **The Hamilton path after Theorem 1.** Let `F` and `G` be two different facets of a simplicial
polytope `P`. The cover graph of the face lattice of `P` has a path from `F` to `G` that visits
exactly the proper faces of `P`, including the empty face. -/
theorem theorem_1_path (hP : IsPolytope P) (hs : IsSimplicial P) {F G : FaceLattice P}
    (hF : IsFacet P F.1) (hG : IsFacet P G.1) (hFG : F ≠ G) :
    ∃ q : (hasse (FaceLattice P)).Walk F G, q.IsPath ∧ ∀ H, H ∈ q.support ↔ H ≠ ⊤ := by
  classical
  obtain ⟨p, hp, rfl, rfl⟩ := theorem_1 hP hs hF hG hFG
  exact Hamiltonicity.exists_isPath_of_isHamiltonianCycle hp

open scoped Classical in
/-- **Corollary 2** (simple polytopes). Let `u` and `v` be two different vertices of a simple
polytope `P`. The cover graph of the face lattice of `P` has a Hamilton cycle in which the two
neighbors of the empty face are `{u}` and `{v}`. -/
theorem corollary_2 (hP : IsPolytope P) (hs : IsSimple P) {u v : E} (hu : u ∈ P.extremePoints ℝ)
    (hv : v ∈ P.extremePoints ℝ) (huv : u ≠ v) :
    ∃ p : (hasse (FaceLattice P)).Walk ⊥ ⊥, p.IsHamiltonianCycle ∧ p.snd.1 = {u} ∧
      p.penultimate.1 = {v} := by
  obtain ⟨Q, hQ, -, -, ⟨φ⟩⟩ := exists_dual hP ⟨u, hu.1⟩
  have hQs : IsSimplicial Q := (IsCombinatoriallyPolar.isSimple_iff hP hQ ⟨φ⟩).1 hs
  have hco : ∀ {w} (hw : w ∈ P.extremePoints ℝ), OrderDual.ofDual (φ (vertexFace hP hw)) ⋖ ⊤ :=
    fun {w} hw => by
      have h1 : IsAtom (vertexFace hP hw) := (isAtom_iff hP).2 ⟨w, hw, rfl⟩
      have h2 := (apply_covBy_apply_iff φ).2 h1.bot_covBy
      rw [φ.map_bot] at h2
      exact toDual_covBy_toDual_iff.1 h2
  obtain ⟨p, hp, hp1, hp2⟩ := exists_isHamiltonianCycle_of_covBy hQ (hco hu) (hco hv)
    (fun h => huv (by
      have h1 := congrArg Subtype.val (φ.injective (OrderDual.ofDual.injective h))
      simpa using h1))
    fun H hH _ => (isSimplicial_iff_isSimplex hQ).1 hQs H.1 H.2 fun h => hH.ne (Subtype.ext h)
  let e : hasse (FaceLattice Q) ≃g hasse (FaceLattice P) :=
    { toEquiv := OrderDual.toDual.trans φ.symm.toEquiv
      map_rel_iff' := fun {a b} => by
        change (φ.symm (OrderDual.toDual a) ⋖ φ.symm (OrderDual.toDual b) ∨
          φ.symm (OrderDual.toDual b) ⋖ φ.symm (OrderDual.toDual a)) ↔ a ⋖ b ∨ b ⋖ a
        rw [apply_covBy_apply_iff φ.symm, apply_covBy_apply_iff φ.symm,
          toDual_covBy_toDual_iff, toDual_covBy_toDual_iff, or_comm] }
  have he : ∀ w (hw : w ∈ P.extremePoints ℝ),
      (e (OrderDual.ofDual (φ (vertexFace hP hw)))).1 = {w} := fun w hw => by
    change (φ.symm (φ (vertexFace hP hw))).1 = {w}
    rw [OrderIso.symm_apply_apply, coe_vertexFace]
  have hbot : e ⊤ = ⊥ := φ.symm.map_bot
  rw [← hbot]
  refine ⟨p.map e.toHom, hp.map e.bijective, ?_, ?_⟩
  · rw [Walk.snd, Walk.getVert_map]
    exact (congrArg (fun x => (e x).1) hp1).trans (he u hu)
  · rw [Walk.penultimate, Walk.length_map, Walk.getVert_map]
    exact (congrArg (fun x => (e x).1) hp2).trans (he v hv)

/-- A polytope of dimension at least one has a facet that is different from a given one. -/
theorem exists_facet_ne (hP : IsPolytope P) {F : FaceLattice P} (hF : IsFacet P F.1) :
    ∃ G : FaceLattice P, G ⋖ ⊤ ∧ G ≠ F := by
  have := Fact.mk hP
  have hbot : (⊥ : FaceLattice P) < F := bot_lt_iff_ne_bot.2 fun h =>
    hF.2.1.ne_empty (congrArg Subtype.val h)
  obtain ⟨z, -, hz⟩ := exists_le_covBy_of_finite hbot
  obtain ⟨G, hG, -, hne⟩ :=
    (isEulerianRank_faceRank hP).exists_covBy_ne hz (hF.isCoatom hP).covBy_top
  exact ⟨G, hG, hne⟩

/-- **Theorem 5** (Chari). Let `l` be a shelling of the boundary of a polytope `P` of positive
dimension. For `1 ≤ k < N`, where `N` is the number of facets, let `K` be the set of the faces that
are contained in one of the first `k` facets, including the empty face. Then the subgraphs of the
cover graph of the face lattice that are induced by `K` and by its complement have perfect
matchings. The cover graph has a perfect matching, too. -/
theorem theorem_5 (hP : IsPolytope P) (hd : 1 ≤ affineDim P) {l : List (FaceLattice P)}
    (hl : IsShelling (Iio ⊤) l) :
    (∀ k, 1 ≤ k → k < l.length →
      (∃ M : ((hasse (FaceLattice P)).induce {H | ∃ F ∈ l.take k, H ≤ F}).Subgraph,
        M.IsPerfectMatching) ∧
      ∃ M : ((hasse (FaceLattice P)).induce {H | ∃ F ∈ l.take k, H ≤ F}ᶜ).Subgraph,
        M.IsPerfectMatching) ∧
    ∃ M : (hasse (FaceLattice P)).Subgraph, M.IsPerfectMatching := by
  have := Fact.mk hP
  have hρ := isEulerianRank_faceRank hP
  refine ⟨fun k _ hk => ?_, ?_⟩
  · have hv : l.drop k ≠ [] := by simpa using hk
    rw [← List.take_append_drop k l] at hl
    refine ⟨isMatched_iff.1 (hl.isMatched_initial hρ hv), isMatched_iff.1 ?_⟩
    have h := hl.isMatched_final hρ hv
    rwa [Iic_top, ← compl_eq_univ_sdiff] at h
  · have hne : l ≠ [] := by
      rintro rfl
      have hbot : (⊥ : FaceLattice P) < ⊤ := bot_lt_iff_ne_bot.2 fun h => by
        have h1 : P = ∅ := congrArg Subtype.val h
        subst h1
        simp [affineDim] at hd
      obtain ⟨F, -, hF⟩ := exists_le_covBy_of_finite hbot
      simpa using hl.mem_iff_covBy.2 hF
    have h := IsShelling.isMatched_final (u := []) hρ hl hne
    exact (by simpa using h : IsMatched _ univ).exists_isPerfectMatching

open scoped Classical in
/-- **Corollary 6 with prescribed neighbors.** Let `F` be a facet of the polytope `P` such that all
other facets are simplices, and let `G` be another facet. The cover graph of the face lattice of `P`
has a Hamilton cycle in which the two neighbors of `P` are `G` and `F`. -/
theorem corollary_6_prescribed (hP : IsPolytope P) {F G : FaceLattice P} (hF : IsFacet P F.1)
    (hs : ∀ H, IsFacet P H → H ≠ F.1 → IsSimplex H) (hG : IsFacet P G.1) (hGF : G ≠ F) :
    ∃ p : (hasse (FaceLattice P)).Walk ⊤ ⊤, p.IsHamiltonianCycle ∧ p.snd = G ∧
      p.penultimate = F :=
  exists_isHamiltonianCycle_of_covBy hP (hG.isCoatom hP).covBy_top (hF.isCoatom hP).covBy_top hGF
    fun H hH hne => hs H.1 ((isCoatom_iff_isFacet hP (by have := hF.2.2.2; omega)).1
      (covBy_top_iff.1 hH)) fun h => hne (Subtype.ext h)

open scoped Classical in
/-- **Corollary 6.** Let `F` be a facet of the polytope `P` such that all other facets are
simplices. The cover graph of the face lattice of `P` has a Hamilton cycle. It can be chosen such
that `F` is a neighbor of `P`. -/
theorem corollary_6 (hP : IsPolytope P) {F : FaceLattice P} (hF : IsFacet P F.1)
    (hs : ∀ H, IsFacet P H → H ≠ F.1 → IsSimplex H) :
    ∃ p : (hasse (FaceLattice P)).Walk ⊤ ⊤, p.IsHamiltonianCycle ∧ p.penultimate = F := by
  obtain ⟨G, hG, hne⟩ := exists_facet_ne hP hF
  obtain ⟨p, hp, -, h⟩ := corollary_6_prescribed hP hF hs
    ((isCoatom_iff_isFacet hP (by have := hF.2.2.2; omega)).1 (covBy_top_iff.1 hG)) hne
  exact ⟨p, hp, h⟩

end HamiltonFaceLattices
