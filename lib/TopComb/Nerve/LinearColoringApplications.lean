module

public import TopComb.Nerve.LinearColorings
public import TopComb.Nerve.NeighborhoodComplex
public import TopComb.Morse.CollapseRealization
public import TopComb.Persistence.CorrespondenceInterleaving
public import TopComb.SimplicialTopology.ReducedHomology
public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability

/-!
# Linear colorings: homology, closure operators and neighborhood complexes

Y. Civan, E. Yalçın, *Linear colorings of simplicial complexes and collapsing*, arXiv:math/0604628.

* `TopComb.LinearColoring.subsingleton_reducedHomology`: a complex with a linear coloring with `k`
  colors has no homology in degrees `≥ k`.
* `TopComb.LinearColoring.sevenTriangles`: a nonevasive complex without dominated vertices, which
  therefore does not LC-reduce to a point.
* `TopComb.LinearColoring.lcReducesTo_orderComplex_range`: for a closure operator `φ` on a finite
  poset `P`, the order complex of `P` LC-reduces to that of `φ(P)`.
* `TopComb.LinearColoring.IsLinearColoring.ne_of_adj`,
  `TopComb.LinearColoring.chromaticNumber_le_linearChromaticNumber`: a linear coloring of the
  neighborhood complex of a graph is a coloring of the graph.
-/

@[expose] public section

open scoped Classical
open scoped ContinuousMap
open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike
  TopComb.FacetNerve TopComb.Nerve

namespace TopComb.LinearColoring

/-! ### Homology -/

/-- Complexes with homotopy equivalent polyhedra have isomorphic reduced homology. -/
theorem nonempty_reducedHomology_equiv_of_poly {α : Type} [LinearOrder α]
    {K L : PreAbstractSimplicialComplex α} (e : Poly K ≃ₕ Poly L) (j : ℕ) :
    Nonempty (SimplicialTopology.ReducedHomology ℤ K j ≃ₗ[ℤ]
      SimplicialTopology.ReducedHomology ℤ L j) := by
  have hmap (M : PreAbstractSimplicialComplex α) :
      (Persistence.onVertices M).toPreAbstractSimplicialComplex.map Subtype.val = M := by
    refine SetLike.ext fun s => mem_map_iff.trans ⟨fun ⟨t, ht, h⟩ => ?_, fun hs => ?_⟩
    · rw [← h]
      convert Persistence.mem_onVertices.1 ht
    · have h : (s.subtype (· ∈ Persistence.vertexSet M)).image Subtype.val = s := by
        ext v
        simpa using fun hv => show v ∈ Persistence.vertexSet M from mem_vertices_of_mem hs hv
      refine ⟨_, Persistence.mem_onVertices.2 ?_, h⟩
      convert hs
      convert h
  let h (M : PreAbstractSimplicialComplex α) :
      (Persistence.onVertices M).Realization ≃ₜ Poly M :=
    (realizationHomeomorph _).trans ((relabelHomeomorph _ (Function.Embedding.subtype _)).trans
      (congrHomeomorph (hmap M)))
  obtain ⟨f⟩ := SimplicialTopology.nonempty_reducedHomology_equiv_of_homotopyEquiv ℤ
    (((h K).toHomotopyEquiv.trans e).trans (h L).symm.toHomotopyEquiv) j
  obtain ⟨g⟩ := SimplicialTopology.nonempty_reducedHomology_map_equiv (R := ℤ)
    Subtype.val_injective (Persistence.onVertices K).toPreAbstractSimplicialComplex j
  obtain ⟨g'⟩ := SimplicialTopology.nonempty_reducedHomology_map_equiv (R := ℤ)
    Subtype.val_injective (Persistence.onVertices L).toPreAbstractSimplicialComplex j
  rw [hmap] at g g'
  exact ⟨(g.symm.trans f).trans g'⟩

/-- Corollary 4.3 of arXiv:math/0604628: if a finite complex has a linear coloring with `k` colors,
each of which is the color of a vertex, then its integral homology vanishes in degrees `≥ k`. The
group `ReducedHomology ℤ K (i + 1)` is the reduced homology in degree `i`. -/
theorem subsingleton_reducedHomology {α : Type} [LinearOrder α] {K : PreAbstractSimplicialComplex α}
    (hK : K.IsFinite) {k : ℕ} {κ : α → Fin k} (h : IsLinearColoring K κ)
    (hκ : ∀ i, ∃ v ∈ K.vertices, κ v = i) {i : ℕ} (hi : k ≤ i) :
    Subsingleton (SimplicialTopology.ReducedHomology ℤ K (i + 1)) := by
  obtain ⟨L, hL⟩ := h.exists_isRepresentative hK hκ
  have hr : LCReducesTo K L := .single ⟨k, κ, h, hL⟩
  obtain ⟨e, -⟩ := exists_homotopyEquiv_polyInclusion_of_collapsesTo (hr.collapsesTo hK)
  obtain ⟨f⟩ := nonempty_reducedHomology_equiv_of_poly e (i + 1)
  have := SimplicialTopology.subsingleton_reducedHomology_of_card_lt (R := ℤ) (K := L) i.succ_pos
    fun s hs => by
      have hle : s.card ≤ L.vertices.ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun v hv => mem_vertices_of_mem hs hv)
          (hK.subset (vertices_mono hL.le))
      rw [hL.ncard_vertices] at hle
      omega
  exact f.symm.toEquiv.subsingleton

/-! ### A nonevasive complex that is not LC-reducible -/

/-- The seven triangles `abc`, `abe`, `ade`, `bef`, `def`, `bcf`, `cdf` with `a = 0, …, f = 5`. -/
def sevenTriangles : PreAbstractSimplicialComplex (Fin 6) :=
  ofFacets ![{0, 1, 2}, {0, 1, 4}, {0, 3, 4}, {1, 4, 5}, {3, 4, 5}, {1, 2, 5}, {2, 3, 5}]

theorem mem_sevenTriangles {s : Finset (Fin 6)} : s ∈ sevenTriangles ↔ s.Nonempty ∧ ∃ i, s ⊆
    ![{0, 1, 2}, {0, 1, 4}, {0, 3, 4}, {1, 4, 5}, {3, 4, 5}, {1, 2, 5}, {2, 3, 5}] i :=
  mem_ofFacets_iff

/-- Example 6.3 of arXiv:math/0604628, first part: the complex of the seven triangles is
nonevasive. Without the vertex `0` it is a cone with apex `5`, and the link of `0` is a path. -/
theorem isNonevasive_sevenTriangles : IsNonevasive sevenTriangles := by
  refine .of_deletion_link (v := 0) (.of_isCone (c := 5) ⟨?_, ?_⟩ (Set.toFinite _))
    (.of_deletion_link (v := 2) (.of_isCone (c := 4) ⟨?_, ?_⟩ (Set.toFinite _))
      (.of_isCone (c := 1) ⟨?_, ?_⟩ (Set.toFinite _)))
  all_goals
    simp only [mem_deletion, mem_link_nonempty, mem_sevenTriangles]
    decide +kernel

/-- No vertex of the complex of the seven triangles is dominated. -/
theorem isIrreducible_sevenTriangles : IsIrreducible sevenTriangles := by
  rintro _ ⟨v, w, -, hwv, hd, -⟩
  have key : ∀ v w : Fin 6, w ≠ v → ∃ s : Finset (Fin 6), v ∈ s ∧
      (s.Nonempty ∧ ∃ i, s ⊆ ![{0, 1, 2}, {0, 1, 4}, {0, 3, 4}, {1, 4, 5}, {3, 4, 5}, {1, 2, 5},
        {2, 3, 5}] i) ∧ ¬ ∃ i, insert w s ⊆ ![{0, 1, 2}, {0, 1, 4}, {0, 3, 4}, {1, 4, 5},
          {3, 4, 5}, {1, 2, 5}, {2, 3, 5}] i := by decide +kernel
  obtain ⟨s, hv, hs, hn⟩ := key v w hwv
  refine hn ?_
  convert (mem_sevenTriangles.1 (hd s (mem_sevenTriangles.2 hs) hv)).2

/-- Proposition 5.5 of arXiv:math/0604628, one direction: a complex without dominated vertices has
only the linear colorings with different colors for all vertices. -/
theorem IsLinearColoring.injOn {α C : Type*} {K : PreAbstractSimplicialComplex α} {κ : α → C}
    (hK : K.IsFinite) (hi : IsIrreducible K) (h : IsLinearColoring K κ) :
    Set.InjOn κ K.vertices := by
  have key {u v : α} (hu : u ∈ K.vertices) (h : facetsAt K u ⊆ facetsAt K v) : u = v := by
    by_contra hne
    exact hi _ ⟨u, v, hu, Ne.symm hne, (dominates_iff_forall_facet hK).2
      fun F hF huF => (h ⟨hF, huF⟩).2, rfl⟩
  intro u hu v hv e
  exact (isLinearColoring_iff_subset_or.1 h u v e).elim (key hu) fun h => (key hv h).symm

/-- **A nonevasive complex that is not LC-reducible to a point**: Example 6.3 of
arXiv:math/0604628. -/
theorem not_lcReducesTo_point_sevenTriangles (v : Fin 6) :
    ¬ LCReducesTo sevenTriangles (point v) := by
  intro h
  rw [lcReducesTo_iff_strongCollapse (Set.toFinite _)] at h
  rcases h.cases_head with h | ⟨L, hL, -⟩
  · have key : ∀ v : Fin 6, ∃ w, w ≠ v := by decide
    obtain ⟨w, hw⟩ := key v
    have h' : ({w} : Finset (Fin 6)) ∈ sevenTriangles :=
      mem_sevenTriangles.2 (by clear hw; revert w; decide +kernel)
    rw [h, singleton_mem_point] at h'
    exact hw h'
  · exact isIrreducible_sevenTriangles L hL

/-! ### Closure operators -/

section Poset

variable {P : Type*} [PartialOrder P]

/-- If every element of `S` that is comparable to `x` is comparable to `a ∈ S`, the vertex `x` of
the order complex of `S` is dominated by `a`: Proposition 7.4 of arXiv:math/0604628. -/
theorem deletes_orderComplex {S : Set P} {x a : P} (hx : x ∈ S) (ha : a ∈ S) (hax : a ≠ x)
    (h : ∀ y ∈ S, y ≤ x ∨ x ≤ y → y ≤ a ∨ a ≤ y) :
    Deletes (fullSub (orderComplex P).toPreAbstractSimplicialComplex S)
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex (S \ {x})) := by
  refine ⟨x, a, mem_fullSub_orderComplex.2 (by simp [hx]), hax, fun s hs hxs => ?_,
    (deletion_fullSub _ _ _).symm⟩
  obtain ⟨-, hc, hS⟩ := mem_fullSub_orderComplex.1 hs
  have hs' (y : P) (hy : y ∈ s) : y ≤ a ∨ a ≤ y := h y (hS y hy) (hc y hy x hxs)
  refine mem_fullSub_orderComplex.2 ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
  · simp only [Finset.forall_mem_insert]
    exact ⟨⟨.inl le_rfl, fun y hy => (hs' y hy).symm⟩, fun y hy => ⟨hs' y hy, hc y hy⟩⟩
  · exact Finset.forall_mem_insert _ _ _ |>.2 ⟨ha, hS⟩

variable [Finite P]

/-- **Closure operators and LC-reductions**: Theorem 7.7 of arXiv:math/0604628. Let `φ` be an
order-preserving map of a finite poset `P` with `φ ∘ φ = φ` such that `φ x` is comparable to `x` for
all `x`. Then the order complex of `P` LC-reduces to the order complex of `φ(P)`. -/
theorem lcReducesTo_orderComplex_range (φ : P →o P) (hφ : ∀ x, x ≤ φ x ∨ φ x ≤ x)
    (hφ' : ∀ x, φ (φ x) = φ x) :
    LCReducesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.range φ)) := by
  have hfix (z : P) (hz : z ∈ Set.range φ) : φ z = z := by
    obtain ⟨y, rfl⟩ := hz
    exact hφ' y
  have hmem {z : P} (hz : z ∉ Set.range φ) : φ z ≠ z := fun e => hz ⟨z, e⟩
  have key (S : Set P) (hS : Set.range φ ⊆ S) :
      StrongCollapse (fullSub (orderComplex P).toPreAbstractSimplicialComplex S)
        (fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.range φ)) := by
    induction hn : (S \ Set.range φ).ncard using Nat.strong_induction_on generalizing S with
    | _ n ih =>
      by_cases hne : (S \ Set.range φ).Nonempty
      · obtain ⟨x, hx, hdom⟩ : ∃ x ∈ S \ Set.range φ,
            ∀ y ∈ S, y ≤ x ∨ x ≤ y → y ≤ φ x ∨ φ x ≤ y := by
          by_cases hup : {x ∈ S \ Set.range φ | x ≤ φ x}.Nonempty
          · obtain ⟨x, hx⟩ := (Set.toFinite {x ∈ S \ Set.range φ | x ≤ φ x}).exists_maximal hup
            refine ⟨x, hx.1.1, fun y hy hxy => hxy.elim (fun h => .inl (h.trans hx.1.2))
              fun h => ?_⟩
            by_cases hy' : y ∈ Set.range φ
            · exact .inr ((φ.monotone h).trans (hfix y hy').le)
            · exact (hφ y).elim (fun h' => .inl ((hx.2 ⟨⟨hy, hy'⟩, h'⟩ h).trans hx.1.2))
                fun h' => .inr ((φ.monotone h).trans h')
          · obtain ⟨x, hx⟩ := (Set.toFinite (S \ Set.range φ)).exists_minimal hne
            have hx' : φ x ≤ x := (hφ x).resolve_left fun h => hup ⟨x, hx.1, h⟩
            refine ⟨x, hx.1, fun y hy hxy => hxy.symm.elim (fun h => .inr (hx'.trans h))
              fun h => ?_⟩
            by_cases hy' : y ∈ Set.range φ
            · exact .inl ((hfix y hy').ge.trans (φ.monotone h))
            · exact .inr (hx'.trans (hx.2 ⟨hy, hy'⟩ h))
        rw [← hn] at ih
        refine .head (deletes_orderComplex hx.1 (hS ⟨x, rfl⟩) (hmem hx.2) hdom) (ih _ ?_ _
          (fun y hy => ⟨hS hy, fun e => hx.2 (e ▸ hy)⟩) rfl)
        exact Set.ncard_lt_ncard ⟨Set.sdiff_subset_sdiff_left Set.sdiff_subset,
          fun h => (h hx).1.2 rfl⟩ (Set.toFinite _)
      · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
        rw [hne.antisymm hS]
  have h := key Set.univ (Set.subset_univ _)
  rw [fullSub_univ] at h
  exact (lcReducesTo_iff_strongCollapse (Set.toFinite _)).2 h

/-- For a closure operator `φ` on a finite poset `P`, in the sense of
`lcReducesTo_orderComplex_range`, the order complex of `P` collapses to that of `φ(P)`. -/
theorem collapsesTo_orderComplex_range (φ : P →o P) (hφ : ∀ x, x ≤ φ x ∨ φ x ≤ x)
    (hφ' : ∀ x, φ (φ x) = φ x) :
    CollapsesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.range φ)) :=
  (lcReducesTo_orderComplex_range φ hφ hφ').collapsesTo (Set.toFinite _)

end Poset

/-! ### Neighborhood complexes -/

/-- The **linear chromatic number** of a complex `K` with vertices in a finite set `α`: the least
`k` such that `K` has a linear coloring `κ : α → [k]` that is surjective. -/
noncomputable def linearChromaticNumber {α : Type*} (K : PreAbstractSimplicialComplex α) : ℕ :=
  sInf {k | ∃ κ : α → Fin k, Function.Surjective κ ∧ IsLinearColoring K κ}

/-- The least number in the definition of the linear chromatic number is attained. -/
theorem exists_isLinearColoring_linearChromaticNumber {α : Type*} [Finite α]
    (K : PreAbstractSimplicialComplex α) : ∃ κ : α → Fin (linearChromaticNumber K),
      Function.Surjective κ ∧ IsLinearColoring K κ :=
  Nat.sInf_mem (s := {k | ∃ κ : α → Fin k, Function.Surjective κ ∧ IsLinearColoring K κ})
    ⟨_, Finite.equivFin α, (Finite.equivFin α).surjective,
      isLinearColoring_of_injective (Finite.equivFin α).injective⟩

variable {V C : Type*} [Finite V] {G : SimpleGraph V}

/-- **A linear coloring of the neighborhood complex `N(G)` is a coloring of `G`**: Proposition 8.1
of arXiv:math/0604628. The graph may have isolated vertices, which are not vertices of `N(G)`. -/
theorem IsLinearColoring.ne_of_adj {κ : V → C} (h : IsLinearColoring (neighborhoodPre G) κ)
    {x y : V} (hxy : G.Adj x y) : κ x ≠ κ y := by
  have key {x y : V} (hxy : G.Adj x y) :
      ¬ facetsAt (neighborhoodPre G) x ⊆ facetsAt (neighborhoodPre G) y := by
    intro hs
    let N := (Set.toFinite {a | G.Adj a y}).toFinset
    have hN (a : V) : a ∈ N ↔ G.Adj a y := by simp [N]
    obtain ⟨F, hNF, hF⟩ := (isFinite_iff_faces_finite.1 (Set.toFinite _)).exists_le_maximal
      (show N ∈ neighborhoodPre G from ⟨⟨x, (hN x).2 hxy⟩, y, fun a ha => (hN a).1 ha⟩)
    obtain ⟨-, z, hz⟩ := hF.1
    have hyF : y ∈ F := (hs ⟨hF, hNF ((hN x).2 hxy)⟩).2
    exact G.loopless.irrefl z (hz z (hNF ((hN z).2 (hz y hyF).symm)))
  intro e
  exact (isLinearColoring_iff_subset_or.1 h x y e).elim (key hxy) (key hxy.symm)

/-- The chromatic number of a finite graph is at most the linear chromatic number of its
neighborhood complex: Corollary 8.2 of arXiv:math/0604628. -/
theorem chromaticNumber_le_linearChromaticNumber (G : SimpleGraph V) :
    G.chromaticNumber ≤ linearChromaticNumber (neighborhoodPre G) := by
  obtain ⟨κ, -, h⟩ := exists_isLinearColoring_linearChromaticNumber (neighborhoodPre G)
  exact SimpleGraph.Colorable.chromaticNumber_le ⟨SimpleGraph.Coloring.mk κ h.ne_of_adj⟩

omit [Finite V] in
/-- Proposition 8.4 of arXiv:math/0604628: if the neighborhoods of any two vertices of the same
color are comparable by inclusion, the coloring is linear for the neighborhood complex. -/
theorem isLinearColoring_neighborhoodPre {κ : V → C}
    (h : ∀ u v, κ u = κ v → G.neighborSet u ⊆ G.neighborSet v ∨
      G.neighborSet v ⊆ G.neighborSet u) : IsLinearColoring (neighborhoodPre G) κ := by
  have key {u v : V} (h : G.neighborSet u ⊆ G.neighborSet v) :
      facetsAt (neighborhoodPre G) u ⊆ facetsAt (neighborhoodPre G) v := by
    rintro F ⟨hF, hu⟩
    obtain ⟨-, y, hy⟩ := hF.1
    refine ⟨hF, hF.2 ⟨Finset.insert_nonempty v F, y, fun a ha => ?_⟩ (Finset.subset_insert _ _)
      (Finset.mem_insert_self _ _)⟩
    exact (Finset.mem_insert.1 ha).elim (fun e => e ▸ h (hy u hu)) (hy a)
  exact isLinearColoring_iff_subset_or.2 fun u v e => (h u v e).imp key key

end TopComb.LinearColoring
