module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TopComb.BannerComplexes.Chains

/-!
# Paths of facets that do not revisit vertices

Let `S` be a family of finite sets, such as the faces of a simplicial complex. Two members of `S`
with `m` elements are adjacent if they have exactly `m - 1` common elements. A path of such sets is
*non-revisiting* if for each vertex `v` the sets on the path that contain `v` are consecutive.

* `TopComb.FacetPaths.facetPathGraph S m`: the graph on the members of `S` with `m` elements.
* `TopComb.FacetPaths.IsNonRevisiting`: the non-revisiting walks in this graph.
* `TopComb.FacetPaths.IsNonRevisiting.append`: a criterion for the concatenation of two walks.
* `TopComb.FacetPaths.IsNonRevisiting.length_add_le`: **a non-revisiting path has length at most
  `n - m`, where `n` is the number of vertices**.

## References

* K. A. Adiprasito, B. Benedetti, *The Hirsch conjecture holds for normal flag complexes*,
  arXiv:1303.3598.
* V. Klee, P. Kleinschmidt, *The d-step conjecture and its relatives*, Math. Oper. Res. 12 (1987),
  718–755.
-/

@[expose] public section

open Finset TopComb.BannerComplexes

namespace TopComb.FacetPaths

variable {ι : Type*} [DecidableEq ι] {S : Set (Finset ι)} {m : ℕ}

/-- The graph on the members of `S` with `m` elements, in which two of them are adjacent if they
have `m - 1` common elements. The other finite sets are isolated vertices of this graph. -/
def facetPathGraph (S : Set (Finset ι)) (m : ℕ) : SimpleGraph (Finset ι) where
  Adj A B := (A ∈ S ∧ A.card = m) ∧ (B ∈ S ∧ B.card = m) ∧ (A ∩ B).card + 1 = m
  symm := ⟨fun A B h => ⟨h.2.1, h.1, by rw [inter_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun A h => by
    have h1 := h.1.2
    have h2 := h.2.2
    rw [inter_self] at h2
    omega⟩

theorem facetPathGraph_adj {A B : Finset ι} : (facetPathGraph S m).Adj A B ↔
    (A ∈ S ∧ A.card = m) ∧ (B ∈ S ∧ B.card = m) ∧ (A ∩ B).card + 1 = m := Iff.rfl

/-- The sets on a walk that ends at a member of `S` with `m` elements are such members of `S`. -/
theorem mem_of_mem_support {X Y : Finset ι} (p : (facetPathGraph S m).Walk X Y)
    (hY : Y ∈ S ∧ Y.card = m) : ∀ A ∈ p.support, A ∈ S ∧ A.card = m := by
  intro A hA
  obtain ⟨i, rfl, -⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hA
  rcases Nat.lt_or_ge i p.length with h | h
  · exact (facetPathGraph_adj.mp (p.adj_getVert_succ h)).1
  · rwa [SimpleGraph.Walk.getVert_of_length_le _ h]

/-- A walk of finite sets is **non-revisiting** if for each `v` the sets on the walk that contain
`v` are consecutive: if the sets with the numbers `i ≤ k` contain `v`, then so do all sets between
them. -/
def IsNonRevisiting {G : SimpleGraph (Finset ι)} {X Y : Finset ι} (p : G.Walk X Y) : Prop :=
  ∀ v i j k, i ≤ j → j ≤ k → k ≤ p.length → v ∈ p.getVert i → v ∈ p.getVert k → v ∈ p.getVert j

omit [DecidableEq ι] in
theorem isNonRevisiting_nil {G : SimpleGraph (Finset ι)} {X : Finset ι} :
    IsNonRevisiting (SimpleGraph.Walk.nil : G.Walk X X) := by
  intro v i j k _ _ _ hi _
  simpa using hi

omit [DecidableEq ι] in
theorem isNonRevisiting_of_length_le_one {G : SimpleGraph (Finset ι)} {X Y : Finset ι}
    {p : G.Walk X Y} (hp : p.length ≤ 1) : IsNonRevisiting p := by
  intro v i j k hij hjk hk hi hk'
  rcases (by omega : j = i ∨ j = k) with rfl | rfl
  · exact hi
  · exact hk'

omit [DecidableEq ι] in
/-- The concatenation of two non-revisiting walks is non-revisiting if each `v` that belongs to a
set of the first walk and to a set of the second walk belongs to their common end. -/
theorem IsNonRevisiting.append {G : SimpleGraph (Finset ι)} {X Y Z : Finset ι} {p : G.Walk X Y}
    {q : G.Walk Y Z} (hp : IsNonRevisiting p) (hq : IsNonRevisiting q)
    (h : ∀ A ∈ p.support, ∀ B ∈ q.support, ∀ v ∈ A, v ∈ B → v ∈ Y) :
    IsNonRevisiting (p.append q) := by
  intro v i j k hij hjk hk hi hk'
  rw [SimpleGraph.Walk.length_append] at hk
  have hY : p.getVert p.length = Y := p.getVert_length
  have hY' : q.getVert 0 = Y := q.getVert_zero
  rw [SimpleGraph.Walk.getVert_append] at hi hk' ⊢
  by_cases h3 : k < p.length
  · rw [ite_eq_left (by omega)] at hi hk' ⊢
    exact hp v i j k hij hjk h3.le hi hk'
  rw [ite_eq_right h3] at hk'
  by_cases h1 : i < p.length
  · rw [ite_eq_left h1] at hi
    have hv := h _ (p.getVert_mem_support i) _ (q.getVert_mem_support _) v hi hk'
    by_cases h2 : j < p.length
    · rw [ite_eq_left h2]
      exact hp v i j p.length hij h2.le le_rfl hi (by rwa [hY])
    · rw [ite_eq_right h2]
      exact hq v 0 (j - p.length) (k - p.length) (Nat.zero_le _) (by omega) (by omega)
        (by rwa [hY']) hk'
  · rw [ite_eq_right h1] at hi
    rw [ite_eq_right (by omega)]
    exact hq v (i - p.length) (j - p.length) (k - p.length) (by omega) (by omega) (by omega) hi hk'

/-! ### The length -/

/-- A non-revisiting walk of length `l` of sets with `m` elements uses at least `m + l` vertices. -/
theorem IsNonRevisiting.add_le_card_biUnion {X Y : Finset ι} {p : (facetPathGraph S m).Walk X Y}
    (hp : IsNonRevisiting p) (hX : X.card = m) : ∀ i ≤ p.length,
      m + i ≤ ((range (i + 1)).biUnion p.getVert).card := by
  intro i
  induction i with
  | zero => intro _; simp [hX]
  | succ i ih =>
    intro hi
    have hadj := facetPathGraph_adj.mp (p.adj_getVert_succ hi)
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ p.getVert (i + 1), v ∉ p.getVert i := by
      by_contra! hall
      have h1 : p.getVert i ∩ p.getVert (i + 1) = p.getVert (i + 1) :=
        inter_eq_right.mpr hall
      have h2 := hadj.2.1.2
      have h3 := hadj.2.2
      rw [h1] at h3
      omega
    have hnot : v ∉ (range (i + 1)).biUnion p.getVert := by
      rw [mem_biUnion]
      rintro ⟨j, hj, hvj⟩
      have hj' := mem_range.mp hj
      exact hv' (hp v j i (i + 1) (by omega) (by omega) hi hvj hv)
    have hsub : insert v ((range (i + 1)).biUnion p.getVert) ⊆
        (range (i + 1 + 1)).biUnion p.getVert := by
      refine insert_subset (mem_biUnion.mpr ⟨i + 1, by simp, hv⟩)
        (biUnion_subset_biUnion_of_subset_left _ ?_)
      exact range_subset_range.mpr (by omega)
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem hnot] at h1
    have := ih (by omega)
    omega

/-- **The length of a non-revisiting path.** A non-revisiting walk of sets with `m` elements that
are contained in a set `V` has length at most `|V| - m`. -/
theorem IsNonRevisiting.length_add_le {X Y : Finset ι} {p : (facetPathGraph S m).Walk X Y}
    (hp : IsNonRevisiting p) (hX : X.card = m) {V : Finset ι} (hV : ∀ A ∈ p.support, A ⊆ V) :
    p.length + m ≤ V.card := by
  have h1 := hp.add_le_card_biUnion hX p.length le_rfl
  have h2 := card_le_card (biUnion_subset.mpr fun i (_ : i ∈ range (p.length + 1)) =>
    hV _ (p.getVert_mem_support i))
  omega

/-! ### Walks in a link -/

/-- The map `A ↦ A ∪ {v}` from the facets of the link of `v` to the facets that contain `v`. -/
def insertHom (S : Set (Finset ι)) (m : ℕ) (v : ι) :
    facetPathGraph (vertexLink S v) m →g facetPathGraph S (m + 1) where
  toFun := insert v
  map_rel' {A B} h := by
    obtain ⟨⟨hA, hAc⟩, ⟨hB, hBc⟩, hc⟩ := facetPathGraph_adj.mp h
    refine facetPathGraph_adj.mpr ⟨⟨hA.2, by rw [card_insert_of_notMem hA.1, hAc]⟩,
      ⟨hB.2, by rw [card_insert_of_notMem hB.1, hBc]⟩, ?_⟩
    rw [← insert_inter_distrib, card_insert_of_notMem fun h => hA.1 (mem_inter.mp h).1, hc]

theorem insertHom_apply {v : ι} (A : Finset ι) : insertHom S m v A = insert v A := rfl

/-- A walk in the link of `v` stays non-revisiting if `v` is added to all sets. -/
theorem IsNonRevisiting.map_insertHom {v : ι} {X Y : Finset ι}
    {p : (facetPathGraph (vertexLink S v) m).Walk X Y} (hp : IsNonRevisiting p) :
    IsNonRevisiting (p.map (insertHom S m v)) := by
  intro w i j k hij hjk hk hi hk'
  rw [SimpleGraph.Walk.length_map] at hk
  rw [SimpleGraph.Walk.getVert_map, insertHom_apply, mem_insert] at hi hk' ⊢
  by_cases hw : w = v
  · exact .inl hw
  · exact .inr (hp w i j k hij hjk hk (hi.resolve_left hw) (hk'.resolve_left hw))

/-- A non-revisiting walk in the link of `v` gives a non-revisiting walk of sets that contain
`v`. -/
theorem exists_walk_of_vertexLink {v : ι} {A B X Y : Finset ι}
    {p : (facetPathGraph (vertexLink S v) m).Walk A B} (hp : IsNonRevisiting p)
    (hX : insert v A = X) (hY : insert v B = Y) :
    ∃ q : (facetPathGraph S (m + 1)).Walk X Y, IsNonRevisiting q ∧
      ∀ D ∈ q.support, ∃ D' ∈ p.support, insert v D' = D := by
  subst hX hY
  refine ⟨p.map (insertHom S m v), hp.map_insertHom, fun D hD => ?_⟩
  have h : D ∈ p.support.map (insertHom S m v) := p.support_map (insertHom S m v) ▸ hD
  exact List.mem_map.mp h

end TopComb.FacetPaths
