module

public import PaperLib.Combinatorics.Hypergraph.PartiteMatching

/-!
# Link graphs of a tripartite hypergraph

For a set `I` in the first class, take the union of the bipartite links of its vertices.
A minimum cover of this graph, together with the first class outside `I`, covers the
hypergraph. By König's theorem this bounds the matching number of the union from below.

Disjoint representatives for some of the links give a matching of the same size in the
hypergraph. These are the two comparisons used in Aharoni's proof of Ryser's inequality.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Tripartite

variable {V : Type} [Fintype V] [DecidableEq V] {H : Hypergraph V}

/-- The three vertex classes and the unique vertex of each color on each edge. -/
structure Parts (H : Hypergraph V) where
  /-- The three vertex classes. -/
  part : Fin 3 → Set V
  /-- The classes are pairwise disjoint. -/
  disj : Pairwise (Function.onFun Disjoint part)
  /-- The classes cover the vertex set. -/
  cover : (⋃ j, part j) = H.vertexSet
  /-- Each edge has exactly one vertex in each class. -/
  one : ∀ e ∈ H.edgeSet, ∀ j : Fin 3, ∃! x ∈ e, x ∈ part j

namespace Parts

variable (P : Parts H)

/-- The family of pairs opposite a vertex of the first class. -/
def link (i : P.part 0) : Finset (Finset V) := by
  classical
  exact univ.filter fun B : Finset V =>
    (B : Set V) ⊆ P.part 1 ∪ P.part 2 ∧ insert i.val (B : Set V) ∈ H.edgeSet

omit [DecidableEq V] in
theorem mem_link {i : P.part 0} {B : Finset V} :
    B ∈ P.link i ↔ (B : Set V) ⊆ P.part 1 ∪ P.part 2 ∧
      insert i.val (B : Set V) ∈ H.edgeSet := by
  classical
  simp [link]

omit [Fintype V] [DecidableEq V] in
theorem outside {x : V} (hx : x ∈ P.part 0) (hy : x ∈ P.part 1 ∪ P.part 2) : False :=
  hy.elim (Set.disjoint_left.mp (P.disj (show (0 : Fin 3) ≠ 1 by decide)) hx)
    (Set.disjoint_left.mp (P.disj (show (0 : Fin 3) ≠ 2 by decide)) hx)

theorem edge_decomposition {e : Set V} (he : e ∈ H.edgeSet) :
    ∃ i : P.part 0, ∃ B ∈ P.link i, insert i.val (B : Set V) = e := by
  classical
  obtain ⟨a, ⟨ha, ha0⟩, hu⟩ := P.one e he 0
  let B := (e \ {a}).toFinset
  have heq : insert a (B : Set V) = e := by
    ext x
    simp [B]
    grind
  refine ⟨⟨a, ha0⟩, B, P.mem_link.mpr ⟨?_, heq.symm ▸ he⟩, heq⟩
  intro x hx
  have hx' : x ∈ e ∧ x ≠ a := by simpa [B] using hx
  have hv := H.mem_vertexSet_of_mem_edgeSet he hx'.1
  rw [← P.cover] at hv
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
  fin_cases j
  · exact (hx'.2 (hu x ⟨hx'.1, hj⟩)).elim
  · exact Or.inl hj
  · exact Or.inr hj

/-- The union of the links, with repeated pairs identified. -/
def graph (I : Finset (P.part 0)) : Hypergraph V where
  vertexSet := P.part 1 ∪ P.part 2
  edgeSet := (fun B : Finset V => (B : Set V)) '' (I.biUnion P.link : Set (Finset V))
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp hB
    exact (P.mem_link.mp hi).1

theorem bipartite (I : Finset (P.part 0)) : (P.graph I).IsPartite 2 := by
  refine ⟨fun j => P.part j.succ, fun _ _ h => P.disj (Fin.succ_injective _ |>.ne h), ?_, ?_⟩
  · change (⋃ j : Fin 2, P.part j.succ) = P.part 1 ∪ P.part 2
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      fin_cases j
      · exact Or.inl hj
      · exact Or.inr hj
    · exact fun hx => hx.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  · rintro _ ⟨B, hB, rfl⟩ j
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp hB
    obtain ⟨x, ⟨hx, hxj⟩, hu⟩ := P.one _ (P.mem_link.mp hi).2 j.succ
    have hxi : x ≠ i.val := by
      rintro rfl
      exact Set.disjoint_left.mp (P.disj (Fin.succ_ne_zero j)) hxj i.property
    exact ⟨x, ⟨(Set.mem_insert_iff.mp hx).resolve_left hxi, hxj⟩,
      fun y hy => hu y ⟨Set.mem_insert_of_mem _ hy.1, hy.2⟩⟩

theorem link_size {i : P.part 0} {B : Finset V} (hb : B ∈ P.link i) : B.card = 2 := by
  classical
  rw [← Set.ncard_coe_finset]
  exact (P.bipartite {i}).isUniform.ncard_eq
    ⟨B, mem_biUnion.mpr ⟨i, mem_singleton_self _, hb⟩, rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem first_cover : H.vertexCoverNum ≤ (P.part 0).encard := by
  have h : H.IsVertexCover (P.part 0) := by
    intro e he
    exact (P.one e he 0).exists
  exact h.vertexCoverNum_le_encard

/-- A matching in the link graph large enough to account for all vertices of a
minimum cover except possibly the vertices outside `I` in the first class. -/
theorem link_matching [Fintype (P.part 0)] (I : Finset (P.part 0)) :
    ∃ M ⊆ I.biUnion P.link, (M : Set (Finset V)).Pairwise Disjoint ∧
      H.vertexCoverNum ≤ (M.card : ℕ∞) + ↑(Fintype.card (P.part 0) - I.card) := by
  classical
  let G := P.graph I
  have hg := P.bipartite I
  have hcov := (G.isVertexCover_vertexSet_iff_hasNonemptyEdges).mpr
    (hg.hasNonemptyEdges (by decide))
  obtain ⟨T, ht, heq⟩ := csInf_mem
    (⟨G.vertexSet.encard, G.vertexSet, hcov, rfl⟩ :
      (Set.encard '' {T : Set V | G.IsVertexCover T}).Nonempty)
  have htc : T.encard = G.matchingNum :=
    heq.trans (hg.vertexCoverNum_eq_matchingNum_of_two (Set.toFinite _))
  let C := Subtype.val '' ((Iᶜ : Finset (P.part 0)) : Set (P.part 0))
  have hc : H.IsVertexCover (T ∪ C) := by
    intro e he
    obtain ⟨i, B, hb, rfl⟩ := P.edge_decomposition he
    by_cases hi : i ∈ I
    · obtain ⟨x, hx, hxT⟩ := ht (B : Set V) ⟨B, mem_biUnion.mpr ⟨i, hi, hb⟩, rfl⟩
      exact ⟨x, Set.mem_insert_of_mem _ hx, Or.inl hxT⟩
    · exact ⟨i.val, Set.mem_insert _ _, Or.inr ⟨i, mem_compl.mpr hi, rfl⟩⟩
  obtain ⟨N, hn, hncard⟩ := Hypergraph.exists_finset_matching_encard_eq_matchingNum
    (G.matchingNum_lt_top (Set.toFinite _))
  let f (e : Set V) := e.toFinset
  have hfinj : Function.Injective f := fun _ _ h => Set.toFinset_inj.mp h
  refine ⟨N.image f, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨e, he, rfl⟩ := mem_image.mp hA
    obtain ⟨B, hb, rfl⟩ := hn.1 he
    simpa [f] using (show B ∈ I.biUnion P.link from hb)
  · intro A ha B hb hab
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    obtain ⟨g, h, rfl⟩ := mem_image.mp hb
    exact Set.disjoint_toFinset.mpr (hn.2 he h fun heq => hab (congrArg f heq))
  · apply hc.vertexCoverNum_le_encard.trans
    apply (Set.encard_union_le T C).trans
    rw [card_image_of_injective N hfinj, hncard, htc]
    apply add_le_add le_rfl
    exact (Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard, card_compl])

/-- Lift disjoint representatives to pairwise disjoint triples. -/
theorem lift_matching (S : Finset (P.part 0)) (A : P.part 0 → Finset V)
    (ha : ∀ i ∈ S, A i ∈ P.link i)
    (hd : (S : Set (P.part 0)).Pairwise fun i j => Disjoint (A i) (A j)) :
    (S.card : ℕ∞) ≤ H.matchingNum := by
  let e (i : P.part 0) := insert i.val (A i : Set V)
  have hdis : (S : Set (P.part 0)).Pairwise (fun i j => Disjoint (e i) (e j)) := by
    intro i hi j hj hne
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · rcases Set.mem_insert_iff.mp hy with he | hy
      · exact hne (Subtype.ext he)
      · exact P.outside i.property ((P.mem_link.mp (ha j hj)).1 hy)
    · rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact P.outside j.property ((P.mem_link.mp (ha i hi)).1 hx)
      · exact Finset.disjoint_left.mp (hd hi hj hne) hx hy
  have hinj : Set.InjOn e (S : Set (P.part 0)) := by
    intro i hi j hj he
    by_contra hn
    exact Set.disjoint_left.mp (hdis hi hj hn) (Set.mem_insert i.val _)
      (he ▸ Set.mem_insert i.val (A i : Set V) : i.val ∈ e j)
  have hm : H.IsMatching (e '' (S : Set (P.part 0))) := by
    constructor
    · rintro _ ⟨i, hi, rfl⟩
      exact (P.mem_link.mp (ha i hi)).2
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ h
      exact hdis hi hj fun heq => h (congrArg e heq)
  have h := hm.encard_le_matchingNum
  rwa [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard] at h

end Parts
end TopComb.Tripartite
