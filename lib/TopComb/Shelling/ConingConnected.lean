module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TopComb.Shelling.ConingExtension

/-!
# Conings of complexes with a connected graph

Let `Γ` be a finite simplicial complex, given by the family of its faces with the empty face, such
that the graph of its vertices and edges is connected, and let `A` be a finite set that is disjoint
from the faces. The number of elements of a facet of the coning is `n ≤ #A + 2`.

* `TopComb.GraphConnected Γ`: the graph of the vertices and edges of `Γ` is connected or empty.
* `TopComb.facetDecomposable_coneFacets_of_connected`: the coning is vertex decomposable.
* `TopComb.extends_coneFacets_of_connected`: if `K` contains `Γ` and has the same vertices, then the
  coning of `Γ` can be extended to the coning of `K` through vertex decomposable complexes, one
  facet at a time.
* `TopComb.FacetDecomposable.graphConnected`: the graph of a `k`-decomposable complex of positive
  dimension is connected.

These statements serve the links of the shedding vertices in Theorem 4.10 of arXiv:2508.04555, the
case `k = 1` of Theorem 3.6 of arXiv:2609.32721.

## References

* S. Oh, *Completing shellings with `d - 2` extra vertices*, arXiv:2609.32721.
* A. Ghosal, B. Han, B. Keller, S. Kerr, J. Liu, S. Oh, R. Tang, C. Weng, arXiv:2508.04555,
  Section 4.
-/

@[expose] public section

open Finset

namespace TopComb

variable {V : Type*} [DecidableEq V]
variable {Γ K X 𝓕 : Finset (Finset V)} {A T : Finset V} {n m k : ℕ} {v : V}

/-- The graph of the vertices and edges of `Γ` is connected or empty: any two vertices are joined by
a path. -/
def GraphConnected (Γ : Finset (Finset V)) : Prop :=
  ∀ x y, {x} ∈ Γ → {y} ∈ Γ → Relation.ReflTransGen (fun a b => ({a, b} : Finset V) ∈ Γ) x y

/-- A vertex of a connected graph with a second vertex has a neighbour. -/
theorem GraphConnected.exists_neighbor (h : GraphConnected Γ) {x y : V} (hx : {x} ∈ Γ)
    (hy : {y} ∈ Γ) (hxy : x ≠ y) : ∃ u ≠ x, ({x, u} : Finset V) ∈ Γ := by
  by_contra hcon
  push Not at hcon
  refine hxy ?_
  have h1 := h x y hx hy
  clear hxy hy
  induction h1 with
  | refl => rfl
  | @tail a b _ hab ih =>
    subst ih
    by_contra hb
    exact hcon b (Ne.symm hb) hab

/-- A complex with a connected graph and at least two vertices has a vertex whose deletion has a
connected graph. -/
theorem GraphConnected.exists_faceDeletion (hΓ : IsLowerSet (Γ : Set (Finset V)))
    (h : GraphConnected Γ) {x y : V} (hx : {x} ∈ Γ) (hy : {y} ∈ Γ) (hxy : x ≠ y) :
    ∃ v, {v} ∈ Γ ∧ GraphConnected (faceDeletion {v} Γ) := by
  let W := Γ.biUnion id
  have hW : ∀ v, v ∈ W ↔ {v} ∈ Γ := fun v => by
    rw [mem_biUnion]
    exact ⟨fun ⟨S, hS, hv⟩ => hΓ (singleton_subset_iff.2 hv) hS,
      fun h => ⟨{v}, h, mem_singleton_self v⟩⟩
  let G : SimpleGraph W :=
    { Adj := fun a b => a ≠ b ∧ ({a.1, b.1} : Finset V) ∈ Γ
      symm := ⟨fun a b hab => ⟨hab.1.symm, by rw [pair_comm]; exact hab.2⟩⟩
      loopless := ⟨fun a ha => ha.1 rfl⟩ }
  have hpre : ∀ a b : W, G.Reachable a b := by
    intro a b
    have h1 := h a b ((hW _).1 a.2) ((hW _).1 b.2)
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    simp only at h1
    induction h1 with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail c b _ hcb ih =>
      have hc : c ∈ W := (hW c).2 (hΓ (singleton_subset_iff.2 (mem_insert_self _ _)) hcb)
      by_cases hne : c = b
      · subst hne
        exact ih hc
      · exact (ih hc).trans (SimpleGraph.Adj.reachable ⟨fun h => hne (congrArg Subtype.val h), hcb⟩)
  have : Nontrivial W := ⟨⟨x, (hW x).2 hx⟩, ⟨y, (hW y).2 hy⟩, fun h => hxy (congrArg Subtype.val h)⟩
  have hG : G.Connected := ⟨fun a b => hpre a b⟩
  obtain ⟨v, hv⟩ := hG.exists_connected_induce_compl_singleton_of_finite_nontrivial
  refine ⟨v, (hW _).1 v.2, fun a b ha hb => ?_⟩
  obtain ⟨ha, hav⟩ := mem_faceDeletion.1 ha
  obtain ⟨hb, hbv⟩ := mem_faceDeletion.1 hb
  have ha' : (⟨a, (hW a).2 ha⟩ : W) ∈ ({v}ᶜ : Set W) := fun h =>
    hav (by rw [← show a = v from congrArg Subtype.val h])
  have hb' : (⟨b, (hW b).2 hb⟩ : W) ∈ ({v}ᶜ : Set W) := fun h =>
    hbv (by rw [← show b = v from congrArg Subtype.val h])
  have h1 := hv.preconnected ⟨_, ha'⟩ ⟨_, hb'⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at h1
  refine h1.lift (fun z => z.1.1) fun c d hcd => ?_
  have h2 : ({c.1.1, d.1.1} : Finset V) ∈ Γ := hcd.2
  refine mem_faceDeletion.2 ⟨h2, fun h3 => ?_⟩
  rcases mem_insert.1 (singleton_subset_iff.1 h3) with h4 | h4
  · exact c.2 (Subtype.ext h4.symm)
  · exact d.2 (Subtype.ext (mem_singleton.1 h4).symm)

/-- For `n ≤ #A + 2` sets with `n - 1` elements can be extended to facets of the coning of a complex
with a connected graph and at least two vertices. -/
theorem exists_mem_coneFacets_of_neighbor (hΓ : IsLowerSet (Γ : Set (Finset V)))
    (hA : ∀ T ∈ Γ, Disjoint T A) (hn : n ≤ #A + 2) (hc : GraphConnected Γ) {x y : V}
    (hx : {x} ∈ Γ) (hy : {y} ∈ Γ) (hxy : x ≠ y) {Q : Finset V} (hQ : Q \ A ∈ Γ)
    (hQn : #Q + 1 = n) : ∃ H ∈ coneFacets n Γ A, Q ⊆ H := by
  have hnb : ∀ z, {z} ∈ Γ → ∃ u ≠ z, ({z, u} : Finset V) ∈ Γ := fun z hz => by
    by_cases h : z = x
    · exact hc.exists_neighbor hz hy (h ▸ hxy)
    · exact hc.exists_neighbor hz hx h
  suffices ∃ T ∈ Γ, Q \ A ⊆ T ∧ n ≤ #T + #A by
    obtain ⟨T, h7, h8, h9⟩ := this
    obtain ⟨H, h10, h11, -⟩ := exists_mem_coneFacets hΓ hA h7
      ((sdiff_le_iff.1 h8).trans (union_comm _ _).subset) (by omega) h9
    exact ⟨H, h10, h11⟩
  rcases Nat.lt_or_ge 1 #(Q \ A) with h | h
  · exact ⟨Q \ A, hQ, Subset.rfl, by omega⟩
  obtain ⟨z, hz, hQz⟩ : ∃ z, {z} ∈ Γ ∧ Q \ A ⊆ {z} := by
    obtain ⟨z, hz⟩ | h0 := (Q \ A).eq_empty_or_nonempty.symm
    · exact ⟨z, hΓ (singleton_subset_iff.2 hz) hQ,
        (eq_singleton_iff_unique_mem.2 ⟨hz, fun w hw => card_le_one.1 h _ hw _ hz⟩).subset⟩
    · exact ⟨x, hx, h0 ▸ empty_subset _⟩
  obtain ⟨u, huz, hu⟩ := hnb z hz
  exact ⟨{z, u}, hu, hQz.trans (singleton_subset_iff.2 (mem_insert_self _ _)), by
    rw [card_pair huz.symm]; omega⟩

/-- If all pairs of vertices are edges, then the coning is vertex decomposable for `n ≤ #A + 2`
(Lemma 2.12 of arXiv:2609.32721 for `k = 1`). -/
theorem facetDecomposable_coneFacets_of_pairs (hΓ : IsLowerSet (Γ : Set (Finset V)))
    (hA : ∀ T ∈ Γ, Disjoint T A) (hn : n ≤ #A + 2)
    (hpair : ∀ x y, {x} ∈ Γ → {y} ∈ Γ → ({x, y} : Finset V) ∈ Γ)
    (hne : (coneFacets n Γ A).Nonempty) : FacetDecomposable 0 n (coneFacets n Γ A) := by
  refine facetDecomposable_coneFacets (W := Γ.biUnion id) (j := 2) hΓ
    ((disjoint_biUnion_left _ _ _).2 hA) (fun T hT => subset_biUnion_of_mem id hT) ?_ hn hne
  intro T hT hT2
  have hv : ∀ x ∈ T, {x} ∈ Γ := fun x hx => by
    obtain ⟨S, hS, hxS⟩ := mem_biUnion.1 (hT hx)
    exact hΓ (singleton_subset_iff.2 hxS) hS
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact empty_mem_of_coneFacets_nonempty hΓ hA hne
  · rcases (T.erase x).eq_empty_or_nonempty with h | ⟨y, hy⟩
    · rw [erase_eq_empty_iff] at h
      rcases h with rfl | rfl
      · simp at hx
      · exact hv x hx
    · refine hΓ (a := {x, y}) (fun z hz => ?_) (hpair x y (hv x hx) (hv y (mem_of_mem_erase hy)))
      by_contra h
      simp only [mem_insert, mem_singleton, not_or] at h
      have h1 : #({x, y, z} : Finset V) = 3 :=
        card_eq_three.2 ⟨x, y, z, (ne_of_mem_erase hy).symm, Ne.symm h.1, Ne.symm h.2, rfl⟩
      have h2 : ({x, y, z} : Finset V) ⊆ T := by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨hx, mem_of_mem_erase hy, hz⟩
      have := card_le_card h2
      omega

/-- The number of vertices decreases under deletion. -/
theorem card_vertices_faceDeletion_lt (hv : {v} ∈ Γ) :
    #((faceDeletion {v} Γ).biUnion id) < #(Γ.biUnion id) := by
  refine card_lt_card ⟨biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _), fun h => ?_⟩
  obtain ⟨S, hS, hvS⟩ := mem_biUnion.1 (h (mem_biUnion.2 ⟨{v}, hv, mem_singleton_self v⟩))
  exact (mem_faceDeletion.1 hS).2 (singleton_subset_iff.2 hvS)

theorem singleton_mem_faceDeletion {x : V} (hx : {x} ∈ Γ) (h : x ≠ v) :
    {x} ∈ faceDeletion {v} Γ :=
  mem_faceDeletion.2 ⟨hx, fun h' => h (mem_singleton.1 (h' (mem_singleton_self v))).symm⟩

/-- A member of the coning of the link is a face of the coning of the deletion. -/
theorem sdiff_mem_faceDeletion (hΓ : IsLowerSet (Γ : Set (Finset V)))
    (hA : ∀ T ∈ Γ, Disjoint T A) {G : Finset V} (hG : G ∈ coneFacets n (shellingFaceLink {v} Γ) A) :
    G \ A ∈ faceDeletion {v} Γ := by
  have hA₂ : ∀ S ∈ shellingFaceLink {v} Γ, Disjoint S A := fun S hS =>
    (hA _ (mem_faceLink.1 hS).2).mono_left subset_union_left
  obtain ⟨h1, h2⟩ := mem_faceLink.1 ((mem_coneFacets hA₂).1 hG).1
  exact mem_faceDeletion.2 ⟨hΓ subset_union_left h2,
    fun h => disjoint_singleton_right.1 h1 (singleton_subset_iff.1 h)⟩

/-- **Conings of complexes with a connected graph.** Let `n ≤ #A + 2`. If the graph of `Γ` is
connected, then the coning of `Γ` by `A`, whose facets have `n` elements, is vertex decomposable. -/
theorem facetDecomposable_coneFacets_of_connected (hΓ : IsLowerSet (Γ : Set (Finset V)))
    (hA : ∀ T ∈ Γ, Disjoint T A) (hn : n ≤ #A + 2) (hc : GraphConnected Γ)
    (hne : (coneFacets n Γ A).Nonempty) : FacetDecomposable 0 n (coneFacets n Γ A) := by
  induction hN : #(Γ.biUnion id) using Nat.strong_induction_on generalizing Γ with
  | _ N ih =>
    by_cases hpair : ∀ x y, {x} ∈ Γ → {y} ∈ Γ → ({x, y} : Finset V) ∈ Γ
    · exact facetDecomposable_coneFacets_of_pairs hΓ hA hn hpair hne
    push Not at hpair
    obtain ⟨x, y, hx, hy, hxyΓ⟩ := hpair
    have hxy : x ≠ y := fun h => hxyΓ (by rw [h, pair_eq_singleton]; exact hy)
    obtain ⟨z, hzx, hz⟩ := hc.exists_neighbor hx hy hxy
    have hzy : z ≠ y := fun h => hxyΓ (h ▸ hz)
    have hz' : {z} ∈ Γ := hΓ (by simp) hz
    obtain ⟨v, hv, hvc⟩ := hc.exists_faceDeletion hΓ hx hy hxy
    have hvA : v ∉ A := disjoint_singleton_left.1 (hA _ hv)
    have h0 : ∅ ∈ Γ := hΓ (empty_subset _) hx
    rcases n with _ | n
    · rw [coneFacets_zero h0 hA]
      exact .of_card card_empty
    obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, {a} ∈ faceDeletion {v} Γ ∧ {b} ∈ faceDeletion {v} Γ ∧
        a ≠ b := by
      by_cases h1 : x = v
      · exact ⟨z, y, singleton_mem_faceDeletion hz' (h1 ▸ hzx),
          singleton_mem_faceDeletion hy (h1 ▸ hxy.symm), hzy⟩
      · by_cases h2 : y = v
        · exact ⟨x, z, singleton_mem_faceDeletion hx h1,
            singleton_mem_faceDeletion hz' (h2 ▸ hzy), hzx.symm⟩
        · exact ⟨x, y, singleton_mem_faceDeletion hx h1, singleton_mem_faceDeletion hy h2, hxy⟩
    obtain ⟨w, hwv, hw⟩ : ∃ u ≠ v, ({v, u} : Finset V) ∈ Γ := by
      by_cases h : v = x
      · exact hc.exists_neighbor hv hy (h ▸ hxy)
      · exact hc.exists_neighbor hv hx h
    have hΓ₁ := isLowerSet_faceDeletion (F := {v}) hΓ
    have hΓ₂ := isLowerSet_faceLink (F := {v}) hΓ
    have hA₁ : ∀ S ∈ faceDeletion {v} Γ, Disjoint S A := fun S hS => hA S (mem_faceDeletion.1 hS).1
    have hA₂ : ∀ S ∈ shellingFaceLink {v} Γ, Disjoint S A := fun S hS =>
      (hA _ (mem_faceLink.1 hS).2).mono_left subset_union_left
    have hw₂ : {w} ∈ shellingFaceLink {v} Γ :=
      mem_faceLink.2 ⟨disjoint_singleton.2 hwv, by rw [union_comm]; exact hw⟩
    have hL : (coneFacets n (shellingFaceLink {v} Γ) A).Nonempty :=
      coneFacets_nonempty hΓ₂ hA₂ hw₂ (by simp; omega)
    have hbd : ∀ G ∈ coneFacets n (shellingFaceLink {v} Γ) A,
        ∃ H ∈ coneFacets (n + 1) (faceDeletion {v} Γ) A, G ⊆ H := fun G hG =>
      exists_mem_coneFacets_of_neighbor hΓ₁ hA₁ hn hvc ha hb hab (sdiff_mem_faceDeletion hΓ hA hG)
        (by rw [card_eq_of_mem_coneFacets hG])
    rw [coneFacets_eq_union (m := n) (F := {v}) hA (disjoint_singleton_left.2 hvA) (by simp)]
    refine .glue (singleton_nonempty v) (by simp) (by simp)
      (ih _ (hN ▸ card_vertices_faceDeletion_lt hv) hΓ₁ hA₁ hvc ?_ rfl)
      (facetDecomposable_coneFacets_of_card hΓ₂ hA₂ (by omega) hL) ?_ ?_ ?_
    · obtain ⟨G, hG⟩ := hL
      obtain ⟨H, hH, -⟩ := hbd G hG
      exact ⟨H, hH⟩
    · exact fun H hH => not_subset_of_mem_coneFacets_faceDeletion hA
        (disjoint_singleton_left.2 hvA) hH
    · exact fun G hG => disjoint_of_mem_coneFacets_faceLink hA (disjoint_singleton_left.2 hvA) hG
    · intro G hG f hf
      rw [mem_singleton.1 hf, erase_singleton, union_empty]
      exact hbd G hG

/-- **Partial additions of a face to the base** for `n ≤ #A + 2`. Let the graph of `Γ` be connected
and `T` a minimal nonface of `Γ` with at least two elements. If some of the facets `S ∪ T`, `S ⊆ A`,
are added to the coning of `Γ`, where the sets `S` form a vertex decomposable family, then the
result is vertex decomposable. -/
theorem facetDecomposable_coneFacets_union_of_connected (hΓ : IsLowerSet (Γ : Set (Finset V)))
    (hA : ∀ S ∈ Γ, Disjoint S A) (hn : n ≤ #A + 2) (hc : GraphConnected Γ)
    (hT : 2 ≤ #T) (hTA : Disjoint T A) (hTΓ : T ∉ Γ) (hbT : ∀ v ∈ T, T.erase v ∈ Γ)
    (hX : FacetDecomposable 0 m X) (hXA : ∀ S ∈ X, S ⊆ A) (hmn : m + #T = n) :
    FacetDecomposable 0 n (coneFacets n Γ A ∪ X.image (· ∪ T)) := by
  induction hN : #(Γ.biUnion id) using Nat.strong_induction_on generalizing Γ with
  | _ N ih =>
    obtain ⟨n, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    have hvT : ∀ u ∈ T, {u} ∈ Γ := fun u hu => by
      obtain ⟨w, hw, hwu⟩ := exists_mem_ne (by omega : 1 < #T) u
      exact hΓ (singleton_subset_iff.2 (mem_erase.2 ⟨hwu.symm, hu⟩)) (hbT w hw)
    obtain ⟨x, hxT, y, hyT, hxy⟩ := one_lt_card.1 (by omega : 1 < #T)
    -- a third vertex
    obtain ⟨z, hz', hzx, hzy⟩ : ∃ z, {z} ∈ Γ ∧ z ≠ x ∧ z ≠ y := by
      by_cases h3 : ∃ z ∈ T, z ≠ x ∧ z ≠ y
      · obtain ⟨z, h1, h2, h3⟩ := h3
        exact ⟨z, hvT z h1, h2, h3⟩
      · push Not at h3
        have h4 : T = {x, y} := by
          ext w
          rw [mem_insert, mem_singleton]
          constructor
          · intro hw
            by_cases h : w = x
            exacts [.inl h, .inr (h3 w hw h)]
          · rintro (rfl | rfl)
            exacts [hxT, hyT]
        obtain ⟨z, hzx, hz⟩ := hc.exists_neighbor (hvT x hxT) (hvT y hyT) hxy
        exact ⟨z, hΓ (by simp) hz, hzx, fun h => hTΓ (h4 ▸ h ▸ hz)⟩
    have hx := hvT x hxT
    have hy := hvT y hyT
    obtain ⟨v, hv, hvc⟩ := hc.exists_faceDeletion hΓ hx hy hxy
    have hvA : v ∉ A := disjoint_singleton_left.1 (hA _ hv)
    obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, {a} ∈ faceDeletion {v} Γ ∧ {b} ∈ faceDeletion {v} Γ ∧
        a ≠ b := by
      by_cases h1 : x = v
      · exact ⟨z, y, singleton_mem_faceDeletion hz' (h1 ▸ hzx),
          singleton_mem_faceDeletion hy (h1 ▸ hxy.symm), hzy⟩
      · by_cases h2 : y = v
        · exact ⟨x, z, singleton_mem_faceDeletion hx h1,
            singleton_mem_faceDeletion hz' (h2 ▸ hzy), hzx.symm⟩
        · exact ⟨x, y, singleton_mem_faceDeletion hx h1, singleton_mem_faceDeletion hy h2, hxy⟩
    obtain ⟨w, hwv, hw⟩ : ∃ u ≠ v, ({v, u} : Finset V) ∈ Γ := by
      by_cases h : v = x
      · exact hc.exists_neighbor hv hy (h ▸ hxy)
      · exact hc.exists_neighbor hv hx h
    have hΓ₁ := isLowerSet_faceDeletion (F := {v}) hΓ
    have hΓ₂ := isLowerSet_faceLink (F := {v}) hΓ
    have hA₁ : ∀ S ∈ faceDeletion {v} Γ, Disjoint S A := fun S hS => hA S (mem_faceDeletion.1 hS).1
    have hA₂ : ∀ S ∈ shellingFaceLink {v} Γ, Disjoint S A := fun S hS =>
      (hA _ (mem_faceLink.1 hS).2).mono_left subset_union_left
    have hw₂ : {w} ∈ shellingFaceLink {v} Γ :=
      mem_faceLink.2 ⟨disjoint_singleton.2 hwv, by rw [union_comm]; exact hw⟩
    have hL : (coneFacets n (shellingFaceLink {v} Γ) A).Nonempty :=
      coneFacets_nonempty hΓ₂ hA₂ hw₂ (by simp; omega)
    have hbd : ∀ G, G \ A ∈ faceDeletion {v} Γ → #G = n →
        ∃ H ∈ coneFacets (n + 1) (faceDeletion {v} Γ) A, G ⊆ H := fun G hG hGn =>
      exists_mem_coneFacets_of_neighbor hΓ₁ hA₁ hn hvc ha hb hab hG (by rw [hGn])
    have hD : (coneFacets (n + 1) (faceDeletion {v} Γ) A).Nonempty := by
      obtain ⟨G, hG⟩ := hL
      obtain ⟨H, hH, -⟩ := hbd G (sdiff_mem_faceDeletion hΓ hA hG) (card_eq_of_mem_coneFacets hG)
      exact ⟨H, hH⟩
    have hdisj : Disjoint ({v} : Finset V) A := disjoint_singleton_left.2 hvA
    by_cases hvmem : v ∈ T
    · have herase : T.erase v ∪ {v} = T := by
        rw [union_comm]
        exact insert_erase hvmem
      have hTv : #(T.erase v) + 1 = #T := card_erase_add_one hvmem
      have hL' := facetDecomposable_coneFacets_union (Γ := shellingFaceLink {v} Γ) (T := T.erase v)
        (n := n) hΓ₂ hA₂ (by omega) hL (card_pos.1 (by omega)) (hTA.mono_left (erase_subset _ _))
        (fun h => hTΓ (herase ▸ (mem_faceLink.1 h).2)) (fun w hw => ?_) hX hXA (by omega)
      · rw [coneFacets_union_image_eq hA hvA hvmem]
        refine .glue (singleton_nonempty v) (by simp) (by simp)
          (facetDecomposable_coneFacets_of_connected hΓ₁ hA₁ hn hvc hD) hL' ?_ ?_ ?_
        · exact fun H hH => not_subset_of_mem_coneFacets_faceDeletion hA hdisj hH
        · intro G hG
          rcases mem_union.1 hG with hG | hG
          · exact disjoint_of_mem_coneFacets_faceLink hA hdisj hG
          · obtain ⟨S, hS, rfl⟩ := mem_image.1 hG
            exact disjoint_union_left.2 ⟨disjoint_singleton_right.2 fun h => hvA (hXA S hS h),
              disjoint_singleton_right.2 (notMem_erase v T)⟩
        · intro G hG f hf
          rw [mem_singleton.1 hf, erase_singleton, union_empty]
          refine hbd G ?_ (hL'.card_eq G hG)
          rcases mem_union.1 hG with hG | hG
          · exact sdiff_mem_faceDeletion hΓ hA hG
          · obtain ⟨S, hS, rfl⟩ := mem_image.1 hG
            rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 (hXA S hS), empty_union,
              sdiff_eq_self_of_disjoint (hTA.mono_left (erase_subset _ _))]
            exact mem_faceDeletion.2
              ⟨hbT v hvmem, fun h => notMem_erase v T (singleton_subset_iff.1 h)⟩
      · obtain ⟨hwv, hwT⟩ := mem_erase.1 hw
        refine mem_faceLink.2 ⟨disjoint_singleton_right.2 fun h => notMem_erase v T
          (mem_of_mem_erase h), ?_⟩
        convert hbT w hwT using 1
        ext x
        simp only [mem_union, mem_erase, mem_singleton]
        constructor
        · rintro (h | rfl)
          exacts [⟨h.1, h.2.2⟩, ⟨hwv.symm, hvmem⟩]
        · rintro ⟨h1, h2⟩
          by_cases h : x = v
          exacts [.inr h, .inl ⟨h1, h, h2⟩]
    · have hvT' : ∀ S ⊆ T, S ∈ Γ → S ∈ faceDeletion {v} Γ := fun S hS hSΓ =>
        mem_faceDeletion.2 ⟨hSΓ, fun h => hvmem (hS (singleton_subset_iff.1 h))⟩
      have hD' := ih _ (hN ▸ card_vertices_faceDeletion_lt hv) hΓ₁ hA₁ hvc
        (fun h => hTΓ (mem_faceDeletion.1 h).1)
        (fun u hu => hvT' _ (erase_subset _ _) (hbT u hu)) rfl
      rw [coneFacets_eq_union (m := n) (F := {v}) hA hdisj (by simp), union_right_comm]
      refine .glue (singleton_nonempty v) (by simp) (by simp) hD'
        (facetDecomposable_coneFacets_of_card hΓ₂ hA₂ (by omega) hL) ?_ ?_ ?_
      · intro H hH
        rcases mem_union.1 hH with hH | hH
        · exact not_subset_of_mem_coneFacets_faceDeletion hA hdisj hH
        · obtain ⟨S, hS, rfl⟩ := mem_image.1 hH
          intro h
          rcases mem_union.1 (singleton_subset_iff.1 h) with h | h
          exacts [hvA (hXA S hS h), hvmem h]
      · exact fun G hG => disjoint_of_mem_coneFacets_faceLink hA hdisj hG
      · intro G hG f hf
        rw [mem_singleton.1 hf, erase_singleton, union_empty]
        obtain ⟨H, h1, h2⟩ := hbd G (sdiff_mem_faceDeletion hΓ hA hG) (card_eq_of_mem_coneFacets hG)
        exact ⟨H, mem_union_left _ h1, h2⟩

/-- **Adding faces to the base for `n ≤ #A + 2`.** Let the graph of `Γ` be connected and let `K` be
a complex that contains `Γ` and has the same vertices. Then the coning of `Γ` can be extended to the
coning of `K` through vertex decomposable complexes, one facet at a time. -/
theorem extends_coneFacets_of_connected (hΓ : IsLowerSet (Γ : Set (Finset V)))
    (hK : IsLowerSet (K : Set (Finset V))) (hA : ∀ S ∈ K, Disjoint S A) (hΓK : Γ ⊆ K)
    (hv : ∀ v, {v} ∈ K → {v} ∈ Γ) (hn : n ≤ #A + 2) (hc : GraphConnected Γ) (h0 : ∅ ∈ Γ) :
    FacetExtends (FacetDecomposable 0 n) (coneFacets n Γ A) (coneFacets n K A) := by
  induction hN : #(K \ Γ) using Nat.strong_induction_on generalizing Γ with
  | _ N ih =>
    by_cases h : Γ = K
    · rw [h]
      exact .refl _ _
    obtain ⟨T, hTK, hTΓ, hbT, hins⟩ := exists_insert_isLowerSet hΓ hK hΓK h
    have hA' : ∀ S ∈ Γ, Disjoint S A := fun S hS => hA S (hΓK hS)
    have hT : 2 ≤ #T := by
      by_contra hcon
      rcases T.eq_empty_or_nonempty with rfl | h1
      · exact hTΓ h0
      · obtain ⟨u, rfl⟩ := card_eq_one.1 (le_antisymm (by omega) h1.card_pos)
        exact hTΓ (hv u hTK)
    have hsub : insert T Γ ⊆ K := insert_subset hTK hΓK
    refine (extends_coneFacets_insert_face (fun S hS => hA S (hsub hS)) fun m X hm hXA hX =>
      facetDecomposable_coneFacets_union_of_connected hΓ hA' hn hc hT (hA T hTK) hTΓ hbT hX hXA
        hm).trans (ih _ ?_ hins hsub (fun v h => mem_insert_of_mem (hv v h)) ?_
          (mem_insert_of_mem h0) rfl)
    · rw [← hN]
      refine card_lt_card ⟨sdiff_subset_sdiff Subset.rfl (subset_insert _ _), fun h2 => ?_⟩
      exact (mem_sdiff.1 (h2 (mem_sdiff.2 ⟨hTK, hTΓ⟩))).2 (mem_insert_self _ _)
    · intro x y hx hy
      exact Relation.ReflTransGen.mono (fun a b h => mem_insert_of_mem h) _ _
        (hc x y (hv x (hsub hx)) (hv y (hsub hy)))

/-- **The graph of a `k`-decomposable complex of positive dimension is connected** (compare Lemma
3.4 of arXiv:2609.32721). -/
theorem FacetDecomposable.graphConnected (h : FacetDecomposable k n 𝓕) (hn : 2 ≤ n) :
    GraphConnected (facetClosure 𝓕) := by
  have hstep : ∀ {𝓖 : Finset (Finset V)} {H : Finset V} {x y : V}, H ∈ 𝓖 → x ∈ H → y ∈ H →
      Relation.ReflTransGen (fun a b => ({a, b} : Finset V) ∈ facetClosure 𝓖) x y :=
    fun hH hx hy =>
      .single (mem_facetClosure.2 ⟨_, hH, insert_subset hx (singleton_subset_iff.2 hy)⟩)
  suffices ∀ H ∈ 𝓕, ∀ H' ∈ 𝓕, ∀ x ∈ H, ∀ y ∈ H',
      Relation.ReflTransGen (fun a b => ({a, b} : Finset V) ∈ facetClosure 𝓕) x y by
    intro x y hx hy
    obtain ⟨H, h1, h2⟩ := mem_facetClosure.1 hx
    obtain ⟨H', h3, h4⟩ := mem_facetClosure.1 hy
    exact this H h1 H' h3 x (singleton_subset_iff.1 h2) y (singleton_subset_iff.1 h4)
  induction h with
  | single s =>
    intro H hH H' hH' x hx y hy
    rw [mem_singleton] at hH hH'
    subst hH hH'
    exact hstep (mem_singleton_self _) hx hy
  | @glue n m D L F hF hFk hmn hD hL hFD hFL hbd ih _ =>
    have hmono : ∀ {x y},
        Relation.ReflTransGen (fun a b => ({a, b} : Finset V) ∈ facetClosure D) x y →
        Relation.ReflTransGen
          (fun a b => ({a, b} : Finset V) ∈ facetClosure (D ∪ L.image (· ∪ F))) x y :=
      fun h => Relation.ReflTransGen.mono (fun a b hab => by
        obtain ⟨H, h1, h2⟩ := mem_facetClosure.1 hab
        exact mem_facetClosure.2 ⟨H, mem_union_left _ h1, h2⟩) _ _ h
    -- every facet shares a vertex with a member of `D`
    have hcom : ∀ H ∈ D ∪ L.image (· ∪ F), ∃ z ∈ H, ∃ H₀ ∈ D, z ∈ H₀ := by
      intro H hH
      rcases mem_union.1 hH with h1 | h1
      · obtain ⟨z, hz⟩ := card_pos.1 (by rw [hD.card_eq H h1]; omega : 0 < #H)
        exact ⟨z, hz, H, h1, hz⟩
      · obtain ⟨G, hG, rfl⟩ := mem_image.1 h1
        obtain ⟨f, hf⟩ := hF
        obtain ⟨H₀, h2, h3⟩ := hbd G hG f hf
        have h4 : 0 < #(G ∪ F.erase f) := by
          rw [card_union_of_disjoint ((hFL G hG).mono_right (erase_subset _ _)),
            card_erase_of_mem hf, hL.card_eq G hG]
          omega
        obtain ⟨z, hz⟩ := card_pos.1 h4
        exact ⟨z, union_subset_union_right (erase_subset _ _) hz, H₀, h2, h3 hz⟩
    intro H hH H' hH' x hx y hy
    obtain ⟨z, hz, H₀, h1, h2⟩ := hcom H hH
    obtain ⟨z', hz', H₀', h1', h2'⟩ := hcom H' hH'
    exact ((hstep hH hx hz).trans (hmono (ih hn H₀ h1 H₀' h1' z h2 z' h2'))).trans
      (hstep hH' hz' hy)

end TopComb
