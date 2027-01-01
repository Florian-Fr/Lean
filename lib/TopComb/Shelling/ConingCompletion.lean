module

public import TopComb.Shelling.ConingConnected

/-!
# Completing decomposable families of facets with additional vertices

Let `𝓕` be the family of the facets of a pure `k`-decomposable complex, with `n` elements each, and
let `A` be a set of additional vertices with `n ≤ #A + 3`. For the dimension `d = n - 1` this means
that `A` has at least `d - 2` elements. For `k ≥ 1` the family can be extended to the family of all
sets with `n` elements, one facet at a time through `k`-decomposable families.

* `TopComb.FacetDecomposable.extends_coneFacets_of_graph`: if `Γ` is a complex that contains `𝓕` and
  has the same vertices and edges, then `𝓕` can be extended to the coning of `Γ` by `A`. For `k = 1`
  and the largest such `Γ` this is Proposition 4.6 of arXiv:2508.04555.
* `TopComb.extends_coneFacets_insert_edge`: an edge between two vertices with a common neighbour can
  be added to the graph (Lemma 4.5 of arXiv:2508.04555).
* `TopComb.FacetDecomposable.extends_powersetCard`: **the completion theorem** (Theorem 3.6 of
  arXiv:2609.32721, Theorem 4.10 of arXiv:2508.04555 for `k = 1`). The translation to simplicial
  complexes is in `TopComb.Shelling.DecomposableCompletion`.

The proof is the same for all `k ≥ 1`. By induction along the decomposition the complex is extended
to the coning of the clique complex of its graph; for this the links are extended by means of
`TopComb.extends_coneFacets_of_subset` and `TopComb.extends_coneFacets_of_connected`. Then the edges
that are not in the graph are added.

## References

* S. Oh, *Completing shellings with `d - 2` extra vertices*, arXiv:2609.32721.
* A. Ghosal, B. Han, B. Keller, S. Kerr, J. Liu, S. Oh, R. Tang, C. Weng, arXiv:2508.04555,
  Section 4.
-/

@[expose] public section

open Finset

namespace TopComb

variable {V : Type*} [DecidableEq V]
variable {Γ 𝓕 : Finset (Finset V)} {A F T W : Finset V} {n m k : ℕ}

/-! ### From a complex to the coning of a complex with the same graph -/

/-- **The coning of a complex with the same graph.** Let `𝓕` be `k`-decomposable, where `k ≥ 1`, and
let `Γ` be a complex that contains `𝓕` and has the same vertices and edges as the complex generated
by `𝓕`. If `n ≤ #A + 3`, then `𝓕` can be extended to the coning of `Γ` by `A` through
`k`-decomposable families, one facet at a time. -/
theorem FacetDecomposable.extends_coneFacets_of_graph (h : FacetDecomposable k n 𝓕)
    (hΓ : IsLowerSet (Γ : Set (Finset V))) (hA : ∀ T ∈ Γ, Disjoint T A) (h𝓕 : 𝓕 ⊆ Γ)
    (hgr : ∀ T ∈ Γ, #T ≤ 2 → T ∈ facetClosure 𝓕) (hn : n ≤ #A + 3) :
    FacetExtends (FacetDecomposable k n) 𝓕 (coneFacets n Γ A) := by
  induction h generalizing Γ with
  | single s =>
    have h1 : Γ = facetClosure {s} := by
      ext T
      constructor
      · intro hT
        refine mem_facetClosure.2 ⟨s, mem_singleton_self s, fun x hx => ?_⟩
        obtain ⟨H, h1, h2⟩ := mem_facetClosure.1
          (hgr {x} (hΓ (singleton_subset_iff.2 hx) hT) (by simp))
        exact mem_singleton.1 h1 ▸ singleton_subset_iff.1 h2
      · intro hT
        obtain ⟨H, h1, h2⟩ := mem_facetClosure.1 hT
        exact hΓ h2 (h𝓕 h1)
    rw [h1]
    exact (FacetDecomposable.single s).extends_coneFacets fun T hT => hA T (h𝓕 hT)
  | @glue n m D L F hF hFk hmn hD hL hFD hFL hbd ih _ =>
    have hLΓ : ∀ G ∈ L, G ∪ F ∈ Γ := fun G hG =>
      h𝓕 (mem_union_right _ (mem_image_of_mem (· ∪ F) hG))
    have hFA : Disjoint F A := by
      obtain ⟨G, hG⟩ := hL.nonempty
      exact (hA _ (hLΓ G hG)).mono_left subset_union_right
    have hF0 := hF.card_pos
    have hΓ₁ := isLowerSet_faceDeletion (F := F) hΓ
    have hΓ₂ := isLowerSet_faceLink (F := F) hΓ
    have hA₁ : ∀ S ∈ faceDeletion F Γ, Disjoint S A := fun S hS => hA S (mem_faceDeletion.1 hS).1
    have hA₂ : ∀ S ∈ shellingFaceLink F Γ, Disjoint S A := fun S hS =>
      (hA _ (mem_faceLink.1 hS).2).mono_left subset_union_left
    have hD₁ : D ⊆ faceDeletion F Γ := fun H hH =>
      mem_faceDeletion.2 ⟨h𝓕 (mem_union_left _ hH), hFD H hH⟩
    have hL₂ : L ⊆ shellingFaceLink F Γ := fun G hG => mem_faceLink.2 ⟨hFL G hG, hLΓ G hG⟩
    -- the graph of the deletion
    have hgr₁ : ∀ T ∈ faceDeletion F Γ, #T ≤ 2 → T ∈ facetClosure D := by
      intro T hT hT2
      obtain ⟨h1, h2⟩ := mem_faceDeletion.1 hT
      obtain ⟨H, h3, h4⟩ := mem_facetClosure.1 (hgr T h1 hT2)
      rcases mem_union.1 h3 with h3 | h3
      · exact mem_facetClosure.2 ⟨H, h3, h4⟩
      · obtain ⟨G, hG, rfl⟩ := mem_image.1 h3
        obtain ⟨f, hf, hfT⟩ := not_subset.1 h2
        obtain ⟨H, hH, h5⟩ := hbd G hG f hf
        refine mem_facetClosure.2 ⟨H, hH, fun x hx => h5 ?_⟩
        rcases mem_union.1 (h4 hx) with h6 | h6
        · exact mem_union_left _ h6
        · exact mem_union_right _ (mem_erase.2 ⟨fun h7 => hfT (h7 ▸ hx), h6⟩)
    have hD' := ih hΓ₁ hA₁ hD₁ hgr₁ hn
    have hFD' : ∀ H ∈ coneFacets n (faceDeletion F Γ) A, ¬ F ⊆ H := fun H hH =>
      not_subset_of_mem_coneFacets_faceDeletion hA hFA hH
    have h1 := FacetDecomposable.extends_deletion hF hFk hmn hD' hL hFD' hFL hbd
    rw [coneFacets_eq_union hA hFA hmn]
    refine h1.trans (FacetDecomposable.extends_link hF hFk hmn (hD'.prop hD) ?_ hFD'
      (fun G hG => disjoint_of_mem_coneFacets_faceLink hA hFA hG) ?_)
    · -- the extension of the link
      have hLA : ∀ T ∈ L, Disjoint T A := fun T hT => hA₂ T (hL₂ hT)
      have hcl : facetClosure L ⊆ shellingFaceLink F Γ := fun T hT => by
        obtain ⟨H, h1, h2⟩ := mem_facetClosure.1 hT
        exact hΓ₂ h2 (hL₂ h1)
      have h2 := hL.extends_coneFacets hLA
      refine h2.trans ?_
      by_cases hm : m ≤ #A + 1
      · exact (extends_coneFacets_of_subset isLowerSet_facetClosure hΓ₂ hA₂ hcl hm
          (hL.nonempty.mono h2.subset)).mono fun X hX => hX.mono (Nat.zero_le k)
      · have hF1 : #F = 1 := by omega
        obtain ⟨w, rfl⟩ := card_eq_one.1 hF1
        refine (extends_coneFacets_of_connected isLowerSet_facetClosure hΓ₂ hA₂ hcl ?_ (by omega)
          (hL.graphConnected (by omega)) ?_).mono fun X hX => hX.mono (Nat.zero_le k)
        · intro v hv
          obtain ⟨h3, h4⟩ := mem_faceLink.1 hv
          have hvw : v ≠ w := disjoint_singleton.1 h3
          obtain ⟨H, h5, h6⟩ := mem_facetClosure.1 (hgr _ h4 (by
            rw [card_union_of_disjoint h3]
            simp))
          rcases mem_union.1 h5 with h5 | h5
          · exact absurd (subset_union_right.trans h6) (hFD H h5)
          · obtain ⟨G, hG, rfl⟩ := mem_image.1 h5
            refine mem_facetClosure.2 ⟨G, hG, singleton_subset_iff.2 ?_⟩
            have := h6 (mem_union_left _ (mem_singleton_self v))
            exact (mem_union.1 this).resolve_right fun h => hvw (mem_singleton.1 h)
        · obtain ⟨G, hG⟩ := hL.nonempty
          exact mem_facetClosure.2 ⟨G, hG, empty_subset _⟩
    · -- the boundary of the shedding face
      intro G hG f hf
      have hGF := disjoint_of_mem_coneFacets_faceLink hA hFA hG
      obtain ⟨h3, h4⟩ := (mem_coneFacets hA₂).1 hG
      obtain ⟨h5, h6⟩ := mem_faceLink.1 h3
      have hsd : (G ∪ F.erase f) \ A = G \ A ∪ F.erase f := by
        rw [union_sdiff_distrib,
          sdiff_eq_self_of_disjoint (hFA.mono_left (erase_subset _ _))]
      have hQ : (G ∪ F.erase f) \ A ∈ faceDeletion F Γ := by
        refine mem_faceDeletion.2 ⟨hsd ▸ hΓ (union_subset_union_right (erase_subset _ _)) h6,
          fun h7 => ?_⟩
        rcases mem_union.1 (mem_sdiff.1 (h7 hf)).1 with h8 | h8
        · exact disjoint_left.1 hGF h8 hf
        · exact notMem_erase f F h8
      have hcard : #(G ∪ F.erase f) + 1 = n := by
        rw [card_union_of_disjoint (hGF.mono_right (erase_subset _ _)), h4, card_erase_of_mem hf]
        omega
      suffices ∃ T ∈ faceDeletion F Γ, (G ∪ F.erase f) \ A ⊆ T ∧ n ≤ #T + #A by
        obtain ⟨T, h7, h8, h9⟩ := this
        obtain ⟨H, h10, h11, -⟩ := exists_mem_coneFacets hΓ₁ hA₁ h7
          ((sdiff_le_iff.1 h8).trans (union_comm _ _).subset) (by omega) h9
        exact ⟨H, h10, h11⟩
      rcases Nat.lt_or_ge 2 #((G ∪ F.erase f) \ A) with h7 | h7
      · exact ⟨_, hQ, Subset.rfl, by omega⟩
      · obtain ⟨H, h8, h9⟩ := mem_facetClosure.1 (hgr₁ _ hQ h7)
        exact ⟨H, hD₁ h8, h9, by rw [hD.card_eq H h8]; omega⟩

/-! ### Adding edges to a flag complex -/

/-- The faces after adding the edge `ab` to the graph of a flag complex `Γ` on `W`. -/
def insertEdge (W : Finset V) (a b : V) (Γ : Finset (Finset V)) : Finset (Finset V) :=
  Γ ∪ {T ∈ W.powerset | a ∈ T ∧ b ∈ T ∧ T.erase a ∈ Γ ∧ T.erase b ∈ Γ}

theorem mem_insertEdge {a b : V} : T ∈ insertEdge W a b Γ ↔
    T ∈ Γ ∨ T ⊆ W ∧ a ∈ T ∧ b ∈ T ∧ T.erase a ∈ Γ ∧ T.erase b ∈ Γ := by
  rw [insertEdge, mem_union, mem_filter, mem_powerset]

theorem isLowerSet_insertEdge {a b : V} (hΓ : IsLowerSet (Γ : Set (Finset V))) :
    IsLowerSet (insertEdge W a b Γ : Set (Finset V)) := by
  intro S T hTS hS
  have hTS' : T ⊆ S := hTS
  rcases mem_insertEdge.1 (mem_coe.1 hS) with hS | ⟨h1, h2, h3, h4, h5⟩
  · exact mem_coe.2 (mem_insertEdge.2 (.inl (hΓ hTS hS)))
  · refine mem_coe.2 (mem_insertEdge.2 ?_)
    by_cases ha : a ∈ T
    · by_cases hb : b ∈ T
      · exact .inr ⟨hTS'.trans h1, ha, hb, hΓ (erase_subset_erase a hTS') h4,
          hΓ (erase_subset_erase b hTS') h5⟩
      · exact .inl (hΓ (subset_erase.2 ⟨hTS', hb⟩) h5)
    · exact .inl (hΓ (subset_erase.2 ⟨hTS', ha⟩) h4)

/-- **Adding an edge** (Lemma 4.5 of arXiv:2508.04555). Let `ab` be a pair of vertices of `Γ` with a
common neighbour `c` that is not an edge, and suppose that every face of `Γ` with at most two
elements is contained in a face with three elements. If `n ≤ #A + 3`, then the coning of `Γ` can be
extended to the coning of the complex with the edge `ab`, one facet at a time and through
`k`-decomposable families, for `k ≥ 1`. The shedding face is `ab`. -/
theorem extends_coneFacets_insertEdge (hk : 1 ≤ k) (hΓ : IsLowerSet (Γ : Set (Finset V)))
    (hWA : Disjoint W A) (hW : ∀ T ∈ Γ, T ⊆ W) (h3 : 3 ≤ n) (hn : n ≤ #A + 3)
    (hpure : ∀ T ∈ Γ, #T ≤ 2 → ∃ T' ∈ Γ, T ⊆ T' ∧ #T' = 3) {a b c : V}
    (hab : ({a, b} : Finset V) ∉ Γ) (hac : {a, c} ∈ Γ) (hbc : {b, c} ∈ Γ) (hne : a ≠ b)
    (h : FacetDecomposable k n (coneFacets n Γ A)) :
    FacetExtends (FacetDecomposable k n) (coneFacets n Γ A)
      (coneFacets n (insertEdge W a b Γ) A) := by
  have hΓ' := isLowerSet_insertEdge (W := W) (a := a) (b := b) hΓ
  have hW' : ∀ T ∈ insertEdge W a b Γ, T ⊆ W := fun T hT =>
    (mem_insertEdge.1 hT).elim (hW T) fun h => h.1
  have hA : ∀ T ∈ insertEdge W a b Γ, Disjoint T A := fun T hT => hWA.mono_left (hW' T hT)
  have hA' : ∀ T ∈ Γ, Disjoint T A := fun T hT => hWA.mono_left (hW T hT)
  have haW : a ∈ W := hW _ hac (mem_insert_self _ _)
  have hbW : b ∈ W := hW _ hbc (mem_insert_self _ _)
  have hcW : c ∈ W := hW _ hac (mem_insert_of_mem (mem_singleton_self _))
  have hFA : Disjoint ({a, b} : Finset V) A :=
    hWA.mono_left (insert_subset haW (singleton_subset_iff.2 hbW))
  have hca : c ≠ a := fun h => hab (by rw [pair_comm, ← h]; exact hbc)
  have hcb : c ≠ b := fun h => hab (h ▸ hac)
  have hdel : faceDeletion {a, b} (insertEdge W a b Γ) = Γ := by
    ext T
    rw [mem_faceDeletion, mem_insertEdge]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd (insert_subset h1.2.1 (singleton_subset_iff.2 h1.2.2.1)) h2
    · exact fun hT => ⟨.inl hT, fun h1 => hab (hΓ h1 hT)⟩
  have hF2 : #({a, b} : Finset V) = 2 := card_pair hne
  have h1 : #(∅ : Finset V) = 0 := card_empty
  have hc₂ : {c} ∈ shellingFaceLink {a, b} (insertEdge W a b Γ) := by
    refine mem_faceLink.2 ⟨?_, mem_insertEdge.2 (.inr ⟨?_, ?_, ?_, ?_, ?_⟩)⟩
    · simp [hca, hcb]
    · exact union_subset (singleton_subset_iff.2 hcW)
        (insert_subset haW (singleton_subset_iff.2 hbW))
    · simp
    · simp
    · refine hΓ (a := {b, c}) (fun x hx => ?_) hbc
      simp only [mem_erase, mem_union, mem_singleton, mem_insert] at hx ⊢
      tauto
    · refine hΓ (a := {a, c}) (fun x hx => ?_) hac
      simp only [mem_erase, mem_union, mem_singleton, mem_insert] at hx ⊢
      tauto
  have hA₂ : ∀ S ∈ shellingFaceLink {a, b} (insertEdge W a b Γ), Disjoint S A := fun S hS =>
    (hA _ (mem_faceLink.1 hS).2).mono_left subset_union_left
  rw [coneFacets_eq_union (m := n - 2) hA hFA (by omega), hdel]
  refine h.extends_glue (insert_nonempty _ _) (by omega) (by omega)
    ((facetDecomposable_coneFacets_of_card (isLowerSet_faceLink hΓ') hA₂ (by omega)
      (coneFacets_nonempty (isLowerSet_faceLink hΓ') hA₂ hc₂ (by simp; omega))).mono
        (Nat.zero_le k)) ?_ ?_ ?_
  · intro H hH h1
    refine hab (hΓ ?_ ((mem_coneFacets hA').1 hH).1)
    exact fun x hx => mem_sdiff.2 ⟨h1 hx, disjoint_left.1 hFA hx⟩
  · exact fun G hG => disjoint_of_mem_coneFacets_faceLink hA hFA hG
  · intro G hG f hf
    have hGF := disjoint_of_mem_coneFacets_faceLink hA hFA hG
    obtain ⟨h3, h4⟩ := (mem_coneFacets hA₂).1 hG
    obtain ⟨h5, h6⟩ := mem_faceLink.1 h3
    have hsd : (G ∪ ({a, b} : Finset V).erase f) \ A = (G \ A ∪ {a, b}).erase f := by
      rw [union_sdiff_distrib,
        sdiff_eq_self_of_disjoint (hFA.mono_left (erase_subset _ _)), erase_union_distrib,
        erase_eq_of_notMem (disjoint_right.1 h5 hf)]
    have hQ : (G ∪ ({a, b} : Finset V).erase f) \ A ∈ Γ := by
      rw [hsd]
      rcases mem_insertEdge.1 h6 with h7 | ⟨-, -, -, h7, h8⟩
      · exact hΓ (erase_subset _ _) h7
      · rcases mem_insert.1 hf with rfl | hf
        exacts [h7, mem_singleton.1 hf ▸ h8]
    have hcard : #(G ∪ ({a, b} : Finset V).erase f) + 1 = n := by
      rw [card_union_of_disjoint (hGF.mono_right (erase_subset _ _)), h4, card_erase_of_mem hf]
      omega
    suffices ∃ T ∈ Γ, (G ∪ ({a, b} : Finset V).erase f) \ A ⊆ T ∧ n ≤ #T + #A by
      obtain ⟨T, h7, h8, h9⟩ := this
      obtain ⟨H, h10, h11, -⟩ := exists_mem_coneFacets hΓ hA' h7
        ((sdiff_le_iff.1 h8).trans (union_comm _ _).subset) (by omega) h9
      exact ⟨H, h10, h11⟩
    rcases Nat.lt_or_ge 2 #((G ∪ ({a, b} : Finset V).erase f) \ A) with h7 | h7
    · exact ⟨_, hQ, Subset.rfl, by omega⟩
    · obtain ⟨T, h8, h9, h10⟩ := hpure _ hQ h7
      exact ⟨T, h8, h9, by omega⟩

/-! ### The completion -/

/-- In a connected graph that is not complete there are two vertices with a common neighbour that
are not joined by an edge. -/
theorem GraphConnected.exists_common_neighbor (h : GraphConnected Γ) {x y : V} (hx : {x} ∈ Γ)
    (hy : {y} ∈ Γ) (hxy : ({x, y} : Finset V) ∉ Γ) :
    ∃ a b c, ({a, b} : Finset V) ∉ Γ ∧ {a, c} ∈ Γ ∧ {b, c} ∈ Γ := by
  by_contra hcon
  push Not at hcon
  refine hxy ?_
  have h1 := h x y hx hy
  clear hxy hy
  induction h1 with
  | refl => rwa [pair_eq_singleton]
  | @tail b c _ hbc ih =>
    by_contra h2
    exact hcon x c b h2 ih (by rwa [pair_comm])

/-- The coning of a flag complex with a connected graph can be completed. -/
theorem extends_coneFacets_of_flag (hk : 1 ≤ k) (hΓ : IsLowerSet (Γ : Set (Finset V)))
    (hWA : Disjoint W A) (hW : ∀ T ∈ Γ, T ⊆ W) (hWΓ : ∀ v ∈ W, {v} ∈ Γ) (h3 : 3 ≤ n)
    (hn : n ≤ #A + 3) (hpure : ∀ T ∈ Γ, #T ≤ 2 → ∃ T' ∈ Γ, T ⊆ T' ∧ #T' = 3)
    (hflag : ∀ T ⊆ W, (∀ x ∈ T, ∀ y ∈ T, ({x, y} : Finset V) ∈ Γ) → T ∈ Γ)
    (hc : GraphConnected Γ) (h : FacetDecomposable k n (coneFacets n Γ A)) :
    FacetExtends (FacetDecomposable k n) (coneFacets n Γ A) ((W ∪ A).powersetCard n) := by
  induction hN : #(W.powerset \ Γ) using Nat.strong_induction_on generalizing Γ with
  | _ N ih =>
    by_cases hall : ∀ x ∈ W, ∀ y ∈ W, ({x, y} : Finset V) ∈ Γ
    · have h1 : Γ = W.powerset := by
        ext T
        rw [mem_powerset]
        exact ⟨hW T, fun hT => hflag T hT fun x hx y hy => hall x (hT hx) y (hT hy)⟩
      rw [h1, coneFacets_powerset hWA]
      exact .refl _ _
    push Not at hall
    obtain ⟨x, hx, y, hy, hxy⟩ := hall
    obtain ⟨a, b, c, hab, hac, hbc⟩ := hc.exists_common_neighbor (hWΓ x hx) (hWΓ y hy) hxy
    have haW : a ∈ W := hW _ hac (mem_insert_self _ _)
    have hbW : b ∈ W := hW _ hbc (mem_insert_self _ _)
    have hcW : c ∈ W := hW _ hac (mem_insert_of_mem (mem_singleton_self _))
    have hne : a ≠ b := fun h => hab (by rw [h, pair_eq_singleton]; exact hWΓ b hbW)
    have hsub : Γ ⊆ insertEdge W a b Γ := subset_union_left
    have h1 := extends_coneFacets_insertEdge hk hΓ hWA hW h3 hn hpure hab hac hbc hne h
    have habc : ({a, b, c} : Finset V) ∈ insertEdge W a b Γ := by
      refine mem_insertEdge.2 (.inr ⟨?_, by simp, by simp, ?_, ?_⟩)
      · simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨haW, hbW, hcW⟩
      · refine hΓ (a := {b, c}) (fun x hx => ?_) hbc
        simp only [mem_erase, mem_singleton, mem_insert] at hx ⊢
        tauto
      · refine hΓ (a := {a, c}) (fun x hx => ?_) hac
        simp only [mem_erase, mem_singleton, mem_insert] at hx ⊢
        tauto
    have hsub3 : ({a, b} : Finset V) ⊆ {a, b, c} :=
      insert_subset_insert a (singleton_subset_iff.2 (mem_insert_self _ _))
    have hab' : ({a, b} : Finset V) ∈ insertEdge W a b Γ := isLowerSet_insertEdge hΓ hsub3 habc
    refine h1.trans (ih _ ?_ (isLowerSet_insertEdge hΓ) (fun T hT => ?_)
      (fun v hv => hsub (hWΓ v hv)) ?_ ?_ ?_ (h1.prop h) rfl)
    · rw [← hN]
      refine card_lt_card ⟨sdiff_subset_sdiff Subset.rfl hsub, fun h2 => ?_⟩
      refine (mem_sdiff.1 (h2 (mem_sdiff.2 ⟨mem_powerset.2 ?_, hab⟩))).2 hab'
      exact insert_subset haW (singleton_subset_iff.2 hbW)
    · exact (mem_insertEdge.1 hT).elim (hW T) fun h => h.1
    · intro T hT hT2
      rcases mem_insertEdge.1 hT with h2 | ⟨-, h2, h3, -⟩
      · obtain ⟨T', h4, h5⟩ := hpure T h2 hT2
        exact ⟨T', hsub h4, h5⟩
      · have h4 : ({a, b} : Finset V) = T :=
          eq_of_subset_of_card_le (insert_subset h2 (singleton_subset_iff.2 h3))
            (by rw [card_pair hne]; exact hT2)
        refine ⟨{a, b, c}, habc, ?_, card_eq_three.2 ⟨a, b, c, hne, ?_, ?_, rfl⟩⟩
        · rw [← h4]
          exact hsub3
        · rintro rfl
          exact hab (by rwa [pair_comm])
        · rintro rfl
          exact hab hac
    · intro T hT hpairs
      have key : ∀ S ⊆ T, ¬ (a ∈ S ∧ b ∈ S) → S ∈ Γ := by
        intro S hS hnot
        refine hflag S (hS.trans hT) fun x hx y hy => ?_
        rcases mem_insertEdge.1 (hpairs x (hS hx) y (hS hy)) with h2 | ⟨-, h2, h3, -⟩
        · exact h2
        · refine absurd ⟨?_, ?_⟩ hnot
          · rcases mem_insert.1 h2 with rfl | h2
            exacts [hx, mem_singleton.1 h2 ▸ hy]
          · rcases mem_insert.1 h3 with rfl | h3
            exacts [hx, mem_singleton.1 h3 ▸ hy]
      by_cases h2 : a ∈ T ∧ b ∈ T
      · exact mem_insertEdge.2 (.inr ⟨hT, h2.1, h2.2,
          key _ (erase_subset _ _) fun h => notMem_erase a T h.1,
          key _ (erase_subset _ _) fun h => notMem_erase b T h.2⟩)
      · exact hsub (key T Subset.rfl h2)
    · intro x y hx hy
      have hxW : x ∈ W := (mem_insertEdge.1 hx).elim (fun h => singleton_subset_iff.1 (hW _ h))
        fun h => singleton_subset_iff.1 h.1
      have hyW : y ∈ W := (mem_insertEdge.1 hy).elim (fun h => singleton_subset_iff.1 (hW _ h))
        fun h => singleton_subset_iff.1 h.1
      exact Relation.ReflTransGen.mono (fun a b h => hsub h) _ _ (hc x y (hWΓ x hxW) (hWΓ y hyW))

/-- **The completion theorem for families of facets** (Theorem 3.6 of arXiv:2609.32721). Let `𝓕` be
the family of the facets of a `k`-decomposable complex with vertex set `W`, where `k ≥ 1` and the
facets have `n ≥ 3` elements, and let `A` be a set of additional vertices with `n ≤ #A + 3`. Then
`𝓕` can be extended to the family of all subsets of `W ∪ A` with `n` elements by adding one set at a
time through `k`-decomposable families. -/
theorem FacetDecomposable.extends_powersetCard (hk : 1 ≤ k) (h3 : 3 ≤ n)
    (h : FacetDecomposable k n 𝓕) (hA : Disjoint (𝓕.biUnion id) A) (hn : n ≤ #A + 3) :
    FacetExtends (FacetDecomposable k n) 𝓕 ((𝓕.biUnion id ∪ A).powersetCard n) := by
  set W := 𝓕.biUnion id with hWdef
  -- the clique complex of the graph of `𝓕`
  let Γ : Finset (Finset V) :=
    {T ∈ W.powerset | ∀ x ∈ T, ∀ y ∈ T, ({x, y} : Finset V) ∈ facetClosure 𝓕}
  have hmem : ∀ T, T ∈ Γ ↔ T ⊆ W ∧ ∀ x ∈ T, ∀ y ∈ T, ({x, y} : Finset V) ∈ facetClosure 𝓕 :=
    fun T => by rw [mem_filter, mem_powerset]
  have hcl : facetClosure 𝓕 ⊆ Γ := fun T hT => by
    obtain ⟨H, h1, h2⟩ := mem_facetClosure.1 hT
    refine (hmem T).2 ⟨h2.trans (subset_biUnion_of_mem id h1), fun x hx y hy => ?_⟩
    exact mem_facetClosure.2 ⟨H, h1, insert_subset (h2 hx) (singleton_subset_iff.2 (h2 hy))⟩
  have h𝓕 : 𝓕 ⊆ Γ := fun H hH => hcl (mem_facetClosure.2 ⟨H, hH, Subset.rfl⟩)
  have hΓ : IsLowerSet (Γ : Set (Finset V)) := fun S T hTS hS => by
    obtain ⟨h1, h2⟩ := (hmem S).1 (mem_coe.1 hS)
    exact mem_coe.2 ((hmem T).2 ⟨Subset.trans hTS h1, fun x hx y hy => h2 x (hTS hx) y (hTS hy)⟩)
  have hW : ∀ T ∈ Γ, T ⊆ W := fun T hT => ((hmem T).1 hT).1
  have hgr : ∀ T ∈ Γ, #T ≤ 2 → T ∈ facetClosure 𝓕 := by
    intro T hT hT2
    obtain ⟨h1, h2⟩ := (hmem T).1 hT
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · obtain ⟨H, hH⟩ := h.nonempty
      exact mem_facetClosure.2 ⟨H, hH, empty_subset _⟩
    · rcases (T.erase x).eq_empty_or_nonempty with h4 | ⟨y, hy⟩
      · refine isLowerSet_facetClosure (a := {x, x}) (fun z hz => ?_) (h2 x hx x hx)
        by_contra hzx
        have : z ∈ T.erase x := mem_erase.2 ⟨fun h => hzx (by simp [h]), hz⟩
        rw [h4] at this
        simp at this
      · obtain ⟨hyx, hyT⟩ := mem_erase.1 hy
        rw [← eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.2 hyT))
          (by rw [card_pair hyx.symm]; exact hT2)]
        exact h2 x hx y hyT
  have h1 := h.extends_coneFacets_of_graph hΓ (fun T hT => hA.mono_left (hW T hT)) h𝓕 hgr hn
  refine h1.trans (extends_coneFacets_of_flag hk hΓ hA hW (fun v hv => ?_) h3 hn ?_
    (fun T hT hp => ?_) ?_ (h1.prop h))
  · obtain ⟨H, h4, h5⟩ := mem_biUnion.1 hv
    exact hcl (mem_facetClosure.2 ⟨H, h4, singleton_subset_iff.2 h5⟩)
  · intro T hT hT2
    obtain ⟨H, h4, h5⟩ := mem_facetClosure.1 (hgr T hT hT2)
    obtain ⟨T', h6, h7, h8⟩ := exists_subsuperset_card_eq h5 (n := 3) (by omega)
      (h.card_eq H h4 ▸ h3)
    exact ⟨T', hcl (mem_facetClosure.2 ⟨H, h4, h7⟩), h6, h8⟩
  · refine (hmem T).2 ⟨hT, fun x hx y hy => hgr _ (hp x hx y hy) ?_⟩
    exact (card_insert_le _ _).trans (by simp)
  · intro x y hx hy
    exact Relation.ReflTransGen.mono (fun a b h => hcl h) _ _
      (h.graphConnected (by omega) x y (hgr _ hx (by simp)) (hgr _ hy (by simp)))

end TopComb
