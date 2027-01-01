module

public import TopComb.Shelling.Coning

/-!
# Adding faces to the base of a coning

Let `Γ` be a finite simplicial complex, given by the family of its faces with the empty face, and
`A` a finite set that is disjoint from the faces. If `A` has enough elements, then faces can be
added to `Γ` such that the facets of the coning are added one at a time and every complex that
occurs is vertex decomposable. As before, `n` is the number of elements of a facet of the coning.

* `TopComb.extends_coneFacets_of_subset`: this holds if `n ≤ #A + 1`, for all complexes `Γ ⊆ K`.
* `TopComb.facetDecomposable_coneFacets_union`: the families that occur when one face is added.

The case `n ≤ #A + 2` for complexes with a connected graph is in `TopComb.Shelling.ConingConnected`.

## References

* S. Oh, *Completing shellings with `d - 2` extra vertices*, arXiv:2609.32721.
* A. Ghosal, B. Han, B. Keller, S. Kerr, J. Liu, S. Oh, R. Tang, C. Weng, arXiv:2508.04555,
  Section 4.
-/

@[expose] public section

open Finset

namespace TopComb

variable {V : Type*} [DecidableEq V]
variable {Γ K X : Finset (Finset V)} {A T : Finset V} {n m k : ℕ} {v : V}

/-! ### Faces of the base and facets of the coning -/

/-- The facets of the coning that are added together with the face `T` of the base. -/
theorem coneFacets_insert (hA : ∀ S ∈ insert T Γ, Disjoint S A) (hmn : m + #T = n) :
    coneFacets n (insert T Γ) A = coneFacets n Γ A ∪ (A.powersetCard m).image (· ∪ T) := by
  have hTA := hA T (mem_insert_self _ _)
  ext G
  rw [mem_coneFacets hA, mem_union, mem_coneFacets fun S hS => hA S (mem_insert_of_mem hS),
    mem_insert, or_and_right, or_comm]
  refine or_congr_right ?_
  rw [mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨G ∩ A, mem_powersetCard.2 ⟨inter_subset_right, ?_⟩, ?_⟩
    · have := card_sdiff_add_card_inter G A
      rw [h1] at this
      omega
    · rw [← h1, union_comm, sdiff_union_inter]
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hS
    refine ⟨?_, ?_⟩
    · rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 h1, empty_union,
        sdiff_eq_self_of_disjoint hTA]
    · rw [card_union_of_disjoint (hTA.symm.mono_left h1), h2, hmn]

/-- A face with more than `n` elements does not contribute to the coning. -/
theorem coneFacets_insert_of_lt (hA : ∀ S ∈ insert T Γ, Disjoint S A) (hn : n < #T) :
    coneFacets n (insert T Γ) A = coneFacets n Γ A := by
  ext G
  rw [mem_coneFacets hA, mem_coneFacets fun S hS => hA S (mem_insert_of_mem hS), mem_insert]
  refine and_congr_left fun hG => or_iff_right ?_
  rintro rfl
  have := card_le_card (sdiff_subset : G \ A ⊆ G)
  omega

/-- Extensions by the members of a decomposable family, joined with a set `T`. -/
theorem extends_union_image {P : Finset (Finset V) → Prop} {B Y : Finset (Finset V)}
    (hY : FacetDecomposable k m Y)
    (h : ∀ X ⊆ Y, FacetDecomposable k m X → P (B ∪ X.image (· ∪ T))) :
    FacetExtends P B (B ∪ Y.image (· ∪ T)) := by
  obtain ⟨t, ht, htY⟩ := hY.exists_extends
  have h1 : B ∪ ({t} : Finset (Finset V)).image (· ∪ T) = insert (t ∪ T) B := by
    rw [image_singleton, union_comm, insert_eq]
  have h2 : FacetExtends P B (B ∪ ({t} : Finset (Finset V)).image (· ∪ T)) := by
    rw [h1]
    exact FacetExtends.insert _
      (h1 ▸ h {t} (singleton_subset_iff.2 ht) (.of_card (hY.card_eq t ht)))
  refine h2.trans (htY.map (Φ := fun X => B ∪ X.image (· ∪ T)) (φ := (· ∪ T)) (fun s X => ?_)
    fun X hX _ hXY => h X hXY hX)
  rw [image_insert, union_insert]

/-- A vertex of the base makes sets with `n - 1` elements extendable for `n ≤ #A + 1`. -/
theorem exists_mem_coneFacets_of_vertex (hΓ : IsLowerSet (Γ : Set (Finset V)))
    (hA : ∀ T ∈ Γ, Disjoint T A) (hn : n ≤ #A + 1) (hv : {v} ∈ Γ) {Q : Finset V}
    (hQ : Q \ A ∈ Γ) (hQn : #Q + 1 = n) : ∃ H ∈ coneFacets n Γ A, Q ⊆ H := by
  suffices ∃ T ∈ Γ, Q \ A ⊆ T ∧ n ≤ #T + #A by
    obtain ⟨T, h7, h8, h9⟩ := this
    obtain ⟨H, h10, h11, -⟩ := exists_mem_coneFacets hΓ hA h7
      ((sdiff_le_iff.1 h8).trans (union_comm _ _).subset) (by omega) h9
    exact ⟨H, h10, h11⟩
  rcases (Q \ A).eq_empty_or_nonempty with h | h
  · exact ⟨{v}, hv, h ▸ empty_subset _, by rw [card_singleton]; omega⟩
  · have := h.card_pos
    exact ⟨Q \ A, hQ, Subset.rfl, by omega⟩

/-! ### Many cone vertices -/

/-- For `n ≤ #A + 1` every coning is vertex decomposable (Lemma 2.12 of arXiv:2609.32721 for
`k = 0`). -/
theorem facetDecomposable_coneFacets_of_card (hΓ : IsLowerSet (Γ : Set (Finset V)))
    (hA : ∀ T ∈ Γ, Disjoint T A) (hn : n ≤ #A + 1) (hne : (coneFacets n Γ A).Nonempty) :
    FacetDecomposable 0 n (coneFacets n Γ A) := by
  refine facetDecomposable_coneFacets (W := Γ.biUnion id) (j := 1) hΓ
    ((disjoint_biUnion_left _ _ _).2 hA) (fun T hT => subset_biUnion_of_mem id hT) ?_ hn hne
  intro T hT hT1
  rcases T.eq_empty_or_nonempty with rfl | hT0
  · exact empty_mem_of_coneFacets_nonempty hΓ hA hne
  · obtain ⟨x, rfl⟩ := card_eq_one.1 (le_antisymm hT1 hT0.card_pos)
    obtain ⟨S, hS, hxS⟩ := mem_biUnion.1 (singleton_subset_iff.1 hT)
    exact hΓ (singleton_subset_iff.2 hxS) hS

/-- The link and the deletion of a vertex `v` of `T` in the complex that is obtained from the coning
of `Γ` by adding facets with the face `T`. -/
theorem coneFacets_union_image_eq (hA : ∀ T ∈ Γ, Disjoint T A) (hvA : v ∉ A) (hv : v ∈ T) :
    coneFacets (n + 1) Γ A ∪ X.image (· ∪ T) = coneFacets (n + 1) (faceDeletion {v} Γ) A ∪
      (coneFacets n (shellingFaceLink {v} Γ) A ∪ X.image (· ∪ T.erase v)).image (· ∪ {v}) := by
  rw [coneFacets_eq_union (m := n) (F := {v}) hA (disjoint_singleton_left.2 hvA) (by simp),
    union_assoc, image_union, image_image]
  congr 2
  refine image_congr fun S _ => ?_
  change S ∪ T = S ∪ T.erase v ∪ {v}
  rw [union_assoc, union_comm (T.erase v)]
  congr 1
  exact (insert_erase hv).symm

theorem faceLink_eq_empty (hΓ : IsLowerSet (Γ : Set (Finset V))) (hv : {v} ∉ Γ) :
    shellingFaceLink {v} Γ = ∅ :=
  eq_empty_of_forall_notMem fun _ hS => hv (hΓ subset_union_right (mem_faceLink.1 hS).2)

/-- **Partial additions of a face to the base** for `n ≤ #A + 1`. Let `T` be a minimal nonface of
`Γ`. If some of the facets `S ∪ T`, `S ⊆ A`, are added to the coning of `Γ`, where the sets `S` form
a vertex decomposable family, then the result is vertex decomposable. -/
theorem facetDecomposable_coneFacets_union (hΓ : IsLowerSet (Γ : Set (Finset V)))
    (hA : ∀ S ∈ Γ, Disjoint S A) (hn : n ≤ #A + 1) (hne : (coneFacets n Γ A).Nonempty)
    (hT : T.Nonempty) (hTA : Disjoint T A) (hTΓ : T ∉ Γ) (hbT : ∀ v ∈ T, T.erase v ∈ Γ)
    (hX : FacetDecomposable 0 m X) (hXA : ∀ S ∈ X, S ⊆ A) (hmn : m + #T = n) :
    FacetDecomposable 0 n (coneFacets n Γ A ∪ X.image (· ∪ T)) := by
  obtain ⟨c, hc⟩ : ∃ c, #T = c + 1 := ⟨#T - 1, by have := hT.card_pos; omega⟩
  induction c generalizing Γ T n with
  | zero =>
    obtain ⟨v, rfl⟩ := card_eq_one.1 hc
    refine .glue hT (by simp) hmn (facetDecomposable_coneFacets_of_card hΓ hA hn hne) hX
      (fun H hH hvH => hTΓ (hΓ ?_ ((mem_coneFacets hA).1 hH).1)) ?_ fun S hS f hf => ?_
    · exact fun x hx => mem_sdiff.2 ⟨hvH hx, disjoint_left.1 hTA hx⟩
    · exact fun S hS => hTA.symm.mono_left (hXA S hS)
    · rw [mem_singleton.1 hf]
      simp only [erase_singleton, union_empty]
      have h0 := empty_mem_of_coneFacets_nonempty hΓ hA hne
      have hSn := hX.card_eq S hS
      have hS0 : S \ A = ∅ := sdiff_eq_empty_iff_subset.2 (hXA S hS)
      rw [card_singleton] at hmn
      rcases Nat.lt_or_ge #A n with h | h
      · obtain ⟨G, hG⟩ := hne
        obtain ⟨h1, h2⟩ := (mem_coneFacets hA).1 hG
        have h3 : (G \ A).Nonempty := by
          rw [sdiff_nonempty]
          intro h4
          have := card_le_card h4
          omega
        obtain ⟨u, hu⟩ := h3
        exact exists_mem_coneFacets_of_vertex hΓ hA hn (hΓ (singleton_subset_iff.2 hu) h1)
          (hS0 ▸ h0) (by omega)
      · obtain ⟨H, h1, h2, -⟩ := exists_mem_coneFacets hΓ hA h0 (Q := S) (n := n)
          (by simpa using hXA S hS) (by omega) (by simpa using h)
        exact ⟨H, h1, h2⟩
  | succ c ih =>
    obtain ⟨v, hv⟩ := hT
    obtain ⟨u, hu⟩ : (T.erase v).Nonempty := card_pos.1 (by rw [card_erase_of_mem hv]; omega)
    obtain ⟨huv, huT⟩ := mem_erase.1 hu
    obtain ⟨n, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    have hvA : v ∉ A := disjoint_left.1 hTA hv
    have huΓ : {u} ∈ Γ := hΓ (singleton_subset_iff.2 hu) (hbT v hv)
    have hvΓ : {v} ∈ Γ :=
      hΓ (singleton_subset_iff.2 (mem_erase.2 ⟨huv.symm, hv⟩)) (hbT u huT)
    have h0 : ∅ ∈ Γ := hΓ (empty_subset _) huΓ
    have hΓ₁ := isLowerSet_faceDeletion (F := {v}) hΓ
    have hΓ₂ := isLowerSet_faceLink (F := {v}) hΓ
    have hA₁ : ∀ S ∈ faceDeletion {v} Γ, Disjoint S A := fun S hS => hA S (mem_faceDeletion.1 hS).1
    have hA₂ : ∀ S ∈ shellingFaceLink {v} Γ, Disjoint S A := fun S hS =>
      (hA _ (mem_faceLink.1 hS).2).mono_left subset_union_left
    have hu₁ : {u} ∈ faceDeletion {v} Γ :=
      mem_faceDeletion.2 ⟨huΓ, fun h => huv.symm (mem_singleton.1 (h (mem_singleton_self v)))⟩
    have h₂ : ∅ ∈ shellingFaceLink {v} Γ := mem_faceLink.2 ⟨disjoint_empty_left _, by simpa using hvΓ⟩
    have herase : T.erase v ∪ {v} = T := by
      rw [union_comm]
      exact insert_erase hv
    have hL := ih (Γ := shellingFaceLink {v} Γ) (T := T.erase v) (n := n) hΓ₂ hA₂ (by omega)
      (coneFacets_nonempty hΓ₂ hA₂ h₂ (by omega)) ⟨u, hu⟩ (hTA.mono_left (erase_subset _ _))
      (fun h => hTΓ (herase ▸ (mem_faceLink.1 h).2)) (fun w hw => ?_) (by
        rw [card_erase_of_mem hv]
        omega) (by
        rw [card_erase_of_mem hv]
        omega)
    · rw [coneFacets_union_image_eq hA hvA hv]
      refine .glue (singleton_nonempty v) (by simp) (by simp)
        (facetDecomposable_coneFacets_of_card hΓ₁ hA₁ hn
          (coneFacets_nonempty hΓ₁ hA₁ hu₁ (by simp; omega))) hL ?_ ?_ ?_
      · exact fun H hH => not_subset_of_mem_coneFacets_faceDeletion hA
          (disjoint_singleton_left.2 hvA) hH
      · intro G hG
        rcases mem_union.1 hG with hG | hG
        · exact disjoint_of_mem_coneFacets_faceLink hA (disjoint_singleton_left.2 hvA) hG
        · obtain ⟨S, hS, rfl⟩ := mem_image.1 hG
          exact disjoint_union_left.2 ⟨disjoint_singleton_right.2 fun h => hvA (hXA S hS h),
            disjoint_singleton_right.2 (notMem_erase v T)⟩
      · intro G hG f hf
        rw [mem_singleton.1 hf, erase_singleton, union_empty]
        refine exists_mem_coneFacets_of_vertex hΓ₁ hA₁ hn hu₁ ?_ (by rw [hL.card_eq G hG])
        rcases mem_union.1 hG with hG | hG
        · obtain ⟨h1, h2⟩ := mem_faceLink.1 ((mem_coneFacets hA₂).1 hG).1
          exact mem_faceDeletion.2 ⟨hΓ subset_union_left h2,
            fun h => disjoint_singleton_right.1 h1 (singleton_subset_iff.1 h)⟩
        · obtain ⟨S, hS, rfl⟩ := mem_image.1 hG
          rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 (hXA S hS), empty_union,
            sdiff_eq_self_of_disjoint (hTA.mono_left (erase_subset _ _))]
          exact mem_faceDeletion.2 ⟨hbT v hv, fun h => notMem_erase v T (singleton_subset_iff.1 h)⟩
    · obtain ⟨hwv, hwT⟩ := mem_erase.1 hw
      refine mem_faceLink.2 ⟨disjoint_singleton_right.2 fun h => notMem_erase v T
        (mem_of_mem_erase h), ?_⟩
      convert hbT w hwT using 1
      ext x
      simp only [mem_union, mem_erase, mem_singleton]
      constructor
      · rintro (h | rfl)
        exacts [⟨h.1, h.2.2⟩, ⟨hwv.symm, hv⟩]
      · rintro ⟨h1, h2⟩
        by_cases h : x = v
        exacts [.inr h, .inl ⟨h1, h, h2⟩]

/-- Adding one face to the base. -/
theorem extends_coneFacets_insert_face {P : Finset (Finset V) → Prop}
    (hA : ∀ S ∈ insert T Γ, Disjoint S A)
    (h : ∀ m X, m + #T = n → (∀ S ∈ X, S ⊆ A) → FacetDecomposable 0 m X →
      P (coneFacets n Γ A ∪ X.image (· ∪ T))) :
    FacetExtends P (coneFacets n Γ A) (coneFacets n (insert T Γ) A) := by
  rcases Nat.lt_or_ge n #T with h1 | h1
  · rw [coneFacets_insert_of_lt hA h1]
    exact .refl _ _
  · rw [coneFacets_insert (m := n - #T) hA (by omega)]
    rcases Nat.lt_or_ge #A (n - #T) with h2 | h2
    · rw [powersetCard_eq_empty.2 h2, image_empty, union_empty]
      exact .refl _ _
    · exact extends_union_image (facetDecomposable_powersetCard (k := 0) h2) fun X hX hX' =>
        h _ X (by omega) (fun S hS => (mem_powersetCard.1 (hX hS)).1) hX'

/-- **Adding faces to the base for `n ≤ #A + 1`.** If `Γ ⊆ K`, then the coning of `Γ` can be
extended to the coning of `K` through vertex decomposable complexes, one facet at a time. -/
theorem extends_coneFacets_of_subset (hΓ : IsLowerSet (Γ : Set (Finset V)))
    (hK : IsLowerSet (K : Set (Finset V))) (hA : ∀ S ∈ K, Disjoint S A) (hΓK : Γ ⊆ K)
    (hn : n ≤ #A + 1) (hne : (coneFacets n Γ A).Nonempty) :
    FacetExtends (FacetDecomposable 0 n) (coneFacets n Γ A) (coneFacets n K A) := by
  induction hc : #(K \ Γ) using Nat.strong_induction_on generalizing Γ with
  | _ c ih =>
    by_cases h : Γ = K
    · rw [h]
      exact .refl _ _
    obtain ⟨T, hTK, hTΓ, hbT, hins⟩ := exists_insert_isLowerSet hΓ hK hΓK h
    have hA' : ∀ S ∈ Γ, Disjoint S A := fun S hS => hA S (hΓK hS)
    have h0 := empty_mem_of_coneFacets_nonempty hΓ hA' hne
    have hT0 : T.Nonempty := nonempty_iff_ne_empty.2 fun h => hTΓ (h ▸ h0)
    have hsub : insert T Γ ⊆ K := insert_subset hTK hΓK
    have h1 : FacetExtends (FacetDecomposable 0 n) (coneFacets n Γ A)
        (coneFacets n (insert T Γ) A) :=
      extends_coneFacets_insert_face (fun S hS => hA S (hsub hS)) fun m X hm hXA hX =>
        facetDecomposable_coneFacets_union hΓ hA' hn hne hT0 (hA T hTK) hTΓ hbT hX hXA hm
    refine h1.trans (ih _ ?_ hins hsub (hne.mono h1.subset) rfl)
    rw [← hc]
    refine card_lt_card ⟨sdiff_subset_sdiff Subset.rfl (subset_insert _ _), fun h2 => ?_⟩
    exact (mem_sdiff.1 (h2 (mem_sdiff.2 ⟨hTK, hTΓ⟩))).2 (mem_insert_self _ _)

end TopComb
