module

public import Mathlib.Data.Finset.Max
public import TopComb.Shelling.FacetDecomposability

/-!
# Coning a complex without changing its dimension

Let `Γ` be a finite simplicial complex, given by the family of its faces with the empty face, and
let `A` be a finite set that is disjoint from the faces. The *coning* of `Γ` by `A` in dimension `d`
is the `d`-skeleton of the join of `Γ` with the simplex on `A`. Its facets, if it is pure, are the
sets `T ∪ S` with `T ∈ Γ`, `S ⊆ A` and `d + 1` elements. The number of elements of a facet is
denoted by `n`.

* `TopComb.coneFacets n Γ A`: the sets with `n` elements of the form `T ∪ S`, `T ∈ Γ`, `S ⊆ A`.
* `TopComb.FacetDecomposable.extends_coneFacets`: **the coning of a `k`-decomposable complex is
  obtained by adding one facet at a time through `k`-decomposable complexes** (Lemma 2.9 of
  arXiv:2609.32721).
* `TopComb.facetDecomposable_coneFacets`: **if every set of at most `j` vertices is a face of `Γ`
  and `A` has at least `n - j` elements, then the coning is vertex decomposable** (Lemma 2.12 of
  arXiv:2609.32721).

## References

* S. Oh, *Completing shellings with `d - 2` extra vertices*, arXiv:2609.32721, Section 2.3.
-/

@[expose] public section

open Finset

namespace TopComb

variable {V : Type*} [DecidableEq V]

/-! ### Links, deletions and closures of families of faces -/

/-- The faces of `Γ` that do not contain `F`. -/
def faceDeletion (F : Finset V) (Γ : Finset (Finset V)) : Finset (Finset V) := {T ∈ Γ | ¬ F ⊆ T}

/-- The sets `T \ F` for the faces `T` of `Γ` that contain `F`. -/
def shellingFaceLink (F : Finset V) (Γ : Finset (Finset V)) : Finset (Finset V) :=
  {T ∈ Γ | F ⊆ T}.image (· \ F)

/-- The subsets of the members of a family. -/
def facetClosure (𝓕 : Finset (Finset V)) : Finset (Finset V) := 𝓕.biUnion powerset

variable {Γ K 𝓕 : Finset (Finset V)} {A F T W : Finset V} {n m j k : ℕ} {v : V}

theorem mem_faceDeletion : T ∈ faceDeletion F Γ ↔ T ∈ Γ ∧ ¬ F ⊆ T := mem_filter

theorem mem_faceLink : T ∈ shellingFaceLink F Γ ↔ Disjoint T F ∧ T ∪ F ∈ Γ := by
  simp only [shellingFaceLink, mem_image, mem_filter]
  constructor
  · rintro ⟨S, ⟨h1, h2⟩, rfl⟩
    exact ⟨sdiff_disjoint, by rwa [sdiff_union_of_subset h2]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨T ∪ F, ⟨h2, subset_union_right⟩, union_sdiff_cancel_right h1⟩

theorem mem_facetClosure : T ∈ facetClosure 𝓕 ↔ ∃ H ∈ 𝓕, T ⊆ H := by
  simp [facetClosure]

theorem isLowerSet_faceDeletion (hΓ : IsLowerSet (Γ : Set (Finset V))) :
    IsLowerSet (faceDeletion F Γ : Set (Finset V)) := fun S T hTS hS => by
  obtain ⟨h1, h2⟩ := mem_faceDeletion.1 (mem_coe.1 hS)
  exact mem_coe.2 (mem_faceDeletion.2 ⟨hΓ hTS h1, fun h => h2 (h.trans hTS)⟩)

theorem isLowerSet_faceLink (hΓ : IsLowerSet (Γ : Set (Finset V))) :
    IsLowerSet (shellingFaceLink F Γ : Set (Finset V)) := fun S T hTS hS => by
  obtain ⟨h1, h2⟩ := mem_faceLink.1 (mem_coe.1 hS)
  exact mem_coe.2 (mem_faceLink.2 ⟨h1.mono_left hTS, hΓ (union_subset_union_left hTS) h2⟩)

theorem isLowerSet_facetClosure : IsLowerSet (facetClosure 𝓕 : Set (Finset V)) :=
  fun S T hTS hS => by
    obtain ⟨H, h1, h2⟩ := mem_facetClosure.1 (mem_coe.1 hS)
    exact mem_coe.2 (mem_facetClosure.2 ⟨H, h1, hTS.trans h2⟩)

/-- Between two different complexes there is a complex with one face more than the smaller one. -/
theorem exists_insert_isLowerSet (hΓ : IsLowerSet (Γ : Set (Finset V)))
    (hK : IsLowerSet (K : Set (Finset V))) (hΓK : Γ ⊆ K) (hne : Γ ≠ K) :
    ∃ T ∈ K, T ∉ Γ ∧ (∀ v ∈ T, T.erase v ∈ Γ) ∧
      IsLowerSet ((insert T Γ : Finset (Finset V)) : Set (Finset V)) := by
  have h1 : (K \ Γ).Nonempty := sdiff_nonempty.2 fun h => hne (hΓK.antisymm h)
  obtain ⟨T, hT, hmin⟩ := exists_min_image _ card h1
  obtain ⟨hTK, hTΓ⟩ := mem_sdiff.1 hT
  have h2 : ∀ S ⊂ T, S ∈ Γ := fun S hS => by
    by_contra h
    have := hmin S (mem_sdiff.2 ⟨hK hS.1 hTK, h⟩)
    have := card_lt_card hS
    omega
  refine ⟨T, hTK, hTΓ, fun v hv => h2 _ (erase_ssubset hv), fun S R hRS hS => ?_⟩
  rcases mem_insert.1 (mem_coe.1 hS) with rfl | hS
  · rcases eq_or_ssubset_of_subset hRS with rfl | h
    · exact mem_coe.2 (mem_insert_self _ _)
    · exact mem_coe.2 (mem_insert_of_mem (h2 R h))
  · exact mem_coe.2 (mem_insert_of_mem (hΓ hRS hS))

/-! ### The facets of the coning -/

/-- The sets with `n` elements of the form `T ∪ S` with `T ∈ Γ` and `S ⊆ A`. If the `(n-1)`-skeleton
of the join of `Γ` with the simplex on `A` is pure of dimension `n - 1`, then these are its facets
(Definition 2.7 of arXiv:2609.32721). -/
def coneFacets (n : ℕ) (Γ : Finset (Finset V)) (A : Finset V) : Finset (Finset V) :=
  {G ∈ Γ.biUnion fun T => A.powerset.image (T ∪ ·) | #G = n}

/-- The members of `coneFacets n Γ A` are the sets `G` with `n` elements such that `G \ A` is a
face of `Γ`. -/
theorem mem_coneFacets (hA : ∀ T ∈ Γ, Disjoint T A) {G : Finset V} :
    G ∈ coneFacets n Γ A ↔ G \ A ∈ Γ ∧ #G = n := by
  simp only [coneFacets, mem_filter, mem_biUnion, mem_image, mem_powerset]
  refine and_congr_left fun _ => ⟨?_, fun h => ⟨G \ A, h, G ∩ A, inter_subset_right, ?_⟩⟩
  · rintro ⟨T, hT, S, hS, rfl⟩
    rwa [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 hS, union_empty,
      sdiff_eq_self_of_disjoint (hA T hT)]
  · exact sdiff_union_inter G A

theorem card_eq_of_mem_coneFacets {G : Finset V} (h : G ∈ coneFacets n Γ A) : #G = n :=
  (mem_filter.1 h).2

theorem coneFacets_empty_right : coneFacets n Γ ∅ = {G ∈ Γ | #G = n} := by
  ext G
  rw [mem_coneFacets fun T _ => disjoint_empty_right T, sdiff_empty, mem_filter]

theorem coneFacets_powerset (hWA : Disjoint W A) :
    coneFacets n W.powerset A = (W ∪ A).powersetCard n := by
  ext G
  rw [mem_coneFacets fun T hT => hWA.mono_left (mem_powerset.1 hT), mem_powerset, mem_powersetCard]
  refine and_congr_left fun _ => ?_
  rw [union_comm, sdiff_le_iff]

theorem coneFacets_zero (h : ∅ ∈ Γ) (hA : ∀ T ∈ Γ, Disjoint T A) : coneFacets 0 Γ A = {∅} := by
  ext G
  rw [mem_coneFacets hA, card_eq_zero, mem_singleton]
  constructor
  · exact fun h => h.2
  · rintro rfl
    simpa using h

/-- A set contained in `T ∪ A`, `T ∈ Γ`, with at most `n` elements is contained in a facet of the
coning if `T ∪ A` has at least `n` elements. -/
theorem exists_mem_coneFacets (hΓ : IsLowerSet (Γ : Set (Finset V)))
    (hA : ∀ T ∈ Γ, Disjoint T A) (hT : T ∈ Γ) {Q : Finset V} (hQ : Q ⊆ T ∪ A) (hQn : #Q ≤ n)
    (hn : n ≤ #T + #A) : ∃ H ∈ coneFacets n Γ A, Q ⊆ H ∧ H ⊆ T ∪ A := by
  rw [← card_union_of_disjoint (hA T hT)] at hn
  obtain ⟨H, h1, h2, h3⟩ := exists_subsuperset_card_eq hQ hQn hn
  refine ⟨H, (mem_coneFacets hA).2 ⟨hΓ (a := T) ?_ hT, h3⟩, h1, h2⟩
  intro x hx
  obtain ⟨h4, h5⟩ := mem_sdiff.1 hx
  exact (mem_union.1 (h2 h4)).resolve_right h5

theorem coneFacets_nonempty (hΓ : IsLowerSet (Γ : Set (Finset V)))
    (hA : ∀ T ∈ Γ, Disjoint T A) (hT : T ∈ Γ) (hn : n ≤ #T + #A) :
    (coneFacets n Γ A).Nonempty :=
  let ⟨H, h, _⟩ := exists_mem_coneFacets hΓ hA hT (empty_subset _) (by simp) hn
  ⟨H, h⟩

theorem empty_mem_of_coneFacets_nonempty (hΓ : IsLowerSet (Γ : Set (Finset V)))
    (hA : ∀ T ∈ Γ, Disjoint T A) (hne : (coneFacets n Γ A).Nonempty) : ∅ ∈ Γ :=
  let ⟨_, h⟩ := hne
  hΓ (empty_subset _) ((mem_coneFacets hA).1 h).1

/-- The facets of the coning that do not contain `F`, and those that contain `F`. -/
theorem coneFacets_eq_union (hA : ∀ T ∈ Γ, Disjoint T A) (hFA : Disjoint F A) (hmn : m + #F = n) :
    coneFacets n Γ A =
      coneFacets n (faceDeletion F Γ) A ∪ (coneFacets m (shellingFaceLink F Γ) A).image (· ∪ F) := by
  have hA₁ : ∀ T ∈ faceDeletion F Γ, Disjoint T A := fun T hT => hA T (mem_faceDeletion.1 hT).1
  have hA₂ : ∀ T ∈ shellingFaceLink F Γ, Disjoint T A := fun T hT =>
    (hA _ (mem_faceLink.1 hT).2).mono_left subset_union_left
  have hFG : ∀ G : Finset V, F ⊆ G \ A ↔ F ⊆ G := fun G =>
    ⟨fun h => h.trans sdiff_subset, fun h x hx => mem_sdiff.2 ⟨h hx, disjoint_left.1 hFA hx⟩⟩
  ext G
  rw [mem_union, mem_coneFacets hA, mem_coneFacets hA₁, mem_faceDeletion, hFG, mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : F ⊆ G
    · refine .inr ⟨G \ F, (mem_coneFacets hA₂).2 ⟨mem_faceLink.2 ⟨?_, ?_⟩, ?_⟩,
        sdiff_union_of_subset h⟩
      · exact sdiff_disjoint.mono_left sdiff_subset
      · rwa [sdiff_right_comm, sdiff_union_of_subset ((hFG G).2 h)]
      · rw [card_sdiff_of_subset h]
        omega
    · exact .inl ⟨⟨h1, h⟩, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨S, hS, rfl⟩)
    · exact ⟨h1.1, h2⟩
    · obtain ⟨h1, h2⟩ := (mem_coneFacets hA₂).1 hS
      obtain ⟨h3, h4⟩ := mem_faceLink.1 h1
      have h5 : Disjoint S F := by
        refine disjoint_left.2 fun x hx hxF => ?_
        exact disjoint_left.1 h3 (mem_sdiff.2 ⟨hx, disjoint_left.1 hFA hxF⟩) hxF
      refine ⟨?_, by rw [card_union_of_disjoint h5, h2, hmn]⟩
      rwa [union_sdiff_distrib, sdiff_eq_self_of_disjoint hFA]

theorem not_subset_of_mem_coneFacets_faceDeletion (hA : ∀ T ∈ Γ, Disjoint T A)
    (hFA : Disjoint F A) {H : Finset V} (hH : H ∈ coneFacets n (faceDeletion F Γ) A) : ¬ F ⊆ H := by
  have hA₁ : ∀ T ∈ faceDeletion F Γ, Disjoint T A := fun T hT => hA T (mem_faceDeletion.1 hT).1
  exact fun h => (mem_faceDeletion.1 ((mem_coneFacets hA₁).1 hH).1).2 fun x hx =>
    mem_sdiff.2 ⟨h hx, disjoint_left.1 hFA hx⟩

theorem disjoint_of_mem_coneFacets_faceLink (hA : ∀ T ∈ Γ, Disjoint T A)
    (hFA : Disjoint F A) {G : Finset V} (hG : G ∈ coneFacets m (shellingFaceLink F Γ) A) :
    Disjoint G F := by
  have hA₂ : ∀ T ∈ shellingFaceLink F Γ, Disjoint T A := fun T hT =>
    (hA _ (mem_faceLink.1 hT).2).mono_left subset_union_left
  refine disjoint_left.2 fun x hx hxF => ?_
  exact disjoint_left.1 (mem_faceLink.1 ((mem_coneFacets hA₂).1 hG).1).1
    (mem_sdiff.2 ⟨hx, disjoint_left.1 hFA hxF⟩) hxF

/-! ### Coning preserves decomposability -/

/-- Coning by one vertex. -/
theorem extends_coneFacets_insert (hΓ : IsLowerSet (Γ : Set (Finset V))) {a : V} (ha : a ∉ A)
    (hA : ∀ T ∈ Γ, Disjoint T (insert a A)) (hpure : ∀ T ∈ Γ, ∃ T' ∈ Γ, T ⊆ T' ∧ n ≤ #T' + #A)
    (h : FacetDecomposable k n (coneFacets n Γ A)) :
    FacetExtends (FacetDecomposable k n) (coneFacets n Γ A) (coneFacets n Γ (insert a A)) := by
  have hA' : ∀ T ∈ Γ, Disjoint T A := fun T hT => (hA T hT).mono_right (subset_insert _ _)
  have haT : ∀ T ∈ Γ, a ∉ T := fun T hT => disjoint_right.1 (hA T hT) (mem_insert_self _ _)
  have haG : ∀ {i G}, G ∈ coneFacets i Γ A → a ∉ G := fun hG h =>
    haT _ ((mem_coneFacets hA').1 hG).1 (mem_sdiff.2 ⟨h, ha⟩)
  have h0 := empty_mem_of_coneFacets_nonempty hΓ hA' h.nonempty
  rcases n with _ | n
  · rw [coneFacets_zero h0 hA', coneFacets_zero h0 hA]
    exact .refl _ _
  have hsk : facetSkeleton n (coneFacets (n + 1) Γ A) = coneFacets n Γ A := by
    ext G
    rw [mem_facetSkeleton, mem_coneFacets hA']
    refine and_congr_left fun hG => ⟨?_, fun h => ?_⟩
    · rintro ⟨H, h1, h2⟩
      exact hΓ (sdiff_subset_sdiff h2 Subset.rfl) ((mem_coneFacets hA').1 h1).1
    · obtain ⟨T', h1, h2, h3⟩ := hpure _ h
      obtain ⟨H, h4, h5, -⟩ := exists_mem_coneFacets hΓ hA' h1 (Q := G)
        (sdiff_le_iff.1 h2 |>.trans (union_comm _ _).subset) (by omega) h3
      exact ⟨H, h4, h5⟩
  have heq : coneFacets (n + 1) Γ (insert a A) =
      coneFacets (n + 1) Γ A ∪ (coneFacets n Γ A).image (· ∪ {a}) := by
    ext G
    rw [mem_coneFacets hA, mem_union, mem_coneFacets hA', mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases haG : a ∈ G
      · refine .inr ⟨G.erase a, (mem_coneFacets hA').2 ⟨?_, ?_⟩, ?_⟩
        · convert h1 using 1
          ext x
          simp only [mem_sdiff, mem_erase, mem_insert]
          tauto
        · rw [card_erase_of_mem haG, h2]
          rfl
        · rw [union_comm]
          exact insert_erase haG
      · refine .inl ⟨?_, h2⟩
        convert h1 using 1
        ext x
        simp only [mem_sdiff, mem_insert, not_or]
        refine and_congr_right fun hx => ⟨fun h => ⟨fun h' => haG (h' ▸ hx), h⟩, fun h => h.2⟩
    · rintro (⟨h1, h2⟩ | ⟨S, hS, rfl⟩)
      · exact ⟨hΓ (sdiff_subset_sdiff Subset.rfl (subset_insert _ _)) h1, h2⟩
      · obtain ⟨h1, h2⟩ := (mem_coneFacets hA').1 hS
        refine ⟨hΓ (a := S \ A) (fun x hx => ?_) h1, ?_⟩
        · simp only [mem_sdiff, mem_union, mem_singleton, mem_insert, not_or] at hx ⊢
          tauto
        · rw [card_union_of_disjoint (disjoint_singleton_right.2 (haG hS)), h2]
          rfl
  rw [heq]
  refine h.extends_glue (singleton_nonempty a) (by simp) (by simp)
    (hsk ▸ h.skeleton (Nat.le_succ n)) ?_ ?_ ?_
  · exact fun H hH h1 => haG hH (singleton_subset_iff.1 h1)
  · exact fun G hG => disjoint_singleton_right.2 (haG hG)
  · intro G hG f hf
    rw [← hsk, mem_facetSkeleton] at hG
    obtain ⟨⟨H, h1, h2⟩, -⟩ := hG
    refine ⟨H, h1, ?_⟩
    rw [mem_singleton.1 hf]
    simpa using h2

/-- **Coning preserves `k`-decomposability, and adds one facet at a time** (Lemma 2.9 of
arXiv:2609.32721). -/
theorem FacetDecomposable.extends_coneFacets (h : FacetDecomposable k n 𝓕)
    (hA : ∀ T ∈ 𝓕, Disjoint T A) :
    FacetExtends (FacetDecomposable k n) 𝓕 (coneFacets n (facetClosure 𝓕) A) := by
  have hA' : ∀ T ∈ facetClosure 𝓕, Disjoint T A := fun T hT => by
    obtain ⟨H, h1, h2⟩ := mem_facetClosure.1 hT
    exact (hA H h1).mono_left h2
  induction A using Finset.induction_on with
  | empty =>
    have : coneFacets n (facetClosure 𝓕) ∅ = 𝓕 := by
      ext G
      rw [coneFacets_empty_right, mem_filter, mem_facetClosure]
      constructor
      · rintro ⟨⟨H, h1, h2⟩, h3⟩
        rwa [eq_of_subset_of_card_le h2 (by rw [h3, h.card_eq H h1])]
      · exact fun hG => ⟨⟨G, hG, Subset.rfl⟩, h.card_eq G hG⟩
    rw [this]
    exact .refl _ _
  | insert a A ha ih =>
    have h1 := ih (fun T hT => (hA T hT).mono_right (subset_insert _ _))
      fun T hT => (hA' T hT).mono_right (subset_insert _ _)
    refine h1.trans (extends_coneFacets_insert isLowerSet_facetClosure ha hA' ?_ (h1.prop h))
    intro T hT
    obtain ⟨H, h2, h3⟩ := mem_facetClosure.1 hT
    refine ⟨H, mem_facetClosure.2 ⟨H, h2, Subset.rfl⟩, h3, ?_⟩
    rw [h.card_eq H h2]
    omega

/-! ### Coned complexes with a full skeleton are vertex decomposable -/

/-- **Coned complexes with enough cone vertices are vertex decomposable** (Lemma 2.12 of
arXiv:2609.32721). Suppose that every subset of `W` with at most `j` elements is a face of the
complex `Γ` on `W`, and that `A` has at least `n - j` elements. Then the coning of `Γ` by `A`, whose
facets have `n` elements, is vertex decomposable. In the notation of the paper `n = d + 1` and
`j = k + 1`. -/
theorem facetDecomposable_coneFacets (hΓ : IsLowerSet (Γ : Set (Finset V))) (hWA : Disjoint W A)
    (hW : ∀ T ∈ Γ, T ⊆ W) (hfull : ∀ T ⊆ W, #T ≤ j → T ∈ Γ) (hn : n ≤ #A + j)
    (hne : (coneFacets n Γ A).Nonempty) : FacetDecomposable 0 n (coneFacets n Γ A) := by
  induction W using Finset.induction_on generalizing Γ n j with
  | empty =>
    have h0 := empty_mem_of_coneFacets_nonempty hΓ
      (fun T hT => (hWA.mono_left (hW T hT))) hne
    have h1 : Γ = (∅ : Finset V).powerset := by
      ext T
      rw [mem_powerset]
      exact ⟨hW T, fun h => subset_empty.1 h ▸ h0⟩
    rw [h1, coneFacets_powerset hWA] at hne ⊢
    exact facetDecomposable_powersetCard (powersetCard_nonempty.1 hne)
  | insert v W hv ih =>
    have hA : ∀ T ∈ Γ, Disjoint T A := fun T hT => hWA.mono_left (hW T hT)
    have hvA : Disjoint {v} A := hWA.mono_left (singleton_subset_iff.2 (mem_insert_self _ _))
    have hWA' : Disjoint W A := hWA.mono_left (subset_insert _ _)
    have h0 := empty_mem_of_coneFacets_nonempty hΓ hA hne
    by_cases hWΓ : insert v W ∈ Γ
    · have h1 : Γ = (insert v W).powerset := by
        ext T
        rw [mem_powerset]
        exact ⟨hW T, fun h => hΓ h hWΓ⟩
      rw [h1, coneFacets_powerset hWA] at hne ⊢
      exact facetDecomposable_powersetCard (powersetCard_nonempty.1 hne)
    rcases n with _ | n
    · rw [coneFacets_zero h0 hA]
      exact .of_card card_empty
    have hD : ∀ T ∈ faceDeletion {v} Γ, T ⊆ W := fun T hT => by
      obtain ⟨h1, h2⟩ := mem_faceDeletion.1 hT
      exact (subset_insert_iff_of_notMem (fun h => h2 (singleton_subset_iff.2 h))).1 (hW T h1)
    have hD' : ∀ T ⊆ W, #T ≤ j → T ∈ faceDeletion {v} Γ := fun T hT hTj =>
      mem_faceDeletion.2 ⟨hfull T (hT.trans (subset_insert _ _)) hTj,
        fun h => hv (hT (singleton_subset_iff.1 h))⟩
    have heq := coneFacets_eq_union (m := n) (n := n + 1) hA hvA (by simp)
    rcases (coneFacets n (shellingFaceLink {v} Γ) A).eq_empty_or_nonempty with hL | hL
    · rw [hL, image_empty, union_empty] at heq
      rw [heq] at hne ⊢
      exact ih (isLowerSet_faceDeletion hΓ) hWA' hD hD' hn hne
    have hA₁ : ∀ T ∈ faceDeletion {v} Γ, Disjoint T A := fun T hT => hWA'.mono_left (hD T hT)
    have hA₂ : ∀ T ∈ shellingFaceLink {v} Γ, Disjoint T A := fun T hT =>
      (hA _ (mem_faceLink.1 hT).2).mono_left subset_union_left
    have h1 := empty_mem_of_coneFacets_nonempty (isLowerSet_faceLink hΓ) hA₂ hL
    have hbd : ∀ G ∈ coneFacets n (shellingFaceLink {v} Γ) A,
        ∃ H ∈ coneFacets (n + 1) (faceDeletion {v} Γ) A, G ⊆ H := by
      intro G hG
      obtain ⟨h2, h3⟩ := (mem_coneFacets hA₂).1 hG
      obtain ⟨h4, h5⟩ := mem_faceLink.1 h2
      have h6 : G \ A ∈ faceDeletion {v} Γ := mem_faceDeletion.2 ⟨hΓ subset_union_left h5,
        fun h => disjoint_singleton_right.1 h4 (singleton_subset_iff.1 h)⟩
      suffices ∃ T ∈ faceDeletion {v} Γ, G \ A ⊆ T ∧ n + 1 ≤ #T + #A by
        obtain ⟨T, h7, h8, h9⟩ := this
        obtain ⟨H, h10, h11, -⟩ := exists_mem_coneFacets (isLowerSet_faceDeletion hΓ) hA₁ h7
          ((sdiff_le_iff.1 h8).trans (union_comm _ _).subset) (by omega) h9
        exact ⟨H, h10, h11⟩
      have h7 := card_sdiff_add_card_inter G A
      have h8 : #(G ∩ A) ≤ #A := card_le_card inter_subset_right
      by_cases h9 : n + 1 ≤ #(G \ A) + #A
      · exact ⟨G \ A, h6, Subset.rfl, h9⟩
      obtain ⟨u, hu, huG⟩ : ∃ u ∈ W, u ∉ G \ A := by
        by_contra hcon
        push Not at hcon
        refine hWΓ (hΓ (a := G \ A ∪ {v}) ?_ h5)
        rw [union_comm]
        exact insert_subset_insert v hcon
      refine ⟨insert u (G \ A), hD' _ (insert_subset hu (hD _ h6)) ?_, subset_insert _ _, ?_⟩ <;>
      · rw [card_insert_of_notMem huG]
        omega
    rw [heq]
    refine .glue (singleton_nonempty v) (by simp) (by simp)
      (ih (isLowerSet_faceDeletion hΓ) hWA' hD hD' hn ?_)
      (ih (j := j - 1) (isLowerSet_faceLink hΓ) hWA' ?_ ?_ (by omega) hL) ?_ ?_ ?_
    · obtain ⟨G, hG⟩ := hL
      obtain ⟨H, hH, -⟩ := hbd G hG
      exact ⟨H, hH⟩
    · intro T hT
      obtain ⟨h2, h3⟩ := mem_faceLink.1 hT
      exact (subset_insert_iff_of_notMem (disjoint_singleton_right.1 h2)).1
        (subset_union_left.trans (hW _ h3))
    · intro T hT hTj
      rcases T.eq_empty_or_nonempty with rfl | hT0
      · exact h1
      have hvT : Disjoint T {v} := disjoint_singleton_right.2 fun h => hv (hT h)
      refine mem_faceLink.2 ⟨hvT, hfull _ ?_ ?_⟩
      · rw [union_comm]
        exact insert_subset_insert v hT
      · have := hT0.card_pos
        rw [card_union_of_disjoint hvT, card_singleton]
        omega
    · exact fun H hH => not_subset_of_mem_coneFacets_faceDeletion hA hvA hH
    · exact fun G hG => disjoint_of_mem_coneFacets_faceLink hA hvA hG
    · intro G hG f hf
      obtain ⟨H, hH, h2⟩ := hbd G hG
      refine ⟨H, hH, ?_⟩
      rw [mem_singleton.1 hf]
      simpa using h2

end TopComb
