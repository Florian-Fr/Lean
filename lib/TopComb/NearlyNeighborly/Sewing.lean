module

public import Mathlib.Algebra.Ring.Parity
public import TopComb.Leray.Basic

/-!
# Sewing along a sequence of edges

Let `𝓕` be a set of facets, that is, of finite sets. For a sequence `e₁, …, e_k` of pairs the set of
facets `sewSet [e₁, …, e_k] 𝓕` consists of the facets that contain `e₁` but whose parts outside `e₁`
are not in the set of facets of the link of `e₁` for the sequence `e₂, …, e_k`. If `F_j` is the
union of `e₁, …, e_j`, these are the facets in
`st F₁ \ (st F₂ \ (… \ (st F_{k-1} \ st F_k) …))`.

A new vertex `v` is sewn onto a set `𝒟` of facets by replacing the complex `D` of the faces of the
facets in `𝒟` by the cone over `D ∩ B`, where `B` is the complex of the faces of the other facets
(`sewComplex`).

* `TopComb.NearlyNeighborly.IsSewable`: a condition for the pairs `e₁, …, e_k`. The link of `F_j` is
  `(k - j)`-neighborly and, if `k - j` is odd, all its missing faces have `k - j + 1` elements.
* `TopComb.NearlyNeighborly.IsSewable.isBalancedPair`: then the minimal faces outside of `B` have
  `k + 1` elements, and the minimal faces outside of `D` have `k` elements.
* `TopComb.NearlyNeighborly.IsSewable.sew`: **the condition holds again after sewing**, for another
  sequence of pairs.

Spheres and balls do not occur: the only property of the facets that is used is that for a facet
`W` and `v ∈ W` there is a facet that contains `W \ {v}` but not `v`.

## References

* I. Novik, H. Zheng, *Missing faces of neighborly and nearly neighborly polytopes and spheres*,
  arXiv:2505.20699, Lemmas 7.6–7.9.
* I. Shemer, *Neighborly polytopes*, Israel J. Math. 43 (1982), 291–314.
-/

@[expose] public section

open Finset TopComb.Leray

namespace TopComb.NearlyNeighborly

variable {α : Type*}

/-- The faces of a set `𝓕` of facets: the subsets of its members. -/
def facesOf (𝓕 : Set (Finset α)) : Set (Finset α) := {t | ∃ W ∈ 𝓕, t ⊆ W}

/-- All sets of at most `j` elements of `V` are faces. -/
def IsNeighborlyOn (j : ℕ) (Γ : Set (Finset α)) (V : Finset α) : Prop :=
  ∀ t ⊆ V, #t ≤ j → t ∈ Γ

/-- Every subset of `V` that is not a face has a subset with `j + 1` elements that is not a face. If
all sets with at most `j` elements are faces, then this says that all missing faces have `j + 1`
elements. -/
def HasMissingFacesOfCard (j : ℕ) (Γ : Set (Finset α)) (V : Finset α) : Prop :=
  ∀ t ⊆ V, t ∉ Γ → ∃ s ⊆ t, #s = j + 1 ∧ s ∉ Γ

theorem isLowerSet_facesOf (𝓕 : Set (Finset α)) : IsLowerSet (facesOf 𝓕) :=
  fun _ _ hst ⟨W, hW, h⟩ => ⟨W, hW, le_trans hst h⟩

theorem facesOf_mono {𝓕 𝓖 : Set (Finset α)} (h : 𝓕 ⊆ 𝓖) : facesOf 𝓕 ⊆ facesOf 𝓖 :=
  fun _ ⟨W, hW, ht⟩ => ⟨W, h hW, ht⟩

variable [DecidableEq α] {𝓕 : Set (Finset α)} {V e t : Finset α} {v : α}

/-- For a facet `W` and `v ∈ W` some facet contains `W \ {v}` but not `v`. -/
def HasNeighbors (𝓕 : Set (Finset α)) : Prop :=
  ∀ W ∈ 𝓕, ∀ v ∈ W, ∃ W' ∈ 𝓕, W.erase v ⊆ W' ∧ v ∉ W'

theorem HasNeighbors.exists_notMem (h : HasNeighbors 𝓕) (ht : t ∈ facesOf 𝓕) (hv : v ∉ t) :
    ∃ W ∈ 𝓕, t ⊆ W ∧ v ∉ W := by
  obtain ⟨W, hW, htW⟩ := ht
  by_cases hvW : v ∈ W
  · obtain ⟨W', hW', h1, h2⟩ := h W hW v hvW
    exact ⟨W', hW', fun x hx => h1 (mem_erase.2 ⟨fun e => hv (e ▸ hx), htW hx⟩), h2⟩
  · exact ⟨W, hW, htW, hvW⟩

theorem HasNeighbors.link (h : HasNeighbors 𝓕) (e : Finset α) : HasNeighbors (link 𝓕 e) := by
  rintro T ⟨hT, hTe⟩ v hv
  have hve : v ∉ e := disjoint_left.1 hT hv
  obtain ⟨W, hW, h1, h2⟩ := h _ hTe v (mem_union_left _ hv)
  have heW : e ⊆ W := fun x hx =>
    h1 (mem_erase.2 ⟨fun h => hve (h ▸ hx), mem_union_right _ hx⟩)
  refine ⟨W \ e, ⟨sdiff_disjoint, by rwa [sdiff_union_of_subset heW]⟩, fun x hx => ?_,
    fun h => h2 (mem_sdiff.1 h).1⟩
  obtain ⟨hxv, hxT⟩ := mem_erase.1 hx
  exact mem_sdiff.2 ⟨h1 (mem_erase.2 ⟨hxv, mem_union_left _ hxT⟩), disjoint_left.1 hT hxT⟩

theorem facesOf_link (𝓕 : Set (Finset α)) (e : Finset α) :
    facesOf (link 𝓕 e) = link (facesOf 𝓕) e := by
  ext t
  constructor
  · rintro ⟨T, ⟨hT, hTe⟩, htT⟩
    exact ⟨disjoint_of_subset_left htT hT, T ∪ e, hTe, union_subset_union_left htT⟩
  · rintro ⟨ht, W, hW, htW⟩
    refine ⟨W \ e, ⟨sdiff_disjoint, ?_⟩, subset_sdiff.2 ⟨subset_union_left.trans htW, ht⟩⟩
    rwa [sdiff_union_of_subset (subset_union_right.trans htW)]

/-! ### The facets along a sequence of pairs -/

/-- The set of facets for a sequence of pairs `e₁, …, e_k`: the facets that contain `e₁` and whose
parts outside `e₁` are not in the set of facets of the link of `e₁` for the sequence
`e₂, …, e_k`. -/
def sewSet : List (α × α) → Set (Finset α) → Set (Finset α)
  | [], _ => ∅
  | e :: E, 𝓕 => {W ∈ 𝓕 | {e.1, e.2} ⊆ W ∧ W \ {e.1, e.2} ∉ sewSet E (link 𝓕 {e.1, e.2})}

theorem sewSet_subset (E : List (α × α)) (𝓕 : Set (Finset α)) : sewSet E 𝓕 ⊆ 𝓕 := by
  cases E with
  | nil => exact Set.empty_subset _
  | cons e E => exact fun _ hW => hW.1

/-- **The condition for a sequence of pairs** `e₁, …, e_k`. The link of the union of the first `j`
pairs is `(k - j)`-neighborly, and for odd `k - j` every set that is not a face of this link has a
subset with `k - j + 1` elements that is not a face. -/
def IsSewable : List (α × α) → Set (Finset α) → Finset α → Prop
  | [], Γ, _ => ∅ ∈ Γ
  | e :: E, Γ, V => e.1 ≠ e.2 ∧ IsNeighborlyOn (E.length + 1) Γ V ∧
      (Odd (E.length + 1) → HasMissingFacesOfCard (E.length + 1) Γ V) ∧
      IsSewable E (link Γ {e.1, e.2}) (V \ {e.1, e.2})

theorem IsSewable.isNeighborlyOn {E : List (α × α)} {Γ : Set (Finset α)}
    (h : IsSewable E Γ V) : IsNeighborlyOn E.length Γ V := by
  cases E with
  | nil =>
    intro t _ ht
    rw [card_eq_zero.1 (Nat.le_zero.1 ht)]
    exact h
  | cons e E => exact h.2.1

theorem IsSewable.hasMissingFacesOfCard {E : List (α × α)} {Γ : Set (Finset α)}
    (h : IsSewable E Γ V) (hE : Odd E.length) : HasMissingFacesOfCard E.length Γ V := by
  cases E with
  | nil => exact absurd hE (by simp)
  | cons e E => exact h.2.2.1 hE

/-- The minimal faces in `Γ` that are not in `B` have `k + 1` elements, and those that are not in
`D` have `k` elements. -/
structure IsBalancedPair (k : ℕ) (Γ D B : Set (Finset α)) : Prop where
  mem_right : ∀ t ∈ Γ, #t ≤ k → t ∈ B
  exists_notMem_right : ∀ t ∈ Γ, t ∉ B → ∃ s ⊆ t, #s = k + 1 ∧ s ∉ B
  mem_left : ∀ t ∈ Γ, #t < k → t ∈ D
  exists_notMem_left : ∀ t ∈ Γ, t ∉ D → ∃ s ⊆ t, #s = k ∧ s ∉ D

/-- The faces of the facets for the sequence `e :: E`. -/
theorem mem_facesOf_sewSet_cons {e : α × α} {E : List (α × α)} :
    t ∈ facesOf (sewSet (e :: E) 𝓕) ↔ t \ {e.1, e.2} ∈
      facesOf (link 𝓕 {e.1, e.2} \ sewSet E (link 𝓕 {e.1, e.2})) := by
  constructor
  · rintro ⟨W, ⟨hW, heW, hWe⟩, htW⟩
    exact ⟨W \ {e.1, e.2}, ⟨⟨sdiff_disjoint, by rwa [sdiff_union_of_subset heW]⟩, hWe⟩,
      sdiff_subset_sdiff htW le_rfl⟩
  · rintro ⟨T, ⟨⟨hT, hTe⟩, hTs⟩, htT⟩
    refine ⟨T ∪ {e.1, e.2}, ⟨hTe, subset_union_right, ?_⟩, sdiff_le_iff'.1 htT⟩
    rwa [union_sdiff_right, sdiff_eq_self_of_disjoint hT]

/-- **Interior faces**: the faces that lie only in facets for the sequence `e :: E` are the faces
that contain `e` and whose part outside `e` is not in a facet of the link for the sequence `E`. -/
theorem notMem_facesOf_sdiff_sewSet_cons (h𝓕 : HasNeighbors 𝓕) {e : α × α} {E : List (α × α)}
    (ht : t ∈ facesOf 𝓕) : t ∉ facesOf (𝓕 \ sewSet (e :: E) 𝓕) ↔
      {e.1, e.2} ⊆ t ∧ t \ {e.1, e.2} ∉ facesOf (sewSet E (link 𝓕 {e.1, e.2})) := by
  constructor
  · intro h
    have he : {e.1, e.2} ⊆ t := fun v hv => by
      by_contra hvt
      obtain ⟨W, hW, htW, hvW⟩ := h𝓕.exists_notMem ht hvt
      exact h ⟨W, ⟨hW, fun hW' => hvW (hW'.2.1 hv)⟩, htW⟩
    refine ⟨he, fun ⟨T, hT, htT⟩ => h ?_⟩
    obtain ⟨hTd, hTe⟩ := sewSet_subset E _ hT
    refine ⟨T ∪ {e.1, e.2}, ⟨hTe, fun hW => hW.2.2 ?_⟩, ?_⟩
    · rwa [union_sdiff_right, sdiff_eq_self_of_disjoint hTd]
    · exact sdiff_le_iff'.1 htT
  · rintro ⟨he, h⟩ ⟨W, ⟨hW, hW'⟩, htW⟩
    refine h ⟨W \ {e.1, e.2}, ?_, sdiff_subset_sdiff htW le_rfl⟩
    by_contra h1
    exact hW' ⟨hW, he.trans htW, h1⟩

/-- **Minimal faces outside of the two complexes** (arXiv:2505.20699, Lemmas 7.7 and 7.8). -/
theorem IsSewable.isBalancedPair {E : List (α × α)} :
    ∀ {𝓕 : Set (Finset α)} {V : Finset α}, IsSewable E (facesOf 𝓕) V → (∀ W ∈ 𝓕, W ⊆ V) →
      HasNeighbors 𝓕 → IsBalancedPair E.length (facesOf 𝓕) (facesOf (sewSet E 𝓕))
        (facesOf (𝓕 \ sewSet E 𝓕)) := by
  induction E with
  | nil =>
    intro 𝓕 V _ _ _
    have h1 : 𝓕 \ sewSet [] 𝓕 = 𝓕 := Set.sdiff_empty
    rw [h1]
    refine ⟨fun t ht _ => ht, fun t ht h => absurd ht h, fun t _ h => absurd h (Nat.not_lt_zero _),
      fun t _ _ => ⟨∅, empty_subset t, card_empty, fun ⟨W, hW, _⟩ => hW⟩⟩
  | cons e E ih =>
    intro 𝓕 V h hV h𝓕
    obtain ⟨he, hN, hM, hL⟩ := h
    rw [← facesOf_link] at hL
    have hLV : ∀ T ∈ link 𝓕 {e.1, e.2}, T ⊆ V \ {e.1, e.2} := fun T hT =>
      subset_sdiff.2 ⟨subset_union_left.trans (hV _ hT.2), hT.1⟩
    have hP := ih hL hLV (h𝓕.link _)
    have hc : #({e.1, e.2} : Finset α) = 2 := card_pair he
    have hsub : ∀ t ∈ facesOf 𝓕, t ⊆ V := fun t ⟨W, hW, htW⟩ => htW.trans (hV W hW)
    have hlink : ∀ t ∈ facesOf 𝓕, {e.1, e.2} ⊆ t →
        t \ {e.1, e.2} ∈ facesOf (link 𝓕 {e.1, e.2}) := fun t ht het => by
      rw [facesOf_link]
      exact ⟨sdiff_disjoint, by rwa [sdiff_union_of_subset het]⟩
    have hdis : ∀ {s t : Finset α}, s ⊆ t \ {e.1, e.2} → s \ {e.1, e.2} = s := fun hs =>
      sdiff_eq_self_of_disjoint (disjoint_of_subset_left hs sdiff_disjoint)
    rw [List.length_cons]
    refine ⟨fun t ht hct => ?_, fun t ht htB => ?_, fun t ht hct => ?_, fun t ht htD => ?_⟩
    · by_contra htB
      obtain ⟨h1, h2⟩ := (notMem_facesOf_sdiff_sewSet_cons h𝓕 ht).1 htB
      refine h2 (hP.mem_left _ (hlink t ht h1) ?_)
      have := card_le_card h1
      rw [card_sdiff_of_subset h1]
      omega
    · obtain ⟨h1, h2⟩ := (notMem_facesOf_sdiff_sewSet_cons h𝓕 ht).1 htB
      obtain ⟨s, hs, hsc, hsD⟩ := hP.exists_notMem_left _ (hlink t ht h1) h2
      have h3 : s ∪ {e.1, e.2} ⊆ t := union_subset (hs.trans sdiff_subset) h1
      have h4 : Disjoint s {e.1, e.2} := disjoint_of_subset_left hs sdiff_disjoint
      refine ⟨s ∪ {e.1, e.2}, h3, by rw [card_union_of_disjoint h4, hsc, hc], ?_⟩
      rw [notMem_facesOf_sdiff_sewSet_cons h𝓕 (isLowerSet_facesOf 𝓕 h3 ht)]
      refine ⟨subset_union_right, ?_⟩
      rwa [union_sdiff_right, sdiff_eq_self_of_disjoint h4]
    · rw [mem_facesOf_sewSet_cons]
      have h1 : #(t \ {e.1, e.2}) ≤ E.length :=
        (card_le_card sdiff_subset).trans (Nat.lt_succ_iff.1 hct)
      exact hP.mem_right _
        (hL.isNeighborlyOn _ (sdiff_subset_sdiff (hsub t ht) le_rfl) h1) h1
    · rw [mem_facesOf_sewSet_cons] at htD
      suffices H : ∃ s ⊆ t \ {e.1, e.2}, #s = E.length + 1 ∧
          s ∉ facesOf (link 𝓕 {e.1, e.2} \ sewSet E (link 𝓕 {e.1, e.2})) by
        obtain ⟨s, hs, hsc, hsB⟩ := H
        exact ⟨s, hs.trans sdiff_subset, hsc, by rwa [mem_facesOf_sewSet_cons, hdis hs]⟩
      by_cases h1 : t \ {e.1, e.2} ∈ facesOf (link 𝓕 {e.1, e.2})
      · exact hP.exists_notMem_right _ h1 htD
      suffices H : ∃ s ⊆ t \ {e.1, e.2}, #s = E.length + 1 ∧ s ∉ facesOf (link 𝓕 {e.1, e.2}) by
        obtain ⟨s, hs, hsc, hsB⟩ := H
        exact ⟨s, hs, hsc, fun h => hsB (facesOf_mono Set.sdiff_subset h)⟩
      have htV : t \ {e.1, e.2} ⊆ V \ {e.1, e.2} := sdiff_subset_sdiff (hsub t ht) le_rfl
      rcases Nat.even_or_odd E.length with hpar | hpar
      · -- the missing faces of the whole complex
        have h2 : t \ {e.1, e.2} ∪ {e.1, e.2} ∉ facesOf 𝓕 := fun h => h1 (by
          rw [facesOf_link]
          exact ⟨sdiff_disjoint, h⟩)
        have h3 : ({e.1, e.2} : Finset α) ⊆ V := by
          obtain ⟨T, hT, -⟩ := (facesOf_link 𝓕 _).ge
            (hL.isNeighborlyOn ∅ (empty_subset _) (by simp) |> (facesOf_link 𝓕 _).le)
          exact subset_union_right.trans (hV _ hT.2)
        obtain ⟨N, hN1, hN2, hN3⟩ := hM hpar.add_one _
          (union_subset ((sdiff_subset).trans (hsub t ht)) h3) h2
        have h4 : N \ {e.1, e.2} ⊆ t \ {e.1, e.2} :=
          sdiff_le_iff'.2 hN1
        have h5 : N \ {e.1, e.2} ∉ facesOf (link 𝓕 {e.1, e.2}) := fun h => hN3 (by
          rw [facesOf_link] at h
          refine isLowerSet_facesOf 𝓕 (?_ : N ⊆ _) h.2
          rw [sdiff_union_self_eq_union]
          exact subset_union_left)
        refine ⟨_, h4, ?_, h5⟩
        have h6 : N \ {e.1, e.2} ≠ N := fun h => hN3 (isLowerSet_facesOf 𝓕
          (show N ⊆ t from h ▸ h4.trans sdiff_subset) ht)
        have h7 := card_lt_card (ssubset_of_subset_of_ne sdiff_subset h6)
        have h8 : ¬#(N \ {e.1, e.2}) ≤ E.length := fun h =>
          h5 (hL.isNeighborlyOn _ (h4.trans htV) h)
        omega
      · exact hL.hasMissingFacesOfCard hpar _ htV h1

/-! ### Sewing a new vertex -/

/-- The complex with a new vertex `v`: the faces of `B` and the sets `{v} ∪ t` with
`t ∈ D ∩ B`. -/
def sewComplex (D B : Set (Finset α)) (v : α) : Set (Finset α) :=
  {t | (v ∉ t ∧ t ∈ B) ∨ (v ∈ t ∧ t.erase v ∈ D ∧ t.erase v ∈ B)}

/-- The sequence of pairs after sewing a new vertex `v`: the second element of each pair is joined
with the new vertex, and its first element is the new vertex for the next pair. -/
def sewPairs : List (α × α) → α → List (α × α)
  | [], _ => []
  | e :: E, v => (e.2, v) :: sewPairs E e.1

omit [DecidableEq α] in
@[simp] theorem length_sewPairs (E : List (α × α)) (v : α) :
    (sewPairs E v).length = E.length := by
  induction E generalizing v with
  | nil => rfl
  | cons e E ih => rw [sewPairs, List.length_cons, List.length_cons, ih]

/-- **Neighborliness after sewing** (arXiv:2505.20699, Lemma 7.6). -/
theorem IsBalancedPair.isNeighborlyOn {k : ℕ} {Γ D B : Set (Finset α)} (h : IsBalancedPair k Γ D B)
    (hN : IsNeighborlyOn k Γ V) : IsNeighborlyOn k (sewComplex D B v) (insert v V) := by
  intro t ht hc
  by_cases hv : v ∈ t
  · have h1 := card_erase_lt_of_mem hv
    have h2 : t.erase v ∈ Γ := hN _ (subset_insert_iff.1 ht) (by omega)
    exact Or.inr ⟨hv, h.mem_left _ h2 (by omega), h.mem_right _ h2 (by omega)⟩
  · exact Or.inl ⟨hv, h.mem_right _ (hN t ((subset_insert_iff_of_notMem hv).1 ht) hc) hc⟩

/-- **Missing faces after sewing** (arXiv:2505.20699, Lemma 7.6). -/
theorem IsBalancedPair.hasMissingFacesOfCard {k : ℕ} {Γ D B : Set (Finset α)}
    (h : IsBalancedPair k Γ D B) (hB : B ⊆ Γ) (hM : HasMissingFacesOfCard k Γ V) (hv : v ∉ V) :
    HasMissingFacesOfCard k (sewComplex D B v) (insert v V) := by
  -- sets without the new vertex
  have key : ∀ t ⊆ V, t ∉ B → ∃ s ⊆ t, #s = k + 1 ∧ s ∉ B := fun t htV ht => by
    by_cases h1 : t ∈ Γ
    · exact h.exists_notMem_right t h1 ht
    · obtain ⟨s, hs, hc, hsΓ⟩ := hM t htV h1
      exact ⟨s, hs, hc, fun h => hsΓ (hB h)⟩
  have key' : ∀ s ⊆ V, s ∉ B → s ∉ sewComplex D B v := fun s hsV hs => by
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact hs h
    · exact hv (hsV h)
  intro t ht htS
  by_cases hvt : v ∈ t
  · have htV : t.erase v ⊆ V := subset_insert_iff.1 ht
    by_cases h1 : t.erase v ∈ B
    · have h2 : t.erase v ∉ D := fun h => htS (Or.inr ⟨hvt, h, h1⟩)
      obtain ⟨s, hs, hc, hsD⟩ := h.exists_notMem_left _ (hB h1) h2
      have hvs : v ∉ s := fun h => notMem_erase v t (hs h)
      refine ⟨insert v s, insert_subset hvt (hs.trans (erase_subset _ _)), by
        rw [card_insert_of_notMem hvs, hc], ?_⟩
      rintro (⟨h, -⟩ | ⟨-, h, -⟩)
      · exact h (mem_insert_self v s)
      · rw [erase_insert hvs] at h
        exact hsD h
    · obtain ⟨s, hs, hc, hsB⟩ := key _ htV h1
      exact ⟨s, hs.trans (erase_subset _ _), hc, key' s (hs.trans htV) hsB⟩
  · have htV : t ⊆ V := (subset_insert_iff_of_notMem hvt).1 ht
    obtain ⟨s, hs, hc, hsB⟩ := key t htV fun h => htS (Or.inl ⟨hvt, h⟩)
    exact ⟨s, hs, hc, key' s (hs.trans htV) hsB⟩

/-- The link of the pair formed by the second element of the first pair and the new vertex: it is
obtained from the link of the first pair by sewing its first element. -/
theorem link_sewComplex {a b : α} {E : List (α × α)} (h𝓕 : HasNeighbors 𝓕) (hV : ∀ W ∈ 𝓕, W ⊆ V)
    (hab : a ≠ b) (hv : v ∉ V) :
    link (sewComplex (facesOf (sewSet ((a, b) :: E) 𝓕))
        (facesOf (𝓕 \ sewSet ((a, b) :: E) 𝓕)) v) {b, v} =
      sewComplex (facesOf (sewSet E (link 𝓕 {a, b})))
        (facesOf (link 𝓕 {a, b} \ sewSet E (link 𝓕 {a, b}))) a := by
  have hdisj : ∀ t ∈ facesOf (link 𝓕 {a, b}), a ∉ t ∧ b ∉ t ∧ v ∉ t ∧ b ∈ V := by
    rintro t ⟨T, ⟨hT, hTe⟩, htT⟩
    rw [disjoint_insert_right, disjoint_singleton_right] at hT
    exact ⟨fun h => hT.1 (htT h), fun h => hT.2 (htT h),
      fun h => hv (hV _ hTe (mem_union_left _ (htT h))), hV _ hTe (by simp)⟩
  -- the faces that contain `b`, in terms of the link
  have key : ∀ t, b ∉ t → v ∉ t → b ≠ v → (t ∪ {b, v} ∈ sewComplex
      (facesOf (sewSet ((a, b) :: E) 𝓕)) (facesOf (𝓕 \ sewSet ((a, b) :: E) 𝓕)) v ↔
        t.erase a ∈ facesOf (link 𝓕 {a, b} \ sewSet E (link 𝓕 {a, b})) ∧
          (a ∈ t → t.erase a ∈ facesOf (sewSet E (link 𝓕 {a, b})))) := by
    intro t hbt hvt hbv
    have h1 : (t ∪ {b, v}).erase v = insert b t := by
      ext x
      simp only [mem_erase, mem_union, mem_insert, mem_singleton]
      constructor
      · tauto
      · rintro (rfl | h)
        · exact ⟨hbv, by simp⟩
        · exact ⟨fun h' => hvt (h' ▸ h), Or.inl h⟩
    have h2 : insert b t \ {a, b} = t.erase a := by
      ext x
      simp only [mem_sdiff, mem_erase, mem_insert, mem_singleton, not_or]
      constructor
      · tauto
      · exact fun h => ⟨Or.inr h.2, h.1, fun h' => hbt (h' ▸ h.2)⟩
    have h3 : {a, b} ⊆ insert b t ↔ a ∈ t := by
      rw [insert_subset_iff, singleton_subset_iff]
      simp [hab]
    have h4 : t ∪ {b, v} ∈ sewComplex (facesOf (sewSet ((a, b) :: E) 𝓕))
        (facesOf (𝓕 \ sewSet ((a, b) :: E) 𝓕)) v ↔
        insert b t ∈ facesOf (sewSet ((a, b) :: E) 𝓕) ∧
          insert b t ∈ facesOf (𝓕 \ sewSet ((a, b) :: E) 𝓕) := by
      rw [← h1]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd (by simp) h
        · exact h
      · exact fun h => Or.inr ⟨by simp, h⟩
    have h5 : insert b t ∈ facesOf (sewSet ((a, b) :: E) 𝓕) ↔
        t.erase a ∈ facesOf (link 𝓕 {a, b} \ sewSet E (link 𝓕 {a, b})) := by
      rw [mem_facesOf_sewSet_cons, h2]
    rw [h4, h5]
    refine and_congr_right fun h6 => ?_
    have h7 : insert b t ∈ facesOf 𝓕 := facesOf_mono (sewSet_subset _ _) (h5.2 h6)
    have h8 := notMem_facesOf_sdiff_sewSet_cons h𝓕 (e := (a, b)) (E := E) h7
    rw [h3, h2] at h8
    tauto
  ext t
  rw [mem_link, disjoint_insert_right, disjoint_singleton_right]
  constructor
  · rintro ⟨⟨hbt, hvt⟩, h⟩
    rcases eq_or_ne b v with rfl | hbv
    · exfalso
      rcases h with ⟨h, -⟩ | ⟨-, ⟨W, hW, hW'⟩, -⟩
      · exact h (by simp)
      · exact hv (hV W hW.1 (hW.2.1 (by simp)))
    · obtain ⟨h1, h2⟩ := (key t hbt hvt hbv).1 h
      by_cases hat : a ∈ t
      · exact Or.inr ⟨hat, h2 hat, h1⟩
      · rw [erase_eq_of_notMem hat] at h1
        exact Or.inl ⟨hat, h1⟩
  · intro h
    have h0 : t.erase a ∈ facesOf (link 𝓕 {a, b} \ sewSet E (link 𝓕 {a, b})) ∧
        (a ∈ t → t.erase a ∈ facesOf (sewSet E (link 𝓕 {a, b}))) ∧ (a ∈ t → a ∈ V) := by
      rcases h with ⟨hat, h⟩ | ⟨hat, h, h'⟩
      · rw [erase_eq_of_notMem hat]
        exact ⟨h, fun h => absurd h hat, fun h => absurd h hat⟩
      · refine ⟨h', fun _ => h, fun _ => ?_⟩
        obtain ⟨T, hT, -⟩ := h'
        exact hV _ hT.1.2 (by simp)
    obtain ⟨-, h2, h3, hbV⟩ := hdisj _ (facesOf_mono Set.sdiff_subset h0.1)
    have hbt : b ∉ t := fun h => h2 (mem_erase.2 ⟨hab.symm, h⟩)
    have hvt : v ∉ t := fun h => by
      by_cases hva : v = a
      · exact hv (hva ▸ h0.2.2 (hva ▸ h))
      · exact h3 (mem_erase.2 ⟨hva, h⟩)
    exact ⟨⟨hbt, hvt⟩, (key t hbt hvt fun h => hv (h ▸ hbV)).2 ⟨h0.1, h0.2.1⟩⟩

/-- **The condition holds again after sewing** (arXiv:2505.20699, Lemma 7.9). -/
theorem IsSewable.sew {E : List (α × α)} :
    ∀ {𝓕 : Set (Finset α)} {V : Finset α} {v : α}, IsSewable E (facesOf 𝓕) V →
      (∀ W ∈ 𝓕, W ⊆ V) → HasNeighbors 𝓕 → v ∉ V →
      IsSewable (sewPairs E v)
        (sewComplex (facesOf (sewSet E 𝓕)) (facesOf (𝓕 \ sewSet E 𝓕)) v) (insert v V) := by
  induction E with
  | nil =>
    intro 𝓕 V v h _ _ _
    have h1 : 𝓕 \ sewSet [] 𝓕 = 𝓕 := Set.sdiff_empty
    rw [h1]
    exact Or.inl ⟨notMem_empty v, h⟩
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    intro 𝓕 V v h hV h𝓕 hv
    have hP := h.isBalancedPair hV h𝓕
    obtain ⟨hab, hN, hM, hL⟩ := h
    rw [← facesOf_link] at hL
    have hLV : ∀ T ∈ link 𝓕 {a, b}, T ⊆ V \ {a, b} := fun T hT =>
      subset_sdiff.2 ⟨subset_union_left.trans (hV _ hT.2), hT.1⟩
    obtain ⟨T, hT, -⟩ := hL.isNeighborlyOn ∅ (empty_subset _) (by simp)
    have haV : a ∈ V := hV _ hT.2 (by simp)
    have hbV : b ∈ V := hV _ hT.2 (by simp)
    have h1 := ih (v := a) hL hLV (h𝓕.link _) (by simp)
    have h2 : insert v V \ {b, v} = insert a (V \ {a, b}) := by
      ext x
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
      constructor
      · rintro ⟨rfl | h, h3, h4⟩
        · exact absurd rfl h4
        · by_cases hx : x = a
          · exact Or.inl hx
          · exact Or.inr ⟨h, hx, h3⟩
      · rintro (rfl | ⟨h, h3, h4⟩)
        · exact ⟨Or.inr haV, hab, fun h => hv (h ▸ haV)⟩
        · exact ⟨Or.inr h, h4, fun h' => hv (h' ▸ h)⟩
    rw [sewPairs, IsSewable, length_sewPairs, link_sewComplex h𝓕 hV hab hv, h2]
    exact ⟨fun h : b = v => hv (h ▸ hbV), hP.isNeighborlyOn hN,
      fun h => hP.hasMissingFacesOfCard (facesOf_mono Set.sdiff_subset) (hM h) hv, h1⟩

/-! ### Relabeling -/

/-- The condition for a sequence of pairs is preserved by injective maps. -/
theorem IsSewable.map {β : Type*} [DecidableEq β] (f : α ↪ β) {E : List (α × α)} :
    ∀ {Γ : Set (Finset α)} {Γ' : Set (Finset β)} {V : Finset α}, IsSewable E Γ V →
      (∀ t : Finset α, t.map f ∈ Γ' ↔ t ∈ Γ) →
        IsSewable (E.map fun e => (f e.1, f e.2)) Γ' (V.map f) := by
  induction E with
  | nil =>
    intro Γ Γ' V h hΓ
    have h1 := (hΓ ∅).2 h
    rwa [map_empty] at h1
  | cons e E ih =>
    intro Γ Γ' V h hΓ
    obtain ⟨he, hN, hM, hL⟩ := h
    have hpair : ({f e.1, f e.2} : Finset β) = ({e.1, e.2} : Finset α).map f := by
      rw [map_insert, map_singleton]
    have h1 := ih (Γ' := link Γ' {f e.1, f e.2}) hL fun t => by
      rw [mem_link, mem_link, hpair, disjoint_map, ← map_union, hΓ]
    rw [List.map_cons, IsSewable, List.length_map]
    refine ⟨f.injective.ne he, fun t ht hc => ?_, fun hodd t ht htΓ => ?_, ?_⟩
    · obtain ⟨s, hs, rfl⟩ := subset_map_iff.1 ht
      exact (hΓ s).2 (hN s hs (by rwa [card_map] at hc))
    · obtain ⟨s, hs, rfl⟩ := subset_map_iff.1 ht
      obtain ⟨r, hr, hc, hrΓ⟩ := hM hodd s hs fun h => htΓ ((hΓ s).2 h)
      exact ⟨r.map f, map_subset_map.2 hr, by rw [card_map, hc], fun h => hrΓ ((hΓ r).1 h)⟩
    · have h2 : (V.map f) \ {f e.1, f e.2} = (V \ {e.1, e.2}).map f := by
        rw [hpair, map_sdiff]
      rw [h2]
      exact h1

end TopComb.NearlyNeighborly
