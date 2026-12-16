module

public import TopComb.Connectivity.GlueComplex

/-!
# Gluing connectivity along finite covers

Let `A i`, `i ∈ S`, be finitely many precomplexes, with polyhedra in the realization of an
abstract simplicial complex `K`. If the polyhedron of every intersection of `t ≥ 1` of them is
`(c - t)`-connected (`IsConnBelow (c + 1 - t)`, for `t ≤ c + 1`), then the polyhedron of their
union is `(c - 1)`-connected (`TopComb.isConnBelow_poly_biSup`). This is the case of a cover whose
nerve is a full simplex in the connectivity form of the nerve theorem (A. Björner, *Topological
methods*, Handbook of Combinatorics (1995), Theorem 10.6 (ii)).

The proof is the standard induction on the number of pieces: the union of the first pieces meets
the last piece `A a` in the union of the precomplexes `A a ⊓ A i`, whose intersections are
intersections of one more piece; the binary gluing lemma `TopComb.isConnBelow_poly_sup` joins the
two parts.

* `TopComb.mem_iInf_iff`, `TopComb.mem_biInf_iff`, `TopComb.mem_biSup_iff`: faces of infima and
  suprema of precomplexes.
* `TopComb.isConnBelow_poly_biSup`: the gluing lemma for finite covers.
-/

@[expose] public section

noncomputable section

open TopologicalSpace Finset

namespace TopComb

variable {ι κ : Type}

/-- Faces of an infimum of precomplexes: the nonempty sets that are faces of every member. -/
theorem mem_iInf_iff {κ : Sort*} (A : κ → PreAbstractSimplicialComplex ι) {σ : Finset ι} :
    σ ∈ ⨅ i, A i ↔ σ.Nonempty ∧ ∀ i, σ ∈ A i := by
  change σ ∈ (⋂ P ∈ Set.range A, P.faces) ∩ {t | t.Nonempty} ↔ _
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_range, Set.mem_ofPred_eq,
    forall_exists_index, forall_apply_eq_imp_iff]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- Faces of a finite intersection of precomplexes over a nonempty index set. -/
theorem mem_biInf_iff (A : κ → PreAbstractSimplicialComplex ι) {T : Finset κ}
    (hT : T.Nonempty) {σ : Finset ι} : σ ∈ ⨅ i ∈ T, A i ↔ ∀ i ∈ T, σ ∈ A i := by
  simp only [mem_iInf_iff]
  constructor
  · exact fun h i hi => (h.2 i).2 hi
  · intro h
    obtain ⟨i, hi⟩ := hT
    have hne : σ.Nonempty := ((A i).isRelLowerSet_faces (h i hi)).1
    exact ⟨hne, fun j => ⟨hne, fun hj => h j hj⟩⟩

/-- Faces of a finite union of precomplexes. -/
theorem mem_biSup_iff (A : κ → PreAbstractSimplicialComplex ι) (S : Finset κ) {σ : Finset ι} :
    σ ∈ ⨆ i ∈ S, A i ↔ ∃ i ∈ S, σ ∈ A i := by
  simp only [mem_iSup_iff, exists_prop]

/-- **Gluing along a finite cover.** Let `S` be a nonempty finite set of indices. If for every
nonempty `T ⊆ S` with `t = #T ≤ c + 1` elements the polyhedron of `⋂_{i ∈ T} A i` is
`IsConnBelow (c + 1 - t)` (that is, `(c - t)`-connected), then the polyhedron of `⋃_{i ∈ S} A i`
is `IsConnBelow c` (`(c - 1)`-connected). A. Björner, *Topological methods*, Handbook of
Combinatorics (1995), Theorem 10.6 (ii), for a cover whose nerve is a full simplex. -/
theorem isConnBelow_poly_biSup [DecidableEq κ] (K : AbstractSimplicialComplex ι) {S : Finset κ}
    (hS : S.Nonempty) {A : κ → PreAbstractSimplicialComplex ι} {c : ℕ}
    (h : ∀ T ⊆ S, T.Nonempty → #T ≤ c + 1 →
      IsConnBelow (c + 1 - #T) (poly K (⨅ i ∈ T, A i))) :
    IsConnBelow c (poly K (⨆ i ∈ S, A i)) := by
  induction S using Finset.induction_on generalizing A c with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a S ha ih =>
    -- the single piece `A a`
    have hsingle : (⨅ i ∈ ({a} : Finset κ), A i) = A a := by
      refine SetLike.ext fun σ => ?_
      rw [mem_biInf_iff _ (singleton_nonempty a)]
      simp
    have hA : ∀ {d : ℕ}, d ≤ c → IsConnBelow d (poly K (A a)) := by
      intro d hd
      have := h {a} (singleton_subset_iff.2 (mem_insert_self a S)) (singleton_nonempty a)
        (by simp)
      rw [hsingle, card_singleton, Nat.add_sub_cancel] at this
      exact this.mono hd
    have hsup : (⨆ i ∈ insert a S, A i) = A a ⊔ ⨆ i ∈ S, A i := by
      refine SetLike.ext fun σ => ?_
      change σ ∈ ⨆ i ∈ insert a S, A i ↔ σ ∈ A a ∨ σ ∈ ⨆ i ∈ S, A i
      rw [mem_biSup_iff, mem_biSup_iff]
      simp
    rcases S.eq_empty_or_nonempty with rfl | hS'
    · have : (⨆ i ∈ insert a (∅ : Finset κ), A i) = A a := by
        refine SetLike.ext fun σ => ?_
        rw [mem_biSup_iff]
        simp
      rw [this]
      exact hA le_rfl
    cases c with
    | zero =>
      obtain ⟨y⟩ := (hA le_rfl).1
      refine (isConnBelow_zero _).2 ⟨⟨y.1, ?_⟩⟩
      rw [hsup]
      exact Or.inl y.2
    | succ m =>
      rw [hsup]
      -- the union of the remaining pieces
      have hB : IsConnBelow (m + 1) (poly K (⨆ i ∈ S, A i)) :=
        ih hS' fun T hT hTne hTc => h T (hT.trans (subset_insert a S)) hTne hTc
      -- its intersection with `A a` is the union of the pieces `A a ⊓ A i`
      have hdist : A a ⊓ (⨆ i ∈ S, A i) = ⨆ i ∈ S, (A a ⊓ A i) := by
        refine SetLike.ext fun σ => ?_
        change σ ∈ A a ∧ σ ∈ ⨆ i ∈ S, A i ↔ _
        rw [mem_biSup_iff, mem_biSup_iff]
        exact ⟨fun ⟨h1, i, hi, h2⟩ => ⟨i, hi, h1, h2⟩, fun ⟨i, hi, h1, h2⟩ => ⟨h1, i, hi, h2⟩⟩
      have hAB : IsConnBelow m (poly K (A a ⊓ ⨆ i ∈ S, A i)) := by
        rw [hdist]
        refine ih hS' fun T hT hTne hTc => ?_
        have haT : a ∉ T := fun h' => ha (hT h')
        have hT' := h (insert a T) (insert_subset_insert a hT) (insert_nonempty a T)
          (by rw [card_insert_of_notMem haT]; omega)
        have hinf : (⨅ i ∈ T, (A a ⊓ A i)) = ⨅ i ∈ insert a T, A i := by
          refine SetLike.ext fun σ => ?_
          rw [mem_biInf_iff _ hTne, mem_biInf_iff _ (insert_nonempty a T)]
          constructor
          · intro h' i hi
            rcases mem_insert.1 hi with rfl | hi
            · obtain ⟨j, hj⟩ := hTne
              exact (h' j hj).1
            · exact (h' i hi).2
          · exact fun h' i hi => ⟨h' a (mem_insert_self a T), h' i (mem_insert_of_mem hi)⟩
        rw [hinf]
        rw [card_insert_of_notMem haT] at hT'
        exact hT'.mono (by omega)
      exact isConnBelow_poly_sup K (hA le_rfl) hB hAB

end TopComb
