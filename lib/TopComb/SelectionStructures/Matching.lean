module

public import TopComb.SelectionStructures.LinkCriterion

/-!
# Matching complexes of hypergraphs

A finite multi-hypergraph is given by a family `h : E → Finset α` of edges. Its matching complex
`matchingComplex h` has as faces the nonempty sets of edges that are pairwise disjoint. For a finite
set `S` of edges, `matchingOn h S` is the matching complex of the edges in `S`.

* `link_matchingOn`, `deletion_matchingOn`: links and deletions are matching complexes.
* `isConnBelow_matchingOn_of_subset`: the connectivity after adding edges one at a time.
* `parallelExpansion_matchingComplex`: **a parallel expansion of a matching complex is the matching
  complex of the hypergraph in which the edges are repeated.**

The statement on parallel expansions is Lemma 1 of P. Soberón, *KKM theorems and discrete geometry
beyond matroids*, arXiv:2606.16832. Uniform hypergraphs are studied in
`TopComb.SelectionStructures.MatchingUniform`.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopologicalSpace

namespace TopComb.SelectionStructures

variable {E α : Type*} {h : E → Finset α}

/-- The matching complex of the multi-hypergraph with the edges `h e`, `e ∈ E`: its faces are the
nonempty finite sets of pairwise disjoint edges. -/
def matchingComplex (h : E → Finset α) : PreAbstractSimplicialComplex E where
  faces := {σ | σ.Nonempty ∧ (σ : Set E).Pairwise fun e f => Disjoint (h e) (h f)}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.1, fun _ hτσ hτ => ⟨hτ, hσ.2.mono (coe_subset.2 hτσ)⟩⟩

theorem mem_matchingComplex {σ : Finset E} : σ ∈ matchingComplex h ↔
    σ.Nonempty ∧ (σ : Set E).Pairwise fun e f => Disjoint (h e) (h f) := Iff.rfl

/-- The matching complex of the edges in the finite set `S`. -/
abbrev matchingOn (h : E → Finset α) (S : Finset E) : PreAbstractSimplicialComplex E :=
  inducedComplex (matchingComplex h) S

theorem singleton_mem_matchingOn {S : Finset E} {e : E} : {e} ∈ matchingOn h S ↔ e ∈ S := by
  simp [mem_matchingComplex]

theorem nonempty_poly_matchingOn {S : Finset E} {e : E} (he : e ∈ S) :
    Nonempty (Nerve.Poly (matchingOn h S)) :=
  NerveConn.nonempty_poly_of_mem (singleton_mem_matchingOn.2 he)

variable [DecidableEq E]

theorem deletion_matchingOn (S : Finset E) (e : E) :
    deletion (matchingOn h S) {e} = matchingOn h (S.erase e) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_deletion, mem_inducedComplex, mem_inducedComplex, singleton_subset_iff,
    subset_erase, and_assoc]

variable [DecidableEq α]

/-- **Links of matching complexes.** If the edges are not empty, the link of a matching `σ` is the
matching complex of the edges that are disjoint from all edges of `σ`. -/
theorem link_matchingOn (hne : ∀ e, (h e).Nonempty) {S σ : Finset E}
    (hσ : σ ∈ augFaces (matchingOn h S)) :
    link (matchingOn h S) σ = matchingOn h (S.filter fun e => ∀ f ∈ σ, Disjoint (h e) (h f)) := by
  have hσS : σ ⊆ S := by
    rcases hσ with rfl | hσ
    exacts [empty_subset _, hσ.2]
  have hσd : (σ : Set E).Pairwise fun e f => Disjoint (h e) (h f) := by
    rcases hσ with rfl | hσ
    exacts [by simp, hσ.1.2]
  refine SetLike.ext fun τ => ?_
  rw [mem_link_nonempty, mem_inducedComplex, mem_inducedComplex, mem_matchingComplex,
    mem_matchingComplex, union_subset_iff]
  constructor
  · rintro ⟨h₁, hdis, ⟨-, h₂⟩, h₃, -⟩
    refine ⟨⟨h₁, h₂.mono (coe_subset.2 subset_union_left)⟩, fun e he => mem_filter.2
      ⟨h₃ he, fun f hf => h₂ (mem_union_left _ he) (mem_union_right _ hf) ?_⟩⟩
    rintro rfl
    exact disjoint_left.1 hdis he hf
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    have key : ∀ e ∈ τ, ∀ f ∈ σ, Disjoint (h e) (h f) := fun e he => (mem_filter.1 (h₃ he)).2
    refine ⟨h₁, disjoint_left.2 fun e he he' => ?_, ⟨h₁.mono subset_union_left, ?_⟩,
      h₃.trans (filter_subset _ _), hσS⟩
    · exact (hne e).ne_empty (disjoint_self_iff_empty _ |>.1 (key e he e he'))
    · intro e he f hf hef
      rcases mem_union.1 he with he | he <;> rcases mem_union.1 hf with hf | hf
      exacts [h₂ he hf hef, key e he f hf, (key f hf e he).symm, hσd he hf hef]

theorem link_singleton_matchingOn (hne : ∀ e, (h e).Nonempty) {S : Finset E} {e : E}
    (he : e ∈ S) : link (matchingOn h S) {e} =
      matchingOn h (S.filter fun f => Disjoint (h f) (h e)) := by
  rw [link_matchingOn hne (.inr (singleton_mem_matchingOn.2 he))]
  simp

omit [DecidableEq α] in
/-- An edge that is disjoint from all others gives a cone. -/
theorem isConnBelow_matchingOn_of_forall_disjoint {S : Finset E} {e : E} (he : e ∈ S)
    (hd : ∀ f ∈ S, f ≠ e → Disjoint (h f) (h e)) (m : ℕ) :
    IsConnBelow m (Nerve.Poly (matchingOn h S)) := by
  refine isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _) (v := e)
    ⟨singleton_mem_matchingOn.2 he, fun σ hσ => ⟨⟨insert_nonempty _ _, ?_⟩,
      insert_subset he hσ.2⟩⟩ m
  rw [coe_insert]
  refine hσ.1.2.insert fun f hf hne => ?_
  have := hd f (hσ.2 hf) hne.symm
  exact ⟨this.symm, this⟩

/-- **Adding edges.** Let `S₀ ⊆ S`. Suppose that the matching complex of `S₀` is `m`-connected and
that for all `S'` between `S₀` and `S` and all `e ∈ S ∖ S'` the matching complex of the edges of
`S'` that are disjoint from `e` is `(m - 1)`-connected. Then the matching complex of `S` is
`m`-connected. -/
theorem isConnBelow_matchingOn_of_subset (hne : ∀ e, (h e).Nonempty) {S₀ S : Finset E} {m : ℕ}
    (hS : S₀ ⊆ S) (h₀ : IsConnBelow (m + 1) (Nerve.Poly (matchingOn h S₀)))
    (hstep : ∀ S', S₀ ⊆ S' → S' ⊆ S → ∀ e ∈ S, e ∉ S' →
      IsConnBelow m (Nerve.Poly (matchingOn h (S'.filter fun f => Disjoint (h f) (h e))))) :
    IsConnBelow (m + 1) (Nerve.Poly (matchingOn h S)) := by
  suffices H : ∀ T : Finset E, T ⊆ S → IsConnBelow (m + 1) (Nerve.Poly (matchingOn h (S₀ ∪ T))) by
    have := H S Subset.rfl
    rwa [union_eq_right.2 hS] at this
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ => by rwa [union_empty]
  | insert e T heT ih =>
    intro hT
    have hT' := (subset_insert e T).trans hT
    have heS := hT (mem_insert_self e T)
    rw [union_insert]
    by_cases he : e ∈ S₀ ∪ T
    · rw [insert_eq_of_mem he]
      exact ih hT'
    have heI := mem_insert_self e (S₀ ∪ T)
    refine isConnBelow_of_deletion_link (singleton_mem_matchingOn.2 heI) ?_ ?_
    · rw [deletion_matchingOn, erase_insert he]
      exact ih hT'
    · rw [link_singleton_matchingOn hne heI, filter_insert, ite_eq_right fun h' =>
        (hne e).ne_empty (disjoint_self_iff_empty _ |>.1 h')]
      exact hstep _ subset_union_left (union_subset hS hT') e heS he

omit [DecidableEq α] in
/-- **Parallel expansions of matching complexes** (Lemma 1 of arXiv:2606.16832). Let the edges of
the hypergraph be nonempty. The parallel expansion of its matching complex by the sets `D w` is the
matching complex of the multi-hypergraph that contains the edge `w` once for every element of
`D w`. For the skeleta of the matching complex see also `parallelExpansion_skeleton`. -/
theorem parallelExpansion_matchingComplex [Fintype E] (hne : ∀ e, (h e).Nonempty)
    (D : E → Finset ℕ) : parallelExpansion (matchingComplex h) D =
      matchingOn (fun v : E × ℕ => h v.1) (univ.biUnion fun e => (D e).image (Prod.mk e)) := by
  refine SetLike.ext fun τ => ?_
  rw [mem_parallelExpansion, mem_inducedComplex, mem_matchingComplex, mem_matchingComplex,
    image_nonempty, and_assoc, and_assoc]
  have hD : (∀ v ∈ τ, v.2 ∈ D v.1) ↔
      τ ⊆ univ.biUnion fun e => (D e).image (Prod.mk e) := by
    refine forall₂_congr fun v _ => ?_
    simp only [mem_biUnion, mem_univ, true_and, mem_image]
    exact ⟨fun hv => ⟨v.1, v.2, hv, rfl⟩, by rintro ⟨e, i, hi, rfl⟩; exact hi⟩
  rw [← hD]
  refine and_congr_right fun _ => ?_
  rw [← and_assoc]
  refine and_congr_left fun _ => ⟨fun ⟨h₁, h₂⟩ v hv v' hv' hvv' => ?_, fun h₁ => ?_⟩
  · exact h₁ (mem_image_of_mem _ hv) (mem_image_of_mem _ hv') fun he => hvv' (h₂ hv hv' he)
  · have hinj : Set.InjOn Prod.fst (τ : Set (E × ℕ)) := fun v hv v' hv' he => by
      by_contra hvv'
      have : Disjoint (h v.1) (h v'.1) := h₁ hv hv' hvv'
      rw [he] at this
      exact (hne _).ne_empty (disjoint_self_iff_empty _ |>.1 this)
    refine ⟨?_, hinj⟩
    rw [coe_image]
    rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ he
    exact h₁ hv hv' fun hvv' => he (congrArg Prod.fst hvv')

end TopComb.SelectionStructures
