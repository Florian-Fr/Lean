import TopComb.Nerve.NerveLemma

/-!
# The nerve lemma

Let a simplicial complex `P` be the union of finitely many subcomplexes `U i` such that every
nonempty intersection of some of them is contractible. Then `P` is homotopy equivalent to the nerve
of the cover, the simplicial complex of the sets `τ` of indices with `⋂ i ∈ τ, U i` nonempty
(`TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_finite_cover`). The complex `P` may be infinite.

Here `PreAbstractSimplicialComplex α` is Mathlib's type of simplicial complexes with vertices in `α`
(not every element of `α` has to be a vertex), and `TopComb.Nerve.Poly P` is the polyhedron of `P`,
a topological space.
-/

open TopComb.Nerve

/-- If two contractible subcomplexes have a contractible intersection, their union is
contractible. -/
example {α : Type*} [DecidableEq α] (A B : PreAbstractSimplicialComplex α)
    (hA : ContractibleSpace (Poly A)) (hB : ContractibleSpace (Poly B))
    (hAB : ContractibleSpace (Poly (A ⊓ B))) : ContractibleSpace (Poly (A ⊔ B)) := by
  -- the intersection is nonempty, so it has a face
  obtain ⟨s, hsA, hsB⟩ : ∃ s, s ∈ A ∧ s ∈ B := by
    obtain ⟨x⟩ : Nonempty (Poly (A ⊓ B)) := inferInstance
    exact ⟨_, x.2⟩
  let U : Fin 2 → PreAbstractSimplicialComplex α := ![A, B]
  have hU : ∀ i, (U i).faces.Nonempty := Fin.forall_fin_two.2 ⟨⟨s, hsA⟩, ⟨s, hsB⟩⟩
  obtain ⟨e⟩ := nonempty_homotopyEquiv_nerve_of_finite_cover (P := A ⊔ B) (U := U)
    (Fin.forall_fin_two.2 ⟨le_sup_left, le_sup_right⟩)
    (fun σ hσ => Fin.exists_fin_two.2 hσ) hU fun τ hτ => by
      -- the nonempty sets of indices are `{0}`, `{1}` and `{0, 1}`
      have key : ∀ τ : Finset (Fin 2), τ.Nonempty → τ = {0} ∨ τ = {1} ∨ τ = {0, 1} := by decide
      rcases key τ hτ.1 with rfl | rfl | rfl
      · rwa [show ⨅ i ∈ ({0} : Finset (Fin 2)), U i = A by simp [U]]
      · rwa [show ⨅ i ∈ ({1} : Finset (Fin 2)), U i = B by simp [U]]
      · rwa [show ⨅ i ∈ ({0, 1} : Finset (Fin 2)), U i = A ⊓ B by simp [U, iInf_or, iInf_inf_eq]]
  -- the nerve is an edge, a cone with apex `0`
  have : ContractibleSpace (Poly (AbstractSimplicialComplex.nerve
      (fun i => (U i).faces) hU).toPreAbstractSimplicialComplex) := by
    have hface : ∀ τ : Finset (Fin 2), τ.Nonempty →
        τ ∈ AbstractSimplicialComplex.nerve (fun i => (U i).faces) hU := fun τ hτ =>
      ⟨hτ, s, Set.mem_iInter₂.2 fun i _ => (Fin.forall_fin_two (p := fun i => s ∈ (U i).faces)).2
        ⟨hsA, hsB⟩ i⟩
    exact TopComb.contractibleSpace_poly_of_isCone _ (PreAbstractSimplicialComplex.le_top _)
      (v := 0)
      ⟨hface _ (Finset.singleton_nonempty _), fun σ _ => hface _ (Finset.insert_nonempty _ _)⟩
  exact e.contractibleSpace
