import TopComb.Morse.Patchwork
import TopComb.Morse.Simplicial
import TopComb.Morse.SmallFibers

/-! # Axiom audit of acyclic matchings on posets

Prints the main results of `Morse/Matching.lean`, `Morse/SmallFibers.lean`, `Morse/Patchwork.lean`
and `Morse/Simplicial.lean` and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. The examples at the end test the decision procedure for
acyclicity and the passage from matchings to collapses. Run with `lake env lean
-DwarningAsError=true Audit/PosetMatching.lean`. -/

#check TopComb.PosetMatching.ext_pairs
/--
info: 'TopComb.PosetMatching.ext_pairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.ext_pairs

#check TopComb.PosetMatching.pairs_ofPairs
/--
info: 'TopComb.PosetMatching.pairs_ofPairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.pairs_ofPairs

#check TopComb.PosetMatching.existsUnique_pairs_eq_iff
/--
info: 'TopComb.PosetMatching.existsUnique_pairs_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.existsUnique_pairs_eq_iff

#check TopComb.PosetMatching.isAcyclic_of_strictMono_step
/--
info: 'TopComb.PosetMatching.isAcyclic_of_strictMono_step' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAcyclic_of_strictMono_step

#check TopComb.PosetMatching.isAcyclic_of_monotone
/--
info: 'TopComb.PosetMatching.isAcyclic_of_monotone' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAcyclic_of_monotone

#check TopComb.PosetMatching.forall_not_transGen_iff_not_exists_cycle
/--
info: 'TopComb.PosetMatching.forall_not_transGen_iff_not_exists_cycle' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.forall_not_transGen_iff_not_exists_cycle

#check TopComb.PosetMatching.isAcyclic_iff_not_exists_cycle
/--
info: 'TopComb.PosetMatching.isAcyclic_iff_not_exists_cycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAcyclic_iff_not_exists_cycle

#check TopComb.PosetMatching.isAcyclic_iff_covBy_of_rank
/--
info: 'TopComb.PosetMatching.isAcyclic_iff_covBy_of_rank' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAcyclic_iff_covBy_of_rank

#check TopComb.PosetMatching.isAcyclic_iff_covBy
/--
info: 'TopComb.PosetMatching.isAcyclic_iff_covBy' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAcyclic_iff_covBy

#check TopComb.PosetMatching.isAcyclic_iff_not_exists_cycle_covBy
/--
info: 'TopComb.PosetMatching.isAcyclic_iff_not_exists_cycle_covBy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAcyclic_iff_not_exists_cycle_covBy

#check TopComb.PosetMatching.IsAcyclic.exists_maximal
/--
info: 'TopComb.PosetMatching.IsAcyclic.exists_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.exists_maximal

#check TopComb.PosetMatching.IsAcyclic.exists_minimal
/--
info: 'TopComb.PosetMatching.IsAcyclic.exists_minimal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.exists_minimal

#check TopComb.PosetMatching.isAcyclic_iff_wellFounded
/--
info: 'TopComb.PosetMatching.isAcyclic_iff_wellFounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAcyclic_iff_wellFounded

#check TopComb.PosetMatching.mem_pairs_ofPairList
/--
info: 'TopComb.PosetMatching.mem_pairs_ofPairList' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.mem_pairs_ofPairList

#check TopComb.PosetMatching.mem_critical_insertPair
/--
info: 'TopComb.PosetMatching.mem_critical_insertPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.mem_critical_insertPair

#check TopComb.PosetMatching.IsAcyclic.insertPair
/--
info: 'TopComb.PosetMatching.IsAcyclic.insertPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.insertPair

#check TopComb.PosetMatching.isAcyclic_iff_iterate_peel
/--
info: 'TopComb.PosetMatching.isAcyclic_iff_iterate_peel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAcyclic_iff_iterate_peel

#check TopComb.PosetMatching.IsAcyclic.exists_freePair
/--
info: 'TopComb.PosetMatching.IsAcyclic.exists_freePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.exists_freePair

#check TopComb.PosetMatching.mk_mem_pairs_comap
/--
info: 'TopComb.PosetMatching.mk_mem_pairs_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.mk_mem_pairs_comap

#check TopComb.PosetMatching.IsAcyclic.comap
/--
info: 'TopComb.PosetMatching.IsAcyclic.comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.comap

#check TopComb.PosetMatching.IsInvariant.mem_critical_restrict
/--
info: 'TopComb.PosetMatching.IsInvariant.mem_critical_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsInvariant.mem_critical_restrict

#check TopComb.PosetMatching.universal_le_iff
/--
info: 'TopComb.PosetMatching.universal_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.universal_le_iff

#check TopComb.PosetMatching.Universal.lift
/--
info: 'TopComb.PosetMatching.Universal.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.Universal.lift

#check TopComb.PosetMatching.Universal.hom_ext
/--
info: 'TopComb.PosetMatching.Universal.hom_ext' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.Universal.hom_ext

#check TopComb.PosetMatching.toUniversal_le_iff_exists
/--
info: 'TopComb.PosetMatching.toUniversal_le_iff_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.toUniversal_le_iff_exists

#check TopComb.PosetMatching.IsAcyclic.toUniversal_eq_iff
/--
info: 'TopComb.PosetMatching.IsAcyclic.toUniversal_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.toUniversal_eq_iff

#check TopComb.PosetMatching.IsAcyclic.bijOn_blocks
/--
info: 'TopComb.PosetMatching.IsAcyclic.bijOn_blocks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.bijOn_blocks

#check TopComb.PosetMatching.IsAcyclic.le_iff_blocksEquiv
/--
info: 'TopComb.PosetMatching.IsAcyclic.le_iff_blocksEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.le_iff_blocksEquiv

#check TopComb.PosetMatching.IsAcyclic.isPartialOrder_blocks
/--
info: 'TopComb.PosetMatching.IsAcyclic.isPartialOrder_blocks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.isPartialOrder_blocks

#check TopComb.hasSmallFibers_of_forall
/--
info: 'TopComb.hasSmallFibers_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasSmallFibers_of_forall

#check TopComb.PosetMatching.mem_pairs_ofSmallFibers
/--
info: 'TopComb.PosetMatching.mem_pairs_ofSmallFibers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.mem_pairs_ofSmallFibers

#check TopComb.PosetMatching.isAcyclic_ofSmallFibers
/--
info: 'TopComb.PosetMatching.isAcyclic_ofSmallFibers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAcyclic_ofSmallFibers

#check TopComb.PosetMatching.IsAcyclic.ofSmallFibers_toUniversal
/--
info: 'TopComb.PosetMatching.IsAcyclic.ofSmallFibers_toUniversal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.ofSmallFibers_toUniversal

#check TopComb.PosetMatching.isAcyclic_iff_exists_smallFibers
/--
info: 'TopComb.PosetMatching.isAcyclic_iff_exists_smallFibers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAcyclic_iff_exists_smallFibers

#check TopComb.PosetMatching.isAcyclic_iff_edge
/--
info: 'TopComb.PosetMatching.isAcyclic_iff_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAcyclic_iff_edge

#check TopComb.PosetMatching.isAcyclic_iff_hasse
/--
info: 'TopComb.PosetMatching.isAcyclic_iff_hasse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAcyclic_iff_hasse

#check TopComb.PosetMatching.isAcyclic_iff_exists_linearOrder
/--
info: 'TopComb.PosetMatching.isAcyclic_iff_exists_linearOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAcyclic_iff_exists_linearOrder

#check TopComb.PosetMatching.IsCollapsingOrderFor.fiber_mem_blocks
/--
info: 'TopComb.PosetMatching.IsCollapsingOrderFor.fiber_mem_blocks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsCollapsingOrderFor.fiber_mem_blocks

#check TopComb.PosetMatching.IsAcyclic.linearExtensionEquiv
/--
info: 'TopComb.PosetMatching.IsAcyclic.linearExtensionEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.linearExtensionEquiv

#check TopComb.PosetMatching.IsAcyclic.exists_collapsingOrder
/--
info: 'TopComb.PosetMatching.IsAcyclic.exists_collapsingOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.exists_collapsingOrder

#check TopComb.PosetMatching.IsAcyclic.exists_collapsingOrder_fin
/--
info: 'TopComb.PosetMatching.IsAcyclic.exists_collapsingOrder_fin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.exists_collapsingOrder_fin

#check TopComb.sigmaLexHomEquiv
/--
info: 'TopComb.sigmaLexHomEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaLexHomEquiv

#check TopComb.preimage_sigmaLexHomEquiv
/--
info: 'TopComb.preimage_sigmaLexHomEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preimage_sigmaLexHomEquiv

#check TopComb.PosetMatching.isAcyclic_iff_restrict_fibers
/--
info: 'TopComb.PosetMatching.isAcyclic_iff_restrict_fibers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAcyclic_iff_restrict_fibers

#check TopComb.PosetMatching.pairs_patch
/--
info: 'TopComb.PosetMatching.pairs_patch' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.pairs_patch

#check TopComb.PosetMatching.mem_critical_patch
/--
info: 'TopComb.PosetMatching.mem_critical_patch' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.mem_critical_patch

#check TopComb.PosetMatching.restrict_patch
/--
info: 'TopComb.PosetMatching.restrict_patch' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.restrict_patch

#check TopComb.PosetMatching.patch_restrict
/--
info: 'TopComb.PosetMatching.patch_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.patch_restrict

#check TopComb.PosetMatching.isAcyclic_patch_iff
/--
info: 'TopComb.PosetMatching.isAcyclic_patch_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAcyclic_patch_iff

#check TopComb.PosetMatching.isAcyclic_patch
/--
info: 'TopComb.PosetMatching.isAcyclic_patch' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAcyclic_patch

#check TopComb.PosetMatching.mem_critical_insertMatching
/--
info: 'TopComb.PosetMatching.mem_critical_insertMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.mem_critical_insertMatching

#check TopComb.PosetMatching.isAcyclic_insertMatching
/--
info: 'TopComb.PosetMatching.isAcyclic_insertMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAcyclic_insertMatching

#check TopComb.PosetMatching.sum_eq_sum_critical
/--
info: 'TopComb.PosetMatching.sum_eq_sum_critical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.sum_eq_sum_critical

#check TopComb.PosetMatching.isAcyclic_iff_covBy_face
/--
info: 'TopComb.PosetMatching.isAcyclic_iff_covBy_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAcyclic_iff_covBy_face

#check TopComb.PosetMatching.collapsesTo_of_isAcyclic
/--
info: 'TopComb.PosetMatching.collapsesTo_of_isAcyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.collapsesTo_of_isAcyclic

#check TopComb.PosetMatching.collapsesTo_of_critical_eq
/--
info: 'TopComb.PosetMatching.collapsesTo_of_critical_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.collapsesTo_of_critical_eq

#check TopComb.PosetMatching.collapsible_of_critical_eq
/--
info: 'TopComb.PosetMatching.collapsible_of_critical_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.collapsible_of_critical_eq

#check TopComb.PosetMatching.exists_isAcyclic_of_collapsesTo
/--
info: 'TopComb.PosetMatching.exists_isAcyclic_of_collapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.exists_isAcyclic_of_collapsesTo

#check TopComb.PosetMatching.collapsesTo_iff_exists_isAcyclic
/--
info: 'TopComb.PosetMatching.collapsesTo_iff_exists_isAcyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.collapsesTo_iff_exists_isAcyclic

/-! ### Examples -/

section Examples

open TopComb PosetMatching PreAbstractSimplicialComplex

/-- The faces of a simplex with vertex set `Fin n`. -/
abbrev SimplexFace (n : ℕ) : Type := {σ : Finset (Fin n) // σ.Nonempty}

-- Matching each face of a tetrahedron with the vertex `0` added: decided and proved.
example : (insertMatching (α := Fin 4) (fun σ => σ.Nonempty) 0).IsAcyclic := by decide

example : (insertMatching (α := Fin 4) (fun σ => σ.Nonempty) 0).IsAcyclic :=
  isAcyclic_insertMatching

-- A matching with a cycle on the boundary of a triangle.
example : ¬ (ofPairList (P := SimplexFace 3)
    [(⟨{0}, by decide⟩, ⟨{0, 1}, by decide⟩), (⟨{1}, by decide⟩, ⟨{1, 2}, by decide⟩),
      (⟨{2}, by decide⟩, ⟨{2, 0}, by decide⟩)] (by decide) (by decide)).IsAcyclic := by
  decide

-- A linear order with the consecutive pairs `(0, 1)` and `(2, 3)`.
example : (ofPairList (P := Fin 5) [(0, 1), (2, 3)] (by decide) (by decide)).IsAcyclic := by decide

-- A simplex with a vertex `x` is collapsible, by the matching that adds `x`.
example {ι : Type} (s : Finset ι) {x : ι} (hx : x ∈ s) : Collapsible (simplex s) := by
  classical
  have hv : ({x} : Finset ι) ∈ simplex s := by simp [mem_simplex, hx]
  refine collapsible_of_critical_eq (M := insertMatching (· ∈ simplex s) x) isAcyclic_insertMatching
    (finite_faces_simplex s) hv (Set.ext fun ⟨σ, hσ⟩ => ?_)
  rw [mem_critical_insertMatching]
  simp only [mem_simplex] at hσ ⊢
  constructor
  · rintro (⟨-, h⟩ | ⟨hxσ, h⟩)
    · exact (h ⟨Finset.insert_nonempty _ _, Finset.insert_subset hx hσ.2⟩).elim
    · have he : σ.erase x = ∅ := by
        by_contra hne
        exact h ⟨Finset.nonempty_iff_ne_empty.mpr hne, (Finset.erase_subset _ _).trans hσ.2⟩
      exact Subtype.ext ((Finset.insert_erase hxσ).symm.trans (by rw [he]; rfl))
  · rintro h
    obtain rfl : σ = {x} := congrArg Subtype.val h
    simp

end Examples
