module

public import TopComb.Polytopes.PolarDuality
public import TopComb.Polytopes.VertexFacetIncidence

/-!
# Combinatorially polar polytopes

Two polytopes are combinatorially polar if the face lattice of one is isomorphic to the opposite of
the face lattice of the other. The polar of a polytope with `0` in its interior is an example, and
every nonempty polytope has a combinatorially polar polytope.

* `TopComb.Polytopes.IsCombinatoriallyPolar`: the definition, for sets in arbitrary spaces.
* `isCombinatoriallyPolar_oneSidedPolar`, `exists_isCombinatoriallyPolar`: existence.
* `IsCombinatoriallyPolar.symm`, `IsCombinatoriallyPolar.trans`: symmetry, and two polytopes polar
  to the same polytope are combinatorially equivalent.
* `IsCombinatoriallyPolar.affineDim_eq`: combinatorially polar polytopes have the same dimension.
* `faceRank_add_faceRank_of_orderIso_dual`, `isFacet_orderIso_dual_iff`: the ranks of corresponding
  faces add up to `dim P + 1`, and vertices correspond to facets.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 2.3.
-/

@[expose] public section

open Set Convex OrderDual

namespace TopComb.Polytopes

section Def

variable {E E' E'' : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [AddCommGroup E']
  [Module ℝ E'] [TopologicalSpace E'] [AddCommGroup E''] [Module ℝ E''] [TopologicalSpace E'']
  {P : Set E} {Q : Set E'} {R : Set E''}

/-- Two sets are **combinatorially polar** if the face lattice of one is isomorphic to the opposite
of the face lattice of the other (G. M. Ziegler, *Lectures on Polytopes*, Section 2.3). -/
def IsCombinatoriallyPolar (P : Set E) (Q : Set E') : Prop :=
  Nonempty (FaceLattice P ≃o (FaceLattice Q)ᵒᵈ)

theorem IsCombinatoriallyPolar.symm (h : IsCombinatoriallyPolar P Q) : IsCombinatoriallyPolar Q P :=
  h.map fun e => (OrderIso.dualDual _).trans e.symm.dual

/-- Two sets that are combinatorially polar to the same set have isomorphic face lattices. -/
theorem IsCombinatoriallyPolar.trans (h : IsCombinatoriallyPolar P Q)
    (h' : IsCombinatoriallyPolar Q R) : Nonempty (FaceLattice P ≃o FaceLattice R) :=
  h.elim fun e => h'.map fun e' => (e.trans e'.dual).trans (OrderIso.dualDual _).symm

/-- A set with the face lattice of `P` is combinatorially polar to the same sets as `P`. -/
theorem IsCombinatoriallyPolar.congr_right (h : IsCombinatoriallyPolar P Q)
    (e : FaceLattice Q ≃o FaceLattice R) : IsCombinatoriallyPolar P R :=
  h.map fun e' => e'.trans e.dual

end Def

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {P : Set E} {Q : Set E'}

/-- A polytope with `0` in its interior and its polar are combinatorially polar (G. M. Ziegler,
*Lectures on Polytopes*, Corollary 2.14). -/
theorem isCombinatoriallyPolar_oneSidedPolar (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    IsCombinatoriallyPolar P (StrongDual.oneSidedPolar P) :=
  ⟨StrongDual.dualFaceOrderIso hP h0⟩

/-- **Every nonempty polytope has a combinatorially polar polytope.** -/
theorem exists_isCombinatoriallyPolar (hP : IsPolytope P) (hne : P.Nonempty) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin (affineDim P))), IsPolytope Q ∧ Q.Nonempty ∧
      affineDim Q = affineDim P ∧ IsCombinatoriallyPolar P Q :=
  exists_dual hP hne

/-- **Combinatorially polar polytopes have the same dimension.** -/
theorem IsCombinatoriallyPolar.affineDim_eq (hP : IsPolytope P) (hQ : IsPolytope Q)
    (h : IsCombinatoriallyPolar P Q) : affineDim P = affineDim Q := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · have hP' : P = ∅ := by
      obtain ⟨e⟩ := h
      have h1 : e ⊤ = e ⊥ := ofDual.injective (Subtype.ext
        ((subset_empty_iff.1 (ofDual (e ⊤)).2.subset).trans
          (subset_empty_iff.1 (ofDual (e ⊥)).2.subset).symm))
      exact congrArg Subtype.val (e.injective h1)
    rw [hP', affineDim_empty, affineDim_empty]
  · obtain ⟨R, hR, -, hd, h'⟩ := exists_isCombinatoriallyPolar hQ hne
    obtain ⟨e⟩ := h.trans h'
    rw [affineDim_eq_of_orderIso hP hR e, hd]

/-- The ranks of corresponding faces of combinatorially polar polytopes add up to the rank of the
polytope. -/
theorem faceRank_add_faceRank_of_orderIso_dual (hP : IsPolytope P) (hQ : IsPolytope Q)
    (e : FaceLattice P ≃o (FaceLattice Q)ᵒᵈ) (F : FaceLattice P) :
    faceRank F.1 + faceRank (ofDual (e F)).1 = faceRank Q := by
  have := Fact.mk hP
  have := Fact.mk hQ
  have h := grade_add_grade_of_orderIso (by rw [grade_faceLattice]; exact faceRank_empty) e F
  rwa [grade_faceLattice, grade_faceLattice, grade_faceLattice] at h

/-- Under an isomorphism of `L(P)` with the opposite of `L(Q)` the facets of `Q` correspond to the
vertices of `P`. -/
theorem isFacet_orderIso_dual_iff (hP : IsPolytope P) (hQ : IsPolytope Q) (hd : 1 ≤ affineDim Q)
    (e : FaceLattice P ≃o (FaceLattice Q)ᵒᵈ) (F : FaceLattice P) :
    IsFacet Q (ofDual (e F)).1 ↔ ∃ v ∈ P.extremePoints ℝ, F.1 = {v} := by
  rw [← isCoatom_iff_isFacet hQ hd, ← isAtom_iff hP, ← isAtom_dual_iff_isCoatom, ← e.isAtom_iff]
  rfl

end TopComb.Polytopes
