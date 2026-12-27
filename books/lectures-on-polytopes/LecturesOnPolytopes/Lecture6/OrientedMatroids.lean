module

public import TopComb.OrientedMatroid.Realizable
public import TopComb.OrientedMatroid.VectorConfigurations
public import TopComb.Polytope.Simplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Lecture 6: equivalence, duality and deletion

G. M. Ziegler, *Lectures on Polytopes*, Sections 6.3 and 6.5, pp. 162–164 and 171.

Corollary 6.9 and Definition 6.10 hold for all oriented matroids on a finite set, not only for those
of vector configurations. The deletion of an element is `TopComb.OrientedMatroid.delete`.
-/

public section

open Module TopComb TopComb.SignVector TopComb.OrientedMatroid

namespace LecturesOnPolytopes

section OrientedMatroids

variable {ι : Type*} [Finite ι]

/-- **Corollary 6.9** (p. 162). For oriented matroids `M` and `N` with the same finite ground set,
equality of the vectors, of the circuits, of the covectors and of the cocircuits are equivalent
conditions. -/
theorem corollary_6_9 (M N : OrientedMatroid ι) :
    List.TFAE [M = N, M.vectors = N.vectors, M.circuits = N.circuits, M.covectors = N.covectors,
      M.cocircuits = N.cocircuits] := by
  tfae_have 1 → 2 := fun h => h ▸ rfl
  tfae_have 1 → 3 := fun h => h ▸ rfl
  tfae_have 1 → 5 := fun h => h ▸ rfl
  tfae_have 2 → 4 := fun h => by rw [← orthogonal_vectors, h, orthogonal_vectors]
  tfae_have 4 → 1 := OrientedMatroid.ext
  tfae_have 3 → 1 := ext_circuits
  tfae_have 5 → 1 := ext_cocircuits
  tfae_finish

/-- **The arrows of Corollary 6.9** (p. 162). The covectors are the sign vectors orthogonal to all
vectors, and also those orthogonal to all circuits; the vectors are the sign vectors orthogonal to
all covectors, and also those orthogonal to all cocircuits. -/
theorem corollary_6_9_orthogonal (M : OrientedMatroid ι) :
    M.covectors = orthogonal M.vectors ∧ M.covectors = orthogonal M.circuits ∧
      M.vectors = orthogonal M.covectors ∧ M.vectors = orthogonal M.cocircuits :=
  ⟨(orthogonal_vectors M).symm, Set.ext fun _ => mem_covectors_iff_forall_circuits, rfl,
    Set.ext fun _ => mem_vectors_iff_forall_cocircuits⟩

/-- **Definition 6.10** (p. 163). Every oriented matroid `M` on a finite set has a unique dual: the
oriented matroid whose covectors are the vectors of `M`. Its vectors, circuits and cocircuits are
the covectors, cocircuits and circuits of `M`, and its dual is `M`. -/
theorem definition_6_10 (M : OrientedMatroid ι) :
    (∀ N : OrientedMatroid ι, N.covectors = M.vectors ↔ N = M.dual) ∧
      M.dual.vectors = M.covectors ∧ M.dual.circuits = M.cocircuits ∧
      M.dual.cocircuits = M.circuits ∧ M.dual.dual = M :=
  ⟨fun _ => ⟨fun h => OrientedMatroid.ext h, fun h => h ▸ rfl⟩, vectors_dual M, circuits_dual M,
    cocircuits_dual M, dual_dual M⟩

/-- **The rank of the dual** (p. 163): the ranks of `M` and of its dual add to the number of
elements. -/
theorem definition_6_10_rank (M : OrientedMatroid ι) : M.rank + M.dual.rank = Nat.card ι :=
  rank_add_rank_dual M

/-- **Proposition 6.11** (p. 164). Let `u i` be a member of a finite family `u` of vectors, and let
`M` be the oriented matroid of `u`. The oriented matroid of the family without `u i` is the deletion
of `i` in `M`. Its vectors and circuits are the restrictions of those that vanish at `i`, its
covectors are the restrictions of all covectors, and its cocircuits are the minimal ones among the
nonzero restrictions of the cocircuits. -/
theorem proposition_6_11 {V : Type*} [AddCommGroup V] [Module ℝ V] (u : ι → V) (i : ι) :
    let M := ofVectors ℝ u
    let N := ofVectors ℝ fun j : ↥({i}ᶜ : Set ι) => u j
    let r : (ι → SignType) → ↥({i}ᶜ : Set ι) → SignType := fun X => X ∘ (↑)
    N = M.delete {i} ∧ N.vectors = r '' {X | X ∈ M.vectors ∧ X i = 0} ∧
      N.covectors = r '' M.covectors ∧ N.circuits = r '' {X | X ∈ M.circuits ∧ X i = 0} ∧
      N.cocircuits = minimalNonzero (r '' M.cocircuits) := by
  intro M N r
  have h : N = M.delete {i} := (delete_ofVectors u {i}).symm
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · rw [h, vectors_delete]
    simp only [Set.mem_singleton_iff, forall_eq]
    rfl
  · rw [h]
    rfl
  · rw [h, circuits_delete]
    simp only [Set.mem_singleton_iff, forall_eq]
    rfl
  · rw [h, cocircuits_delete]

end OrientedMatroids

/-- **Polytopes with `d + 1` vertices** (Section 6.5, p. 171). A nonempty polytope of dimension `d`
with `d + 1` vertices is a simplex: its vertices are affinely independent. -/
theorem page_171_simplex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : Convex.IsPolytope P)
    (hcard : (P.extremePoints ℝ).ncard = Convex.affineDim P + 1) :
    AffineIndependent ℝ ((↑) : P.extremePoints ℝ → E) := by
  have := hP.extremePoints_finite.fintype
  have hc : Fintype.card (P.extremePoints ℝ) = Convex.affineDim P + 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard]
  rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ _ hc, Subtype.range_coe]
  have h := TopComb.Polytope.affineDim_convexHull (P.extremePoints ℝ)
  exact h.symm.trans (congrArg _ hP.convexHull_extremePoints.symm)

end LecturesOnPolytopes
