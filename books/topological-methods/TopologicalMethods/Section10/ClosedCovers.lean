module

public import TopComb.ClosedCovers.CircleExample
public import TopComb.ClosedCovers.NerveTheorem

/-!
# Section 10: the nerve theorem for closed covers

A. Björner, *Topological methods*, Theorem 10.7 for finite families of closed sets, and the two
examples after the theorem, p. 1850.

A triangulable space is a space that is homeomorphic to the realization of a simplicial complex. The
complex may be infinite, and it need not be locally finite. The nerve of a family of nonempty
subsets `A i` is the simplicial complex `nerve A h`, where `h` is the proof that the sets are
nonempty.
-/

public section

open Set Topology AbstractSimplicialComplex TopComb.ClosedCovers Real
open scoped ContinuousMap

universe u v

namespace TopologicalMethods

/-- **Theorem 10.7 for closed sets** (nerve theorem, p. 1850): let `X` be a triangulable space, and
let `X` be the union of a finite family of nonempty closed subsets such that every nonempty
intersection of them is contractible. Then `X` and the nerve of the family are homotopy equivalent.
Nothing else is assumed: the closed sets need not be neighborhood retracts, the intersections need
not be locally contractible, and `X` need not be compact. -/
theorem theorem_10_7_closed {X : Type u} [TopologicalSpace X] {V : Type*}
    (Δ : AbstractSimplicialComplex V) (e : X ≃ₜ Δ.Realization) {I : Type v} [Finite I]
    (A : I → Set X) (hne : ∀ i, (A i).Nonempty) (hclosed : ∀ i, IsClosed (A i))
    (hcover : ⋃ i, A i = univ)
    (hcontr : ∀ J : Finset I, J.Nonempty → (⋂ i ∈ J, A i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, A i)) :
    Nonempty (X ≃ₕ (nerve A hne).Realization) :=
  nonempty_homotopyEquiv_nerve_of_triangulable Δ e hne hclosed hcover hcontr

/-- **The first example after Theorem 10.7** (p. 1850): the theorem does not hold for infinite
closed covers such that every point lies in finitely many sets. The unit circle is covered by the
closed arcs `{exp (2πit) | 1/(i+1) ≤ t ≤ 1/i}`, `i = 1, 2, …`; here `i = n + 1`. Every point lies
in finitely many arcs, every nonempty intersection of finitely many arcs is contractible, and the
circle is not homotopy equivalent to the nerve. -/
theorem section_10_circle_example :
    ∃ A : ℕ → Set Circle,
      (∀ n, A n = (fun t : ℝ => Circle.exp (2 * π * t)) ''
        Icc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) ∧
      (∀ n, IsClosed (A n)) ∧ ⋃ n, A n = univ ∧ (∀ z, {n | z ∈ A n}.Finite) ∧
      (∀ J : Finset ℕ, J.Nonempty → (⋂ n ∈ J, A n).Nonempty →
        ContractibleSpace ↥(⋂ n ∈ J, A n)) ∧
      ∃ hne : ∀ n, (A n).Nonempty, ¬ Nonempty (Circle ≃ₕ (nerve A hne).Realization) :=
  ⟨arc, fun _ => rfl, isClosed_arc, iUnion_arc, finite_setOf_mem_arc,
    fun _ => contractibleSpace_biInter_arc, arc_nonempty, not_nonempty_homotopyEquiv_nerve_arcs⟩

/-- **The second example after Theorem 10.7** (p. 1850): the theorem does not hold for arbitrary
spaces. Let `X` be the union of two combs in the plane that have only the end `0` of the limit tooth
of both combs in common; `doubleComb = comb ∪ -comb`, where the comb consists of the segment from
`(0, -1)` to `(1, -1)` and of the teeth `{x} × [-1, 0]` for `x = 0` and `x = 1/n`, `n ≥ 1`. The
space `X` is compact, both combs are closed and contractible, they meet in one point, and `X` is not
homotopy equivalent to the nerve of the cover by the two combs, which is a segment. -/
theorem section_10_comb_example :
    IsCompact doubleComb ∧ doubleComb = comb ∪ (fun p => -p) ⁻¹' comb ∧
      comb ∩ (fun p => -p) ⁻¹' comb = {0} ∧
      ∃ A : Bool → Set doubleComb,
        A false = {p | p.1 ∈ comb} ∧ A true = {p | -p.1 ∈ comb} ∧
        (∀ b, IsClosed (A b)) ∧ ⋃ b, A b = univ ∧
        (∀ J : Finset Bool, J.Nonempty → ContractibleSpace ↥(⋂ b ∈ J, A b)) ∧
        ¬ ContractibleSpace doubleComb ∧
        ∃ hne : ∀ b, (A b).Nonempty, ContractibleSpace (nerve A hne).Realization ∧
          ¬ Nonempty (doubleComb ≃ₕ (nerve A hne).Realization) :=
  ⟨isCompact_doubleComb, rfl, comb_inter_neg_comb, halves, rfl, rfl, isClosed_halves, iUnion_halves,
    contractibleSpace_biInter_halves, not_contractibleSpace_doubleComb, halves_nonempty,
    contractibleSpace_nerve_halves, not_nonempty_homotopyEquiv_nerve_halves⟩

end TopologicalMethods
