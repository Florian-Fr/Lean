module

public import TopComb.OrientedMatroid.Acyclic
public import TopComb.OrientedMatroid.ChirotopeExistence
public import TopComb.OrientedMatroid.CircuitAxioms
public import TopComb.OrientedMatroid.Pseudosphere
public import TopComb.OrientedMatroid.TopeGraph

/-!
# Oriented matroids: overview

This module imports the theory of oriented matroids on a finite set `E` and describes its main
results. A worked example follows: the oriented matroid of the coordinate hyperplanes.

## Axiom systems

An `OrientedMatroid E` is given by its covectors, a set of sign vectors `E → SignType`. The
operations on sign vectors are in `TopComb.SignVector`: composition `X ∘ₛ Y`, the separation set
`sep X Y`, the conformal order `X ≤ₛ Y` and orthogonality `X ⟂ₛ Y`. The equivalent descriptions are
the following.

* *Vector configurations*: `OrientedMatroid.ofVectors K v` for vectors `v : E → V` over an ordered
  field `K`. The covectors are the signs of the values of the linear functionals.
* *Signed circuits*: `OrientedMatroid.circuitsEquiv` is the equivalence of oriented matroids with
  the sets that satisfy the axioms for signed circuits (`IsSignedCircuitSet`). Weak elimination
  implies strong elimination (`IsSignedCircuitSet.strongElim`).
* *Orthogonal pairs*: `IsDualPair.toOrientedMatroid`.
* *Chirotopes*: `Chirotope.toOrientedMatroid`, `OrientedMatroid.exists_chirotope` and
  `Chirotope.toOrientedMatroid_eq_iff`: every oriented matroid is given by a chirotope that is
  unique up to sign. For vectors one takes the signs of the determinants
  (`Chirotope.toOrientedMatroid_ofVectors`).

## Duality, minors and the underlying matroid

* `OrientedMatroid.dual`, `OrientedMatroid.dual_dual`, `OrientedMatroid.dual_delete` and
  `OrientedMatroid.dual_contract`.
* `OrientedMatroid.toMatroid` is a Mathlib `Matroid`. Its circuits are the supports of the signed
  circuits (`OrientedMatroid.isCircuit_toMatroid_iff`), its flats are the zero sets of the covectors
  (`OrientedMatroid.isFlat_toMatroid_iff`), and it is compatible with duality
  (`OrientedMatroid.toMatroid_dual`).
* `OrientedMatroid.IsAcyclic` and `OrientedMatroid.hull`, with the theorems of Carathéodory and
  Radon.

## The topology of the poset of covectors

Let `M` have rank `r = d + 1`.

* The poset `M.FaceLattice` of the covectors with a greatest element is graded of rank `r + 1` and
  thin (`OrientedMatroid.isThinPoset_faceLattice`).
* The poset `M.Cell` of the nonzero covectors is shellable
  (`OrientedMatroid.isShellable_orderComplex_cell`), and its order complex is homeomorphic to the
  sphere of dimension `d` (`OrientedMatroid.nonempty_homeomorph_sphere`).
* If `e` is not a loop, the two closed sides of `e` are balls of dimension `d`. If also `d ≥ 1`, the
  nonzero covectors that vanish at `e` form a sphere of dimension `d - 1`, the boundary of both
  balls
  (`OrientedMatroid.isCombinatorialSphere_vanishingCells`,
  `OrientedMatroid.isCombinatorialBall_closedSide`,
  `OrientedMatroid.pseudomanifoldBoundary_closedSide`).
* The tope graph is connected, and its distance is the number of the separating elements
  (`OrientedMatroid.topeGraph_connected`, `OrientedMatroid.dist_topeGraph`).

## Example

`OrientedMatroid.coordinate E` is the oriented matroid of the standard basis of `E → ℚ`. All sign
vectors are covectors. The rank is the number of elements of `E`, and the theorem on the sphere
describes the barycentric subdivision of the boundary of the cross-polytope. The tope graph is the
graph of the cube, and opposite topes have the distance `Nat.card E`.
-/

public section

namespace TopComb

namespace OrientedMatroid

open SignVector

variable (E : Type*) [Finite E]

/-- The oriented matroid of the standard basis of `E → ℚ`. -/
@[expose]
noncomputable def coordinate : OrientedMatroid E :=
  letI := Classical.decEq E
  ofVectors ℚ fun e : E => (Pi.single e 1 : E → ℚ)

/-- All sign vectors are covectors of the oriented matroid of the coordinate hyperplanes. -/
@[simp]
theorem covectors_coordinate : (coordinate E).covectors = Set.univ := by
  classical
  have := Fintype.ofFinite E
  refine Set.eq_univ_of_forall fun X => mem_covectors_ofVectors.mpr
    ⟨∑ e, ((X e : ℤ) : ℚ) • LinearMap.proj e, fun e => ?_⟩
  have h : (∑ f, ((X f : ℤ) : ℚ) • LinearMap.proj f : (E → ℚ) →ₗ[ℚ] ℚ) (Pi.single e 1) =
      ((X e : ℤ) : ℚ) := by
    rw [LinearMap.sum_apply, Finset.sum_eq_single e]
    · simp
    · intro f _ hf
      simp [hf]
    · simp
  refine (congrArg SignType.sign h).trans ?_
  generalize X e = a
  revert a
  decide

/-- All sets are independent. -/
theorem indep_coordinate (A : Set E) : (coordinate E).toMatroid.Indep A := by
  classical
  refine indep_toMatroid.mpr fun e _ => ⟨Pi.single e 1, by simp, by simp, fun f _ hf => ?_⟩
  simp [hf]

/-- The rank is the number of elements. -/
theorem rank_coordinate : (coordinate E).rank = Nat.card E := by
  have h : ((coordinate E).rank : ℕ∞) = Nat.card E := by
    rw [coe_rank, Matroid.eRank_def, ground_toMatroid, (indep_coordinate E Set.univ).eRk_eq_encard,
      Set.encard_univ, ENat.card_eq_coe_natCard]
  exact_mod_cast h

/-- The topes are the sign vectors without zeros. -/
theorem mem_topes_coordinate {T : E → SignType} : T ∈ (coordinate E).topes ↔ ∀ e, T e ≠ 0 := by
  refine ⟨fun h e he => ?_, fun h => ⟨by simp, fun _ _ e he => absurd he (h e)⟩⟩
  exact absurd (h.2 1 (by simp) he) one_ne_zero

theorem isSimple_coordinate : (coordinate E).IsSimple := by
  classical
  exact fun e f h => ⟨Pi.single f 1, by simp, Pi.single_eq_of_ne h 1, by simp⟩

theorem isAcyclic_coordinate : (coordinate E).IsAcyclic := by simp [IsAcyclic]

/-- The nonzero sign vectors on `d + 1` elements form a sphere of dimension `d`: the barycentric
subdivision of the boundary of the cross-polytope. -/
example (d : ℕ) :
    Nonempty ((TauCeti.AbstractSimplicialComplex.orderComplex
      (coordinate (Fin (d + 1))).Cell).Realization ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  nonempty_homeomorph_sphere _ (by rw [rank_coordinate, Nat.card_fin])

/-- Opposite topes have the largest possible distance in the tope graph. -/
example (T R : (coordinate E).topes) (h : R.1 = -T.1) :
    (coordinate E).topeGraph.dist T R = Nat.card E := by
  rw [dist_topeGraph (isSimple_coordinate E), h, ← Set.ncard_univ]
  congr 1
  refine Set.eq_univ_of_forall fun e => ⟨(mem_topes_coordinate E).mp T.2 e, ?_⟩
  rw [Pi.neg_apply, neg_neg]

end OrientedMatroid

end TopComb
