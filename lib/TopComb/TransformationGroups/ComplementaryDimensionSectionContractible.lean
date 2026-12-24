module

public import TopComb.GCW.LefschetzCompact.SingularLefschetz
public import TopComb.TransformationGroups.ComplementaryDimensionSectionUniqueness

/-!
# Simply connected orbit spaces are contractible

This file proves two of the statements in the last paragraph of Theorem V.2.1 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 230: if `M` is simply
connected, then so is `M* = M/G`, by Corollary II.6.3, and if `M*` is simply connected, then it is
contractible.

For the second statement let `X` be a compact Euclidean neighbourhood retract whose integral Čech
cohomology is that of a point. Over `ℚ` and over `ℤ_p` the Čech cohomology of `X` is the singular
cohomology, which is the dual of the singular homology. So `Hₙ(X; ℤ) = 0` for `n > 0`. A compact
manifold with boundary is such a retract and has the homotopy type of a CW complex, so its identity
is null-homotopic if it is simply connected.

## Main results

* `TopComb.isZero_intSingularHomology_of_isENR`: the integral homology of an acyclic compact
  Euclidean neighbourhood retract vanishes in positive degrees.
* `TopComb.IsManifoldWithBoundaryOfDim.contractibleSpace`: a simply connected acyclic compact
  manifold with boundary is contractible.
* `TopComb.IsComplementaryAction.simplyConnectedSpace_quotient`: `M/G` is simply connected if
  `M` is.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology TopologicalSpace MulAction Module TauCeti
open AlgebraicTopology
open scoped Manifold

namespace TopComb

section Homology

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

omit [CompactSpace X] in
/-- For a Euclidean neighbourhood retract and a field `k`, the homology `Hₙ(X; k)` vanishes
if the Čech cohomology `Ȟⁿ(X; k)` does. -/
theorem IsENR.subsingleton_singularHomology_of_cohomology (h : IsENR X) (k : Type) [Field k]
    (n : ℕ) [Subsingleton (Cech.cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, 0} k) n)] :
    Subsingleton (((singularChains k).obj (TopCat.of X)).homology n) := by
  have := h.metrizableSpace
  have := h.isIso_cechToSingular k (Smith.fieldCoeff.{0, 0} k) n
  have e := (asIso (Cech.cechToSingular (TopCat.of X) k (Smith.fieldCoeff.{0, 0} k)
    n)).toLinearEquiv.trans (Smith.cohomologyDualEquiv.{0, 0} _ n)
  have hd : Subsingleton (Module.Dual k (((singularChains k).obj (TopCat.of X)).homology n)) :=
    e.symm.toEquiv.subsingleton
  refine subsingleton_of_forall_eq 0 fun x => ?_
  exact (Module.forall_dual_apply_eq_zero_iff k x).1 fun f => by
    rw [Subsingleton.elim f 0, LinearMap.zero_apply]

/-- **Acyclic compact Euclidean neighbourhood retracts.** If the compact Euclidean neighbourhood
retract `X` has the integral Čech cohomology of a point, then `Hₙ(X; ℤ) = 0` for `n > 0`. -/
theorem isZero_intSingularHomology_of_isENR (h : IsENR X) (hX : Cech.IsAcyclic X) {n : ℕ}
    (hn : 0 < n) : IsZero (intSingularHomology n X) := by
  have := h.metrizableSpace
  refine isZero_singularHomology_int_of_prime_fields (TopCat.of X) ?_ fun p _ => ?_
  · have h₁ : Module.Finite ℚ (Cech.cohomology PUnit.{1} X ∅ Cech.ratCoeff.{0} n) :=
      (Cech.gradedFG_cohomology_rat h.cohomologyFG).1 n
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h₂ : Subsingleton (Cech.cohomology PUnit.{1} X ∅ Cech.intCoeff.{0} (n + 1)) :=
      hX.subsingleton n
    have h₃ : Subsingleton (Cech.cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, 0} ℚ) (n + 1)) :=
      finrank_zero_iff.1 ((Cech.finrank_cohomology_rat ∅ (n + 1)).trans
        finrank_zero_of_subsingleton)
    exact (ModuleCat.isZero_iff_subsingleton).2 (h.subsingleton_singularHomology_of_cohomology ℚ _)
  · have h₃ : Subsingleton (Cech.cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, 0} (ZMod p))
        (n + 1)) :=
      rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp ((hX.isModCohomologyDisk p (n + 1)).trans
        (by simp)))
    exact (ModuleCat.isZero_iff_subsingleton).2
      (h.subsingleton_singularHomology_of_cohomology (ZMod p) _)

end Homology

/-- **Simply connected acyclic manifolds are contractible** (Bredon, *Introduction to Compact
Transformation Groups*, p. 230). A compact manifold with boundary that is simply connected and has
the integral Čech cohomology of a point is contractible. -/
theorem IsManifoldWithBoundaryOfDim.contractibleSpace {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {k : ℕ} (h : IsManifoldWithBoundaryOfDim X k) (hX : Cech.IsAcyclic X)
    [SimplyConnectedSpace X] : ContractibleSpace X := by
  let := h.chartedSpace
  have : SecondCountableTopology (EuclideanHalfSpace (k + 1)) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (k + 1)) X
  have hE : IsENR X := .inr (isEuclideanNeighborhoodRetract_of_chartedSpace (𝓡∂ (k + 1)) X)
  have : CWType X := cwType_of_chartedSpace (𝓡∂ (k + 1)) X
  exact (contractible_iff_id_nullhomotopic X).2
    (nullhomotopic_of_isZero_singularHomology (ContinuousMap.id X) fun n hn =>
      isZero_intSingularHomology_of_isENR hE hX hn)

namespace IsComplementaryAction

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {d m : ℕ}
  {ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ} {M : Type} [TopologicalSpace M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MulAction G M] [ContinuousSMul G M]
  (h : IsComplementaryAction ρ m M)
include h

/-- The orbit space is acyclic over the integers. -/
theorem isAcyclic_quotient (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hm : m ≠ 0) :
    Cech.IsAcyclic (orbitRel.Quotient G M) := by
  have hu : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := by simp
  let := (nonempty_chartedSpace_of_isLocallyEuclideanAt h.isLocallyEuclideanAt).some
  exact (h.nonfixedSphere hG hm hu).isAcyclic_orbitSpace (n := m + d + 1)

omit [SecondCountableTopology M] [CompactSpace M] in
/-- **`M/G` is simply connected if `M` is** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.2.1, p. 230), by Corollary II.6.3, as the action has a fixed point. -/
theorem simplyConnectedSpace_quotient (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [SimplyConnectedSpace M] : SimplyConnectedSpace (orbitRel.Quotient G M) := by
  obtain ⟨x, hx, -⟩ := h.exists_fixedPoint
  refine simplyConnectedSpace_orbitRel_quotient hG ⟨x, ?_⟩
  have h₁ : orbit G x = {x} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 (mem_orbit_self x))
    rintro _ ⟨g, rfl⟩
    exact hx g
  rw [h₁]
  exact isConnected_singleton

/-- **`M/G` is contractible if it is simply connected** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.2.1, p. 230). -/
theorem contractibleSpace_quotient (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hm : m ≠ 0)
    [SimplyConnectedSpace (orbitRel.Quotient G M)] :
    ContractibleSpace (orbitRel.Quotient G M) := by
  have := hG.isTopologicalGroup
  have : T2Space (orbitRel.Quotient G M) := t2Space_orbitRel_quotient
  have : CompactSpace (orbitRel.Quotient G M) := inferInstanceAs (CompactSpace (Quotient _))
  exact (h.isManifoldWithBoundaryOfDim_and_boundary hG hm).1.contractibleSpace
    (h.isAcyclic_quotient hG hm)

end IsComplementaryAction

end TopComb
