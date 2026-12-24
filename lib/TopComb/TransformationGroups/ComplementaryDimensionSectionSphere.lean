module

public import TopComb.Cech.DoubleCoverBoundary
public import TopComb.Cohomology.AlexanderDuality.Duality
public import TopComb.TransformationGroups.ComplementaryDimensionSectionContractible

/-!
# Manifolds with acyclic pieces

Two applications of duality for the existence part of Theorem V.2.1 of G. E. Bredon, *Introduction
to Compact Transformation Groups* (Academic Press, 1972), p. 230.

* Let the compact `n`-manifold `Z` contain an acyclic closed set `C` whose complement `Y` is path
  connected with `H_q(Y; ℤ) = 0` for `q > 0`. Then `Z` is an integral cohomology `n`-sphere: `Y` is
  orientable, so `Ȟⁱ(Z, C; ℤ) ≅ H_{n-i}(Y; ℤ)` is `ℤ` for `i = n` and vanishes otherwise, and the
  sequence of the pair `(Z, C)` splits off the cohomology of a point.
* A compact acyclic manifold with boundary, of positive dimension, has nonempty boundary, since
  the top cohomology of a closed orientable manifold does not vanish.

## Main results

* `TopComb.Cech.isIntCohomologySphere_of_isAcyclic_of_compl`
* `TopComb.IsManifoldWithBoundaryOfDim.nonempty_manifoldBoundary`
* `TopComb.IsManifoldWithBoundaryOfDim.pathConnectedSpace`,
  `TopComb.IsManifoldWithBoundaryOfDim.isZero_intSingularHomology`: an acyclic compact manifold
  with boundary is path connected with vanishing homology in positive degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology TopologicalSpace Module TauCeti AlgebraicTopology
open scoped Manifold

namespace TopComb

/-- A closed set with acyclic Čech cohomology: the restriction `Ȟⁱ(Z; ℤ) → Ȟⁱ(C; ℤ)` is onto. -/
theorem Cech.IsAcyclic.surjective_cohomologyRestriction {Z : Type} [TopologicalSpace Z] {C : Set Z}
    (hC : Cech.IsAcyclic C) (i : ℕ) :
    Function.Surjective (Cech.cohomologyRestriction C Cech.intCoeff.{0} i).hom := by
  intro x
  rcases i with _ | j
  · have hcomp : Cech.pointCohomologyMap Z Cech.intCoeff.{0} 0 ≫
        Cech.cohomologyRestriction C Cech.intCoeff.{0} 0 =
          Cech.pointCohomologyMap C Cech.intCoeff.{0} 0 :=
      (Cech.cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := Cech.intCoeff.{0}) (n := 0)
        (f := (Subtype.val : C → Z)) (g := fun _ : Z => PUnit.unit.{1})
        continuous_subtype_val (fun _ _ => rfl) continuous_const (fun _ _ => rfl)
        continuous_const (fun _ _ => rfl) (empty_subset _) (empty_subset _)
        (empty_subset _)).symm
    obtain ⟨a, rfl⟩ := hC.surjective_pointCohomologyMap x
    exact ⟨(Cech.pointCohomologyMap Z Cech.intCoeff.{0} 0).hom a,
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomp) a⟩
  · have := hC.subsingleton j
    exact ⟨0, Subsingleton.elim _ _⟩

/-- `Ȟ⁰(X; ℤ) ≅ ℤ` for an acyclic space. -/
theorem Cech.IsAcyclic.nonempty_zeroEquiv {X : Type} [TopologicalSpace X] (hX : Cech.IsAcyclic X) :
    Nonempty (Cech.cohomology PUnit.{1} X ∅ Cech.intCoeff.{0} 0 ≃ₗ[ℤ] ℤ) := by
  have := hX.2 0
  exact ⟨(asIso (Cech.pointCohomologyMap X Cech.intCoeff.{0} 0)).toLinearEquiv.symm.trans
    ((Cech.pointEquiv (R := ℤ) Cech.intCoeff.{0}).trans ULift.moduleEquiv)⟩

/-- A second countable manifold acyclic over the integers is orientable. -/
theorem nonempty_homologicalOrientation_of_isAcyclic {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    (hY : Cech.IsAcyclic Y) : Nonempty (HomologicalOrientation Y (EuclideanSpace ℝ (Fin n)) n) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) Y
  have := metrizableSpace_of_t3_secondCountable Y
  have : ParacompactSpace Y := HereditarilyParacompact.of_metrizableSpace.paracompactSpace
  refine nonempty_homologicalOrientation_of_cohomology_one finrank_euclideanSpace_fin ?_
  exact rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp
    ((hY.isModCohomologyDisk 2 1).trans (by simp)))

/-- The vanishing of `H_q(X; ℤ)`, with the coefficients of Čech cohomology. -/
theorem isZero_singularHomology_intCoeff {X : Type} [TopologicalSpace X] {q : ℕ}
    (h : IsZero (intSingularHomology q X)) :
    IsZero (AlexanderDuality.singularHomology Cech.intCoeff.{0} q (TopCat.of X)) :=
  h.of_iso (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app (TopCat.of X))

/-- **Manifolds with an acyclic closed set with acyclic complement.** Let `Z` be a compact Hausdorff
second countable space that is locally homeomorphic to `ℝⁿ`, `n > 0`, and let `C ⊆ Z` be a closed
set with the integral Čech cohomology of a point, whose complement `Y` is path connected with
`H_q(Y; ℤ) = 0` for `q > 0`. Then `Z` is an integral Čech cohomology `n`-sphere. -/
theorem Cech.isIntCohomologySphere_of_isAcyclic_of_compl {Z : Type} [TopologicalSpace Z]
    [T2Space Z] [CompactSpace Z] [SecondCountableTopology Z] {n : ℕ} (hn : n ≠ 0)
    (hZ : ∀ z : Z, IsLocallyEuclideanAt z n) {C : Set Z} (hC : IsClosed C)
    (hCa : Cech.IsAcyclic C) [PathConnectedSpace (Cᶜ : Set Z)]
    (hY : ∀ q, 0 < q → IsZero (intSingularHomology q (Cᶜ : Set Z))) :
    Cech.IsIntCohomologySphere Z n := by
  have hj : IsOpenEmbedding (Subtype.val : (Cᶜ : Set Z) → Z) :=
    hC.isOpen_compl.isOpenEmbedding_subtypeVal
  let := (nonempty_chartedSpace_of_isLocallyEuclideanAt
    fun y : (Cᶜ : Set Z) => (hZ y).of_map hj).some
  have hYa : Cech.IsAcyclic (Cᶜ : Set Z) :=
    (Cech.isAcyclic_iff_isSingularAcyclic_of_chartedSpace (EuclideanSpace ℝ (Fin n))).2
      (isSingularAcyclic_of_isZero _ hY)
  obtain ⟨o⟩ := nonempty_homologicalOrientation_of_isAcyclic (n := n) hYa
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let j : TopCat.of (Cᶜ : Set Z) ⟶ TopCat.of Z := TopCat.ofHom ⟨Subtype.val, hj.continuous⟩
  have hj' : IsOpenEmbedding j := hj
  have hjC : (range j)ᶜ = C := by
    rw [show range j = (Cᶜ : Set Z) from Subtype.range_coe, compl_compl]
  -- the cohomology of the pair
  have hD : ∀ i, i ≠ n → Subsingleton (Cech.cohomology PUnit.{1} Z C Cech.intCoeff.{0} i) := by
    intro i hi
    rcases lt_or_gt_of_ne hi with h | h
    · have := ModuleCat.subsingleton_of_isZero
        (isZero_singularHomology_intCoeff (hY (n - i) (Nat.sub_pos_of_lt h)))
      exact (AlexanderDuality.bijective_duality o hfr Cech.intCoeff.{0} hj' hjC i (n - i)
        (by omega)).1.subsingleton
    · exact AlexanderDuality.subsingleton_cohomology_of_lt o hfr Cech.intCoeff.{0} hj' hjC i h
  have hDn : Nonempty (Cech.cohomology PUnit.{1} Z C Cech.intCoeff.{0} n ≃ₗ[ℤ] ℤ) := by
    have h₁ : PathConnectedSpace (TopCat.of (Cᶜ : Set Z)) := ‹PathConnectedSpace (Cᶜ : Set Z)›
    exact ⟨((LinearEquiv.ofBijective _ (AlexanderDuality.bijective_duality o hfr Cech.intCoeff.{0}
      hj' hjC n 0 (add_zero n))).trans (asIso ((TopCat.of (Cᶜ : Set Z)).singularHomology₀ε
        Cech.intCoeff.{0})).toLinearEquiv).trans ULift.moduleEquiv⟩
  -- the sequence of the pair splits
  have hr := fun i => hCa.surjective_cohomologyRestriction i
  have hinj : ∀ i, Function.Injective (Cech.cohomologyMapOfSubset PUnit.{1} .rel (empty_subset C)
      Cech.intCoeff.{0} (i + 1)).hom := by
    intro i
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (Cech.exact_closedPair₃ C Cech.intCoeff.{0} i hC x).1 hx
    exact (Cech.exact_closedPair₂ C Cech.intCoeff.{0} i hC y).2 (hr i y)
  intro i
  rcases i with _ | i
  · have := hD 0 hn.symm
    have hbij : Function.Bijective (Cech.cohomologyRestriction C Cech.intCoeff.{0} 0).hom := by
      refine ⟨?_, hr 0⟩
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, rfl⟩ := (Cech.exact_closedPair₁ C Cech.intCoeff.{0} 0 hC x).1 hx
      rw [Subsingleton.elim y 0, map_zero]
    obtain ⟨e⟩ := hCa.nonempty_zeroEquiv
    rw [show (if 0 = 0 then 1 else 0) + (if 0 = n then 1 else 0) = 1 by simp [hn.symm]]
    exact ⟨((LinearEquiv.ofBijective _ hbij).trans e).trans
      (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm⟩
  · have := hCa.subsingleton i
    have hbij : Function.Bijective (Cech.cohomologyMapOfSubset PUnit.{1} .rel (empty_subset C)
        Cech.intCoeff.{0} (i + 1)).hom :=
      ⟨hinj i, fun x => (Cech.exact_closedPair₁ C Cech.intCoeff.{0} (i + 1) hC x).1
        (Subsingleton.elim _ _)⟩
    by_cases hi : i + 1 = n
    · subst hi
      obtain ⟨e⟩ := hDn
      rw [show (if i + 1 = 0 then 1 else 0) + (if i + 1 = i + 1 then 1 else 0) = 1 by simp]
      exact ⟨((LinearEquiv.ofBijective _ hbij).symm.trans e).trans
        (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm⟩
    · have := hD (i + 1) hi
      have h₁ : Subsingleton (Cech.cohomology PUnit.{1} Z ∅ Cech.intCoeff.{0} (i + 1)) :=
        hbij.2.subsingleton
      rw [show (if i + 1 = 0 then 1 else 0) + (if i + 1 = n then 1 else 0) = 0 by simp [hi]]
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩

section Boundary

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {k : ℕ}

omit [T2Space X] in
/-- Compact manifolds with boundary are second countable. -/
theorem IsManifoldWithBoundaryOfDim.secondCountableTopology
    (h : IsManifoldWithBoundaryOfDim X k) : SecondCountableTopology X := by
  let := h.chartedSpace
  have : SecondCountableTopology (EuclideanHalfSpace (k + 1)) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (k + 1)) X

omit [T2Space X] [CompactSpace X] in
/-- An acyclic manifold with boundary is path connected. -/
theorem IsManifoldWithBoundaryOfDim.pathConnectedSpace (h : IsManifoldWithBoundaryOfDim X k)
    (hX : Cech.IsAcyclic X) : PathConnectedSpace X := by
  let := h.chartedSpace
  have := (𝓡∂ (k + 1)).stronglyLocallyContractibleSpace
  have := ChartedSpace.stronglyLocallyContractibleSpace (EuclideanHalfSpace (k + 1)) X
  have := (hX.isModCohomologyDisk 2).connectedSpace
  exact pathConnectedSpace_iff_connectedSpace.2 inferInstance

/-- An acyclic compact manifold with boundary has no integral homology in positive degrees. -/
theorem IsManifoldWithBoundaryOfDim.isZero_intSingularHomology
    (h : IsManifoldWithBoundaryOfDim X k) (hX : Cech.IsAcyclic X) {n : ℕ} (hn : 0 < n) :
    IsZero (intSingularHomology n X) := by
  have := h.secondCountableTopology
  let := h.chartedSpace
  have := hX.1
  exact isZero_intSingularHomology_of_isENR
    (.inr (isEuclideanNeighborhoodRetract_of_chartedSpace (𝓡∂ (k + 1)) X)) hX hn

/-- **Compact acyclic manifolds of positive dimension have a boundary.** -/
theorem IsManifoldWithBoundaryOfDim.nonempty_manifoldBoundary
    (h : IsManifoldWithBoundaryOfDim X k) (hX : Cech.IsAcyclic X) :
    (manifoldBoundary X k).Nonempty := by
  by_contra hB
  rw [not_nonempty_iff_eq_empty] at hB
  have := h.secondCountableTopology
  have hloc : ∀ x : X, IsLocallyEuclideanAt x (k + 1) := fun x => by
    have h₁ := Cech.isLocallyEuclidean_compl_manifoldBoundary h
    have hx : x ∈ (manifoldBoundary X k)ᶜ := by rw [hB]; exact fun h => h
    exact (Cech.isLocallyEuclidean_iff.1 h₁ ⟨x, hx⟩).map
      (isClosed_manifoldBoundary h).isOpen_compl.isOpenEmbedding_subtypeVal
  let := (nonempty_chartedSpace_of_isLocallyEuclideanAt hloc).some
  obtain ⟨o⟩ := nonempty_homologicalOrientation_of_isAcyclic (n := k + 1) hX
  have := h.pathConnectedSpace hX
  have h₁ : PathConnectedSpace (TopCat.of X) := ‹PathConnectedSpace X›
  have h₂ := AlexanderDuality.bijective_duality o finrank_euclideanSpace_fin Cech.intCoeff.{0}
    (j := 𝟙 (TopCat.of X)) (Homeomorph.refl X).isOpenEmbedding (C := ∅)
    (by rw [show range (𝟙 (TopCat.of X)) = univ from range_id, compl_univ]) (k + 1) 0 (add_zero _)
  have h₃ := hX.subsingleton k
  have h₄ : Subsingleton (AlexanderDuality.singularHomology Cech.intCoeff.{0} 0 (TopCat.of X)) :=
    h₂.2.subsingleton
  have h₅ : Subsingleton ℤ := ((asIso ((TopCat.of X).singularHomology₀ε
    Cech.intCoeff.{0})).toLinearEquiv.trans ULift.moduleEquiv).symm.toEquiv.subsingleton
  exact not_subsingleton ℤ h₅

end Boundary

end TopComb
