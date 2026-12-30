module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientGroupHomology
public import TopComb.MetricThickening.CriticalSphere.RotationQuotientIntegralRank

import PaperLib.AlgebraicTopology.ClassifyingSpace.BalancedProduct
import TauCeti.Topology.Homotopy.SerreFibration.Connected

@[expose] public section

/-!
# Third integral homology of the simplex rotation quotient

The third integral homology has rank one in sphere dimensions at least four.
The classifying-space comparison for the Spin cover induces a surjection onto
the third group homology of the binary simplex deck group.

The quotient `SO(n+1)/A_{n+2}` is the one in Theorem 5.4 and Remark 5.6 of M. Adamaszek, H. Adams,
F. Frick, *Metric reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Module Set TauCeti TopComb
  TopComb.Discontinuity TopologicalSpace
open scoped ContinuousMap

namespace TopComb.CriticalSphere

open RegularFrame

/-- The third integral homology of the simplex rotation quotient. -/
abbrev rotationQuotientThirdHomology (n : ℕ) :=
  ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 3

/-- In sphere dimensions at least four the rotation quotient has third integral homology
of rank one. -/
theorem finrank_rotationQuotientThirdIntegralHomology (n : ℕ) (hn : 4 ≤ n) :
    finrank ℤ (rotationQuotientThirdHomology n) = 1 := by
  rw [finrank_singularHomology_int_eq_rat]
  exact finrank_rotationQuotientRationalHomology_three n hn

private def diagonalQuotientProjection
    {G E B X : Type} [Group G] [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]
    [MulAction G E] [MulAction G X] {q : E → B}
    (c : IsQuotientCoveringMap q G) : TopCat.of (BalancedProduct G E X) ⟶ TopCat.of B :=
  TopCat.ofHom ⟨BalancedProduct.proj X (fun g _ => c.map_smul g),
    BalancedProduct.continuous_proj X _ c.continuous⟩

private def diagonalQuotientSwap {G E X : Type} [Group G] [TopologicalSpace E] [TopologicalSpace X]
    [MulAction G E] [MulAction G X] : BalancedProduct G E X ≃ₜ BalancedProduct G X E where
  toFun := Quotient.map Prod.swap fun a b h => by
    obtain ⟨g, hg⟩ := show a ∈ MulAction.orbit G b from h
    exact ⟨g, congrArg Prod.swap hg⟩
  invFun := Quotient.map Prod.swap fun a b h => by
    obtain ⟨g, hg⟩ := show a ∈ MulAction.orbit G b from h
    exact ⟨g, congrArg Prod.swap hg⟩
  left_inv := Quotient.ind fun _ => rfl
  right_inv := Quotient.ind fun _ => rfl
  continuous_toFun := (continuous_quot_mk.comp continuous_swap).quotient_lift _
  continuous_invFun := (continuous_quot_mk.comp continuous_swap).quotient_lift _

/-- At the degree one above the connectivity of the total space of a regular cover,
the classifying-space comparison is surjective on homology. -/
theorem exists_quotientHomology_surjection_groupHomology
    {G E B : Type} [Group G] [TopologicalSpace E] [TopologicalSpace B]
    [MulAction G E] {q : E → B} (c : IsQuotientCoveringMap q G)
    (R : Type) [CommRing R] {i : ℕ} (hE : IsNConnected i E) :
    ∃ f : (((singularChains R).obj (TopCat.of B)).homology (i + 1)) ⟶
      groupHomology (Rep.trivial R G R) (i + 1), Function.Surjective f := by
  let U := universalGSpace G
  let : ContinuousConstSMul G E := c.toContinuousConstSMul
  let cU := isQuotientCoveringMap_classifyingSpaceProj G
  let p := diagonalQuotientProjection (X := U) c
  let r := diagonalQuotientProjection (X := E) cU
  have hp : p.hom.IsWeakHomotopyEquivalence := by
    apply TauCeti.TopCat.isWeakHomotopyEquivalence_of_contractible_fiber
      (c.mem_serreFibrations_balancedProductProj U)
    intro b
    obtain ⟨e, rfl⟩ := c.surjective b
    exact (c.balancedProductFiberHomeomorph U e).symm.toHomotopyEquiv.contractibleSpace
  have hr : r.hom.IsNConnected (i + 1) := by
    apply (TauCeti.TopCat.isNConnected_iff_of_mem_serreFibrations
      (cU.mem_serreFibrations_balancedProductProj E) (i + 1)).mpr
    intro b
    obtain ⟨e, rfl⟩ := cU.surjective b
    let h := cU.balancedProductFiberHomeomorph E e
    have hF := h.isNConnected_space_iff.mp hE
    exact ⟨hF.nonempty, fun x k hk => (isNConnected_iff.mp hF).2 k (by omega) x⟩
  let H := (singularHomologyFunctor (ModuleCat.{0} R) (i + 1)).obj (ModuleCat.of R R)
  let : IsIso (H.map p) := hp.isIso_singularHomologyMap (ModuleCat.of R R) (i + 1)
  let : Epi (H.map r) := hr.epi_singularHomologyMap R le_rfl
  let e := (asIso (H.map p)).symm ≪≫ diagonalQuotientSwap.toHomotopyEquiv.singularHomologyIso
    (ModuleCat.of R R) (i + 1)
  let e' := classifyingSpaceSingularHomologyIsoGroupHomology R G (i + 1)
  have hs : Function.Surjective (H.map r) := (ModuleCat.epi_iff_surjective _).mp inferInstance
  exact ⟨e.hom ≫ H.map r ≫ e'.hom,
    e'.toLinearEquiv.surjective.comp (hs.comp e.toLinearEquiv.surjective)⟩

/-- The third integral homology surjects onto the third group homology of the
opposite binary simplex group. -/
theorem exists_rotationQuotientThirdHomology_surjection_binaryGroup (n : ℕ) (hn : 2 ≤ n) :
    ∃ f : rotationQuotientThirdHomology n ⟶
      groupHomology (Rep.trivial ℤ (SpinSimplexGroup n).op ℤ) 3, Function.Surjective f := by
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  exact exists_quotientHomology_surjection_groupHomology (spinSimplexQuotientCovering n) ℤ
    (isTwoConnected_rotationSpin n hn)

end TopComb.CriticalSphere
