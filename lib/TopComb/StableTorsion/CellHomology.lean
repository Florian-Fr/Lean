module

public import TopComb.Homotopy.RationalHurewicz
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.CellAttachment
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.DiskBoundary
public import TauCeti.AlgebraicTopology.Cellular.Homology
public import TauCeti.AlgebraicTopology.Cellular.Incidence
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Flat.Localization
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars

@[expose] public section

/-!
# The homology of an attachment of cells along independent homotopy classes

Let `X` be a Hausdorff space with `πₖ(X, x) = 0` for `k < n + 2`, and let `Y` be obtained from `X`
by attaching `(n + 3)`-cells along loops `p i` whose classes in `πₙ₊₂(X, x)` are linearly
independent over `ℤ`. Then `Hₗ(X; ℤ) → Hₗ(Y; ℤ)` is surjective for every `l`. For `l ≠ n + 3` the
group `Hₗ(Y, X; ℤ)` is trivial. For `l = n + 3` the map `Hₙ₊₃(Y, X; ℤ) → Hₙ₊₂(X; ℤ)` is injective
by the theorem of Hurewicz
(`TopComb.StableTorsion.surjective_singularHomologyMap_cellAttachmentIncl`).

The file also has the equivalence between `Hₙ(X; ℚ) = 0` and the torsion of `Hₙ(X; ℤ)`
(`TopComb.StableTorsion.isAddTorsion_singularHomology_int_iff`).
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology MonoidalCategory TauCeti Topology Set
  Topology.RelCWComplex HomotopicalAlgebra
open scoped Topology.Homotopy

namespace TopComb.StableTorsion

/-- **Rational acyclicity and torsion of integral homology**: `Hₙ(X; ℤ)` is a torsion group if and
only if `Hₙ(X; ℚ) = 0`. -/
theorem isAddTorsion_singularHomology_int_iff (X : TopCat.{0}) (n : ℕ) :
    IsAddTorsion (((singularChains ℤ).obj X).homology n) ↔
      Subsingleton (((singularChains ℚ).obj X).homology n) := by
  refine ⟨fun h ↦ ?_, isAddTorsion_singularHomology_int_of_subsingleton_rat X n⟩
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  -- `ℚ ⊗ Hₙ(X; ℤ) ≅ Hₙ(X; ℚ ⊗ ℤ) ≅ Hₙ(X; ℚ)`, the last as `ℤ`-modules.
  let e₁ := (Functor.singularHomologyFunctorObjCompIso (tensorLeft (ModuleCat.of ℤ ℚ))
    (ModuleCat.of ℤ ℤ) n).app X
  let e₂ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
    (TensorProduct.rid ℤ ℚ).toModuleIso).app X
  let e₃ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
      (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ℚ) ℚ).symm).app X ≪≫
    ((Functor.singularHomologyFunctorObjCompIso
      (ModuleCat.restrictScalars.{0} (algebraMap ℤ ℚ)) (ModuleCat.of ℚ ℚ) n).app X).symm
  have ht : Module.IsTorsion ℤ (((singularChains ℤ).obj X).homology n) := by
    intro x
    obtain ⟨a, ha, hax⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1 (h x)
    refine ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, ?_⟩
    rw [← int_smul_eq_zsmul] at hax
    exact hax
  have h1 := (TauCeti.Module.isTorsion_iff_subsingleton_tensorProduct ℚ).1 ht
  have h2 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ) ⋙
      tensorLeft (ModuleCat.of ℤ ℚ)).obj X) := h1
  exact (e₁ ≪≫ e₂ ≪≫ e₃).toLinearEquiv.symm.toEquiv.subsingleton

/-- A linear map which sends a basis to a linearly independent family is injective. -/
theorem injective_of_linearIndependent_basis {R M M' κ : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] (b : Module.Basis κ R M) (f : M →ₗ[R] M')
    (h : LinearIndependent R fun i ↦ f (b i)) : Function.Injective f := by
  intro x y hxy
  have h1 (z : M) : f z = Finsupp.linearCombination R (fun i ↦ f (b i)) (b.repr z) := by
    conv_lhs => rw [← b.linearCombination_repr z, Finsupp.apply_linearCombination]
    rfl
  exact b.repr.injective (h (by rw [← h1, ← h1, hxy]))

/-- If the images of the cells under the connecting morphism are linearly independent, then the
`(n + 1)`-cells do not create homology in the degree `n + 1`. -/
theorem epi_homologyMap_skeletonPair_of_linearIndependent {Y : Type} [TopologicalSpace Y]
    [T2Space Y] {D : Set Y} (C : Set Y) [RelCWComplex C D] (n : ℕ)
    (v : cell C (n + 1) →
      (skeletonHomology C (ModuleCat.of ℤ ℤ) (n + 1) n : ModuleCat.{0} ℤ))
    (hv : ∀ j, (skeletonPairδ C (ModuleCat.of ℤ ℤ) n).hom (cellularChainBasis C ℤ (n + 1) j) = v j)
    (h : LinearIndependent ℤ v) :
    Epi (SSet.homologyMap (TopCat.toSSet.map (skeletonPair C (n + 1)).map) (ModuleCat.of ℤ ℤ)
      (n + 1)) := by
  have hmono : Mono (skeletonPairδ C (ModuleCat.of ℤ ℤ) n) :=
    (ModuleCat.mono_iff_injective _).2 (injective_of_linearIndependent_basis _ _
      ((funext hv : (fun j ↦ _) = v) ▸ h))
  refine ((skeletonPair C (n + 1)).singularHomology_exact_space (ModuleCat.of ℤ ℤ) (n + 1)).epi_f ?_
  exact zero_of_comp_mono (skeletonPairδ C (ModuleCat.of ℤ ℤ) n)
    ((skeletonPair C (n + 1)).singularHomologyπ_comp_singularHomologyδ (ModuleCat.of ℤ ℤ) (n + 1) n)

section Surjective

variable {X : TopCat.{0}} [T2Space X] {x : X} {ι : Type} {n : ℕ}

omit [T2Space X] in
/-- The Hurewicz classes of linearly independent classes are linearly independent, and so are the
images of the generator of the homology of the attaching spheres. -/
theorem linearIndependent_singularHomologyMap_diskBoundaryMap
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) (p : ι → Ω^ (Fin (n + 2)) X x)
    (hp : LinearIndependent ℤ fun i ↦
      (Additive.ofMul ⟦p i⟧ : Additive (HomotopyGroup (Fin (n + 2)) X x))) :
    LinearIndependent ℤ fun i ↦
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).map
          (_root_.GenLoop.diskBoundaryMap (p i))).hom
        ((reducedSingularHomologyι (ModuleCat.of ℤ ℤ) (n + 2)).app (TopCat.diskBoundary.{0} (n + 3))
          ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (n + 2)).inv 1)) := by
  obtain ⟨ε, hε⟩ :=
    TauCeti.exists_singularHomologyMap_diskBoundaryMap_eq_units_smul_hurewicz (n + 1)
  let h := HomotopyGroup.hurewiczAddEquiv hX
  have hh (a : HomotopyGroup (Fin (n + 2)) X x) :
      h (Additive.ofMul a) = (HomotopyGroup.hurewicz (ModuleCat.of ℤ ℤ) (n + 1) a).hom 1 := by
    rw [HomotopyGroup.hurewiczAddEquiv_apply, HomotopyGroup.hurewiczHom_apply, toMul_ofMul]
  have hh' (i : ι) : h (Additive.ofMul ⟦p i⟧) =
      (_root_.GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (p i)).hom 1 :=
    (hh _).trans (congrArg (fun t ↦ ModuleCat.Hom.hom t (1 : ℤ))
      (HomotopyGroup.hurewicz_mk (ModuleCat.of ℤ ℤ) (n + 1) (p i)))
  have h1 : LinearIndependent ℤ fun i ↦ h (Additive.ofMul ⟦p i⟧) :=
    hp.map' h.toIntLinearEquiv.toLinearMap h.toIntLinearEquiv.ker
  obtain rfl | rfl := Int.units_eq_one_or ε
  · convert h1 using 1
    funext i
    exact (hε X x (p i)).trans ((one_zsmul _).trans (hh' i).symm)
  · convert h1.neg using 1
    funext i
    exact (hε X x (p i)).trans ((neg_one_zsmul _).trans (congrArg Neg.neg (hh' i).symm))

/-- **Attaching cells along independent classes does not create homology.** Let `X` be a Hausdorff
space with `πₖ(X, x) = 0` for `k < n + 2`, and attach `(n + 3)`-cells along loops `p i` whose
classes in `πₙ₊₂(X, x)` are linearly independent over `ℤ`. Then `Hₗ(X; ℤ) → Hₗ(X ∪ ⋃ᵢ Dⁿ⁺³; ℤ)` is
surjective for every `l`. -/
theorem surjective_singularHomologyMap_cellAttachmentIncl
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) (p : ι → Ω^ (Fin (n + 2)) X x)
    (hp : LinearIndependent ℤ fun i ↦
      (Additive.ofMul ⟦p i⟧ : Additive (HomotopyGroup (Fin (n + 2)) X x))) (l : ℕ) :
    Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) l).obj (ModuleCat.of ℤ ℤ)).map
      (cellAttachmentIncl fun i ↦ _root_.GenLoop.diskBoundaryMap (p i))).hom := by
  set φ : ι → (TopCat.diskBoundary (n + 2 + 1) ⟶ X) :=
    fun i ↦ _root_.GenLoop.diskBoundaryMap (p i)
  let F (l : ℕ) := (singularHomologyFunctor (ModuleCat.{0} ℤ) l).obj (ModuleCat.of ℤ ℤ)
  -- `Y` as a relative CW complex over `X`, all of whose cells have the dimension `n + 3`
  let c := cellAttachmentAttachCells φ
  let _ := c.toRelativeCWComplex.toRelCWComplex
  have hD := c.skeletonLT_toRelCWComplex (m := n + 2 + 1) le_rfl
  have hY := c.skeletonLT_toRelCWComplex_eq_univ (m := n + 2 + 1 + 1) (by omega)
  let P := skeletonPair (univ : Set (cellAttachment φ)) (n + 2 + 1)
  let eIso : X ≅ skeletonObj (univ : Set (cellAttachment φ)) (n + 2 + 1) := TopCat.isoOfHomeo
    ((isClosedEmbedding_cellAttachmentIncl φ).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hD.symm))
  let jIso : skeletonObj (univ : Set (cellAttachment φ)) (n + 2 + 1 + 1) ≅ cellAttachment φ :=
    TopCat.isoOfHomeo ((Homeomorph.setCongr hY).trans (Homeomorph.Set.univ _))
  let i : skeletonObj (univ : Set (cellAttachment φ)) (n + 2 + 1) ⟶
    skeletonObj (univ : Set (cellAttachment φ)) (n + 2 + 1 + 1) := P.map
  have hepi : Epi ((F l).map i) := by
    by_cases hl : l = n + 2 + 1
    · subst hl
      -- the connecting morphism is injective on the basis of the cells
      have hatt (j : cell (univ : Set (cellAttachment φ)) (n + 2 + 1)) :
          cellAttachingMap j = φ (c.cellToRelCWComplexEquiv j) ≫ eIso.hom := by
        ext z
        have hb := ConcreteCategory.congr_hom
          (cellAttachment_boundary φ (c.cellToRelCWComplexEquiv j)) z
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hb
        rw [c.coe_cellAttachingMap_toRelCWComplex_apply,
          show c.cell (c.cellToRelCWComplexEquiv j) =
            cellAttachmentCell φ (c.cellToRelCWComplexEquiv j) from
              cellAttachmentAttachCells_cell φ _, ← hb]
        rfl
      have hli := ((linearIndependent_singularHomologyMap_diskBoundaryMap hX p hp).comp
        c.cellToRelCWComplexEquiv c.cellToRelCWComplexEquiv.injective).map'
        ((F (n + 2)).mapIso eIso).toLinearEquiv.toLinearMap (LinearEquiv.ker _)
      refine epi_homologyMap_skeletonPair_of_linearIndependent
        (univ : Set (cellAttachment φ)) (n + 2) _ (fun j ↦ ?_) hli
      refine (skeletonPairδ_cellularChainBasis (univ : Set (cellAttachment φ)) ℤ (n + 2) j).trans ?_
      rw [hatt j]
      exact congrArg (fun t ↦ ModuleCat.Hom.hom t _) ((F (n + 2)).map_comp _ _)
    · exact P.epi_homologyMap_map_of_isZero _ (isZero_singularHomology_skeletonPair_of_ne _ _ hl)
  -- the inclusion of `X` is the composite of `eIso`, `i` and `jIso`
  have hfac : cellAttachmentIncl φ = eIso.hom ≫ i ≫ jIso.hom := by
    ext z
    rfl
  have : Epi ((F l).map (cellAttachmentIncl φ)) := by
    rw [hfac, Functor.map_comp, Functor.map_comp]
    infer_instance
  exact (ModuleCat.epi_iff_surjective _).1 this

end Surjective

end TopComb.StableTorsion
