module

public import TopComb.Homotopy.FiniteGeneration.FiberResolution
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Degree
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.AlgebraicTopology.EilenbergMacLane.Homology
import TauCeti.AlgebraicTopology.EilenbergMacLane.LoopSpace
import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Torus.AddCircle
import TauCeti.AlgebraicTopology.UniversalCover.Torus.EilenbergMacLane

/-!
# The homology of the Eilenberg–Mac Lane spaces of finitely generated groups

Let `R` be a principal ideal domain. The homology groups with coefficients in `R` of a `K(A, m)`
space, `m ≥ 1`, are finitely generated if the abelian group `A` is
(`TopComb.IsEilenbergMacLaneSpace.finite_homology_of_fg`).

For `m = 1` a product of a torus and the classifying space of a finite group is a `K(A, 1)` space.
The step from `m` to `m + 1` is `TopComb.finite_homology_of_pathFiber` for the path fibration.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex TauCeti
open scoped Topology.Homotopy Topology

namespace TopComb

variable (R : Type) [CommRing R]

/-- The homology of the classifying space of a finite group is finitely generated. -/
theorem finite_homology_classifyingSpace [IsNoetherianRing R] (G : Type) [Group G] [Finite G]
    (i : ℕ) :
    Module.Finite R (((singularChains R).obj (TopCat.of (classifyingSpace G))).homology i) := by
  let K := groupHomology.inhomogeneousChains (Rep.trivial R G R)
  have hK : Module.Finite R (K.X i) := inferInstanceAs (Module.Finite R ((Fin i → G) →₀ R))
  have : Module.Finite R (K.cycles i) := Module.Finite.of_injective (K.iCycles i).hom
    ((ModuleCat.mono_iff_injective _).1 inferInstance)
  have : Module.Finite R (groupHomology (Rep.trivial R G R) i) :=
    Module.Finite.of_surjective (K.homologyπ i).hom
      ((ModuleCat.epi_iff_surjective _).1 inferInstance)
  exact Module.Finite.equiv
    (classifyingSpaceSingularHomologyIsoGroupHomology R G i).toLinearEquiv.symm

variable [IsDomain R] [IsPrincipalIdealRing R]

namespace IsEilenbergMacLaneSpace

/-- The homology of a `K(A, 1)` space is finitely generated for a finitely generated abelian
group `A`. -/
theorem finite_homology_one_of_fg {A : Type} [AddCommGroup A] [AddGroup.FG A] {X : Type}
    [TopologicalSpace X] {x : X} (hX : IsEilenbergMacLaneSpaceOne (Multiplicative A) X x) (i : ℕ) :
    Module.Finite R (((singularChains R).obj (TopCat.of X)).homology i) := by
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  let F := DirectSum ι fun i ↦ ZMod (p i ^ e i)
  have : Finite F := by
    have (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
    classical
    exact Finite.of_equiv _ (DirectSum.addEquivProd fun i ↦ ZMod (p i ^ e i)).symm.toEquiv
  let T := Fin n → AddCircle (1 : ℝ)
  let B := classifyingSpace (Multiplicative F)
  have hT : IsEilenbergMacLaneSpaceOne (∀ _ : Fin n, Multiplicative ℤ) T 0 :=
    AddCircle.isEilenbergMacLaneSpaceOne_pi (fun _ ↦ 1) (fun _ ↦ one_ne_zero) 0
  have hB := isEilenbergMacLaneSpaceOne_classifyingSpace (Multiplicative F)
  let φ : ((∀ _ : Fin n, Multiplicative ℤ) × Multiplicative F) ≃* Multiplicative A :=
    ((MulEquiv.refl _).prodCongr (MulEquiv.refl _)).trans
      ((MulEquiv.prodCongr (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)
        ).symm.toAddEquiv.toMultiplicative (MulEquiv.refl _)).trans
          ((MulEquiv.prodMultiplicative _ _).symm.trans f.symm.toMultiplicative))
  have hP := (hT.prod hB).of_mulEquiv φ
  have : PathConnectedSpace T := hT.isAspherical.pathConnectedSpace
  have : PathConnectedSpace B := hB.isAspherical.pathConnectedSpace
  have : Module.Finite R (((singularChains R).obj (TopCat.of (T × B))).homology i) :=
    finite_homology_prod R (TopCat.of T) (TopCat.of B) (0 : T)
      (fun j _ ↦ ModuleCat.finite_singularHomology_pi_addCircle (ModuleCat.of R R)
        (fun _ : Fin n ↦ (1 : ℝ)) j)
      (fun j _ ↦ finite_homology_classifyingSpace R _ j) (finite_homology_classifyingSpace R _ i)
  exact Module.Finite.equiv ((hP.nonempty_singularHomologyIsoGroupHomology R i).some ≪≫
    (hX.nonempty_singularHomologyIsoGroupHomology R i).some.symm).toLinearEquiv

/-- **The homology of `K(A, m)`**, `m ≥ 1`, with coefficients in a principal ideal domain is
finitely generated for a finitely generated abelian group `A`. -/
theorem finite_homology_of_fg {A : Type} [AddCommGroup A] [AddGroup.FG A] (m : ℕ) :
    ∀ {X : Type} [TopologicalSpace X] {x : X},
      TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) (m + 1) X x → ∀ i,
        Module.Finite R (((singularChains R).obj (TopCat.of X)).homology i) := by
  induction m with
  | zero => exact fun hX ↦ finite_homology_one_of_fg R (isEilenbergMacLaneSpace_one_iff.1 hX)
  | succ m ih =>
    intro X _ x hX i
    have := hX.pathConnectedSpace
    have hL := hX.loopSpace
    have := hL.pathConnectedSpace
    exact finite_homology_of_pathFiber (ContinuousMap.id X) x R
      (fun j _ ↦ ModuleCat.finite_singularHomology_of_contractibleSpace (ModuleCat.of R R) _ j)
      fun j _ ↦ ih hL j

end IsEilenbergMacLaneSpace

end TopComb
