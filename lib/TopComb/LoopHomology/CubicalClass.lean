module

public import TopComb.LoopHomology.RelativeChains
public import TopComb.LoopHomology.PontryaginPowers
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.CrossProduct

/-!
# The homology class of a cubical cycle and the Pontryagin product

Let `R` be a commutative ring.  The comparison `N(Y; R) → C(Y; R)` of the normalized cubical chains
with the singular chains assigns to every cubical cycle of a space `Y` a class in the singular
homology of `Y`.

## Main definitions and results

* `TopComb.LoopHomology.cubicalClass`: the class of a cubical cycle in singular homology.
* `TopComb.LoopHomology.cubicalClass_surjective`: every class is the class of a cubical cycle.
* `TopComb.LoopHomology.cubicalClass_eq_zero_of_eq_differential`: the class of a boundary is zero.
* `TopComb.LoopHomology.cubicalClass_cyclesMap`: naturality.
* `TopComb.LoopHomology.exists_cubicalClass_eq_cross`: the class of the cross product of two cubical
  cycles is the cross product of their classes.
* `TopComb.LoopHomology.exists_cubicalClass_eq_pontryagin`: if `M` is a topological monoid, the
  class of the product of two cubical cycles of `M` is the Pontryagin product of their classes.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter VII.
* A. Hatcher, *Algebraic Topology*, Section 3.C, for the Pontryagin product.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Limits TauCeti HomologicalComplex TensorProduct
open TopCat (singularHomologyCrossBilinear)
open ContinuousMap (singularHomologyMap)

universe u

namespace TopComb.LoopHomology

variable {R : Type u} [CommRing R] {X Y : TopCat.{u}}

/-- The class of a cubical cycle in singular homology. -/
def cubicalClass (R : Type u) [CommRing R] (Y : TopCat.{u}) (n : ℕ) :
    ((normalizedCubicalChainComplex R).obj Y).cycles n →ₗ[R] Homol R Y n :=
  (homologyMap ((cubicalToSingular R).app Y) n).hom ∘ₗ
    (((normalizedCubicalChainComplex R).obj Y).homologyπ n).hom

theorem cubicalClass_apply {n : ℕ} (z : ((normalizedCubicalChainComplex R).obj Y).cycles n) :
    cubicalClass R Y n z = homologyMap ((cubicalToSingular R).app Y) n
      (((normalizedCubicalChainComplex R).obj Y).homologyπ n z) := rfl

/-- Every homology class is the class of a cubical cycle. -/
theorem cubicalClass_surjective (n : ℕ) : Function.Surjective (cubicalClass R Y n) :=
  ((ModuleCat.epi_iff_surjective (homologyMap ((cubicalToSingular R).app Y) n)).1
    inferInstance).comp ((ModuleCat.epi_iff_surjective _).1 inferInstance)

/-- The class of a cycle that is a boundary is zero. -/
theorem cubicalClass_eq_zero_of_eq_differential {n : ℕ}
    (z : ((normalizedCubicalChainComplex R).obj Y).cycles n)
    (w : NormalizedCubicalChain Y R (n + 1))
    (h : cubicalChainLof Y R n (((normalizedCubicalChainComplex R).obj Y).iCycles n z) =
      cubicalChainDifferential Y R (cubicalChainLof Y R (n + 1) w)) : cubicalClass R Y n z = 0 := by
  have h0 : ((normalizedCubicalChainComplex R).obj Y).homologyπ n z = 0 := by
    refine (((normalizedCubicalChainComplex R).obj Y).moduleCat_homologyπ_eq_zero_iff
      (m := n + 1) (by simp) z).2 ⟨w, ((normalizedCubicalChainComplex R).obj
        Y).moduleCat_iCycles_injective n ?_⟩
    refine (moduleCat_iCycles_toCycles_apply _ _ _ _).trans ?_
    refine lof_injective (Y := Y) (R := R) n ?_
    exact (lof_d (n := n + 1) w).trans h.symm
  rw [cubicalClass_apply, h0, map_zero]

/-- The class of the image of a cycle is the image of the class. -/
theorem cubicalClass_cyclesMap (f : X ⟶ Y) {n : ℕ}
    (z : ((normalizedCubicalChainComplex R).obj X).cycles n) :
    cubicalClass R Y n (cyclesMap ((normalizedCubicalChainComplex R).map f) n z) =
      singularHomologyMap R n f.hom (cubicalClass R X n z) := by
  have h1 := ConcreteCategory.congr_hom
    (homologyπ_naturality ((normalizedCubicalChainComplex R).map f) n) z
  have h2 := ConcreteCategory.congr_hom (congrArg (fun φ ↦ homologyMap φ n)
    ((cubicalToSingular R).naturality f))
      (((normalizedCubicalChainComplex R).obj X).homologyπ n z)
  simp only [homologyMap_comp] at h2
  exact (congrArg (homologyMap ((cubicalToSingular R).app Y) n) h1.symm).trans h2

/-- **The class of the cross product of two cubical cycles** is the cross product of the classes. -/
theorem exists_cubicalClass_eq_cross {p q n : ℕ} (h : p + q = n)
    (z : ((normalizedCubicalChainComplex R).obj X).cycles p)
    (w : ((normalizedCubicalChainComplex R).obj Y).cycles q) :
    ∃ v : ((normalizedCubicalChainComplex R).obj (X ⊗ Y)).cycles n,
      ((normalizedCubicalChainComplex R).obj (X ⊗ Y)).iCycles n v =
        NormalizedCubicalChain.cast R h (NormalizedCubicalChain.crossProduct X Y R p q
          (((normalizedCubicalChainComplex R).obj X).iCycles p z)
          (((normalizedCubicalChainComplex R).obj Y).iCycles q w)) ∧
      cubicalClass R (X ⊗ Y) n v = singularHomologyCrossBilinear R X Y p q n h
        (cubicalClass R X p z) (cubicalClass R Y q w) := by
  let K := (normalizedCubicalChainComplex R).obj X
  let L := (normalizedCubicalChainComplex R).obj Y
  let f := (cubicalToSingular R).app X
  let g := (cubicalToSingular R).app Y
  let φ := cubicalCrossProduct R X Y
  refine ⟨cyclesMap φ n (cyclesCross K L p q n h (z ⊗ₜ[R] w)), ?_, ?_⟩
  · refine (moduleCat_iCycles_cyclesMap_apply _ _ _ _).trans ?_
    refine (congrArg (φ.f n) (ConcreteCategory.congr_hom (cyclesCross_iCycles K L p q n h)
      (z ⊗ₜ[R] w))).trans ?_
    refine (ConcreteCategory.congr_hom (ι_cubicalCrossProduct_f (R := R) (X := X) (Y := Y) h)
      (K.iCycles p z ⊗ₜ[R] L.iCycles q w)).trans ?_
    exact cubicalCrossProductSummand_apply R X Y p q n h _ _
  · let t := homologyCross K L p q n h (K.homologyπ p z ⊗ₜ[R] L.homologyπ q w)
    have h1 : cubicalClass R (X ⊗ Y) n (cyclesMap φ n (cyclesCross K L p q n h (z ⊗ₜ[R] w))) =
        homologyMap (cubicalCrossProductToSingularApp R X Y) n t := by
      rw [cubicalCrossProductToSingularApp_def, homologyMap_comp]
      exact (congrArg (homologyMap ((cubicalToSingular R).app (X ⊗ Y)) n)
        (moduleCat_homologyMap_homologyCross_tmul K L p q n h φ z w)).symm
    rw [h1, homologyMap_cubicalCrossProductToSingularApp_eq_singularCrossProductOfCubicalApp,
      singularCrossProductOfCubicalApp_def, homologyMap_comp]
    have h2 : homologyMap (f ⊗ₘ g) n t = homologyCross ((singularChains R).obj X)
        ((singularChains R).obj Y) p q n h
        (cubicalClass R X p z ⊗ₜ[R] cubicalClass R Y q w) :=
      (ConcreteCategory.congr_hom (homologyCross_naturality (φ := f) (ψ := g) p q n h)
        (K.homologyπ p z ⊗ₜ[R] L.homologyπ q w)).symm
    refine (congrArg (homologyMap (singularCrossProduct R X Y) n) h2).trans ?_
    let o := 𝟙_ (ModuleCat.{u} R)
    refine (ConcreteCategory.congr_hom ((congrArg (homologyMap · n)
      (singularCrossProduct_def R X Y)).trans
        (homologyMap_comp (TopCat.shuffle X Y o o) _ n)) _).trans ?_
    refine Eq.trans ?_ (TopCat.singularHomologyCrossBilinear_apply R X Y p q n h _ _).symm
    exact congrArg (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).map
      (λ_ o).hom).app (X ⊗ Y)) (ConcreteCategory.congr_hom
        (TopCat.singularHomologyCross_def X Y o o p q n h)
          (cubicalClass R X p z ⊗ₜ[R] cubicalClass R Y q w)).symm

variable {M : Type u} [TopologicalSpace M] [Monoid M] [ContinuousMul M]

/-- The product of the identity with itself is the multiplication of `M`. -/
theorem mulFamily_id_id :
    mulFamily (ContinuousMap.id M) (ContinuousMap.id M) = mulMap M :=
  ContinuousMap.ext fun x ↦ (mulMap_apply M x).symm

/-- **The class of the product of two cubical cycles** of a topological monoid is the Pontryagin
product of the classes. -/
theorem exists_cubicalClass_eq_pontryagin {p q n : ℕ} (h : p + q = n)
    (z : ((normalizedCubicalChainComplex R).obj (TopCat.of M)).cycles p)
    (w : ((normalizedCubicalChainComplex R).obj (TopCat.of M)).cycles q) :
    ∃ v : ((normalizedCubicalChainComplex R).obj (TopCat.of M)).cycles n,
      cubicalChainLof M R n (((normalizedCubicalChainComplex R).obj (TopCat.of M)).iCycles n v) =
        cubicalChainLof M R p
            (((normalizedCubicalChainComplex R).obj (TopCat.of M)).iCycles p z) *
          cubicalChainLof M R q
            (((normalizedCubicalChainComplex R).obj (TopCat.of M)).iCycles q w) ∧
      cubicalClass R (TopCat.of M) n v = pontryagin p q n h (cubicalClass R (TopCat.of M) p z)
        (cubicalClass R (TopCat.of M) q w) := by
  subst h
  obtain ⟨v, hv, hc⟩ := exists_cubicalClass_eq_cross rfl z w
  refine ⟨cyclesMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom (mulMap M))) _ v, ?_, ?_⟩
  · refine Eq.trans ?_ (cubicalChainLof_mul M R _ _).symm
    refine congrArg (cubicalChainLof M R (p + q)) ((moduleCat_iCycles_cyclesMap_apply _ _ _
      _).trans ?_)
    refine (normalizedCubicalChainComplex_map_f_apply _ _ _).trans ?_
    exact (congrArg (NormalizedCubicalChain.map R (mulMap M) (p + q))
      (hv.trans (NormalizedCubicalChain.cast_rfl R _))).trans
        (NormalizedCubicalChain.mul_def _ _).symm
  · refine (cubicalClass_cyclesMap _ v).trans ((congrArg _ hc).trans ?_)
    have h1 := pontryagin_map_map (R := R) (ContinuousMap.id M) (ContinuousMap.id M)
      (rfl : p + q = p + q) (cubicalClass R (TopCat.of M) p z) (cubicalClass R (TopCat.of M) q w)
    rw [ContinuousMap.singularHomologyMap_id, ContinuousMap.singularHomologyMap_id,
      mulFamily_id_id] at h1
    exact h1.symm

end TopComb.LoopHomology
