module

public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.AlgebraicTopology.Singular.Coefficients.Bockstein
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ZModCoefficientSequence
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Field.ZMod

/-!
# Maps that are zero in mod `p` homology because of torsion prime to `p`

Let `f : X → Y` be a continuous map and `p` a prime number.

* `surjective_reduction`: if `H_{n-1}(X; ℤ)` has no `p`-torsion, then every class of `H_n(X; ℤ/p)`
  is the reduction of an integral class.
* `singularHomologyMap_eq_zero_of_coprime_torsion`: if moreover every element of `H_n(Y; ℤ)` is
  annihilated by a number prime to `p`, then `f` is zero on `H_n( ; 𝔽_p)`.
* `singularCohomologyMap_eq_zero_of_coprime_torsion`: under the same hypotheses `f` is zero
  on `H^n( ; 𝔽_p)`.

Here `H_n( ; 𝔽_p)` is the homology of chains with coefficients in the vector space `𝔽_p` over `𝔽_p`,
which is compared with the homology with coefficients in the abelian group `ℤ/p` by restriction of
scalars.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.A.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology TauCeti

namespace TopComb.Cohomology

variable (p : ℕ) [hp : Fact p.Prime] {X Y : TopCat.{0}}

/-- The homology `H_n(X; A)` with coefficients in an abelian group. -/
abbrev homologyWith (A : ModuleCat.{0} ℤ) (n : ℕ) (X : TopCat.{0}) : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj A).obj X

/-- `H_n(X; ℤ)` for the two copies of `ℤ`. -/
def liftIntIso (n : ℕ) : (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ≅
      (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ) :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso

/-- **Reduction modulo `p` is surjective** on `H_{m+1}(X)` if `H_m(X; ℤ)` has no `p`-torsion. -/
theorem surjective_reduction {m : ℕ}
    (hX : ∀ z : homologyWith (ModuleCat.of ℤ ℤ) m X, p • z = 0 → z = 0) :
    Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).map
      (zmodCoefficientSequence.{0} p).g).app X) := by
  have hS := zmodCoefficientSequence_shortExact.{0} p
  rw [← ModuleCat.epi_iff_surjective]
  have hinj : Function.Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).map
      (zmodCoefficientSequence.{0} p).f).app X) := by
    refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    let e := ((liftIntIso m).app X).toLinearEquiv
    refine e.injective ?_
    rw [map_zero]
    refine hX (e z) ?_
    rw [← map_nsmul]
    refine (congrArg e ?_).trans (map_zero e)
    have := X.singularHomologyFunctor_map_zmodCoefficientSequence_f_app p m
    change (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).map
      (zmodCoefficientSequence.{0} p).f).app X).hom z = 0 at hz
    rw [this, LinearMap.lsmul_apply] at hz
    exact ((natCast_zsmul _ p).symm.trans (int_smul_eq_zsmul _ _ _).symm).trans hz
  have hmono := (ModuleCat.mono_iff_injective _).mpr hinj
  refine (X.singularHomology_exact_coefficient₃ hS (m + 1) m).epi_f ?_
  exact Mono.right_cancellation (f := ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).map
      (zmodCoefficientSequence.{0} p).f).app X) _ _
    ((X.singularHomologyBockstein_comp hS (m + 1) m).trans zero_comp.symm)

/-- **Maps into torsion prime to `p`, abelian coefficients**: if `H_m(X; ℤ)` has no `p`-torsion and
every element of `H_{m+1}(Y; ℤ)` is annihilated by a number prime to `p`, then every map `X → Y` is
zero on `H_{m+1}( ; ℤ/p)`. -/
theorem singularHomologyMap_zmod_eq_zero {m : ℕ} (f : X ⟶ Y)
    (hX : ∀ z : homologyWith (ModuleCat.of ℤ ℤ) m X, p • z = 0 → z = 0)
    (hY : ∀ z : homologyWith (ModuleCat.of ℤ ℤ) (m + 1) Y,
      ∃ r : ℕ, r.Coprime p ∧ r • z = 0) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} (ZMod p)))).map f = 0 := by
  ext x
  obtain ⟨z, rfl⟩ := surjective_reduction p hX x
  have hn := ConcreteCategory.congr_hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).map
    (zmodCoefficientSequence.{0} p).g).naturality f) z
  refine hn.symm.trans ?_
  change ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).map
    (zmodCoefficientSequence.{0} p).g).app Y (((singularHomologyFunctor (ModuleCat.{0} ℤ)
      (m + 1)).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map f z) = 0
  set w := ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map f z with hw
  set g := ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).map
    (zmodCoefficientSequence.{0} p).g).app Y with hg
  obtain ⟨r, hr, h1⟩ : ∃ r : ℕ, r.Coprime p ∧ r • w = 0 := by
    let e := ((liftIntIso (m + 1)).app Y).toLinearEquiv
    obtain ⟨r, hr, h⟩ := hY (e w)
    refine ⟨r, hr, e.injective ?_⟩
    rw [map_nsmul, map_zero]
    exact h
  have h2 : p • g w = 0 := by
    rw [← map_nsmul]
    have h3 : p • w = ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).map
        (zmodCoefficientSequence.{0} p).f).app Y w := by
      have := Y.singularHomologyFunctor_map_zmodCoefficientSequence_f_app p (m + 1)
      refine Eq.trans ?_ (LinearMap.congr_fun this w).symm
      rw [LinearMap.lsmul_apply]
      exact ((int_smul_eq_zsmul _ _ _).trans (natCast_zsmul _ p)).symm
    rw [h3]
    exact ConcreteCategory.congr_hom ((Y.singularChainComplexCoefficientShortComplex
      (zmodCoefficientSequence.{0} p)).map (HomologicalComplex.homologyFunctor _ _ (m + 1))).zero w
  have h5 : r • g w = 0 := by rw [← map_nsmul, h1, map_zero]
  have h6 := (addOrderOf_dvd_of_nsmul_eq_zero h2)
  have h7 := (addOrderOf_dvd_of_nsmul_eq_zero h5)
  have h8 : addOrderOf (g w) = 1 := Nat.eq_one_of_dvd_coprimes hr h7 h6
  exact AddMonoid.addOrderOf_eq_one_iff.mp h8

/-- **Maps into torsion prime to `p`**: if `H_m(X; ℤ)` has no `p`-torsion and
every element of `H_{m+1}(Y; ℤ)` is annihilated by a number prime to `p`, then every map `X → Y` is
zero on `H_{m+1}( ; 𝔽_p)`. -/
theorem singularHomologyMap_eq_zero_of_coprime_torsion {m : ℕ} (f : X ⟶ Y)
    (hX : ∀ z : homologyWith (ModuleCat.of ℤ ℤ) m X, p • z = 0 → z = 0)
    (hY : ∀ z : homologyWith (ModuleCat.of ℤ ℤ) (m + 1) Y,
      ∃ r : ℕ, r.Coprime p ∧ r • z = 0) :
    ((singularHomologyFunctor (ModuleCat.{0} (ZMod p)) (m + 1)).obj
      (ModuleCat.of (ZMod p) (ZMod p))).map f = 0 := by
  let G := ModuleCat.restrictScalars.{0} (Int.castRingHom (ZMod p))
  have : ∀ T : Type, PreservesColimitsOfShape (Discrete T) G := fun _ => ⟨inferInstance⟩
  let e := G.singularHomologyFunctorObjCompIso (ModuleCat.of (ZMod p) (ZMod p)) (m + 1)
  let l : G.obj (ModuleCat.of (ZMod p) (ZMod p)) ≅ ModuleCat.of ℤ (ULift.{0} (ZMod p)) :=
    LinearEquiv.toModuleIso (X₁ := G.obj (ModuleCat.of (ZMod p) (ZMod p)))
      (AddEquiv.ulift.symm : ZMod p ≃+ ULift.{0} (ZMod p)).toIntLinearEquiv
  let e' := e ≪≫ (singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).mapIso l
  refine G.map_injective ?_
  rw [G.map_zero, ← cancel_mono (e'.hom.app Y), zero_comp]
  refine (e'.hom.naturality f).trans ?_
  rw [singularHomologyMap_zmod_eq_zero p f hX hY, comp_zero]

/-- **Maps into torsion prime to `p`, cohomology**: if `H_m(X; ℤ)` has no `p`-torsion and
every element of `H_{m+1}(Y; ℤ)` is annihilated by a number prime to `p`, then every map `X → Y` is
zero on `H^{m+1}( ; 𝔽_p)`. -/
theorem singularCohomologyMap_eq_zero_of_coprime_torsion {m : ℕ} (f : X ⟶ Y)
    (hX : ∀ z : homologyWith (ModuleCat.of ℤ ℤ) m X, p • z = 0 → z = 0)
    (hY : ∀ z : homologyWith (ModuleCat.of ℤ ℤ) (m + 1) Y,
      ∃ r : ℕ, r.Coprime p ∧ r • z = 0) :
    TopCat.singularCohomologyMap (R := ModuleCat.of (ZMod p) (ZMod p)) (k := ZMod p)
      (M := ModuleCat.of (ZMod p) (ZMod p)) f (m + 1) = 0 := by
  ext a
  refine (X.singularCohomologyDualEquiv (k := ZMod p) (m + 1)).injective ?_
  rw [TopCat.singularCohomologyDualEquiv_apply, TopCat.singularKronecker_naturality,
    singularHomologyMap_eq_zero_of_coprime_torsion p f hX hY, zero_comp]
  exact (map_zero _).symm

end TopComb.Cohomology
