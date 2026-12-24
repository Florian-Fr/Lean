module

public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
public import Mathlib.Algebra.CharP.Two
public import TopComb.Algebra.ExtCyclic

/-!
# The integral cohomology of the real projective plane

The integral cohomology groups of the real projective plane are `ℤ`, `0`, `ℤ/2` in the degrees `0`,
`1`, `2`, and `0` in higher degrees. They are computed from the integral homology groups `ℤ`, `ℤ/2`,
`0` by the universal coefficient theorem.
-/

@[expose] public section

open CategoryTheory Limits Abelian AlgebraicTopology TauCeti

namespace TopComb

/-- The integral singular homology of the real projective plane. -/
private noncomputable abbrev planeHomology (n : ℕ) : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (RealProjectiveSpace 2))

/-- The integral singular cohomology of the real projective plane. -/
noncomputable abbrev realProjectivePlaneCohomology (n : ℕ) : ModuleCat.{0} ℤ :=
  (TopCat.of (RealProjectiveSpace 2)).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n

private noncomputable def homIntEquiv {A : ModuleCat.{0} ℤ} (e : A ≃ₗ[ℤ] ℤ) :
    (A ⟶ ModuleCat.of ℤ ℤ) ≃+ ℤ :=
  (ModuleCat.homAddEquiv.trans (LinearEquiv.congrLeft ℤ ℤ e).toAddEquiv).trans
    (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).toAddEquiv

private noncomputable def universalCoefficientAddEquiv {k : Type} [CommRing k]
    [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1] (X : TopCat.{0}) (R M : ModuleCat.{0} k)
    [Module.Projective k R] (n : ℕ) : X.singularCohomology R k M (n + 1) ≃+
      Ext.{0} (((singularHomologyFunctor (ModuleCat.{0} k) n).obj R).obj X) M 1 ×
        (((singularHomologyFunctor (ModuleCat.{0} k) (n + 1)).obj R).obj X ⟶ M) :=
  (X.singularUniversalCoefficientEquiv R M n).toAddEquiv

/-- The integral cohomology of the real projective plane in degree `0` is `ℤ`. -/
theorem nonempty_realProjectivePlaneCohomology_zero :
    Nonempty (realProjectivePlaneCohomology 0 ≃+ ℤ) :=
  ⟨(LinearEquiv.ofBijective _
    ((TopCat.of (RealProjectiveSpace 2)).singularKronecker_bijective_of_projective_homology_lt
      (R := ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) 0 fun j hj =>
        absurd hj j.not_lt_zero)).toAddEquiv.trans
    (homIntEquiv (RealProjectiveSpace.singularHomologyZeroLinearEquiv ℤ))⟩

/-- The integral cohomology of the real projective plane in degree `1` is zero. -/
theorem subsingleton_realProjectivePlaneCohomology_one :
    Subsingleton (realProjectivePlaneCohomology 1) := by
  have h0 : Projective (planeHomology 0) :=
    Projective.of_iso (RealProjectiveSpace.singularHomologyZeroLinearEquiv
      (N := 2) ℤ).toModuleIso.symm (inferInstanceAs (Projective (ModuleCat.of ℤ ℤ)))
  let e : planeHomology 1 ≃ₗ[ℤ] ZMod 2 :=
    RealProjectiveSpace.singularHomologyIntLinearEquivOfOdd odd_one one_lt_two
  refine ((TopCat.of (RealProjectiveSpace 2)).singularKroneckerEquivSuccOfProjectiveHomology
    (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) 0).toEquiv.subsingleton_congr.2 ⟨fun f g => ?_⟩
  have h : ∀ f : planeHomology 1 ⟶ ModuleCat.of ℤ ℤ, f = 0 := fun f => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h2 : x + x = 0 := e.injective (by
      rw [map_add, map_zero]
      exact CharTwo.add_self_eq_zero (e x))
    have h3 : (f.hom x : ℤ) + f.hom x = 0 := by
      rw [← map_add, h2, map_zero]
    exact self_eq_neg.1 (eq_neg_of_add_eq_zero_left h3)
  exact (h f).trans (h g).symm

/-- The integral cohomology of the real projective plane in degree `2` is cyclic of order two. -/
theorem nonempty_realProjectivePlaneCohomology_two :
    Nonempty (realProjectivePlaneCohomology 2 ≃+ ZMod 2) := by
  let e : planeHomology 1 ≃ₗ[ℤ] ZMod 2 :=
    RealProjectiveSpace.singularHomologyIntLinearEquivOfOdd odd_one one_lt_two
  have hz : IsZero (planeHomology 2) :=
    RealProjectiveSpace.isZero_singularHomology_int_of_even even_two two_ne_zero
  have : Unique (planeHomology 2 ⟶ ModuleCat.of ℤ ℤ) := ⟨⟨0⟩, fun _ => hz.eq_of_src _ _⟩
  obtain ⟨φ⟩ := nonempty_ext_zmod_int 2
  exact ⟨((universalCoefficientAddEquiv (TopCat.of (RealProjectiveSpace 2))
    (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) 1).trans AddEquiv.prodUnique).trans
      ((extAddEquivOfIso e.toModuleIso (Iso.refl _) 1).trans φ)⟩

/-- The integral cohomology of the real projective plane vanishes above degree `2`. -/
theorem subsingleton_realProjectivePlaneCohomology {n : ℕ} (hn : 2 < n) :
    Subsingleton (realProjectivePlaneCohomology n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  have hz : ∀ j, 2 ≤ j → IsZero (planeHomology j) := fun j hj => by
    rcases hj.eq_or_lt with rfl | hj
    · exact RealProjectiveSpace.isZero_singularHomology_int_of_even even_two two_ne_zero
    · exact RealProjectiveSpace.isZero_singularHomology_of_lt ℤ hj
  have : Projective (planeHomology (2 + m)) := (hz _ (by lia)).projective
  exact ModuleCat.subsingleton_of_isZero
    ((TopCat.of (RealProjectiveSpace 2)).isZero_singularCohomology_succ_of_projective_homology
      (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) (2 + m) (hz _ (by lia)))

end TopComb
