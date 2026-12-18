module

public import MetricReconstruction.RotationQuotientCodimensionThree
public import MetricReconstruction.RotationQuotientThreePrimary
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

public section

/-!
# Cyclic torsion in codimension three

The degree-two integral bound gives a one-generator bound in codimension three
by the mod-three coefficient sequence and the codimension-three Bockstein comparison.
-/

noncomputable section

open AlgebraicTopology CategoryTheory TauCeti

namespace MetricReconstruction

open RegularFrame

private abbrev integralHomology (n j : ℕ) :=
  ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology j

/-- Integral homology in codimension three of the simplex rotation quotient. -/
abbrev rotationQuotientCodimensionThreeHomology (n : ℕ) :=
  ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
    ((n + 1).choose 2 - 3)

private theorem exists_surjective_zmodThree_to_secondModThreeHomology
    (n : ℕ) (hn : n = 4 ∨ n = 5) :
    let X := TopCat.of (SimplexRotationQuotient n)
    let H := ((singularChains (ZMod 3)).obj X).homology 2
    ∃ f : ZMod 3 →ₗ[ℤ] H, Function.Surjective f := by
  let X := TopCat.of (SimplexRotationQuotient n)
  let H := ((singularChains (ZMod 3)).obj X).homology 2
  let S := modCoefficients 3
  let hS := modCoefficients_shortExact 3 (by decide)
  let f := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map S.g).app X
  let e := singularHomologyRestrictModPrimeIso X 3 2
  have hf : Epi f := (X.singularHomology_exact_coefficient₃ hS 2 1 rfl).epi_f
    ((isZero_rotationQuotientFirstHomology n (by omega)).eq_of_tgt _ _)
  let eInt : _ ≃ₗ[ℤ] H := e.toLinearEquiv.symm.toAddEquiv.toIntLinearEquiv
  let f' : integralHomology n 2 →ₗ[ℤ] H := eInt.toLinearMap.comp f.hom
  have hsurj : Function.Surjective f' :=
    eInt.surjective.comp ((ModuleCat.epi_iff_surjective _).mp hf)
  rcases rotationQuotientSecondHomology_isZero_or_cyclicThree n hn with hz | he
  · let := ModuleCat.subsingleton_of_isZero hz
    let : Subsingleton H := hsurj.subsingleton
    exact ⟨0, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
  · obtain ⟨e'⟩ := he
    exact ⟨f'.comp e'.symm.toLinearMap, hsurj.comp e'.symm.surjective⟩

/-- The part of integral codimension-three homology killed by three embeds into the cyclic
group of order three for the four- and five-sphere rotation quotients. -/
theorem rotationQuotientCodimensionThreeThreeTorsion_embeds_zmodThree
    (n : ℕ) (hn : n = 4 ∨ n = 5) :
    ∃ f : LinearMap.ker ((3 : ℕ) •
      (LinearMap.id : rotationQuotientCodimensionThreeHomology n →ₗ[ℤ] rotationQuotientCodimensionThreeHomology n)) →ₗ[ℤ] ZMod 3,
      Function.Injective f := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let E := rotationQuotientCodimensionThreePrimeTorsionLinearEquivDual n (by omega) 3 (by decide)
  obtain ⟨q, hq⟩ := exists_surjective_zmodThree_to_secondModThreeHomology n hn
  let ev := (Module.Dual.eval (ZMod 3) _ (q 1)).restrictScalars ℤ
  refine ⟨ev.comp E.toLinearMap, ?_⟩
  intro x y hxy
  apply E.injective
  apply LinearMap.ext
  intro z
  obtain ⟨a, rfl⟩ := hq z
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective a
  have hb : (b : ZMod 3) = b • (1 : ZMod 3) := by simp [zsmul_eq_mul]
  rw [hb, map_zsmul q, map_zsmul (E x), map_zsmul (E y)]
  exact congrArg (b • ·) hxy

/-- In codimension three, the entire torsion subgroup of the integral homology is cyclic of
order dividing nine for the four- and five-sphere simplex rotation quotients. -/
theorem rotationQuotientCodimensionThree_torsion_has_generator
    (n : ℕ) (hn : n = 4 ∨ n = 5) :
    ∃ t : rotationQuotientCodimensionThreeHomology n, (9 : ℕ) • t = 0 ∧
      ∀ y : rotationQuotientCodimensionThreeHomology n, IsOfFinAddOrder y → ∃ b : ℤ, b • t = y := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let A := rotationQuotientCodimensionThreeHomology n
  let K := LinearMap.ker ((3 : ℕ) • (LinearMap.id : A →ₗ[ℤ] A))
  obtain ⟨f, hf⟩ := rotationQuotientCodimensionThreeThreeTorsion_embeds_zmodThree n hn
  have hgen (w : K) (hw : w ≠ 0) (z : K) : ∃ b : ℤ, b • w = z := by
    have hfw : f w ≠ 0 := fun he => hw (hf (he.trans f.map_zero.symm))
    obtain ⟨b, hb⟩ := ZMod.intCast_surjective (f z / f w)
    refine ⟨b, hf ?_⟩
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul (R := ZMod 3), smul_eq_mul, hb, div_mul_cancel₀ _ hfw]
  have h9 (y : A) (hy : IsOfFinAddOrder y) : (9 : ℕ) • y = 0 := by
    rcases hn with rfl | rfl
    · exact nsmul9_eq_zero_of_isOfFinAddOrder_rotationQuotientFourHomology_seven y hy
    · exact nsmul9_eq_zero_of_isOfFinAddOrder_rotationQuotientFiveHomology_twelve y hy
  by_cases he : ∃ t : A, IsOfFinAddOrder t ∧ (3 : ℕ) • t ≠ 0
  · obtain ⟨t, ht, ht'⟩ := he
    refine ⟨t, h9 t ht, fun y hy => ?_⟩
    have mk3 (z : A) (hz : IsOfFinAddOrder z) : (3 : ℕ) • z ∈ K := by
      change 3 • (3 • z) = 0
      rw [← mul_nsmul]
      exact h9 z hz
    let w : K := ⟨3 • t, mk3 t ht⟩
    let z : K := ⟨3 • y, mk3 y hy⟩
    have hw : w ≠ 0 := fun h => ht' (congrArg Subtype.val h)
    obtain ⟨b, hb⟩ := hgen w hw z
    have hb' : b • ((3 : ℕ) • t) = (3 : ℕ) • y := congrArg Subtype.val hb
    have hmem : y - b • t ∈ K := by
      change (3 : ℕ) • (y - b • t) = 0
      rw [nsmul_sub, smul_comm, hb', sub_self]
    obtain ⟨a, ha⟩ := hgen w hw ⟨y - b • t, hmem⟩
    have ha' : a • ((3 : ℕ) • t) = y - b • t := congrArg Subtype.val ha
    refine ⟨a * 3 + b, ?_⟩
    rw [add_zsmul, mul_zsmul]
    have hcast : (3 : ℤ) • t = (3 : ℕ) • t := natCast_zsmul t 3
    rw [hcast, ha', sub_add_cancel]
  · have h3 (y : A) (hy : IsOfFinAddOrder y) : y ∈ K := by
      change (3 : ℕ) • y = 0
      exact not_not.mp (fun h => he ⟨y, hy, h⟩)
    rcases subsingleton_or_nontrivial K with h | h
    · refine ⟨0, nsmul_zero _, fun y hy => ⟨0, ?_⟩⟩
      have hy' : (⟨y, h3 y hy⟩ : K) = 0 := Subsingleton.elim _ _
      exact (zero_zsmul _).trans (congrArg Subtype.val hy').symm
    · obtain ⟨w, hw⟩ := exists_ne (0 : K)
      have h3w : (3 : ℕ) • (w : A) = 0 := w.property
      refine ⟨w, ?_, fun y hy => ?_⟩
      · change (3 * 3 : ℕ) • (w : A) = 0
        rw [mul_nsmul, h3w, nsmul_zero]
      · obtain ⟨b, hb⟩ := hgen w hw ⟨y, h3 y hy⟩
        exact ⟨b, congrArg Subtype.val hb⟩

/-- The nine-torsion subgroup is isomorphic to a cyclic group of order dividing nine. -/
theorem rotationQuotientCodimensionThreeNineTorsion_equiv_zmod
    (n : ℕ) (hn : n = 4 ∨ n = 5) :
    ∃ d : ℕ, d ∣ 9 ∧ Nonempty
      (AddSubgroup.torsionBy (rotationQuotientCodimensionThreeHomology n) 9 ≃+ ZMod d) := by
  let T := AddSubgroup.torsionBy (rotationQuotientCodimensionThreeHomology n) 9
  obtain ⟨t, ht, hgen⟩ := rotationQuotientCodimensionThree_torsion_has_generator n hn
  let u : T := ⟨t, AddSubgroup.torsionBy.nsmul_iff.mpr ht⟩
  have hu (x : T) : x ∈ AddSubgroup.zmultiples u := by
    have hx : IsOfFinAddOrder x.val := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨9, by decide, AddSubgroup.torsionBy.nsmul_iff.mp x.property⟩
    obtain ⟨b, hb⟩ := hgen x hx
    exact ⟨b, Subtype.ext hb⟩
  have hc : Nat.card T = addOrderOf u :=
    (Nat.card_congr (Equiv.subtypeUnivEquiv hu)).symm.trans (Nat.card_zmultiples u)
  exact ⟨addOrderOf u, addOrderOf_dvd_iff_nsmul_eq_zero.mpr (AddSubgroup.torsionBy.nsmul u),
    ⟨(zmodAddEquivOfGenerator hu hc).symm⟩⟩

end MetricReconstruction
