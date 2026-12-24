module

public import TopComb.Cohomology.CirclePairRestriction.HighDegrees
public import TopComb.Cohomology.CyclicClassifyingSpace

/-!
# The family of the subgroups with vanishing reduced cohomology of the classifying space

Let `G` be a finite cyclic group or the circle, and let `M` be a module over a commutative ring `K`.
The family `𝔉` of T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.4, p. 197, consists
of the closed subgroups `H` of `G` with `H̃^*(BH; M) = 0`. We show that this is the family of the
closed subgroups whose order is invertible on `M`, III.(4.1); the order of the circle counts as `0`.

* `TopComb.PeriodicExtensions.isInvertibleOn_iff_classifyingSpace`: the subgroups of `ℤ/m`;
* `TopComb.CirclePairRestriction.isInvertibleOn_iff_classifyingSpace`: the finite subgroups of the
  circle;
* `TopComb.CirclePairRestriction.isInvertibleOn_top_iff_base`: the circle.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set TauCeti
open TopComb.Volovikov.Periodicity (Cg)

namespace TopComb

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K)

/-- **The family** `𝔉` for `G = ℤ/m` (T. tom Dieck, *Transformation Groups*, III.(4.1), p. 197): the
order of a subgroup `H` is invertible on `M` if and only if `Hⁱ(BH; M) = 0` for `i > 0`. -/
theorem PeriodicExtensions.isInvertibleOn_iff_classifyingSpace (m : ℕ) [NeZero m]
    (S : Subgroup (Cg m)) : IsInvertibleOn m M S ↔ ∀ i, 0 < i → Subsingleton
      ((TopCat.of (classifyingSpace S)).singularCohomology (ModuleCat.of K K) K M i) := by
  have : Fintype S := Fintype.ofFinite S
  refine Iff.trans ?_ (subsingleton_classifyingSpace_singularCohomology_pos_iff K M).symm
  simp only [Nat.cast_smul_eq_nsmul]
  rfl

namespace CirclePairRestriction

/-- **The family** `𝔉` for `G = S¹` (T. tom Dieck, *Transformation Groups*, III.(4.1), p. 197): the
order of a finite subgroup `H` is invertible on `M` if and only if `Hⁱ(BH; M) = 0` for `i > 0`. -/
theorem isInvertibleOn_iff_classifyingSpace (S : Subgroup Circle) [Finite S] :
    IsInvertibleOn M S ↔ ∀ i, 0 < i → Subsingleton
      ((TopCat.of (classifyingSpace S)).singularCohomology (ModuleCat.of K K) K M i) := by
  have : Fintype S := Fintype.ofFinite S
  have : IsCyclic S := isCyclic_of_injective_ringHom (Circle.coeHom.comp S.subtype)
    (Circle.coe_injective.comp Subtype.val_injective)
  refine Iff.trans ?_ (subsingleton_classifyingSpace_singularCohomology_pos_iff K M).symm
  simp only [Nat.cast_smul_eq_nsmul]
  rfl

/-- The cohomology of `BS¹` with coefficients in `M` vanishes in odd degrees, and in the even
degrees it vanishes only for `M = 0`. -/
theorem subsingleton_base_iff (k : ℕ) :
    Subsingleton ((TopCat.of (MilnorJoin.Base Circle)).singularCohomology
        (ModuleCat.of K K) K M (2 * k + 1)) ∧
      (Subsingleton ((TopCat.of (MilnorJoin.Base Circle)).singularCohomology
        (ModuleCat.of K K) K M (2 * k)) ↔ Subsingleton M) := by
  induction k with
  | zero =>
    constructor
    · have : Subsingleton ((TopCat.of PUnit.{1}).singularCohomology (ModuleCat.of K K) K M 1) :=
        ModuleCat.subsingleton_of_isZero
          (isZero_singularCohomology_of_contractibleSpace _ K M _ (by omega))
      exact (bijective_cohomology_circle_low M (n := 1) (by omega)).2.subsingleton
    · refine (Equiv.ofBijective _
        (bijective_cohomology_circle_low M (n := 0) (by omega))).symm.subsingleton_congr.trans ?_
      refine (TauCeti.singularCohomologyPointZeroIso (ModuleCat.of K K) K M
        (TopCat.of PUnit.{1})).toLinearEquiv.toEquiv.subsingleton_congr.trans ?_
      exact (ModuleCat.homEquiv.trans
        (LinearMap.ringLmapEquivSelf K K M).toEquiv).subsingleton_congr
  | succ k ih =>
    have h (p : ℕ) := (Equiv.ofBijective _ (bijective_cup_circleChern M p)).subsingleton_congr
    exact ⟨(h (2 * k + 1)).1 ih.1, (h (2 * k)).symm.trans ih.2⟩

/-- **The family** `𝔉` for `G = S¹`: the group `S¹` belongs to the family, that is
`Hⁱ(BS¹; M) = 0` for `i > 0`, if and only if `M = 0`. -/
theorem isInvertibleOn_top_iff_base :
    (IsInvertibleOn M (⊤ : Subgroup Circle) ↔ Subsingleton M) ∧
      (IsInvertibleOn M (⊤ : Subgroup Circle) ↔ ∀ i, 0 < i → Subsingleton
        ((TopCat.of (MilnorJoin.Base Circle)).singularCohomology (ModuleCat.of K K) K M i)) := by
  have := infinite_circle
  have : Infinite (⊤ : Subgroup Circle) := Infinite.of_injective _
    (Subgroup.topEquiv (G := Circle)).symm.injective
  have h := isInvertibleOn_iff_of_infinite M (⊤ : Subgroup Circle)
  refine ⟨h, h.trans ⟨fun hM i hi ↦ ?_, fun hi ↦ (subsingleton_base_iff M 1).2.1 (hi 2 (by omega))⟩⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  exacts [(subsingleton_base_iff M k).2.2 hM, (subsingleton_base_iff M k).1]

end CirclePairRestriction

end TopComb
