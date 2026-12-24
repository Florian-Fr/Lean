module

public import TopComb.Cohomology.PeriodicExtensions.HighDegreeRestriction
public import TopComb.Cohomology.CirclePairRestriction.HighDegrees

/-!
# Surjectivity of the restriction in high degrees and torsion

Let `G = ℤ/m`, let `(X, A)` be a pair of `G`-spaces with `Hⁱ(X, A; M) = 0` for `i > n` and let
`F ⊆ X` be the set of the points whose isotropy group has an order that is not invertible on `M`.
Under the hypotheses of the localization theorem the restriction
`Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is injective for `r > n`. We show that it is surjective for all
`r ≥ k`, where `k > n`, if and only if the product with the class `t ∈ H²(BG)` is injective on
`Hʳ_G(F, F ∩ A; M)` for all `r ≥ k`. Hence it is not surjective in a degree `r > n` in which
`Hʳ_G(F, F ∩ A; M)` has a nonzero element `x` with `p x = 0` for an integer `p` prime to `m`,
because `m t = 0`. For `G = S¹` the same criterion holds with `r > n - 1`.
See T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.9), p. 199.

* `TopComb.PeriodicExtensions.injective_cyclicMul_of_surjective`,
  `TopComb.PeriodicExtensions.cyclic_surjective_iff`: the criterion for `G = ℤ/m`;
* `TopComb.PeriodicExtensions.nsmul_cyclicMul_eq_zero`: `m t = 0`;
* `TopComb.PeriodicExtensions.cyclic_not_surjective_of_torsion`: torsion prime to `m`;
* `TopComb.CirclePairRestriction.circle_surjective_iff`: the criterion for `G = S¹`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti
open TopComb.PairLocalization (H R pull rel)
open TopComb.RelativeDouble (pair)
open TopComb.Volovikov.Periodicity (Cg)

namespace TopComb

namespace PeriodicExtensions

variable (m : ℕ) [NeZero m] {X : Type} [TopologicalSpace X] [MulAction (Cg m) X]
  [ContinuousConstSMul (Cg m) X] {K : Type} [CommRing K] (M : ModuleCat.{0} K)

omit [ContinuousConstSMul (Cg m) X] in
/-- The restriction to `F` commutes with the products with the classes `t`. -/
theorem pairRestrict_cyclicMul (F A : SubMulAction (Cg m) X) (k : ℕ)
    (x : R M (pair (borelPart A)) k) :
    pairRestrict M F A (k + 2) (cyclicMul m M A k x) =
      cyclicMul m M (restrictPart F A) k (pairRestrict M F A k x) := by
  have h := rel_relCup M (borelInclusion F) (mapsTo_borelInclusion F A) (cyclicClass m K X) k
    (k + 2) (add_comm 2 k) x
  rw [cohomologyMap_borelInclusion] at h
  exact h

/-- The product with `t` is annihilated by the order of the group. -/
theorem nsmul_cyclicMul_eq_zero (A : SubMulAction (Cg m) X) (k : ℕ)
    (x : R M (pair (borelPart A)) k) : m • cyclicMul m M A k x = 0 := by
  let f : EquivariantMap (Cg m) X (Cg m ⧸ (⊤ : Subgroup (Cg m))) :=
    { toFun := fun _ ↦ QuotientGroup.mk 1
      continuous_toFun := continuous_const
      map_smul' := fun g _ ↦ QuotientGroup.eq.2 (Subgroup.mem_top _) }
  have h := nsmul_cyclicClass_eq_zero m K f
  have hc : Nat.card (⊤ : Subgroup (Cg m)) = m := by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  rw [hc] at h
  let L : CohomologyGroup K (TopCat.of (BorelQuotient (Cg m) X)) 2 →ₗ[K]
      R M (pair (borelPart A)) k →ₗ[K] R M (pair (borelPart A)) (k + 2) :=
    (pair (borelPart A)).singularCup K
      (MonoidalCategory.leftUnitor (ModuleCat.of K K)).inv
      (MonoidalCategory.leftUnitor M).hom 2 k (k + 2) (add_comm 2 k)
  have h1 : L (m • cyclicClass m K X) x = m • L (cyclicClass m K X) x := by
    rw [map_nsmul, LinearMap.smul_apply]
  refine h1.symm.trans ?_
  rw [h, map_zero, LinearMap.zero_apply]

variable {F : SubMulAction (Cg m) X} (A : SubMulAction (Cg m) X) {n : ℕ}

section Criterion

variable (hX : ∀ i, n < i → Subsingleton (R M (pair (A : Set X)) i))

include hX

/-- If the restriction to `F` is surjective in a degree `r > n` and injective in the degree `r + 2`,
then the product with `t` is injective on `Hʳ_G(F, F ∩ A; M)`. -/
theorem injective_cyclicMul_of_surjective {r : ℕ} (hr : n < r)
    (hs : Function.Surjective (pairRestrict M F A r))
    (hi : Function.Injective (pairRestrict M F A (r + 2))) :
    Function.Injective (cyclicMul m M (restrictPart F A) r) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := hs x
  rw [← pairRestrict_cyclicMul] at hx
  have h := ((cyclic_high_degree m M A hX r).1 hr).1
  rw [(injective_iff_map_eq_zero _).1 h y ((injective_iff_map_eq_zero _).1 hi _ hx), map_zero]

end Criterion

variable (hK : ∀ H : Subgroup (Cg m), IsInvertibleOn m M H → IsUnit (Nat.card H : K))
  (hX : ∀ i, n < i → Subsingleton (R M (pair (A : Set X)) i)) (hF : IsClosed (F : Set X))
  (htaut : IsBorelTautSubset M F) (htaut' : IsBorelTautSubset M (restrictPart A F))
  (hfin : IsFiniteInvertibleType m M (subMulActionCompl F))

include hK hX hF htaut htaut' hfin

/-- **The restriction in high degrees and the class `t`**, `G = ℤ/m`: the restriction
`Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is surjective for all `r ≥ k`, where `k > n`, if and only if the
product with `t` is injective on `Hʳ_G(F, F ∩ A; M)` for all `r ≥ k`. -/
theorem cyclic_surjective_iff {k : ℕ} (hk : n < k) :
    (∀ r, k ≤ r → Function.Surjective (pairRestrict M F A r)) ↔
      ∀ r, k ≤ r → Function.Injective (cyclicMul m M (restrictPart F A) r) :=
  ⟨fun h r hr ↦ injective_cyclicMul_of_surjective m M A hX (hk.trans_le hr) (h r hr)
      ((cyclic_restriction m hK A hX hF htaut htaut' hfin (r + 2)).1 (by omega)),
    fun h r hr ↦ (cyclic_restriction m hK A hX hF htaut htaut' hfin r).2 (by omega)
      fun j hj ↦ h j (hr.trans hj)⟩

/-- **Torsion prime to the order of the group**, `G = ℤ/m`: if `Hʳ_G(F, F ∩ A; M)`, `r > n`, has an
element `x ≠ 0` with `p x = 0` for an integer `p` prime to `m`, then the restriction
`Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is not surjective. -/
theorem cyclic_not_surjective_of_torsion {p r : ℕ} (hr : n < r) (hp : p.Coprime m)
    {x : R M (pair (borelPart (restrictPart F A))) r} (hx : x ≠ 0) (hpx : p • x = 0) :
    ¬ Function.Surjective (pairRestrict M F A r) := fun hs ↦ by
  have h := injective_cyclicMul_of_surjective m M A hX hr hs
    ((cyclic_restriction m hK A hX hF htaut htaut' hfin (r + 2)).1 (by omega))
  refine hx ((injective_iff_map_eq_zero _).1 h x ?_)
  have h1 : p • cyclicMul m M (restrictPart F A) r x = 0 := by rw [← map_nsmul, hpx, map_zero]
  have h2 := nsmul_cyclicMul_eq_zero m M (restrictPart F A) r x
  have h3 := addOrderOf_dvd_of_nsmul_eq_zero h1
  have h4 := addOrderOf_dvd_of_nsmul_eq_zero h2
  exact AddMonoid.addOrderOf_eq_one_iff.1 (Nat.dvd_one.1 (hp ▸ Nat.dvd_gcd h3 h4))

end PeriodicExtensions

namespace CirclePairRestriction

open PeriodicExtensions CirclePeriodicity

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  {K : Type} [CommRing K] {M : ModuleCat.{0} K} {F : SubMulAction Circle X}
  (A : SubMulAction Circle X) {n : ℕ}

/-- **The restriction in high degrees and the class `t`**, `G = S¹`: the restriction
`Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is surjective for all `r ≥ k`, where `k > n - 1`, if and only if
the product with `t` is injective on `Hʳ_G(F, F ∩ A; M)` for all `r ≥ k`. -/
theorem circle_surjective_iff
    (hX : ∀ i, n < i → Subsingleton (R M (pair (A : Set X)) i))
    (hK : ∀ S : Subgroup Circle, IsInvertibleOn M S → IsUnit (Nat.card S : K))
    (hF : IsClosed (F : Set X)) (htaut : IsBorelTautSubset M F)
    (htaut' : IsBorelTautSubset M (restrictPart A F))
    (hfin : IsFiniteInvertibleType M (subMulActionCompl F)) {k : ℕ} (hk : n < k + 1) :
    (∀ r, k ≤ r → Function.Surjective (pairRestrict M F A r)) ↔
      ∀ r, k ≤ r → Function.Injective (mulT M (restrictPart F A) r) := by
  have h (r : ℕ) := circle_restriction A hX hK hF htaut htaut' hfin r
  refine ⟨fun hs r hr ↦ (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_,
    fun ht r hr ↦ (h r).2 (by omega) fun j hj ↦ ht j (hr.trans hj)⟩
  obtain ⟨y, rfl⟩ := hs r hr x
  have h1 := rel_relCup M (borelInclusion F) (mapsTo_borelInclusion F A)
    (CircleBorel.baseChern K X) r (r + 2) (add_comm 2 r) y
  rw [cohomologyMap_borelInclusion_baseChern] at h1
  have h2 := (injective_iff_map_eq_zero _).1 ((h (r + 2)).1 (by omega)) _ (h1.trans hx)
  exact (congrArg (pairRestrict M F A r)
    ((injective_iff_map_eq_zero _).1 ((high_degree M A hX r).1 (by omega)).1 y h2)).trans
      (map_zero (pairRestrict M F A r))

end CirclePairRestriction

end TopComb
