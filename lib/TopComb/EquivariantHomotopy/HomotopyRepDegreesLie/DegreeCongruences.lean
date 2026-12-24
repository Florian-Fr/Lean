module

public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.SelfMaps

/-!
# The congruences between the degrees of a self-map

Let `G` be a compact Lie group and `K` a closed subgroup with finite `WK`. The congruence of the
Burnside ring which belongs to `K` contains the value at `(K)` with the coefficient one. Hence it
expresses this value modulo `|WK|` by the values at the larger classes, with integral coefficients
`a(H, K)` which depend only on `G`. For the degrees of a self-map of a homotopy representation this
is the congruence (10.23) of T. tom Dieck, *Transformation Groups*, Chapter II.

* `TopComb.largerClassCoeff`: the coefficients;
* `TopComb.LieCongruences.modEq_finsum`: the congruences for functions on `φ(G)`;
* `TopComb.HomotopyRep.CellModel.degreeFunction_modEq_finsum`: the congruences for degrees.
-/

@[expose] public section

noncomputable section

open MulAction

namespace TopComb

section Coeff

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

open Classical in
/-- **The numbers `a(H, K)`** of T. tom Dieck, *Transformation Groups*, II (10.23): the number
`-n(K, H)` for `(H) ≠ (K)`, and zero for `(H) = (K)`. Here `n(K, H)` is the number of the elements
`w ∈ WK` such that `K` and `w` generate a subgroup in the class `(H)`. -/
def largerClassCoeff (K : SubgroupSpace G) (c : finiteWeylClasses G) : ℤ :=
  if c.1 = .mk K then 0 else -lieCongruenceCoeff K c.1

variable [CompactSpace G]

/-- `a(H, K) ≠ 0` only if `(H) > (K)`. -/
theorem lt_of_largerClassCoeff_ne_zero {K : SubgroupSpace G} {c : finiteWeylClasses G}
    (h : largerClassCoeff K c ≠ 0) :
    (SubgroupClassSpace.mk K).toOrbitType < c.1.toOrbitType := by
  have h1 : c.1 ≠ .mk K := fun he => h (ite_eq_left he)
  rw [largerClassCoeff, ite_eq_right h1, neg_ne_zero, lieCongruenceCoeff, Nat.cast_ne_zero,
    Nat.card_ne_zero] at h
  obtain ⟨⟨w, hw⟩⟩ := h.1
  rw [← hw] at h1 ⊢
  refine lt_of_le_not_ge (SubgroupClassSpace.mk_le_mk (K.le_weylSpan w))
    (K.mk_lt_mk_weylSpan fun (h2 : w = 1) => h1 (by rw [h2, K.weylSpan_one]))

include hG

/-- `a(H, K) ≠ 0` for only finitely many classes `(H)`. -/
theorem finite_support_largerClassCoeff {K : SubgroupSpace G}
    (hK : Finite (NormalizerQuotient K.toSubgroup)) :
    (Function.support (largerClassCoeff K)).Finite := by
  refine (Set.finite_range (weylSpanClass hG K hK)).subset fun c hc => ?_
  have h1 : c.1 ≠ .mk K := fun he => hc (ite_eq_left he)
  have h2 : lieCongruenceCoeff K c.1 ≠ 0 := fun h0 => hc (by
    rw [largerClassCoeff, h0, neg_zero, ite_self])
  rw [lieCongruenceCoeff, Nat.cast_ne_zero, Nat.card_ne_zero] at h2
  obtain ⟨⟨w, hw⟩⟩ := h2.1
  exact ⟨w, Subtype.ext hw⟩

/-- **The congruences (10.23) for functions on `φ(G)`**: if `z` satisfies the congruences of the
Burnside ring, then `z(K) ≡ ∑ a(H, K) z(H) mod |WK|`, the sum over the classes `(H) > (K)`. -/
theorem LieCongruences.modEq_finsum {z : finiteWeylClasses G → ℤ} (h : LieCongruences z)
    (K : SubgroupSpace G) (hK : Finite (NormalizerQuotient K.toSubgroup)) :
    z ⟨.mk K, hK⟩ ≡ ∑ᶠ c, largerClassCoeff K c * z c
      [ZMOD Nat.card (NormalizerQuotient K.toSubgroup)] := by
  classical
  have h1 (c : finiteWeylClasses G) : lieCongruenceCoeff K c.1 * z c =
      (if c = ⟨.mk K, hK⟩ then z c else 0) - largerClassCoeff K c * z c := by
    by_cases hc : c = ⟨.mk K, hK⟩
    · rw [ite_eq_left hc, hc, lieCongruenceCoeff_self, largerClassCoeff, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hc, largerClassCoeff, ite_eq_right fun he => hc (Subtype.ext he)]
      ring
  have h3 : ∑ᶠ c : finiteWeylClasses G, (if c = ⟨.mk K, hK⟩ then z c else 0) =
      z ⟨.mk K, hK⟩ :=
    (finsum_eq_single _ (⟨.mk K, hK⟩ : finiteWeylClasses G) fun c hc => ite_eq_right hc).trans
      (ite_eq_left rfl)
  have h2 := h K hK
  rw [finsum_congr h1, finsum_sub_distrib
    ((Set.finite_singleton (⟨.mk K, hK⟩ : finiteWeylClasses G)).subset fun c hc => by
      by_contra hne
      exact hc (ite_eq_right hne))
    ((finite_support_largerClassCoeff hG hK).subset
      (Function.support_mul_subset_left _ _))] at h2
  exact (Int.modEq_iff_dvd.mpr (h2.trans (dvd_of_eq (congrArg (· - _) h3)))).symm

end Coeff

namespace HomotopyRep

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {T : Type} [TopologicalSpace T]
  [MulAction G T] [ContinuousConstSMul G T] {d : Subgroup G → ℕ}

/-- **Display II (10.23)** (T. tom Dieck, *Transformation Groups*). Let `T` have a cell model and
let `K` be a closed subgroup with finite `WK`. For all `G`-maps `f : T → T`,
`d(f^K) ≡ ∑ a(H, K) d(f^H) mod |WK|`, the sum over the classes `(H) > (K)` in `φ(G)`. The numbers
`a(H, K)` do not depend on `f`. -/
theorem CellModel.degreeFunction_modEq_finsum (M : CellModel G T d) (oT : RepOrientation T d)
    (f : GMap G T T) (K : SubgroupSpace G) (hK : Finite (NormalizerQuotient K.toSubgroup)) :
    degreeFunction oT oT f K.toSubgroup ≡ ∑ᶠ c, largerClassCoeff K c *
      M.spherical.degreeLocallyConstant hG M.spherical (Coherent.refl oT) f c
        [ZMOD Nat.card (NormalizerQuotient K.toSubgroup)] :=
  (M.lieCongruences_degreeLocallyConstant hG oT f).modEq_finsum hG K hK

end HomotopyRep

end TopComb
