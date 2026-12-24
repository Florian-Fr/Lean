module

public import TopComb.CircleFixedSpheres.PairGysin
public import TopComb.ClassifyingSpaces.CircleActions.PairSpecialization

/-!
# The Betti numbers of the fixed points of a pair of circle spaces

Let the circle `G = S¹` act on `X`, let `A ⊆ X` be an invariant subset and let `K` be a field.
Suppose that the restrictions of the Borel cohomology of `X` and of `A` to the fixed point sets are
isomorphisms after inverting `t ∈ H²(BG; K)`. If `Hⁱ(X, A; K) = 0` for `i > n`, then for `r ≥ n`

`Hʳ_G(X, A; K) ⊕ Hʳ⁺¹_G(X, A; K) ≅ H*(X^G, A^G; K)`

(`TopComb.CirclePairs.bijective_fixedPair`): the group `Hʳ_G(X, A; K)` corresponds to the part of
degrees congruent to `r` mod 2. Let `H*(X, A; K)` be finite dimensional. Then

* `TopComb.CirclePairs.finrank_fixed_le`: `dim H*(X^G, A^G; K) ≤ dim H*(X, A; K)`;
* `TopComb.CirclePairs.finrank_fixed_eq_iff`: equality holds if and only if the restriction
  `H*_G(X, A; K) → H*(X, A; K)` to the fibre is surjective.

Compare T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.16), for `p = 0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti DirectSum MulAction Set Module

namespace TopComb.CirclePairs

open CircleBorel
open CircleRelative (underlying fixed)

variable {K : Type} [Field K] {X : Type} [TopologicalSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] {A : SubMulAction Circle X}
  (hX : IsCircleLocalIso K (fixedSetSubMulAction Circle X))
  (hA : IsCircleLocalIso K (fixedSetSubMulAction Circle A)) {n : ℕ}
  (hn : ∀ i, n < i → Subsingleton (PairCohomology.Group K (underlying A) i))

include hX hA

/-- The kernel of `Θ : H*_G(X, A; K) → H*(X^G, A^G; K)` in terms of the multiplications by `t`. -/
theorem pairSpecialization_eq_zero_iff_shift
    (x : PairCohomology.Total K (CircleRelative.borel A)) : pairSpecialization K A x = 0 ↔
      ∃ z, x = GysinRanks.shift (chernMul K A) z - z := by
  rw [(pairSpecialization_of_localIso hX hA).2 x]
  exact exists_congr fun z ↦ by rw [sub_smul, one_smul, chern_smul_eq_shift]

include hn

/-- **The cohomology of the fixed points from two high degrees.** If `Hⁱ(X, A; K) = 0` for `i > n`
and `r ≥ n`, then restriction to the fixed points and evaluation at `t = 1` map
`Hʳ_G(X, A; K) ⊕ Hʳ⁺¹_G(X, A; K)` isomorphically onto `H*(X^G, A^G; K)`. -/
theorem bijective_fixedPair {r : ℕ} (hr : n ≤ r) : Function.Bijective
    ((pairSpecialization K A ∘ₗ PairCohomology.of r).coprod
      (pairSpecialization K A ∘ₗ PairCohomology.of (r + 1))) :=
  GysinRanks.bijective_specialization (Θ := pairSpecialization K A)
    (pairSpecialization_of_localIso hX hA).1 (pairSpecialization_eq_zero_iff_shift hX hA)
    (fun _ _ y hi ↦ pairSpecialization_parity y hi)
    fun _ h ↦ bijective_chernMul hn (hr.trans h)

variable (hf : ∀ i, FiniteDimensional K (PairCohomology.Group K (underlying A) i))

include hf

/-- The dimension of `H*(X^G, A^G; K)` is the sum of the dimensions of `Hʳ_G(X, A; K)` and
`Hʳ⁺¹_G(X, A; K)` for every `r ≥ n`, if `Hⁱ(X, A; K) = 0` for `i > n`. -/
theorem finrank_fixed_eq {r : ℕ} (hr : n ≤ r) :
    FiniteDimensional K (PairCohomology.Total K (underlying (fixed A))) ∧
      finrank K (PairCohomology.Total K (underlying (fixed A))) =
        finrank K (PairCohomology.Group K (CircleRelative.borel A) r) +
          finrank K (PairCohomology.Group K (CircleRelative.borel A) (r + 1)) := by
  have := fun i ↦ (CircleRelative.dimension_borel_pair A hf i).1
  let e := LinearEquiv.ofBijective _ (bijective_fixedPair hX hA hn hr)
  exact ⟨Module.Finite.equiv e, e.finrank_eq.symm.trans finrank_prod⟩

/-- **The Betti numbers of the fixed points of a pair** (T. tom Dieck, *Transformation Groups*,
III.(4.16)(i), for `p = 0`): `dim H*(X^G, A^G; K) ≤ dim H*(X, A; K)`. -/
theorem finrank_fixed_le : finrank K (PairCohomology.Total K (underlying (fixed A))) ≤
    finrank K (PairCohomology.Total K (underlying A)) := by
  rw [(finrank_fixed_eq hX hA hn hf le_rfl).2]
  exact finrank_borel_add_succ_le hf hn le_rfl

/-- **Equality of the Betti numbers** (T. tom Dieck, *Transformation Groups*, III.(4.16),
(ii) ⇔ (iii), for `p = 0`): `dim H*(X^G, A^G; K) = dim H*(X, A; K)` if and only if the restriction
to the fibre is surjective. -/
theorem finrank_fixed_eq_iff (e : MilnorJoin Circle) :
    finrank K (PairCohomology.Total K (underlying (fixed A))) =
      finrank K (PairCohomology.Total K (underlying A)) ↔
        ∀ j, Function.Surjective (fiberPull K A e j) := by
  constructor
  · intro h
    rw [(finrank_fixed_eq hX hA hn hf le_rfl).2] at h
    exact surjective_fiberPull_of_finrank hf hn le_rfl h e
  · intro h
    rw [(finrank_fixed_eq hX hA hn hf n.le_succ).2]
    have ht := (tfae_surjective_fiberPull hf hn e).out 1 2
    exact ht.1 h _ n.lt_succ_self

end TopComb.CirclePairs
