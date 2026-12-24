module

public import CompactTransformationGroups.ChapterVII.ProductsOfSpheres
public import TopComb.BorelCech.CircleExamples.OddSphereProductFibre
public import TopComb.BorelCech.CircleExamples.SpecialUnitaryConjugation
public import TopComb.BorelCech.CircleExamples.SphereProductConstruction
public import TopComb.BorelCech.CircleExamples.SphereProductEquivalence
public import TopComb.BorelCech.CircleExamples.TangentRotationProducts

/-!
# Chapter VII: examples of circle actions on products of odd-dimensional spheres

Bredon, *Introduction to Compact Transformation Groups*, Section VII.10, pp. 422 and 425, and
Exercises VII.14 and VII.17 (p. 430), for the circle group `G = S¹` (Mathlib's `Circle`).

* `TopComb.BorelCech.CircleGroup R X n` is the group `Ȟⁿ_G(X; R) = Ȟⁿ(X_G; R)`; the restriction to
  the fibre is `toFibre n : Ȟⁿ(X_G; R) → Ȟⁿ(X; R)`, and `pull f hf n` is the map of an equivariant
  map `f`.
* `TrivialSpace F` is the space `F` with the trivial action. In `Ȟ^*(F_G; ℤ)`, which contains
  `H^*(BG; ℤ) ⊗ Ȟ^*(F; ℤ)`, the class `1 ⊗ x` is `TrivialSpace.oneTensor n x`, and `tMul` is the
  product with the generator `t ∈ H²(BG; ℤ)`.
* `TopComb.Cech.IsGenerator x` says that every element of the group is a multiple of `x`.
* `S³` is the group `unitary ℍ[ℝ]` of unit quaternions, and `circleQuaternion : S¹ → S³` is the
  inclusion of the unit complex numbers.
* A space `X` homeomorphic to `Sᵐ` satisfies `TopComb.Cech.IsRoundSphere m X`.
-/

@[expose] public section

noncomputable section

open MulAction TopComb TopComb.Cech TopComb.BorelCech
open scoped Quaternion

namespace CompactTransformationGroups

section Remark

variable {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] {k : ℕ} {n : Fin (k + 2) → ℕ}

/-- **The remark before Theorem VII.10.1** (p. 422). Let the circle act on the paracompact Hausdorff
space `X ∼_ℚ S^{n₁} × ⋯ × S^{n_k}` with odd numbers `n₁ ≤ n₂ ≤ ⋯ ≤ n_k`, `k ≥ 2`, such that
`n₁ + n₂ > n_k`, and let the fixed set be nonempty. Then `X` is totally nonhomologous to zero in
`X_G` over `ℚ`. -/
theorem remark_VII_10_1 (hF : (fixedPoints Circle X).Nonempty) (hn : ∀ i, Odd (n i))
    (hmono : Monotone n) (h : n (Fin.last (k + 1)) < n 0 + n 1) (hX : IsOddSphereProduct ℚ X n) :
    BorelCech.TotallyNonhomologous Circle (∅ : Set X) (Smith.fieldCoeff.{0, 0} ℚ) := by
  refine totallyNonhomologous_of_isOddSphereProduct hF hn hX fun i j l hij => ?_
  refine (hmono (Fin.le_last l)).trans_lt (h.trans_le ?_)
  have key : ∀ a b : Fin (k + 2), a < b → n 0 + n 1 ≤ n a + n b := fun a b hab =>
    Nat.add_le_add (hmono (Fin.zero_le a)) (hmono (by
      rw [Fin.le_def, Fin.val_one]
      have := Fin.lt_def.1 hab
      omega))
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact key i j h'
  · exact (key j i h').trans_eq (Nat.add_comm _ _)

/-- **Theorem VII.10.1 under the condition** `n₁ + n₂ > n_k` (p. 422): if also the orbit space is
finitistic, then `F ∼_ℚ S^{r₁} × ⋯ × S^{r_k}` with odd numbers `rᵢ ≤ nᵢ`. -/
theorem remark_VII_10_1_fixedPoints (hB : Finitistic (orbitRel.Quotient Circle X))
    (hF : (fixedPoints Circle X).Nonempty) (hn : ∀ i, Odd (n i)) (hmono : Monotone n)
    (h : n (Fin.last (k + 1)) < n 0 + n 1) (hX : IsOddSphereProduct ℚ X n) :
    ∃ r : Fin (k + 2) → ℕ, (∀ i, r i ≤ n i ∧ Odd (r i)) ∧
      IsOddSphereProduct ℚ (fixedPoints Circle X) r :=
  theorem_VII_10_1 hB hn hX (remark_VII_10_1 hF hn hmono h hX)

end Remark

section Example

open Metric RotatedProduct

local notation "𝕊" n => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- **The map** `φ : S³ × S⁵ → S⁸` **of degree one** in the example on p. 425: there is a map that
induces an isomorphism of `Ȟ⁸( ; ℤ)`. -/
theorem example_VII_10_exists_map : ∃ φ : C((𝕊 3) × 𝕊 5, 𝕊 8),
    Function.Bijective (groupMap (R := ℤ) φ.continuous 8) :=
  RotatedProduct.exists_bijective

variable (φ : C((𝕊 3) × 𝕊 5, 𝕊 8))

/-- **The space of the example on p. 425** is homeomorphic to `S³ × S⁵ × S⁹`. The circle acts on
`RotatedProduct φ` by `z (b, v) = (b, R_z v)`, where `R_z` is the rotation of the plane of `ℝ¹⁰`
spanned by `(φ(b), 0)` and the last basis vector; so `RotatedProduct φ` is the unit sphere bundle of
`φ^*(τ ⊕ ε)`, in the trivialization of `τ ⊕ ε`, where `τ` is the tangent bundle of `S⁸` with the
trivial action and `ε` the trivial plane bundle with the rotations. -/
theorem example_VII_10_homeomorph : Nonempty (RotatedProduct φ ≃ₜ (𝕊 3) × (𝕊 5) × 𝕊 9) :=
  ⟨RotatedProduct.productHomeomorph φ⟩

/-- **The fixed set of the example on p. 425** is the unit sphere bundle of `φ^*(τ)`: the space of
the pairs `(w, b)` with `w ∈ S⁸` orthogonal to `φ(b)`; and the action is free outside the fixed
set. -/
theorem example_VII_10_fixedPoints :
    Nonempty (fixedPoints Circle (RotatedProduct φ) ≃ₜ
      {p : (𝕊 8) × ((𝕊 3) × 𝕊 5) // inner ℝ p.1.1 (φ p.2).1 = 0}) ∧
    ∀ (x : RotatedProduct φ) (z : Circle), x ∉ fixedPoints Circle (RotatedProduct φ) →
      z • x = x → z = 1 :=
  ⟨⟨RotatedProduct.fixedHomeomorph φ⟩, fun _ _ hx h => RotatedProduct.free_of_notMem hx h⟩

variable {φ} (hφ : Function.Bijective (groupMap (R := ℤ) φ.continuous 8))

include hφ

/-- **The cohomology of the fixed set in the example on p. 425**: `Ȟⁱ(F; ℚ) ≅ ℚ` for
`i = 0, 3, 5, 10, 12, 15`, and `Ȟⁱ(F; ℚ) = 0` otherwise. -/
theorem example_VII_10_cohomology (i : ℕ) :
    Module.rank ℚ (CohomologyGroup ℚ (fixedPoints Circle (RotatedProduct φ)) i) =
      if i ∈ ({0, 3, 5, 10, 12, 15} : Finset ℕ) then 1 else 0 :=
  RotatedProduct.rank_fixedPoints hφ i

/-- **The products in the example on p. 425**: the product of two classes of positive degrees of
`Ȟ^*(F; ℚ)` is zero unless its degree is `15`. -/
theorem example_VII_10_products {i j m : ℕ} (h : i + j = m) (hi : i ≠ 0) (hj : j ≠ 0) (hm : m ≠ 15)
    (a : CohomologyGroup ℚ (fixedPoints Circle (RotatedProduct φ)) i)
    (b : CohomologyGroup ℚ (fixedPoints Circle (RotatedProduct φ)) j) : ringCup h a b = 0 :=
  RotatedProduct.ringCup_fixedPoints_eq_zero hφ h hi hj hm a b

/-- **The products into** `Ȟ¹⁵(F; ℚ)` **in the example on p. 425**: the product of two nonzero
classes of positive degrees with the sum `15` is not zero; by `example_VII_10_cohomology` the
degrees are `3` and `12`, or `5` and `10`. This theorem and `example_VII_10_products` together are
the statement of the book that only the products into `Ȟ¹⁵(F; ℚ)` are nonzero. -/
theorem example_VII_10_products_top {i j : ℕ} (h : i + j = 15) (hi : i ≠ 0) (hj : j ≠ 0)
    {a : CohomologyGroup ℚ (fixedPoints Circle (RotatedProduct φ)) i}
    {b : CohomologyGroup ℚ (fixedPoints Circle (RotatedProduct φ)) j} (ha : a ≠ 0) (hb : b ≠ 0) :
    ringCup h a b ≠ 0 :=
  RotatedProduct.ringCup_fixedPoints_ne_zero hφ h hi hj ha hb

/-- **The condition of Theorem VII.10.1 that** `X` **is totally nonhomologous to zero** cannot be
dropped (p. 425): for the action of the example, `X ∼_ℚ S³ × S⁵ × S⁹` is not totally nonhomologous
to zero in `X_G` over `ℚ`, and `F` is not a rational cohomology product of odd-dimensional spheres,
for any number of factors. -/
theorem example_VII_10 : IsOddSphereProduct ℚ (RotatedProduct φ) ![3, 5, 9] ∧
    ¬BorelCech.TotallyNonhomologous Circle (∅ : Set (RotatedProduct φ))
      (Smith.fieldCoeff.{0, 0} ℚ) ∧
    ∀ (k : ℕ) (r : Fin k → ℕ),
      ¬IsOddSphereProduct ℚ (fixedPoints Circle (RotatedProduct φ)) r :=
  ⟨RotatedProduct.isOddSphereProduct φ, RotatedProduct.not_totallyNonhomologous hφ,
    fun _ r => RotatedProduct.not_isOddSphereProduct_fixedPoints hφ r⟩

end Example

section SpecialUnitary

open Matrix

attribute [local instance] circleConjAction continuousSMul_circleConj

/-- **Exercise VII.14, the action** (p. 430). The circle `S¹ = U(1) ⊂ U(3)` acts on `X = SU(3)` by
conjugation with `diag(z, 1, 1)`. The action is semifree, and its fixed set is homeomorphic to
`S¹ × S³`. -/
theorem exercise_VII_14_fixedPoints :
    (∀ (z : Circle) (A : specialUnitaryGroup (Fin 3) ℂ), (z • A).1 =
      diagonal ![(z : ℂ), 1, 1] * A.1 * diagonal (star ![(z : ℂ), 1, 1])) ∧
    (∀ (z : Circle) (A : specialUnitaryGroup (Fin 3) ℂ),
      A ∉ fixedPoints Circle (specialUnitaryGroup (Fin 3) ℂ) → z • A = A → z = 1) ∧
    Nonempty (Circle × unitary ℍ[ℝ] ≃ₜ fixedPoints Circle (specialUnitaryGroup (Fin 3) ℂ)) :=
  ⟨fun _ _ => rfl, circleConj_free, ⟨conjFixedHomeomorph⟩⟩

/-- **Exercise VII.14, the class** `α` (p. 430). The restriction
`Ȟ³(X_G; ℤ) → Ȟ³(X; ℤ) ≅ ℤ` is bijective. Let `α ∈ Ȟ³(X_G; ℤ)` restrict to a generator of
`Ȟ³(X; ℤ)`, and let `j : S¹ × S³ → X` be the equivariant embedding `conjFixedMap` onto the fixed set
`F`. There are generators `u ∈ Ȟ¹(F; ℤ)` and `v ∈ Ȟ³(F; ℤ)` such that
`j^*(α) = 1 ⊗ v + t ⊗ u`. -/
theorem exercise_VII_14 :
    Function.Bijective (toFibre (R := ℤ) (X := specialUnitaryGroup (Fin 3) ℂ) 3) ∧
    Nonempty (CohomologyGroup ℤ (specialUnitaryGroup (Fin 3) ℂ) 3 ≃ₗ[ℤ] ℤ) ∧
    Function.Injective conjFixedMap ∧
    Set.range conjFixedMap = fixedPoints Circle (specialUnitaryGroup (Fin 3) ℂ) ∧
    ∀ α : CircleGroup ℤ (specialUnitaryGroup (Fin 3) ℂ) 3, IsGenerator (toFibre 3 α) →
      ∃ (u : CohomologyGroup ℤ (Circle × unitary ℍ[ℝ]) 1)
        (v : CohomologyGroup ℤ (Circle × unitary ℍ[ℝ]) 3), IsGenerator u ∧ IsGenerator v ∧
          pull conjFixedMap conjFixedMap_smul 3 α =
            TrivialSpace.oneTensor 3 v + tMul rfl (TrivialSpace.oneTensor 1 u) :=
  ⟨bijective_toFibre_specialUnitary, cohomology_specialUnitary_three.2.2, injective_conjFixedMap,
    range_conjFixedMap, fun α hα => exists_generators_specialUnitary α
      (IsGenerator.of_map (f := (toFibre 3).toAddMonoidHom)
        bijective_toFibre_specialUnitary.1 hα)⟩

end SpecialUnitary

section Twisted

open TwistedProduct

/-- **Exercise VII.17, the action on** `S³ × S³` (p. 430): `z (p, q) = (p, p z p⁻¹ q z⁻¹)` defines
an action of the circle on `S³ × S³` with the kernel `{1, -1} = ℤ₂`; the embedding
`(l, p) ↦ (p, p l)` of `S¹ × S³` has the fixed set as its image, so `F ≈ S¹ × S³`. -/
theorem exercise_VII_17_action :
    (∀ (z : Circle) (p q : unitary ℍ[ℝ]), z • BorelCech.TwistedProduct.mk p q =
      BorelCech.TwistedProduct.mk p (p * circleQuaternion z * p⁻¹ * q * (circleQuaternion z)⁻¹)) ∧
    (∀ z : Circle, (∀ x : TwistedProduct, z • x = x) ↔ z = 1 ∨ z = -1) ∧
    (∀ (l : Circle) (p : unitary ℍ[ℝ]),
      fixedMap (l, p) = BorelCech.TwistedProduct.mk p (p * circleQuaternion l)) ∧
    Set.range fixedMap = fixedPoints Circle TwistedProduct ∧
    Nonempty (Circle × unitary ℍ[ℝ] ≃ₜ fixedPoints Circle TwistedProduct) :=
  ⟨smul_mk, forall_smul_eq_iff, fixedMap_apply, range_fixedMap, ⟨fixedHomeomorph⟩⟩

/-- **Exercise VII.17, the extension** (p. 430): there is an action of the circle on a space `X`
with a homeomorphism `X ≅ S⁵ × S³` and an equivariant embedding `S³ × S³ → X` over the second
factor `S³` such that the action is free outside `S³ × S³`; the fixed set is that of `S³ × S³`.

The structure `TwistedProduct.Extension X Z` consists of a homeomorphism `X ≅ Z × S³`, where `Z` is
homeomorphic to `S⁵`, and of such an embedding `incl`; `fixedIncl` is the restriction of `incl` to
`S¹ × S³`. -/
theorem exercise_VII_17_extension :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MulAction Circle X), T2Space X ∧ CompactSpace X ∧
      ContinuousSMul Circle X ∧ ∃ (Z : Type) (_ : TopologicalSpace Z) (E : Extension X Z),
        IsRoundSphere 5 Z ∧ Function.Injective E.incl ∧
        (∀ (z : Circle) y, E.incl (z • y) = z • E.incl y) ∧
        (∀ (z : Circle) (x : X), x ∉ Set.range E.incl → z • x = x → z = 1) ∧
        Set.range E.fixedIncl = fixedPoints Circle X :=
  have E := ExtendedProduct.extension
  ⟨ExtendedProduct, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    FiveSphere, inferInstance, E, E.isRoundSphere, E.injective_incl, E.incl_smul, E.free,
    E.range_fixedIncl⟩

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [MulAction Circle X]
  [ContinuousSMul Circle X]

/-- **Exercise VII.17, the classes** `α` **and** `β` (p. 430). Let the circle act on `X ≅ S⁵ × S³`
such that the action extends the action on `S³ × S³` and is free outside `S³ × S³`. Let
`j : S¹ × S³ → X` be the embedding of the fixed set. The restriction `Ȟ³(X_G; ℤ) → Ȟ³(X; ℤ)` is
bijective. If `α ∈ Ȟ³(X_G; ℤ)` restricts to a generator of `Ȟ³(X; ℤ)`, there are generators
`u ∈ Ȟ¹(F; ℤ)` and `v ∈ Ȟ³(F; ℤ)` with

`j^*(α) = 1 ⊗ v + 2 t ⊗ u`

and the following properties. Every `β ∈ Ȟ⁵(X_G; ℤ)` that restricts to a generator of `Ȟ⁵(X; ℤ)`
satisfies `j^*(β) = ± (m t ⊗ v + 2 (m - 1) t² ⊗ u)` for an integer `m`; every integer `m` occurs for
a suitable `β`; in particular `β` can be chosen such that `j^*(β) = t ⊗ v`. -/
theorem exercise_VII_17 [T2Space X] [CompactSpace X] (E : Extension X Z) :
    Function.Bijective (toFibre (R := ℤ) (X := X) 3) ∧
    ∀ α : CircleGroup ℤ X 3, IsGenerator (toFibre 3 α) →
      ∃ (u : CohomologyGroup ℤ (Circle × unitary ℍ[ℝ]) 1)
        (v : CohomologyGroup ℤ (Circle × unitary ℍ[ℝ]) 3), IsGenerator u ∧ IsGenerator v ∧
          pull E.fixedIncl E.fixedIncl_smul 3 α =
            TrivialSpace.oneTensor 3 v + (2 : ℤ) • tMul rfl (TrivialSpace.oneTensor 1 u) ∧
          (∀ β : CircleGroup ℤ X 5, IsGenerator (toFibre 5 β) → ∃ m : ℤ,
            pull E.fixedIncl E.fixedIncl_smul 5 β =
              m • tMul (i := 3) rfl (TrivialSpace.oneTensor 3 v) +
                (2 * (m - 1)) • tMul (i := 3) rfl (tMul (i := 1) rfl (TrivialSpace.oneTensor 1 u)) ∨
            pull E.fixedIncl E.fixedIncl_smul 5 β =
              -(m • tMul (i := 3) rfl (TrivialSpace.oneTensor 3 v) + (2 * (m - 1)) •
                tMul (i := 3) rfl (tMul (i := 1) rfl (TrivialSpace.oneTensor 1 u)))) ∧
          (∀ m : ℤ, ∃ β : CircleGroup ℤ X 5, IsGenerator (toFibre 5 β) ∧
            pull E.fixedIncl E.fixedIncl_smul 5 β =
              m • tMul (i := 3) rfl (TrivialSpace.oneTensor 3 v) + (2 * (m - 1)) •
                tMul (i := 3) rfl (tMul (i := 1) rfl (TrivialSpace.oneTensor 1 u))) ∧
          ∃ β : CircleGroup ℤ X 5, IsGenerator (toFibre 5 β) ∧
            pull E.fixedIncl E.fixedIncl_smul 5 β =
              tMul (i := 3) rfl (TrivialSpace.oneTensor 3 v) := by
  refine ⟨E.bijective_toFibre, fun α hα => ?_⟩
  obtain ⟨u, v, hu, hv, h₁, h₂, h₃⟩ := E.exists_generators
    (IsGenerator.of_map (f := (toFibre 3).toAddMonoidHom) E.bijective_toFibre.1 hα)
  refine ⟨u, v, hu, hv, h₁, h₂, h₃, ?_⟩
  obtain ⟨β, hβ, h⟩ := h₃ 1
  refine ⟨β, hβ, h.trans ?_⟩
  rw [one_zsmul, sub_self, mul_zero, zero_zsmul, add_zero]

/-- **Exercise VII.17, the comparison with product actions on** `S⁵ × S³` (p. 430): the actions
of `exercise_VII_17` are not equivalent to a product action, for any two actions of the circle on
spaces homeomorphic to `S⁵` and `S³`. -/
theorem exercise_VII_17_not_product (E : Extension X Z) {X₁ X₂ : Type} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [MulAction Circle X₁] [MulAction Circle X₂] [ContinuousSMul Circle X₁]
    [ContinuousSMul Circle X₂] (h₁ : IsRoundSphere 5 X₁) (h₂ : IsRoundSphere 3 X₂) :
    ¬∃ f : X ≃ₜ X₁ × X₂, ∀ (z : Circle) x, f (z • x) = z • f x :=
  E.not_exists_equiv_prod h₁ h₂

/-- **Exercise VII.17, the action on** `S³ × S³` **as a product action**: the homeomorphism
`(p, q) ↦ (p, p⁻¹ q)` is an equivalence of the action on `S³ × S³` with the product of the trivial
action and of the action `z r = z r z⁻¹` on `S³`. -/
theorem exercise_VII_17_product_threeSphere :
    ∃ f : TwistedProduct ≃ₜ TrivialSpace (unitary ℍ[ℝ]) × WeightSphere 2,
      (∀ p q, f (BorelCech.TwistedProduct.mk p q) = (p, WeightSphere.mk 2 (p⁻¹ * q))) ∧
      (∀ (z : Circle) x, f (z • x) = z • f x) ∧
      ∀ (z : Circle) (r : unitary ℍ[ℝ]), z • WeightSphere.mk 2 r =
        WeightSphere.mk 2 (circleQuaternion z * r * (circleQuaternion z)⁻¹) :=
  ⟨TwistedProduct.homeomorph, fun _ _ => rfl, TwistedProduct.homeomorph_smul,
    WeightSphere.smul_two⟩

end Twisted

end CompactTransformationGroups
