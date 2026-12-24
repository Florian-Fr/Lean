module

public import TopComb.BorelCech.CircleProjectivePoints

/-!
# Values of equivariant classes at the fixed points of a circle action

Let the circle act on `X`.

* `BorelCech.exists_equivariant_lift`: if `Ȟⁱ(X; R) = 0` for all odd `i`, every class of
  `Ȟⁿ(X; R)` is the restriction of an equivariant class. This is the form of the collapse of the
  spectral sequence used on p. 395 of Bredon, *Introduction to Compact Transformation Groups*.
* `BorelCech.valueAt x`: **the value at a fixed point** `x`, a homomorphism of algebras
  `Ȟ_{S¹}^*(X; R) → R[t]`. For a class `α` of degree `2k` the value is `c tᵏ`
  (`BorelCech.valueAt_of`), and `c = BorelCech.coeffAt x α ∈ R`. If `X ∼_ℤ Pʰ(2k)` and `α` restricts
  to a generator, the numbers `c` are the integers `cᵢ` of Bredon, p. 395.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages DirectSum

universe v

namespace TopComb.BorelCech

section Lifts

variable {R : Type v} [CommRing R] {X : Type} [TopologicalSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] [T2Space X] [ParacompactSpace X]

/-- If the odd cohomology of `X` is zero, the odd equivariant cohomology is zero. -/
theorem of_eq_zero_of_odd (hX : ∀ i, Odd i → Subsingleton (Cech.CohomologyGroup R X i)) {n : ℕ}
    (hn : Odd n) (x : Cech.CohomologyGroup R (AssocSpace Circle (MilnorJoin Circle) X) n) :
    of (Cech.CohomologyGroup R _) n x = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have := hX n hn
    rcases exists_circleElement_mul x ((Cech.cohomologyRingMap_of _ n x).trans
      ((congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _))) with h | ⟨i, rfl, y, hy⟩
    · exact h
    · rw [← hy, ih i (by omega) (by rw [Nat.odd_iff] at hn ⊢; omega) y, mul_zero]

/-- **Lifts to equivariant classes**: if `Ȟⁱ(X; R) = 0` for all odd `i`, every class of `Ȟⁿ(X; R)`
is the restriction of a class of `Ȟⁿ_{S¹}(X; R)`. -/
theorem exists_equivariant_lift (hX : ∀ i, Odd i → Subsingleton (Cech.CohomologyGroup R X i))
    {n : ℕ} (x : Cech.CohomologyGroup R X n) :
    ∃ α : Cech.CohomologyGroup R (AssocSpace Circle (MilnorJoin Circle) X) n,
      fibreRestriction R Circle X (of (Cech.CohomologyGroup R _) n α) =
        of (Cech.CohomologyGroup R X) n x := by
  rcases Nat.even_or_odd n with hn | hn
  · have hS := isGysinSequence_circle (R := R) (X := X) (A := ⊥) isClosed_empty
      (Smith.fieldCoeff.{v, 0} R)
    obtain ⟨y, hy⟩ : ∃ y : cohomology Circle X ∅ (Smith.fieldCoeff.{v, 0} R) n,
        (fibreMap ∅ _ n).hom y = x := by
      by_cases h : n + 1 < 2
      · exact hS.surjective_π n h x
      · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
        refine (hS.exact_π_δ hi.symm x).1 ?_
        refine (groupEquiv Circle X R i).injective (DirectSum.of_injective i ?_)
        rw [map_zero, map_zero]
        refine of_eq_zero_of_odd hX ?_ _
        rw [Nat.even_iff] at hn
        rw [Nat.odd_iff]
        omega
    exact ⟨groupEquiv Circle X R n y, by rw [fibreRestriction_of, hy]⟩
  · have := hX n hn
    exact ⟨0, by rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]⟩

end Lifts

section Values

variable (R : Type v) [CommRing R] {X : Type} [TopologicalSpace X] [MulAction Circle X]

/-- The restriction of the equivariant classes to a fixed point. -/
def pointRestriction (x : X) (hx : ∀ g : Circle, g • x = x) :
    EquivariantRing R Circle X →ₐ[R] EquivariantRing R Circle PUnit.{1} :=
  equivariantRingMap R (ContinuousMonoidHom.id Circle) (.const _ x) fun g _ => (hx g).symm

/-- **The value of an equivariant class at a fixed point** `x`, a polynomial in `t`. -/
def valueAt (x : X) (hx : ∀ g : Circle, g • x = x) :
    EquivariantRing R Circle X →ₐ[R] Polynomial R :=
  (circleRingEquiv R).symm.toAlgHom.comp (pointRestriction R x hx)

variable {R}

/-- The relation between the value and the restriction to the point. -/
theorem valueAt_eq_iff {x : X} {hx : ∀ g : Circle, g • x = x} (α : EquivariantRing R Circle X)
    (P : Polynomial R) : valueAt R x hx α = P ↔ pointRestriction R x hx α = circleRingEquiv R P :=
  (circleRingEquiv R).symm_apply_eq

theorem circleRingEquiv_valueAt {x : X} {hx : ∀ g : Circle, g • x = x}
    (α : EquivariantRing R Circle X) :
    circleRingEquiv R (valueAt R x hx α) = pointRestriction R x hx α :=
  (circleRingEquiv R).apply_symm_apply _

/-- For a point the class `t` is the generator of the polynomial ring. -/
theorem circleElement_point : circleElement R PUnit.{1} = circleRingEquiv R Polynomial.X :=
  equivariantRingMap_id R _ _

/-- The value of `t` is `t`. -/
theorem valueAt_circleElement (x : X) (hx : ∀ g : Circle, g • x = x) :
    valueAt R x hx (circleElement R X) = Polynomial.X := by
  rw [valueAt_eq_iff, ← circleElement_point]
  exact equivariantRingMap_circleElement R _ _

/-- The value of a polynomial in `t`. -/
theorem valueAt_aeval (x : X) (hx : ∀ g : Circle, g • x = x) (P : Polynomial R) :
    valueAt R x hx (Polynomial.aeval (circleElement R X) P) = P := by
  rw [← Polynomial.aeval_algHom_apply, valueAt_circleElement, Polynomial.aeval_X_left_apply]

/-- The isomorphism `R[t] = H^*(BS¹; R)` on the powers of `t`. -/
theorem circleRingEquiv_monomial (k : ℕ) (c : R) : circleRingEquiv R (Polynomial.monomial k c) =
    of (Cech.CohomologyGroup R _) (2 * k) (baseEquiv Circle R (2 * k) (c • circlePow R k)) := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, map_pow,
    circleRingEquiv_X, map_smul]
  refine (congrArg (c • ·) (eulerElement_pow (isThomGroup_circle R) k)).trans ?_
  exact ((DirectSum.lof R ℕ (Cech.CohomologyGroup R _) (2 * k)).map_smul c _).symm

/-- A homogeneous class of a point has a homogeneous polynomial. -/
theorem exists_monomial (k : ℕ)
    (z : Cech.CohomologyGroup R (AssocSpace Circle (MilnorJoin Circle) PUnit.{1}) (2 * k)) :
    ∃ c : R, circleRingEquiv R (Polynomial.monomial k c) =
      of (Cech.CohomologyGroup R _) (2 * k) z := by
  obtain ⟨z, rfl⟩ := (baseEquiv Circle R (2 * k)).surjective z
  obtain ⟨c, rfl⟩ := (bijective_smul_circlePow R k).2 z
  exact ⟨c, circleRingEquiv_monomial k c⟩

/-- **The coefficient of the value at a fixed point**: a class `α` of degree `2k` has the value
`c tᵏ`, and `coeffAt x α = c`. -/
def coeffAt (x : X) (hx : ∀ g : Circle, g • x = x) {k : ℕ}
    (α : Cech.CohomologyGroup R (AssocSpace Circle (MilnorJoin Circle) X) (2 * k)) : R :=
  (valueAt R x hx (of (Cech.CohomologyGroup R _) (2 * k) α)).coeff k

/-- **The value of a class of degree `2k` is a multiple of** `tᵏ`. -/
theorem valueAt_of (x : X) (hx : ∀ g : Circle, g • x = x) {k : ℕ}
    (α : Cech.CohomologyGroup R (AssocSpace Circle (MilnorJoin Circle) X) (2 * k)) :
    valueAt R x hx (of (Cech.CohomologyGroup R _) (2 * k) α) =
      Polynomial.monomial k (coeffAt x hx α) := by
  obtain ⟨c, hc⟩ := exists_monomial k (groupMap (R := R) (assocHom (ContinuousMonoidHom.id Circle)
    (.const PUnit.{1} x) fun g _ => (hx g).symm).continuous (2 * k) α)
  have h : valueAt R x hx (of (Cech.CohomologyGroup R _) (2 * k) α) = Polynomial.monomial k c := by
    rw [valueAt_eq_iff, hc]
    exact Cech.cohomologyRingMap_of _ _ _
  rw [coeffAt, h, Polynomial.coeff_monomial_same]

/-- The value at the image of a point under an equivariant map. -/
theorem valueAt_equivariantRingMap {Y : Type} [TopologicalSpace Y] [MulAction Circle Y]
    (f : C(X, Y)) (hf : ∀ (g : Circle) x, f (g • x) = g • f x) (x : X)
    (hx : ∀ g : Circle, g • x = x) (hy : ∀ g : Circle, g • f x = f x)
    (α : EquivariantRing R Circle Y) :
    valueAt R x hx (equivariantRingMap R (ContinuousMonoidHom.id Circle) f hf α) =
      valueAt R (f x) hy α :=
  congrArg (circleRingEquiv R).symm (equivariantRingMap_comp R _ _ _ (fun _ => rfl)
    (fun _ => rfl) α)

/-- Adding a multiple of `tᵏ` to `α` adds the same number to all coefficients. -/
theorem coeffAt_add_smul (x : X) (hx : ∀ g : Circle, g • x = x) {k : ℕ}
    {α β : Cech.CohomologyGroup R (AssocSpace Circle (MilnorJoin Circle) X) (2 * k)} {m : R}
    (h : of (Cech.CohomologyGroup R _) (2 * k) β = of (Cech.CohomologyGroup R _) (2 * k) α +
      algebraMap R _ m * circleElement R X ^ k) :
    coeffAt x hx β = coeffAt x hx α + m := by
  rw [coeffAt, h, map_add, map_mul, map_pow, valueAt_circleElement, AlgHom.commutes,
    Polynomial.coeff_add, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  rfl

end Values

end TopComb.BorelCech
