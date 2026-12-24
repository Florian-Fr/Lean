module

public import TopComb.ClassifyingSpaces.CyclicPeriodicity.QuaternionicLine

/-!
# The cohomology ring of `BS³`

Let `Y` be a space with `H⁰(Y; K) = K`, let `e ∈ Hʳ(Y; K)`, `r ≥ 1`, be a class such that the
product with `e` is bijective in all degrees, and let `Hⁿ(Y; K) = 0` for `0 < n < r`. Then
`H*(Y; K) = K[e]`. By the Gysin sequence this applies to `BS³` and an Euler class of
`ES³ ×_{S³} ℍ → BS³`.

* `TopComb.bijective_aeval_of_periodic`: the criterion;
* `TopComb.quaternionEuler`: the class `d ∈ H⁴(BS³; K)`;
* `TopComb.quaternionRingEquiv`: `K[T] ≃ H*(BS³; K)`, `T ↦ d`.

## References

* T. tom Dieck, *Transformation Groups*, III.(2.7), Exercise 3, p. 189.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology MulAction TauCeti Module DirectSum

namespace TopComb

section Algebra

variable {K : Type} [CommRing K] {Y : TopCat.{0}}

/-- The powers `eᵏ ∈ Hʳᵏ(Y; K)` of a class `e` of degree `r`. -/
def degreePow {r : ℕ} (e : CohomologyGroup K Y r) : ∀ k, CohomologyGroup K Y (r * k)
  | 0 => cohomologyOne
  | k + 1 => cohomologyCup rfl (degreePow e k) e

/-- The powers of a class in the cohomology ring. -/
theorem cohomologyOf_degreePow {r : ℕ} (e : CohomologyGroup K Y r) :
    ∀ k, cohomologyOf (r * k) (degreePow e k) = cohomologyOf r e ^ k
  | 0 => (pow_zero _).symm
  | k + 1 => (cohomologyOf_mul rfl _ _).symm.trans
      ((congrArg (· * cohomologyOf r e) (cohomologyOf_degreePow e k)).trans (pow_succ _ _).symm)

variable {r : ℕ} {e : CohomologyGroup K Y r}
  (h₀ : Function.Bijective (cohomologyUnit : K →+ CohomologyGroup K Y 0))
  (hc : ∀ p, Function.Bijective fun a : CohomologyGroup K Y p ↦
    (cohomologyCup rfl a e : CohomologyGroup K Y (p + r)))

include h₀ hc

/-- The group of degree `rk` is free of rank one with the generator `eᵏ`. -/
theorem bijective_smul_degreePow (k : ℕ) :
    Function.Bijective fun a : K ↦ a • degreePow e k := by
  induction k with
  | zero => exact h₀
  | succ k ih =>
    have h : (fun a : K ↦ a • degreePow e (k + 1)) =
        (fun a ↦ cohomologyCup rfl a e) ∘ fun a : K ↦ a • degreePow e k := funext fun a ↦ by
      change a • cohomologyCup rfl (degreePow e k) e = cohomologyCup rfl (a • degreePow e k) e
      rw [map_smul, LinearMap.smul_apply]
    rw [h]
    exact (hc (r * k)).comp ih

/-- **A polynomial cohomology ring on one generator.** Suppose that `H⁰(Y; K) = K`, that the product
with `e ∈ Hʳ(Y; K)`, `r ≥ 1`, is bijective in all degrees, and that `Hⁿ(Y; K) = 0` for `0 < n < r`.
Then `K[T] → H*(Y; K)`, `T ↦ e`, is bijective. -/
theorem bijective_aeval_of_periodic (hr : 0 < r)
    (hz : ∀ n, 0 < n → n < r → Subsingleton (CohomologyGroup K Y n)) :
    Function.Bijective (Polynomial.aeval (R := K) (cohomologyOf r e : CohomologyRing K Y)) := by
  have hmon (k : ℕ) (a : K) : Polynomial.aeval (cohomologyOf r e : CohomologyRing K Y)
      (Polynomial.monomial k a) = cohomologyOf (r * k) (a • degreePow e k) := by
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, ← cohomologyOf_degreePow, map_smul]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun f hf ↦
      AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ?_)
    have hcoef : ∀ g : Polynomial K, (Polynomial.aeval (cohomologyOf r e : CohomologyRing K Y) g)
        (r * k) = g.coeff k • degreePow e k := by
      intro g
      induction g using Polynomial.induction_on' with
      | add g g' hg hg' =>
        rw [map_add, DirectSum.add_apply, hg, hg', Polynomial.coeff_add, add_smul]
      | monomial j a =>
        rw [hmon, Polynomial.coeff_monomial]
        by_cases hj : j = k
        · subst hj
          rw [Finsupp.single_eq_same]
          exact DirectSum.of_eq_same _ _
        · rw [Finsupp.single_eq_of_ne (Ne.symm hj), zero_smul]
          exact DirectSum.of_eq_of_ne _ _ _ fun h ↦ hj (Nat.eq_of_mul_eq_mul_left hr h).symm
    refine (bijective_smul_degreePow h₀ hc k).1 ?_
    change f.coeff k • degreePow e k = (0 : Polynomial K).coeff k • degreePow e k
    rw [← hcoef, hf, Polynomial.coeff_zero, zero_smul, DirectSum.zero_apply]
  · have key : ∀ n (b : CohomologyGroup K Y n), cohomologyOf n b ∈
        (Polynomial.aeval (R := K) (cohomologyOf r e : CohomologyRing K Y)).range := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro b
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · obtain ⟨a, rfl⟩ := h₀.2 b
          exact ⟨Polynomial.C a, Polynomial.aeval_C _ a⟩
        · rcases lt_or_ge n r with hnr | hnr
          · have := hz n hn hnr
            rw [Subsingleton.elim b 0, map_zero]
            exact zero_mem _
          · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hnr
            obtain ⟨a, rfl⟩ := (hc p).2 b
            change cohomologyOf (p + r) (cohomologyCup rfl a e) ∈ _
            rw [← cohomologyOf_mul rfl]
            exact mul_mem (ih p (by omega) a) ⟨Polynomial.X, Polynomial.aeval_X _⟩
    intro y
    change y ∈ (Polynomial.aeval (R := K) (cohomologyOf r e : CohomologyRing K Y)).range
    induction y using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of n b => exact key n b
    | add x y hx hy => exact add_mem hx hy

end Algebra

/-! ### The cohomology of `BS³` -/

section Quaternion

open QuaternionNumeration

variable (K : Type) [CommRing K]

/-- The numeration of the universal `S³`-space. -/
def quaternionNumeration : QuaternionNumeration (MilnorJoin UnitQuaternion) :=
  (QuaternionNumeration.nonempty ⟨ContinuousMap.id _, fun _ _ ↦ rfl⟩).some

/-- **The generator** `d ∈ H⁴(BS³; K)`: an Euler class of the universal quaternionic line bundle
`ES³ ×_{S³} ℍ → BS³`. -/
def quaternionEuler : CohomologyGroup K (TopCat.of (MilnorJoin.Base UnitQuaternion)) 4 :=
  (quaternionNumeration.exists_isEulerClass K).choose

/-- The class `d` is an Euler class of the universal quaternionic line bundle. -/
theorem isEulerClass_quaternionEuler : quaternionNumeration.IsEulerClass (quaternionEuler K) :=
  (quaternionNumeration.exists_isEulerClass K).choose_spec

variable {K}
variable {e : CohomologyGroup K (TopCat.of (MilnorJoin.Base UnitQuaternion)) 4}

/-- **Periodicity**: for every `K`-module `M` the product with an Euler class of the universal
quaternionic line bundle is an isomorphism `Hᵖ(BS³; M) ≅ Hᵖ⁺⁴(BS³; M)`. -/
theorem bijective_cup_quaternionEuler (he : quaternionNumeration.IsEulerClass e)
    (M : ModuleCat.{0} K) (p : ℕ) : Function.Bijective (cupRight M e p (p + 4) rfl) := by
  have := Lashof.contractible UnitQuaternion
  obtain ⟨⟨ψ, h₁, -, h₃⟩, -⟩ := he.exists_gysin M
  have hs : ∀ n, n ≠ 0 → Subsingleton ((TopCat.of (MilnorJoin UnitQuaternion)).singularCohomology
      (ModuleCat.of K K) K M n) := fun n hn ↦
    ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_contractibleSpace _ K _ _ hn)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
    obtain ⟨y, rfl⟩ := (h₃ (p + 3) p rfl a).1 ha
    have := hs (p + 3) (by omega)
    rw [Subsingleton.elim y 0, map_zero]
  · intro b
    have := hs (p + 4) (by omega)
    exact (h₁ p (p + 4) rfl b).1 (Subsingleton.elim _ _)

/-- The cohomology of `BS³` vanishes in the degrees one, two and three. -/
theorem subsingleton_cohomology_quaternion_low (M : ModuleCat.{0} K) {n : ℕ} (h₀ : 0 < n)
    (hn : n < 4) : Subsingleton ((TopCat.of (MilnorJoin.Base UnitQuaternion)).singularCohomology
      (ModuleCat.of K K) K M n) := by
  have := Lashof.contractible UnitQuaternion
  have : Subsingleton ((TopCat.of (MilnorJoin UnitQuaternion)).singularCohomology
      (ModuleCat.of K K) K M n) :=
    ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_contractibleSpace _ K _ _ h₀.ne')
  exact (((isEulerClass_quaternionEuler K).exists_gysin M).2 n hn).subsingleton

/-- **The cohomology ring of `BS³`** is a polynomial ring: for an Euler class `e` of the universal
quaternionic line bundle the map `K[T] → H*(BS³; K)`, `T ↦ e`, is bijective. -/
theorem bijective_aeval_quaternionEuler (he : quaternionNumeration.IsEulerClass e) :
    Function.Bijective (Polynomial.aeval (R := K) (cohomologyOf 4 e :
      CohomologyRing K (TopCat.of (MilnorJoin.Base UnitQuaternion)))) := by
  refine bijective_aeval_of_periodic ?_ (fun p ↦ ?_) (by norm_num) fun n h₀ hn ↦
    subsingleton_cohomology_quaternion_low (ModuleCat.of K K) h₀ hn
  · have := Lashof.contractible UnitQuaternion
    have hs : Function.Surjective (QuaternionNumeration.proj (P := MilnorJoin UnitQuaternion)) :=
      Quotient.mk_surjective
    have : PathConnectedSpace (MilnorJoin.Base UnitQuaternion) :=
      hs.pathConnectedSpace continuous_quotient_mk'
    exact bijective_cohomologyUnit K (TopCat.of (MilnorJoin.Base UnitQuaternion))
  · convert bijective_cup_quaternionEuler he (ModuleCat.of K K) p using 2
    exact (cupRight_eq_cohomologyCup _ _ _).symm

variable (K) in
/-- **The isomorphism of `K`-algebras** `K[T] ≃ H*(BS³; K)`, `T ↦ d`, for every commutative ring
`K`. -/
def quaternionRingEquiv : Polynomial K ≃ₐ[K]
    CohomologyRing K (TopCat.of (MilnorJoin.Base UnitQuaternion)) :=
  AlgEquiv.ofBijective _ (bijective_aeval_quaternionEuler (isEulerClass_quaternionEuler K))

/-- The isomorphism maps the variable to `d`. -/
@[simp] theorem quaternionRingEquiv_X :
    quaternionRingEquiv K Polynomial.X = cohomologyOf 4 (quaternionEuler K) :=
  Polynomial.aeval_X _

end Quaternion

end TopComb
