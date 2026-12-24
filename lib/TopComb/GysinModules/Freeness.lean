module

public import TopComb.GysinModules.Coordinates
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Freeness over the polynomial ring

For a Gysin sequence of degree `d` (`GysinModules.IsGysinSequence`) the maps `t : Hⁱ → Hᵈ⁺ⁱ` make
the direct sum `⨁ Hⁿ` a module over the polynomial ring `R[X]`, on which `X` acts as `t`
(`GysinModules.PolynomialAction t`). If `π : Hⁿ → Fⁿ` is onto and `s` is a section of `π`, then

`R[X] ⊗ ⨁ Fⁿ → ⨁ Hⁿ`, `Xᵏ ⊗ a ↦ tᵏ s(a)`,

is an isomorphism of `R[X]`-modules (`IsGysinSequence.polynomialEquiv`). Over a field `K` the module
`⨁ Hⁿ` is therefore free over `K[X]` (`IsGysinSequence.free_polynomialAction`). In topological
terms: if the fibre is totally nonhomologous to zero, the equivariant cohomology is free over
`H^*(BG)`.
-/

@[expose] public section

noncomputable section

namespace TopComb.GysinModules

open Function Finset Polynomial
open scoped DirectSum TensorProduct

variable {R : Type*} [CommRing R] {H F : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)]
  [∀ n, AddCommGroup (F n)] [∀ n, Module R (F n)] {d : ℕ}

/-- The map of `⨁ Hⁿ` given by the maps `t : Hⁱ → Hᵈ⁺ⁱ`. -/
def totalMap (t : ∀ i n, d + i = n → H i →ₗ[R] H n) : (⨁ n, H n) →ₗ[R] ⨁ n, H n :=
  DirectSum.toModule R ℕ _ fun i => DirectSum.lof R ℕ H (d + i) ∘ₗ t i (d + i) rfl

theorem totalMap_lof (t : ∀ i n, d + i = n → H i →ₗ[R] H n) (i : ℕ) (x : H i) :
    totalMap t (DirectSum.lof R ℕ H i x) = DirectSum.lof R ℕ H (d + i) (t i (d + i) rfl x) :=
  DirectSum.toModule_lof ..

/-- **The module** `⨁ Hⁿ` **over** `R[X]`, on which `X` acts as `t`. -/
def PolynomialAction (_ : ∀ i n, d + i = n → H i →ₗ[R] H n) : Type _ :=
  ⨁ n, H n

section

variable (t : ∀ i n, d + i = n → H i →ₗ[R] H n)

instance : AddCommGroup (PolynomialAction t) := inferInstanceAs (AddCommGroup (⨁ n, H n))

instance : Module R (PolynomialAction t) := inferInstanceAs (Module R (⨁ n, H n))

/-- The map `t` as an endomorphism of the module `PolynomialAction t`. -/
def actionEnd : Module.End R (PolynomialAction t) := totalMap t

instance : Module R[X] (PolynomialAction t) :=
  Module.compHom (PolynomialAction t) (aeval (R := R) (actionEnd t)).toRingHom

/-- The variable `X` acts as `t`. -/
theorem X_smul_eq (x : PolynomialAction t) : (X : R[X]) • x = actionEnd t x :=
  LinearMap.congr_fun (aeval_X (R := R) (actionEnd t)) x

instance : IsScalarTower R R[X] (PolynomialAction t) :=
  .of_algebraMap_smul fun r x => LinearMap.congr_fun
    (aeval_C (R := R) (actionEnd t) r) x

/-- The element of `PolynomialAction t` given by `x ∈ Hⁿ`. -/
def ofDegree (n : ℕ) : H n →ₗ[R] PolynomialAction t := DirectSum.lof R ℕ H n

/-- The variable `X` acts as `t`. -/
theorem X_smul_ofDegree {i n : ℕ} (h : d + i = n) (x : H i) :
    (X : R[X]) • ofDegree t i x = ofDegree t n (t i n h x) := by
  subst h
  exact (X_smul_eq t _).trans (totalMap_lof t i x)

/-- The powers of `X` act as the powers of `t`. -/
theorem X_pow_smul_ofDegree (hd : 0 < d) {k i n : ℕ} (h : d * k + i = n) (x : H i) :
    (X ^ k : R[X]) • ofDegree t i x = ofDegree t n (tPow t i n x) := by
  induction k generalizing n with
  | zero => obtain rfl : i = n := by omega
            rw [pow_zero, one_smul, tPow_self t hd]
  | succ k ih =>
    have h' : d + (d * k + i) = n := by rw [← h, Nat.mul_succ]; omega
    rw [pow_succ', mul_smul, ih rfl, X_smul_ofDegree t h', t_tPow t hd h' (by omega)]

end

namespace IsGysinSequence

variable {t : ∀ i n, d + i = n → H i →ₗ[R] H n} {π : ∀ n, H n →ₗ[R] F n}
  {δ : ∀ n i, d + i = n + 1 → F n →ₗ[R] H i} (S : IsGysinSequence d t π δ)
  {s : ∀ n, F n →ₗ[R] H n} (hs : ∀ n x, π n (s n x) = x)

variable (t s) in
/-- The map `R[X] ⊗ ⨁ Fⁿ → ⨁ Hⁿ`, `Xᵏ ⊗ a ↦ tᵏ s(a)`, linear over `R[X]`. -/
def polynomialMap : R[X] ⊗[R] (⨁ n, F n) →ₗ[R[X]] PolynomialAction t :=
  LinearMap.liftBaseChange R[X] (DirectSum.toModule R ℕ _ fun n => ofDegree t n ∘ₗ s n)

theorem polynomialMap_tmul (f : R[X]) (i : ℕ) (a : F i) :
    polynomialMap t s (f ⊗ₜ DirectSum.lof R ℕ F i a) = f • ofDegree t i (s i a) := by
  rw [polynomialMap, LinearMap.liftBaseChange_tmul]
  exact congrArg _ (DirectSum.toModule_lof ..)

include S hs in
/-- **Freeness over the polynomial ring**: the map `Xᵏ ⊗ a ↦ tᵏ s(a)` is an isomorphism
`R[X] ⊗ ⨁ Fⁿ ≅ ⨁ Hⁿ`. -/
theorem bijective_polynomialMap : Bijective (polynomialMap t s) := by
  -- the inverse map
  let g : PolynomialAction t →ₗ[R] R[X] ⊗[R] (⨁ n, F n) :=
    DirectSum.toModule R ℕ _ fun n => ∑ i ∈ range (n + 1),
      TensorProduct.mk R R[X] (⨁ n, F n) (X ^ ((n - i) / d)) ∘ₗ DirectSum.lof R ℕ F i ∘ₗ
        S.coord hs i n
  have hg (n : ℕ) (x : H n) : g (ofDegree t n x) = ∑ i ∈ range (n + 1),
      (X ^ ((n - i) / d) : R[X]) ⊗ₜ DirectSum.lof R ℕ F i (S.coord hs i n x) := by
    refine Eq.trans (DirectSum.toModule_lof ..) ?_
    rw [LinearMap.sum_apply]
    rfl
  have h₁ : g ∘ₗ (polynomialMap t s).restrictScalars R = LinearMap.id := by
    refine TensorProduct.ext' fun f y => ?_
    induction y using DirectSum.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add y y' h h' => rw [TensorProduct.tmul_add, map_add, map_add, h, h']
    | of i a =>
      induction f using Polynomial.induction_on' with
      | add f f' h h' => rw [TensorProduct.add_tmul, map_add, map_add, h, h']
      | monomial k r =>
        have e : (monomial k r : R[X]) ⊗ₜ[R] (DirectSum.of F i a) =
            r • ((X ^ k : R[X]) ⊗ₜ[R] DirectSum.lof R ℕ F i a) := by
          rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, TensorProduct.smul_tmul']
          rfl
        rw [e, map_smul, map_smul]
        congr 1
        change g (polynomialMap t s _) = _
        rw [polynomialMap_tmul, X_pow_smul_ofDegree t S.pos rfl, hg, sum_eq_single i]
        · rw [(S.coord_tPow_s hs (i := i) rfl a).2, Nat.add_sub_cancel, Nat.mul_div_cancel_left _
            S.pos]
          rfl
        · intro j _ hj
          rw [(S.coord_tPow_s hs rfl a).1 hj, map_zero, TensorProduct.tmul_zero]
        · exact fun h => absurd (mem_range.2 (by omega)) h
  have h₂ (x : PolynomialAction t) : polynomialMap t s (g x) = x := by
    induction x using DirectSum.induction_on with
    | zero => exact (congrArg (polynomialMap t s) (map_zero g)).trans (map_zero _)
    | add y y' h h' =>
      exact (congrArg (polynomialMap t s) (map_add g _ _)).trans
        ((map_add _ _ _).trans (congrArg₂ _ h h'))
    | of n x =>
      change polynomialMap t s (g (ofDegree t n x)) = ofDegree t n x
      rw [hg, map_sum]
      conv_rhs => rw [← S.sum_coord hs n x, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [polynomialMap_tmul]
      by_cases h : ∃ k, d * k + i = n
      · obtain ⟨k, rfl⟩ := h
        rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ S.pos, X_pow_smul_ofDegree t S.pos rfl]
      · rw [S.coord_eq_zero hs h, map_zero, map_zero, map_zero, map_zero, smul_zero]
  exact ⟨LeftInverse.injective (g := g) (LinearMap.congr_fun h₁), fun x => ⟨g x, h₂ x⟩⟩

/-- **The isomorphism** `R[X] ⊗ ⨁ Fⁿ ≅ ⨁ Hⁿ` of `R[X]`-modules, `Xᵏ ⊗ a ↦ tᵏ s(a)`. -/
def polynomialEquiv : R[X] ⊗[R] (⨁ n, F n) ≃ₗ[R[X]] PolynomialAction t :=
  LinearEquiv.ofBijective _ (S.bijective_polynomialMap hs)

theorem polynomialEquiv_tmul (f : R[X]) (i : ℕ) (a : F i) :
    S.polynomialEquiv hs (f ⊗ₜ DirectSum.lof R ℕ F i a) = f • ofDegree t i (s i a) :=
  polynomialMap_tmul f i a

/-- **Freeness of the module** `⨁ Hⁿ` over the polynomial ring `K[X]` of a field, if `π` is onto. -/
theorem free_polynomialAction {K : Type*} [Field K] {H F : ℕ → Type*} [∀ n, AddCommGroup (H n)]
    [∀ n, Module K (H n)] [∀ n, AddCommGroup (F n)] [∀ n, Module K (F n)]
    {t : ∀ i n, d + i = n → H i →ₗ[K] H n} {π : ∀ n, H n →ₗ[K] F n}
    {δ : ∀ n i, d + i = n + 1 → F n →ₗ[K] H i} (S : IsGysinSequence d t π δ)
    (hπ : ∀ n, Surjective (π n)) : Module.Free K[X] (PolynomialAction t) :=
  let ⟨_, hs⟩ := exists_section hπ
  Module.Free.of_equiv (S.polynomialEquiv hs)

end IsGysinSequence

end TopComb.GysinModules
