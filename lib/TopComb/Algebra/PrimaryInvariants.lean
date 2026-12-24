module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Uniqueness in the structure theorem of finitely generated abelian groups

Mathlib proves that a finitely generated abelian group is a direct sum of infinite cyclic groups and
of cyclic groups of prime power order (`AddCommGroup.equiv_free_prod_directSum_zmod`). This file
adds that the summands are unique.

## Main results

* `TopComb.card_nsmul_eq_zero_of_decomposition`: the number of solutions of `a • x = 0` in terms of
  a decomposition;
* `TopComb.finrank_eq_of_primary_decomposition`: the number of infinite summands is the rank;
* `TopComb.exists_equiv_of_primary_decompositions`: two decompositions of the same group into
  infinite cyclic groups and cyclic groups of orders `p i ^ e i ≠ 1` have the same number of
  infinite summands, and there is a bijection between the finite summands that preserves the primes
  and the exponents;
* `TopComb.exists_primary_decomposition`: existence with nontrivial finite summands.
-/

@[expose] public section

universe u

open scoped DirectSum

namespace TopComb

/-- In a cyclic group of order `m` the number of solutions of `a • x = 0` is `gcd m a`. -/
theorem card_nsmul_eq_zero_zmod (m a : ℕ) [NeZero m] :
    Nat.card {x : ZMod m // a • x = 0} = m.gcd a := by
  have h := IsAddCyclic.card_nsmulAddMonoidHom_ker (G := ZMod m) a
  rw [Nat.card_zmod] at h
  exact h

section Count

variable {n : ℕ} {ι : Type*} [Fintype ι] {p e : ι → ℕ}

/-- The number of solutions of `a • x = 0`, for `a ≠ 0`, in a direct sum of infinite cyclic groups
and of cyclic groups of orders `p i ^ e i`. -/
theorem card_nsmul_eq_zero_of_decomposition {G : Type*} [AddCommGroup G] (hp : ∀ i, (p i).Prime)
    (φ : G ≃+ (Fin n →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) {a : ℕ} (ha : a ≠ 0) :
    Nat.card {x : G // a • x = 0} = ∏ i, (p i ^ e i).gcd a := by
  have hne : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  classical
  let ψ : (⨁ i, ZMod (p i ^ e i)) ≃+ ∀ i, ZMod (p i ^ e i) := DirectSum.addEquivProd _
  have E : {x : G // a • x = 0} ≃ ∀ i, {x : ZMod (p i ^ e i) // a • x = 0} :=
    { toFun := fun x i => ⟨ψ (φ x.1).2 i, by
        have h := congrArg (fun y => ψ (φ y).2 i) x.2
        simpa using h⟩
      invFun := fun y => ⟨φ.symm (0, ψ.symm fun i => (y i).1), by
        rw [← map_nsmul, Prod.smul_mk, smul_zero, ← map_nsmul]
        have : a • (fun i => (y i).1) = 0 := funext fun i => (y i).2
        rw [this, map_zero]
        exact map_zero _⟩
      left_inv := fun x => by
        have h : (φ x.1).1 = 0 := by
          have h := congrArg (fun y => (φ y).1) x.2
          simp only [map_nsmul, Prod.smul_fst, map_zero, Prod.fst_zero] at h
          exact (smul_eq_zero.1 h).resolve_left ha
        refine Subtype.ext ?_
        change φ.symm (0, ψ.symm (ψ (φ x.1).2)) = x.1
        rw [ψ.symm_apply_apply, ← h, Prod.mk.eta, φ.symm_apply_apply]
      right_inv := fun y => by
        funext i
        refine Subtype.ext ?_
        change ψ (φ (φ.symm (0, ψ.symm fun i => (y i).1))).2 i = (y i).1
        rw [φ.apply_symm_apply, ψ.apply_symm_apply] }
  rw [Nat.card_congr E, Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_nsmul_eq_zero_zmod _ a

/-- The product of the numbers `gcd (p i ^ e i) (r ^ k)` for a prime `r` is a power of `r`. -/
theorem prod_gcd_prime_pow (hp : ∀ i, (p i).Prime) {r : ℕ} (hr : r.Prime) (k : ℕ) :
    ∏ i, (p i ^ e i).gcd (r ^ k) = r ^ ∑ i with p i = r, min (e i) k := by
  rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h
  · subst h
    rcases le_total (e i) k with h | h
    · rw [min_eq_left h, Nat.gcd_eq_left (pow_dvd_pow _ h)]
    · rw [min_eq_right h, Nat.gcd_eq_right (pow_dvd_pow _ h)]
  · exact ((Nat.coprime_primes (hp i) hr).2 h).pow _ _

/-- The number of the summands of order `r ^ (k + 1)` in terms of the exponents of `r` in the
numbers of solutions. -/
theorem card_filter_add_eq (p e : ι → ℕ) (r k : ℕ) :
    Finset.card {i | (p i, e i) = (r, k + 1)} + (∑ i with p i = r, min (e i) (k + 2)) +
      ∑ i with p i = r, min (e i) k = 2 * ∑ i with p i = r, min (e i) (k + 1) := by
  have h : Finset.card {i | (p i, e i) = (r, k + 1)} =
      ∑ i with p i = r, if e i = k + 1 then 1 else 0 := by
    rw [Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

/-- The number of the infinite cyclic summands in a decomposition is the rank of the group. -/
theorem finrank_eq_of_primary_decomposition {G : Type*} [AddCommGroup G] (hp : ∀ i, (p i).Prime)
    (φ : G ≃+ (Fin n →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) : Module.finrank ℤ G = n := by
  have hne : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  classical
  let ψ : (⨁ i, ZMod (p i ^ e i)) ≃+ ∀ i, ZMod (p i ^ e i) := DirectSum.addEquivProd _
  have : Finite (⨁ i, ZMod (p i ^ e i)) := Finite.of_equiv _ ψ.symm.toEquiv
  have : Module.Finite ℤ G := Module.Finite.equiv φ.symm.toIntLinearEquiv
  let π : G →ₗ[ℤ] (Fin n →₀ ℤ) := (LinearMap.fst ℤ _ _) ∘ₗ φ.toIntLinearEquiv.toLinearMap
  have hπ : LinearMap.range π = ⊤ := LinearMap.range_eq_top.2 fun x =>
    ⟨φ.symm (x, 0), by simp [π]⟩
  have hk : Module.finrank ℤ (LinearMap.ker π) = 0 := by
    have : Finite (LinearMap.ker π) := by
      refine Finite.of_injective (fun x : LinearMap.ker π => (φ x.1).2) fun x y h => ?_
      have hx : (φ x.1).1 = 0 := x.2
      have hy : (φ y.1).1 = 0 := y.2
      exact Subtype.ext (φ.injective (Prod.ext (hx.trans hy.symm) h))
    rw [Module.finrank_eq_zero_iff]
    intro x
    refine ⟨Nat.card (LinearMap.ker π), by exact_mod_cast Nat.card_pos.ne', ?_⟩
    rw [Nat.cast_smul_eq_nsmul]
    exact card_nsmul_eq_zero'
  have h := π.finrank_range_add_finrank_ker
  rw [hπ, hk, finrank_top, add_zero] at h
  rw [← h]
  simp

end Count

/-- Summands of order `1` can be left out in a finite direct sum of cyclic groups of prime power
order. -/
private def neZeroEquiv {ι : Type} [Fintype ι] (p e : ι → ℕ) :
    (⨁ i, ZMod (p i ^ e i)) ≃+ ⨁ i : {i // e i ≠ 0}, ZMod (p i ^ e i) :=
  (DirectSum.addEquivProd _).trans <| AddEquiv.trans
    { toFun := fun (x : ∀ i, ZMod (p i ^ e i)) (i : {i // e i ≠ 0}) => x i.1
      invFun := fun y i => if h : e i ≠ 0 then y ⟨i, h⟩ else 0
      left_inv := fun x => funext fun i => by
        by_cases h : e i ≠ 0
        · simp [h]
        · have : Subsingleton (ZMod (p i ^ e i)) := by
            rw [not_not.1 h, pow_zero]
            infer_instance
          exact Subsingleton.elim _ _
      right_inv := fun y => funext fun i => by simp [i.2]
      map_add' := fun _ _ => rfl }
    (DirectSum.addEquivProd fun i : {i // e i ≠ 0} => ZMod (p i ^ e i)).symm

/-- **Uniqueness of the primary decomposition.** Let a group be a direct sum of `n` infinite cyclic
groups and of cyclic groups of the orders `p i ^ e i`, and also of `m` infinite cyclic groups and of
cyclic groups of the orders `q j ^ f j`, with primes `p i`, `q j` and positive exponents. Then
`n = m`, and there is a bijection between the finite summands that preserves the primes and the
exponents. -/
theorem exists_equiv_of_primary_decompositions {G : Type*} [AddCommGroup G] {n m : ℕ}
    {ι κ : Type*} [Fintype ι] [Fintype κ] {p e : ι → ℕ} {q f : κ → ℕ} (hp : ∀ i, (p i).Prime)
    (hq : ∀ j, (q j).Prime) (he : ∀ i, e i ≠ 0) (hf : ∀ j, f j ≠ 0)
    (φ : G ≃+ (Fin n →₀ ℤ) × ⨁ i, ZMod (p i ^ e i))
    (ψ : G ≃+ (Fin m →₀ ℤ) × ⨁ j, ZMod (q j ^ f j)) :
    n = m ∧ ∃ σ : ι ≃ κ, ∀ i, p i = q (σ i) ∧ e i = f (σ i) := by
  constructor
  · rw [← finrank_eq_of_primary_decomposition hp φ, finrank_eq_of_primary_decomposition hq ψ]
  · have key : ∀ {r : ℕ}, r.Prime → ∀ k, ∑ i with p i = r, min (e i) k =
        ∑ j with q j = r, min (f j) k := by
      intro r hr k
      have h := (card_nsmul_eq_zero_of_decomposition hp φ (pow_ne_zero k hr.ne_zero)).symm.trans
        (card_nsmul_eq_zero_of_decomposition hq ψ (pow_ne_zero k hr.ne_zero))
      rw [prod_gcd_prime_pow hp hr, prod_gcd_prime_pow hq hr] at h
      exact Nat.pow_right_injective hr.two_le h
    have hcard : ∀ y : ℕ × ℕ, Finset.card {i | (p i, e i) = y} =
        Finset.card {j | (q j, f j) = y} := by
      rintro ⟨r, k⟩
      by_cases hr : r.Prime
      · cases k with
        | zero =>
          rw [Finset.filter_false_of_mem fun i _ h => he i (Prod.ext_iff.1 h).2,
            Finset.filter_false_of_mem fun j _ h => hf j (Prod.ext_iff.1 h).2]
          rfl
        | succ k =>
          have h₁ := card_filter_add_eq p e r k
          have h₂ := card_filter_add_eq q f r k
          rw [key hr, key hr, key hr] at h₁
          omega
      · have h₁ : ∀ i, (p i, e i) ≠ (r, k) := fun i h => by
          obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact hr (hp i)
        have h₂ : ∀ j, (q j, f j) ≠ (r, k) := fun j h => by
          obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact hr (hq j)
        rw [Finset.filter_false_of_mem fun i _ => h₁ i, Finset.filter_false_of_mem fun j _ => h₂ j]
        rfl
    have hE : ∀ y : ℕ × ℕ, Nonempty ({i // (p i, e i) = y} ≃ {j // (q j, f j) = y}) := fun y =>
      Fintype.card_eq.1 (by rw [Fintype.card_subtype, Fintype.card_subtype, hcard])
    let E := fun y => (hE y).some
    let σ : ι ≃ κ := (Equiv.sigmaFiberEquiv fun i => (p i, e i)).symm.trans
      ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv fun j => (q j, f j)))
    refine ⟨σ, fun i => ?_⟩
    have h : (q (σ i), f (σ i)) = (p i, e i) := (E (p i, e i) ⟨i, rfl⟩).2
    exact ⟨(Prod.ext_iff.1 h).1.symm, (Prod.ext_iff.1 h).2.symm⟩

/-- A finitely generated abelian group is a direct sum of finitely many infinite cyclic groups and
of nontrivial cyclic groups of prime power order. -/
theorem exists_primary_decomposition (G : Type u) [AddCommGroup G] [AddGroup.FG G] :
    ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (p e : ι → ℕ), (∀ i, (p i).Prime) ∧ (∀ i, e i ≠ 0) ∧
      Nonempty (G ≃+ (Fin n →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) := by
  classical
  obtain ⟨n, ι, hι, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  exact ⟨n, {i : ι // e i ≠ 0}, inferInstance, fun i => p i, fun i => e i, fun i => hp i,
    fun i => i.2, ⟨φ.trans ((AddEquiv.refl _).prodCongr (neZeroEquiv p e))⟩⟩

end TopComb
