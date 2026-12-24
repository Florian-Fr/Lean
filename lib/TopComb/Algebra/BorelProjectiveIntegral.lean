module

public import TopComb.Algebra.BorelProjectiveGenerator
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.RingTheory.Int.Basic

/-!
# Integral bases from bases modulo all primes

* `TopComb.bijective_of_forall_prime`: in a finitely generated abelian group `M` a finite family
  that is a basis of `M/pM` for every prime `p` is a basis of `M`;
* `TopComb.exists_forall_prime_torsion`: `M` has no `q`-torsion for all large primes `q`;
* `TopComb.bijective_powers_smul`: multiples of a truncated generator by units.

These are the algebraic steps at the end of the proof of Theorem VII.5.1 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 394.
-/

@[expose] public section

open DirectSum

namespace TopComb

/- The groups are modules over `ℤ` through the given structures only. -/
attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul

section Primes

variable {M : Type*} [AddCommGroup M] [Module ℤ M]

/-- **A subgroup `N` of a finitely generated abelian group `M` with `M = N + pM` for every prime
`p`** is `M`. -/
theorem eq_top_of_forall_prime [Module.Finite ℤ M] (N : Submodule ℤ M)
    (h : ∀ p : ℕ, p.Prime → ∀ x : M, ∃ y ∈ N, ∃ z : M, x = y + p • z) : N = ⊤ := by
  by_contra hN
  obtain ⟨K, hK, hNK⟩ := (eq_top_or_exists_le_coatom N).resolve_left hN
  have hs : IsSimpleModule ℤ (M ⧸ K) := isSimpleModule_iff_isCoatom.2 hK
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 hs
  obtain ⟨g, rfl⟩ := IsPrincipalIdealRing.principal m
  have hg0 : g ≠ 0 := by
    rintro rfl
    refine Int.not_isField (Ring.isField_iff_maximal_bot.2 ?_)
    simpa using hm
  have hg : Prime g := (Ideal.span_singleton_prime hg0).1 hm.isPrime
  have hp : g.natAbs.Prime := Int.prime_iff_natAbs_prime.1 hg
  have hz : ∀ z : M, g.natAbs • z ∈ K := by
    intro z
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, ← e.map_eq_zero_iff,
      map_nsmul]
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (e (Submodule.Quotient.mk z))
    rw [← hw, ← map_nsmul]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ?_)
    rw [nsmul_eq_mul]
    exact Dvd.dvd.mul_right (Int.dvd_natCast.2 dvd_rfl) w
  refine hK.1 (eq_top_iff.2 fun x _ => ?_)
  obtain ⟨y, hy, z, rfl⟩ := h _ hp x
  exact K.add_mem (hNK hy) (hz z)

/-- **Bases from bases modulo all primes**: let `v` be a finite family in the finitely generated
abelian group `M`. If for every prime `p` the classes of the `vⱼ` form a basis of `M/pM`, then `v`
is a basis of `M`. -/
theorem bijective_of_forall_prime [Module.Finite ℤ M] {m : ℕ} (v : Fin m → M)
    (hinj : ∀ p : ℕ, p.Prime → ∀ c : Fin m → ℤ, (∃ y, (p : ℤ) • y = ∑ j, c j • v j) →
      ∀ j, (p : ℤ) ∣ c j)
    (hsurj : ∀ p : ℕ, p.Prime → ∀ x, ∃ (c : Fin m → ℤ) (y : M), x = ∑ j, c j • v j + (p : ℤ) • y) :
    Function.Bijective fun c : Fin m → ℤ => ∑ j, c j • v j := by
  let φ : (Fin m → ℤ) →ₗ[ℤ] M := Fintype.linearCombination ℤ v
  constructor
  · refine (injective_iff_map_eq_zero φ).2 fun c hc => funext fun j => ?_
    obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes ((c j).natAbs + 1)
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hinj p hpr c ⟨0, by rw [smul_zero]; exact hc.symm⟩
      j) (by rw [Int.natAbs_natCast]; omega)
  · refine (LinearMap.range_eq_top (f := φ)).1 (eq_top_of_forall_prime _ fun p hp x => ?_)
    obtain ⟨c, y, hy⟩ := hsurj p hp x
    exact ⟨_, ⟨c, rfl⟩, y, hy.trans (by rw [Nat.cast_smul_eq_nsmul]; rfl)⟩

/-- **No torsion at large primes** in a finitely generated abelian group. -/
theorem exists_forall_prime_torsion (M : Type*) [AddCommGroup M] [Module ℤ M]
    [Module.Finite ℤ M] :
    ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q → ∀ x : M, q • x = 0 → x = 0 := by
  have : Finite (Submodule.torsion ℤ M) :=
    Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  refine ⟨Nat.card (Submodule.torsion ℤ M), fun q hq hB x hx => ?_⟩
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  let y : Submodule.torsion ℤ M := ⟨x, ⟨⟨(q : ℤ), mem_nonZeroDivisors_of_ne_zero hq0⟩, by
    change (q : ℤ) • x = 0
    rw [Nat.cast_smul_eq_nsmul, hx]⟩⟩
  have hy : q • y = 0 := Subtype.ext hx
  have h1 : addOrderOf y ∣ q := addOrderOf_dvd_of_nsmul_eq_zero hy
  rcases (Nat.dvd_prime hq).1 h1 with h2 | h2
  · exact congrArg Subtype.val (AddMonoid.addOrderOf_eq_one_iff.1 h2)
  · have h3 : addOrderOf y ∣ Nat.card (Submodule.torsion ℤ M) := addOrderOf_dvd_natCard y
    have h4 := Nat.le_of_dvd Nat.card_pos h3
    omega

/-- A finitely generated torsion-free abelian group of rank one has a generator. -/
theorem exists_generator_of_finrank_one (M : Type*) [AddCommGroup M] [Module ℤ M]
    [Module.Finite ℤ M]
    (h : ∀ p : ℕ, p.Prime → ∀ x : M, p • x = 0 → x = 0) (h1 : Module.finrank ℤ M = 1) :
    ∃ v : M, ∀ x : M, ∃ c : ℤ, c • v = x := by
  have h2 : ∀ n : ℕ, n ≠ 0 → ∀ x : M, n • x = 0 → x = 0 := by
    intro n
    induction n using induction_on_primes with
    | zero => exact fun h => absurd rfl h
    | one => exact fun _ x hx => by rwa [one_smul] at hx
    | prime_mul p a hp ih =>
      intro hpa x hx
      rw [mul_smul] at hx
      exact ih (right_ne_zero_of_mul hpa) x (h p hp _ hx)
  have h3 : Module.IsTorsionFree ℤ M := by
    refine .of_smul_eq_zero fun r x hrx => or_iff_not_imp_left.2 fun hr => ?_
    refine h2 r.natAbs (Int.natAbs_ne_zero.2 hr) x ?_
    rw [← Nat.cast_smul_eq_nsmul ℤ]
    rcases Int.natAbs_eq r with h3 | h3
    · rwa [← h3]
    · rw [h3, neg_smul, neg_eq_zero] at hrx
      exact hrx
  have : Module.Free ℤ M := inferInstance
  let b := Module.basisUnique Unit h1
  refine ⟨b (), fun x => ⟨b.repr x (), ?_⟩⟩
  simpa using b.sum_repr x

end Primes

section Powers

variable {R : Type*} [CommRing R] {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  [GRing V] [GAlgebra R V]

omit [GAlgebra R V] in
/-- Multiples of combinations of powers. -/
theorem sum_mul_smul_pow {l n : ℕ} (a : V n) (r : R) (d : Fin l → R) :
    ∑ j, (r * d j) • DirectSum.of V n a ^ (j : ℕ) =
      r • ∑ j, d j • DirectSum.of V n a ^ (j : ℕ) := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _

omit [GAlgebra R V] in
/-- The combination of powers with the coefficients zero. -/
theorem sum_zero_smul_pow {l n : ℕ} (a : V n) :
    ∑ j : Fin l, (0 : Fin l → R) j • DirectSum.of V n a ^ (j : ℕ) = 0 :=
  Finset.sum_eq_zero fun _ _ => zero_smul R _

omit [GAlgebra R V] in
/-- **The degree of the generator**: if the powers `1, a, …, aʰ`, `h ≥ 1`, of `a ∈ Vₙ`, `n ≥ 1`,
form a basis, then every element of `Vₙ` is a multiple of `a`. -/
theorem exists_smul_eq_of_bijective_powers {h n : ℕ} (hh : 1 ≤ h) (hn : 1 ≤ n) {a : V n}
    (ha : Function.Bijective fun c : Fin (h + 1) → R => ∑ j, c j • DirectSum.of V n a ^ (j : ℕ))
    (x : V n) : ∃ r : R, r • a = x := by
  obtain ⟨c, hc⟩ := ha.2 (DirectSum.of V n x)
  refine ⟨c ⟨1, by omega⟩, DirectSum.of_injective n ?_⟩
  have h2 := degreePart_sum_pow (R := R) a hn c 1
  rw [one_mul, dite_eq_left (show 1 < h + 1 by omega), pow_one] at h2
  exact ((DirectSum.lof R ℕ V n).map_smul _ _).trans
    (h2.symm.trans ((congrArg _ hc).trans (degreePart_of_same (R := R) n x)))

omit [GAlgebra R V] in
/-- The generator is not a zero divisor of the ring of scalars. -/
theorem smul_eq_zero_of_bijective_powers {h n : ℕ} (hh : 1 ≤ h) {a : V n}
    (ha : Function.Bijective fun c : Fin (h + 1) → R => ∑ j, c j • DirectSum.of V n a ^ (j : ℕ))
    {r : R} (hr : r • a = 0) : r = 0 := by
  have h1 := @ha.1 (Pi.single ⟨1, by omega⟩ r) 0 (by
    refine (Finset.sum_eq_zero fun j _ => ?_).trans
      (Finset.sum_eq_zero fun j _ => zero_smul R _).symm
    by_cases hj : j = ⟨1, by omega⟩
    · rw [hj, pow_one, Pi.single_eq_same]
      exact ((DirectSum.lof R ℕ V n).map_smul _ _).symm.trans
        ((congrArg _ hr).trans (map_zero _))
    · rw [Pi.single_eq_of_ne hj, zero_smul])
  have h2 := congrFun h1 ⟨1, by omega⟩
  rwa [Pi.single_eq_same] at h2

/-- **Multiples of a generator by units** are generators. -/
theorem bijective_powers_smul {A : Type*} [Ring A] [Algebra R A] {m : ℕ} {x : A}
    (hx : Function.Bijective fun c : Fin m → R => ∑ j, c j • x ^ (j : ℕ)) (r : Rˣ) :
    Function.Bijective fun c : Fin m → R => ∑ j, c j • ((r : R) • x) ^ (j : ℕ) := by
  let e : (Fin m → R) ≃ (Fin m → R) :=
    Equiv.piCongrRight fun j : Fin m => (r ^ (j : ℕ)).mulRight
  refine (congrArg Function.Bijective (funext fun c => ?_)).mp (hx.comp e.bijective)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_pow, smul_smul]
  rfl

end Powers

end TopComb
