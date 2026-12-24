module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Powers of the augmentation ideal of `ℤ[t]/(1 - tᵖ)`

Let `p` be a prime number and `t` an element of a commutative ring with `tᵖ = 1`, for example the
class of `t` in the representation ring `ℤ[t]/(1 - tᵖ)` of the cyclic group of order `p`, whose
augmentation ideal is `I = (1 - t)`. The elements `(1 - t)ᵖ` and `p (1 - t)` divide each other, that
is `Iᵖ = p I`, and `(1 - t)ⁿ` is divisible by `pʰ` for `h = [(n - 1)/(p - 1)]`
(G. E. Bredon, *Introduction to Compact Transformation Groups*, Corollary VI.10.4 and the remarks
after it, p. 358).

* `TopComb.KTheory.prime_mul_one_sub_dvd`, `TopComb.KTheory.one_sub_pow_prime_dvd`: `Iᵖ = p I`;
* `TopComb.KTheory.prime_pow_mul_one_sub_dvd`: `I^(h(p-1)+1) ⊆ pʰ I`, and
  `TopComb.KTheory.one_sub_pow_dvd_prime_pow_mul` the reverse inclusion;
* `TopComb.KTheory.prime_pow_dvd_of_one_sub_pow_dvd`: divisibility by `(1 - t)ⁿ` implies
  divisibility by `pʰ`, `h = [(n - 1)/(p - 1)]`;
* `TopComb.KTheory.CyclicRepRing p`: the ring `ℤ[t]/(1 - tᵖ)`, with its augmentation;
* `TopComb.KTheory.CyclicRepRing.one_sub_pow_dvd_iff`: an element `φ` of augmentation zero is
  divisible by `(1 - t)ⁿ` if and only if `(1 - t)ⁱ φ` is divisible by `pʰ`, where
  `n + i = h(p - 1) + 1`.
-/

noncomputable section

namespace TopComb.KTheory

open Polynomial

section Prime

variable (p : ℕ) [Fact p.Prime]

/-- `(1 - X)ᵖ = 1 - Xᵖ + p (1 - X) s(X)` for an integer polynomial `s`. -/
theorem exists_one_sub_X_pow_prime :
    ∃ s : ℤ[X], (1 - X) ^ p = 1 - X ^ p + (p : ℤ[X]) * ((1 - X) * s) := by
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 : (C (p : ℤ)) ∣ (1 - X) ^ p - (1 - X ^ p : ℤ[X]) := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have h2 : ((1 - X) ^ p - (1 - X ^ p : ℤ[X])).map (Int.castRingHom (ZMod p)) = 0 := by
      simp [sub_pow_char]
    have h3 := congrArg (fun q : (ZMod p)[X] => q.coeff i) h2
    simp only [coeff_map, coeff_zero, eq_intCast] at h3
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h3
  obtain ⟨r, hr⟩ := h1
  have h4 : r.eval 1 = 0 := by
    have h5 := congrArg (eval 1) hr
    simp only [eval_sub, eval_pow, eval_one, eval_X, eval_mul, eval_C, sub_self, one_pow,
      zero_pow (Fact.out : p.Prime).ne_zero] at h5
    exact (mul_eq_zero.1 h5.symm).resolve_left hp
  obtain ⟨s, rfl⟩ := dvd_iff_isRoot.2 h4
  refine ⟨-s, ?_⟩
  rw [sub_eq_iff_eq_add] at hr
  rw [hr, map_one, map_natCast]
  ring

variable {p} {R : Type*} [CommRing R] {t : R}

/-- `(1 - t)ᵖ` is a multiple of `p (1 - t)` if `tᵖ = 1`: the inclusion `Iᵖ ⊆ p I` (Bredon,
*Introduction to Compact Transformation Groups*, p. 358). -/
theorem prime_mul_one_sub_dvd (ht : t ^ p = 1) : (p : R) * (1 - t) ∣ (1 - t) ^ p := by
  obtain ⟨s, hs⟩ := exists_one_sub_X_pow_prime p
  have h := congrArg (aeval t) hs
  simp only [map_pow, map_add, map_sub, map_one, aeval_X, map_mul, map_natCast, ht, sub_self,
    zero_add] at h
  exact ⟨aeval t s, by rw [h, mul_assoc]⟩

/-- `p (1 - t)` is a multiple of `(1 - t)ᵖ` if `tᵖ = 1`: the inclusion `p I ⊆ Iᵖ` (Bredon,
*Introduction to Compact Transformation Groups*, p. 358). -/
theorem one_sub_pow_prime_dvd (ht : t ^ p = 1) : (1 - t) ^ p ∣ (p : R) * (1 - t) := by
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1p : 1 ≤ p := (Fact.out : p.Prime).one_le
  obtain ⟨s, hs⟩ := exists_one_sub_X_pow_prime p
  -- division by `1 - X` and evaluation at `1` give `s(1) = -1`
  have h1 : (1 - X : ℤ[X]) ^ (p - 1) = ∑ i ∈ Finset.range p, X ^ i + (p : ℤ[X]) * s := by
    have h2 : (1 - X : ℤ[X]) ≠ 0 := by
      rw [sub_ne_zero]
      exact (fun h => by simpa using congrArg (eval 0) h)
    refine mul_left_cancel₀ h2 ?_
    rw [← pow_succ', Nat.sub_add_cancel h1p, hs, mul_add, ← geom_sum_mul_neg]
    ring
  have hs1 : s.eval 1 = -1 ∨ p = 1 := by
    by_cases hp1 : p = 1
    · exact .inr hp1
    · have h3 := congrArg (eval 1) h1
      simp only [eval_sub, eval_pow, eval_one, eval_X, eval_add, eval_mul, eval_natCast, sub_self,
        zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne h1p (Ne.symm hp1))), eval_finsetSum,
        one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h3
      exact .inl (mul_left_cancel₀ hp (by linear_combination -h3))
  have hs1 := hs1.resolve_right (Fact.out : p.Prime).ne_one
  obtain ⟨u, hu⟩ : (X - C 1 : ℤ[X]) ∣ s + 1 := dvd_iff_isRoot.2 (by
    simp [IsRoot, hs1])
  have h := congrArg (aeval t) hs
  have h' := congrArg (aeval t) hu
  simp only [map_pow, map_add, map_sub, map_one, aeval_X, map_mul, map_natCast, ht, sub_self,
    zero_add] at h h'
  set d := 1 - t
  set v := aeval t u
  -- `p d (1 + d v) = - dᵖ`
  have h3 : (p : R) * d * (1 - -(d * v)) = -d ^ p := by
    rw [h]
    linear_combination (p : R) * d * h'
  have h4 : d ^ p ∣ (p : R) * d * (1 - (-(d * v)) ^ p) := by
    rw [← mul_neg_geom_sum, ← mul_assoc, h3]
    exact ((dvd_refl _).neg_right).mul_right _
  have h5 : d ^ p ∣ (p : R) * d * (-(d * v)) ^ p := by
    rw [neg_pow, mul_pow]
    exact ⟨(p : R) * d * (-1) ^ p * v ^ p, by ring⟩
  have h6 := dvd_add h4 h5
  rwa [mul_sub, mul_one, sub_add_cancel] at h6

/-- `(1 - t)^(h (p - 1) + 1)` is a multiple of `pʰ (1 - t)` if `tᵖ = 1` (Bredon, *Introduction to
Compact Transformation Groups*, proof of Corollary VI.10.4, p. 358). -/
theorem prime_pow_mul_one_sub_dvd (ht : t ^ p = 1) (h : ℕ) :
    (p : R) ^ h * (1 - t) ∣ (1 - t) ^ (h * (p - 1) + 1) := by
  have h1p : 1 ≤ p := (Fact.out : p.Prime).one_le
  induction h with
  | zero => simp
  | succ h ih =>
    have e1 : (h + 1) * (p - 1) + 1 = h * (p - 1) + 1 + (p - 1) := by ring
    have e2 : (1 - t) * (1 - t) ^ (p - 1) = (1 - t) ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel h1p]
    rw [e1, pow_add (1 - t)]
    refine Dvd.dvd.trans ?_ (mul_dvd_mul_right ih ((1 - t) ^ (p - 1)))
    rw [mul_assoc, e2, pow_succ, mul_assoc]
    exact mul_dvd_mul_left _ (prime_mul_one_sub_dvd ht)

/-- `pʰ (1 - t)` is a multiple of `(1 - t)^(h (p - 1) + 1)` if `tᵖ = 1`. -/
theorem one_sub_pow_dvd_prime_pow_mul (ht : t ^ p = 1) (h : ℕ) :
    (1 - t) ^ (h * (p - 1) + 1) ∣ (p : R) ^ h * (1 - t) := by
  have h1p : 1 ≤ p := (Fact.out : p.Prime).one_le
  induction h with
  | zero => simp
  | succ h ih =>
    have e1 : (h + 1) * (p - 1) + 1 = h * (p - 1) + p := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel h1p).symm⟩
      rw [Nat.add_sub_cancel]
      ring
    rw [e1, pow_add]
    refine (mul_dvd_mul_left _ (one_sub_pow_prime_dvd ht)).trans ?_
    obtain ⟨c, hc⟩ := ih
    rw [pow_succ] at hc
    exact ⟨c, by rw [pow_succ (p : R)]; linear_combination (p : R) * hc⟩

/-- **Divisibility by powers of `p`.** Let `tᵖ = 1` for the prime number `p`. An element which is
divisible by `(1 - t)ⁿ` is divisible by `pʰ` for `h = [(n - 1)/(p - 1)]` (Bredon, *Introduction to
Compact Transformation Groups*, Corollary VI.10.4, p. 358). -/
theorem prime_pow_dvd_of_one_sub_pow_dvd (ht : t ^ p = 1) {n : ℕ} {a : R} (ha : (1 - t) ^ n ∣ a) :
    (p : R) ^ ((n - 1) / (p - 1)) ∣ a := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  refine ((Dvd.intro _ rfl).trans (prime_pow_mul_one_sub_dvd ht _)).trans
    ((pow_dvd_pow _ ?_).trans ha)
  have := Nat.div_mul_le_self (n - 1) (p - 1)
  omega

end Prime

/-! ### The ring `ℤ[t]/(1 - tᵖ)` -/

/-- The ring `ℤ[t]/(1 - tᵖ)`, the complex representation ring of the cyclic group of order `p`
(Bredon, *Introduction to Compact Transformation Groups*, p. 356). -/
abbrev CyclicRepRing (p : ℕ) : Type := ℤ[X] ⧸ Ideal.span {(1 - X ^ p : ℤ[X])}

namespace CyclicRepRing

variable (p : ℕ)

/-- The class of `t` in `ℤ[t]/(1 - tᵖ)`. -/
def gen : CyclicRepRing p := Ideal.Quotient.mk _ X

/-- `tᵖ = 1`. -/
theorem gen_pow : gen p ^ p = 1 := by
  have h : (Ideal.Quotient.mk (Ideal.span {(1 - X ^ p : ℤ[X])})) (1 - X ^ p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [map_sub, map_one, map_pow, sub_eq_zero] at h
  exact h.symm

/-- The augmentation `ℤ[t]/(1 - tᵖ) → ℤ`, `t ↦ 1`, which assigns to a representation its
dimension. -/
def augmentation : CyclicRepRing p →+* ℤ :=
  Ideal.Quotient.lift _ (evalRingHom 1) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp

@[simp]
theorem augmentation_gen : augmentation p (gen p) = 1 := by
  rw [gen, augmentation, Ideal.Quotient.lift_mk, coe_evalRingHom, eval_X]

variable {p}

/-- **The augmentation ideal** of `ℤ[t]/(1 - tᵖ)` is generated by `1 - t` (Bredon, *Introduction to
Compact Transformation Groups*, p. 356). -/
theorem one_sub_gen_dvd_iff (a : CyclicRepRing p) : 1 - gen p ∣ a ↔ augmentation p a = 0 := by
  constructor
  · rintro ⟨b, rfl⟩
    simp
  · obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    intro h
    rw [augmentation, Ideal.Quotient.lift_mk, coe_evalRingHom] at h
    obtain ⟨r, rfl⟩ := dvd_iff_isRoot.2 h
    refine ⟨-Ideal.Quotient.mk _ r, ?_⟩
    rw [map_mul, map_sub, map_one, map_one, gen]
    ring

/-- An element of the augmentation ideal which is annihilated by `1 - t` is zero. -/
theorem eq_zero_of_one_sub_gen_mul [NeZero p] {a : CyclicRepRing p} (ha : augmentation p a = 0)
    (h : (1 - gen p) * a = 0) : a = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  have h1 : (Ideal.Quotient.mk (Ideal.span {(1 - X ^ p : ℤ[X])})) ((1 - X) * q) = 0 := by
    rw [map_mul, map_sub, map_one]
    exact h
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
  have h2 : (1 - X : ℤ[X]) ≠ 0 := by
    rw [sub_ne_zero]
    exact (fun h => by simpa using congrArg (eval 0) h)
  have hq : q = (∑ i ∈ Finset.range p, X ^ i) * g := by
    refine mul_left_cancel₀ h2 ?_
    rw [hg, ← geom_sum_mul_neg]
    ring
  rw [augmentation, Ideal.Quotient.lift_mk, coe_evalRingHom, hq, eval_mul, eval_finsetSum] at ha
  simp only [eval_pow, eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at ha
  have hg1 : g.eval 1 = 0 :=
    (mul_eq_zero.1 ha).resolve_left (Int.natCast_ne_zero.2 (NeZero.ne p))
  obtain ⟨r, rfl⟩ := dvd_iff_isRoot.2 hg1
  refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨-r, ?_⟩)
  rw [hq, ← geom_sum_mul_neg, map_one]
  ring

/-- An element of the augmentation ideal which is annihilated by a power of `1 - t` is zero. -/
theorem eq_zero_of_one_sub_gen_pow_mul [NeZero p] {a : CyclicRepRing p}
    (ha : augmentation p a = 0) (i : ℕ) (h : (1 - gen p) ^ i * a = 0) : a = 0 := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    refine ih (eq_zero_of_one_sub_gen_mul (by rw [map_mul, ha, mul_zero]) ?_)
    rw [← mul_assoc, ← pow_succ', h]

/-- **A criterion for divisibility by `(1 - t)ⁿ`.** Let `p` be a prime number, `φ` an element of
`ℤ[t]/(1 - tᵖ)` of augmentation zero, `n ≥ 1` and `n + i = h (p - 1) + 1`. Then `φ` is divisible by
`(1 - t)ⁿ` if and only if `(1 - t)ⁱ φ` is divisible by `pʰ` (Bredon, *Introduction to Compact
Transformation Groups*, Remarks after Corollary VI.10.4, p. 358). -/
theorem one_sub_pow_dvd_iff [Fact p.Prime] {φ : CyclicRepRing p} (hφ : augmentation p φ = 0)
    {n i h : ℕ} (hn : 1 ≤ n) (hni : n + i = h * (p - 1) + 1) :
    (1 - gen p) ^ n ∣ φ ↔ (p : CyclicRepRing p) ^ h ∣ (1 - gen p) ^ i * φ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne p)
  constructor
  · rintro ⟨ψ, rfl⟩
    rw [← mul_assoc, ← pow_add, add_comm i, hni]
    exact ((Dvd.intro _ rfl).trans (prime_pow_mul_one_sub_dvd (gen_pow p) h)).mul_right _
  · rintro ⟨ψ, hψ⟩
    have h1 : augmentation p ψ = 0 := by
      have h2 := congrArg (augmentation p) hψ
      rw [map_mul, map_mul, hφ, mul_zero, map_pow, map_natCast] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hp)
    obtain ⟨χ, rfl⟩ := (one_sub_gen_dvd_iff ψ).2 h1
    obtain ⟨c, hc⟩ := one_sub_pow_dvd_prime_pow_mul (gen_pow p) h
    rw [← mul_assoc, hc, ← hni, add_comm, pow_add, mul_assoc, mul_assoc] at hψ
    refine ⟨c * χ, sub_eq_zero.1 (eq_zero_of_one_sub_gen_pow_mul ?_ i ?_)⟩
    · rw [map_sub, hφ, map_mul, map_pow, map_sub, map_one, augmentation_gen, sub_self,
        zero_pow (by omega), zero_mul, sub_zero]
    · rw [mul_sub, hψ, sub_self]

end CyclicRepRing

end TopComb.KTheory
