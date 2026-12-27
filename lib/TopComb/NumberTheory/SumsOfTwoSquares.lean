module

public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.SumTwoSquares

@[expose] public section

/-!
# The number of representations as a sum of two squares

* `TopComb.finite_sq_add_sq`: a natural number has only finitely many representations
  `x² + y² = m` with integers `x`, `y`.
* `TopComb.two_mul_ncard_sq_add_sq_le`: if `p` is a prime with `p % 4 = 1` that does not divide `m`,
  then `p m` has at least twice as many representations as `m`.
* `TopComb.two_pow_card_le_ncard_sq_add_sq`: a product of `r` different primes of the form `4 k + 1`
  has at least `2^r` representations.

The representations of `m` are the Gaussian integers of norm `m`. For `p = α ᾱ` the representations
`z` of `m` give the representations `z α` and `z ᾱ` of `p m`. These are different, since `α` and `ᾱ`
are relatively prime and `p` does not divide the norm of `z`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Lemma 4.2.3.
-/

namespace TopComb

/-- A natural number is a sum of the squares of two integers in finitely many ways. -/
theorem finite_sq_add_sq (m : ℕ) : {q : ℤ × ℤ | q.1 ^ 2 + q.2 ^ 2 = m}.Finite := by
  refine ((Set.finite_Icc (-(m : ℤ)) m).prod (Set.finite_Icc (-(m : ℤ)) m)).subset ?_
  rintro ⟨x, y⟩ (h : x ^ 2 + y ^ 2 = m)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> nlinarith

/-- The two factors of a prime `p` with `p % 4 = 1` in the Gaussian integers have no common
divisor. -/
private theorem isCoprime_of_sq_add_sq {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = p) : IsCoprime (⟨a, b⟩ : GaussianInt) ⟨a, -b⟩ := by
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have h2 : ¬ (p : ℤ) ∣ 2 * a := by
    intro h
    rcases hpi.dvd_or_dvd h with h | h
    · have := Nat.le_of_dvd two_pos (Int.natCast_dvd_natCast.1 h)
      have := hp.two_le
      omega
    · -- then `p²` divides `a²`, and `a = 0`
      obtain ⟨c, rfl⟩ := h
      have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
      rcases eq_or_ne c 0 with rfl | hc
      · have hb : b ^ 2 = p := by linarith
        exact hpi.not_isSquare ⟨b, by rw [← hb, sq]⟩
      · have h0 : 0 < c ^ 2 := by positivity
        have h1 : 1 ≤ c ^ 2 := h0
        have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (p : ℤ))
        nlinarith [sq_nonneg b]
  obtain ⟨u, v, huv⟩ := (hpi.coprime_iff_not_dvd.2 h2)
  -- `u p + v (2 a) = 1`
  refine ⟨⟨v, 0⟩ + ⟨u, 0⟩ * ⟨a, -b⟩, ⟨v, 0⟩, ?_⟩
  apply Zsqrtd.ext
  · simp
    linear_combination huv + u * hab
  · simp
    ring

/-- **Twice as many representations**: if `p` is a prime with `p % 4 = 1` that does not divide `m`,
then `p m` has at least twice as many representations as a sum of two squares as `m`. -/
theorem two_mul_ncard_sq_add_sq_le {p m : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (hpm : ¬ p ∣ m) :
    2 * {q : ℤ × ℤ | q.1 ^ 2 + q.2 ^ 2 = m}.ncard ≤
      {q : ℤ × ℤ | q.1 ^ 2 + q.2 ^ 2 = (p * m : ℕ)}.ncard := by
  have := Fact.mk hp
  obtain ⟨a', b', hab'⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a ^ 2 + b ^ 2 = p := ⟨a', b', by exact_mod_cast hab'⟩
  set R := {q : ℤ × ℤ | q.1 ^ 2 + q.2 ^ 2 = m} with hR
  -- multiplication by a factor of `p`
  let f (b : ℤ) (q : ℤ × ℤ) : ℤ × ℤ := (q.1 * a - q.2 * b, q.1 * b + q.2 * a)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hinj (b : ℤ) (hab : a ^ 2 + b ^ 2 = p) : Function.Injective (f b) := by
    intro q q' h
    have h1 : q.1 * a - q.2 * b = q'.1 * a - q'.2 * b := congrArg Prod.fst h
    have h2 : q.1 * b + q.2 * a = q'.1 * b + q'.2 * a := congrArg Prod.snd h
    refine Prod.ext (mul_right_cancel₀ hp0 ?_) (mul_right_cancel₀ hp0 ?_)
    · rw [← hab]
      linear_combination a * h1 + b * h2
    · rw [← hab]
      linear_combination a * h2 - b * h1
  have hab2 : a ^ 2 + (-b) ^ 2 = p := by rw [neg_sq, hab]
  have hdisj : Disjoint (f b '' R) (f (-b) '' R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, -, rfl⟩ ⟨q', hq', h⟩
    have h1 : q'.1 * a - q'.2 * (-b) = q.1 * a - q.2 * b := congrArg Prod.fst h
    have h2 : q'.1 * (-b) + q'.2 * a = q.1 * b + q.2 * a := congrArg Prod.snd h
    have h3 : (⟨a, b⟩ : GaussianInt) ∣ ⟨q'.1, q'.2⟩ * ⟨a, -b⟩ := by
      refine ⟨⟨q.1, q.2⟩, Zsqrtd.ext ?_ ?_⟩
      · simp
        linear_combination h1
      · simp
        linear_combination h2
    obtain ⟨c, hc⟩ := (isCoprime_of_sq_add_sq hp hp1 hab).dvd_of_dvd_mul_right h3
    have h4 := congrArg Zsqrtd.norm hc
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_def, Zsqrtd.norm_def] at h4
    refine hpm (Int.natCast_dvd_natCast.1 ⟨c.norm, ?_⟩)
    have hq' : q'.1 ^ 2 + q'.2 ^ 2 = m := hq'
    dsimp only at h4
    rw [← hq', ← hab]
    linear_combination h4
  have hsub : f b '' R ∪ f (-b) '' R ⊆ {q : ℤ × ℤ | q.1 ^ 2 + q.2 ^ 2 = (p * m : ℕ)} := by
    have key (b : ℤ) (hab : a ^ 2 + b ^ 2 = p) :
        f b '' R ⊆ {q : ℤ × ℤ | q.1 ^ 2 + q.2 ^ 2 = (p * m : ℕ)} := by
      rintro _ ⟨q, hq, rfl⟩
      have hq : q.1 ^ 2 + q.2 ^ 2 = m := hq
      change (q.1 * a - q.2 * b) ^ 2 + (q.1 * b + q.2 * a) ^ 2 = (p * m : ℕ)
      push_cast
      rw [← hq, ← hab]
      ring
    exact Set.union_subset (key b hab) (key (-b) hab2)
  calc 2 * R.ncard = (f b '' R).ncard + (f (-b) '' R).ncard := by
        rw [Set.ncard_image_of_injective _ (hinj b hab), Set.ncard_image_of_injective _
          (hinj (-b) hab2), two_mul]
    _ = (f b '' R ∪ f (-b) '' R).ncard := (Set.ncard_union_eq hdisj
        ((finite_sq_add_sq m).image _) ((finite_sq_add_sq m).image _)).symm
    _ ≤ _ := Set.ncard_le_ncard hsub (finite_sq_add_sq _)

/-- **Many representations as a sum of two squares** (J. Matoušek, *Lectures on Discrete Geometry*,
Lemma 4.2.3): the product of `r` different primes of the form `4 k + 1` is a sum of the squares of
two integers in at least `2^r` ways. The order and the signs are taken into account. -/
theorem two_pow_card_le_ncard_sq_add_sq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 1) :
    2 ^ S.card ≤ {q : ℤ × ℤ | q.1 ^ 2 + q.2 ^ 2 = (∏ p ∈ S, p : ℕ)}.ncard := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine (Set.ncard_pos (finite_sq_add_sq _)).2 ⟨(1, 0), ?_⟩
    simp
  | insert p S hpS ih =>
    have hp := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime ∧ q % 4 = 1 := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.card_insert_of_notMem hpS, Finset.prod_insert hpS, pow_succ, mul_comm]
    refine (Nat.mul_le_mul_left 2 (ih hS')).trans (two_mul_ncard_sq_add_sq_le hp.1 hp.2 fun h => ?_)
    obtain ⟨q, hq, hpq⟩ := (hp.1.prime.dvd_finsetProd_iff _).1 h
    exact hpS ((Nat.prime_dvd_prime_iff_eq hp.1 (hS' q hq).1).1 hpq ▸ hq)

end TopComb
