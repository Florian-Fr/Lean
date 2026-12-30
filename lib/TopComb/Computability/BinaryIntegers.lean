module

public import TopComb.TropicalConvexity.ColorfulProgramNPComplete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision
import all TopComb.TropicalConvexity.ColorfulProgramNPComplete

/-!
# Polynomial-time arithmetic on integers and rational numbers in binary

Integers have the encoding `TopComb.TropicalConvexity.encInt` by the sign and the binary digits of
the absolute value. A rational number is encoded by the numerator and the denominator in lowest
terms, so the length of the code is proportional to the number of binary digits of the two numbers.

* `TopComb.Computability.computableInPolyTime_int_add`, `computableInPolyTime_int_mul`,
  `computableInPolyTime_int_neg`, `computableInPolyTime_int_lt`: arithmetic and comparison.
* `TopComb.Computability.computableInPolyTime_finset_sum`, `computableInPolyTime_finset_prod`: sums
  and products with a fixed number of terms.
* `TopComb.Computability.computableInPolyTime_list_sum`: sums of lists of integers.
* `TopComb.Computability.computableInPolyTime_gcd`: the greatest common divisor, by the Euclidean
  algorithm.
* `TopComb.Computability.encRat`, `computableInPolyTime_mkRat`: rational numbers.
-/

@[expose] public section

open Turing.MultiTapeTM TopComb.TropicalConvexity

namespace TopComb.Computability

variable {α : Type} {enc : α ↪ List Bool}

/-! ### Integers -/

/-- An integer function is polynomial-time if its sign and its absolute value are. -/
theorem computableInPolyTime_int_of_sign_natAbs {f : α → ℤ}
    (h1 : ComputableInPolyTime (fun a => decide (f a < 0)) enc encBool)
    (h2 : ComputableInPolyTime (fun a => (f a).natAbs) enc encNat) :
    ComputableInPolyTime f enc encInt :=
  (h1.prod h2).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_int_isNeg {f : α → ℤ} (hf : ComputableInPolyTime f enc encInt) :
    ComputableInPolyTime (fun a => decide (f a < 0)) enc encBool :=
  (ComputableInPolyTime.fst encBool encNat).comp (hf.of_enc_eq fun _ => rfl)

@[fun_prop]
theorem computableInPolyTime_int_natAbs {f : α → ℤ} (hf : ComputableInPolyTime f enc encInt) :
    ComputableInPolyTime (fun a => (f a).natAbs) enc encNat :=
  (ComputableInPolyTime.snd encBool encNat).comp
    (g := fun a => (decide (f a < 0), (f a).natAbs)) (hf.of_enc_eq fun _ => rfl)

/-- A natural number as an integer. -/
@[fun_prop]
theorem computableInPolyTime_int_natCast {f : α → ℕ} (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => (f a : ℤ)) enc encInt := by
  refine computableInPolyTime_int_of_sign_natAbs ?_ (by simpa using hf)
  have h (a : α) : decide ((f a : ℤ) < 0) = false := decide_eq_false (by omega)
  simpa only [h] using ComputableInPolyTime.const (encIn := enc) (encOut := encBool) false

@[fun_prop]
theorem computableInPolyTime_int_neg {f : α → ℤ} (hf : ComputableInPolyTime f enc encInt) :
    ComputableInPolyTime (fun a => -f a) enc encInt := by
  refine computableInPolyTime_int_of_sign_natAbs ?_
    (by simpa only [Int.natAbs_neg] using computableInPolyTime_int_natAbs hf)
  have h : (fun a => decide (-f a < 0)) = fun a =>
      !decide (f a < 0) && decide (0 < (f a).natAbs) := by
    funext a
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  rw [h]
  fun_prop

/-- Addition of integers in binary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_int_add {f g : α → ℤ} (hf : ComputableInPolyTime f enc encInt)
    (hg : ComputableInPolyTime g enc encInt) :
    ComputableInPolyTime (fun a => f a + g a) enc encInt := by
  refine computableInPolyTime_int_of_sign_natAbs ?_ ?_
  · have h : (fun a => decide (f a + g a < 0)) = fun a =>
        (decide (f a < 0) && decide (g a < 0)) ||
          ((decide (f a < 0) && decide ((g a).natAbs < (f a).natAbs)) ||
            (decide (g a < 0) && decide ((f a).natAbs < (g a).natAbs))) := by
      funext a
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
    rw [h]
    fun_prop
  · have h : (fun a => (f a + g a).natAbs) = fun a =>
        if (decide (f a < 0) == decide (g a < 0)) then (f a).natAbs + (g a).natAbs
        else ((f a).natAbs - (g a).natAbs) + ((g a).natAbs - (f a).natAbs) := by
      funext a
      by_cases h1 : f a < 0 <;> by_cases h2 : g a < 0 <;>
        simp only [h1, h2, decide_true, decide_false, beq_self_eq_true, ite_true,
          Bool.true_beq, Bool.false_beq, Bool.not_true, Bool.false_eq_true, ite_false] <;> omega
    rw [h]
    exact (ComputableInPolyTime.beq (computableInPolyTime_int_isNeg hf)
      (computableInPolyTime_int_isNeg hg)).ite' (by fun_prop) (by fun_prop)

@[fun_prop]
theorem computableInPolyTime_int_lt {f g : α → ℤ} (hf : ComputableInPolyTime f enc encInt)
    (hg : ComputableInPolyTime g enc encInt) :
    ComputableInPolyTime (fun a => decide (f a < g a)) enc encBool := by
  have h : (fun a => decide (f a < g a)) = fun a => !decide (g a ≤ f a) := by
    funext a
    rw [← decide_not]
    exact decide_eq_decide.2 not_le.symm
  rw [h]
  have := computableInPolyTime_decide_int_le hg hf
  fun_prop

/-- Multiplication of integers in binary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_int_mul {f g : α → ℤ} (hf : ComputableInPolyTime f enc encInt)
    (hg : ComputableInPolyTime g enc encInt) :
    ComputableInPolyTime (fun a => f a * g a) enc encInt := by
  refine computableInPolyTime_int_of_sign_natAbs ?_ (by simp only [Int.natAbs_mul]; fun_prop)
  have h (a : α) : f a * g a < 0 ↔ (f a < 0 ∧ 0 < g a) ∨ (g a < 0 ∧ 0 < f a) := by
    rw [mul_neg_iff]
    tauto
  simp only [h]
  fun_prop

/-! ### Sums and products of a fixed number of terms -/

/-- A sum of a fixed number of integers. -/
theorem computableInPolyTime_finset_sum {ι : Type*} (s : Finset ι) {f : α → ι → ℤ}
    (hf : ∀ i ∈ s, ComputableInPolyTime (fun a => f a i) enc encInt) :
    ComputableInPolyTime (fun a => ∑ i ∈ s, f a i) enc encInt := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ComputableInPolyTime.const (encIn := enc) (encOut := encInt) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact computableInPolyTime_int_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- A product of a fixed number of integers. -/
theorem computableInPolyTime_finset_prod {ι : Type*} (s : Finset ι) {f : α → ι → ℤ}
    (hf : ∀ i ∈ s, ComputableInPolyTime (fun a => f a i) enc encInt) :
    ComputableInPolyTime (fun a => ∏ i ∈ s, f a i) enc encInt := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ComputableInPolyTime.const (encIn := enc) (encOut := encInt) 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact computableInPolyTime_int_mul (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-! ### Sums and products of lists -/

theorem length_encInt (z : ℤ) : (encInt z).length = 3 + z.natAbs.size := by
  simp [encInt, Nat.size_eq_bits_len]
  omega

/-- The sum of a list of integers in binary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_list_sum {f : α → List ℤ}
    (hf : ComputableInPolyTime f enc (encList encInt)) :
    ComputableInPolyTime (fun a => (f a).sum) enc encInt := by
  have h := ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encInt)
    (encL := encList encInt) (encB := encInt) (par := fun l : List ℤ => l) (list := fun l => l)
    (step := fun _ s a => s + a) ComputableInPolyTime.id' ComputableInPolyTime.id'
    (ComputableInPolyTime.const 0) (by fun_prop)
    (growth := fun l => (encList encInt l).length + 1) (.add .self (.const 1))
    (fun l s a ha => by
      have h1 := length_le_encList_of_mem encInt ha
      rw [length_encInt] at h1 ⊢
      rw [length_encInt]
      have h2 := Nat.size_le_size (Int.natAbs_add_le s a)
      have h3 := Nat.size_add_le s.natAbs a.natAbs
      omega)
  simp only [← List.sum_eq_foldl] at h
  exact h.comp hf

/-- The product of a list of natural numbers in binary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_list_prod {f : α → List ℕ}
    (hf : ComputableInPolyTime f enc (encList encNat)) :
    ComputableInPolyTime (fun a => (f a).prod) enc encNat := by
  have h := ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encNat)
    (encL := encList encNat) (encB := encNat) (par := fun l : List ℕ => l) (list := fun l => l)
    (step := fun _ s a => s * a) ComputableInPolyTime.id' ComputableInPolyTime.id'
    (ComputableInPolyTime.const 1) (by fun_prop)
    (growth := fun l => (encList encNat l).length) .self
    (fun l s a ha => by
      have h1 := length_le_encList_of_mem encNat ha
      simp only [encNat_apply, Nat.size_eq_bits_len] at h1 ⊢
      have h2 := Nat.size_mul_le s a
      omega)
  simp only [← List.prod_eq_foldl] at h
  exact h.comp hf

/-! ### The greatest common divisor -/

/-- A step of the Euclidean algorithm. -/
def gcdStep (p : ℕ × ℕ) : ℕ × ℕ := if p.2 = 0 then p else (p.2, p.1 % p.2)

theorem gcd_gcdStep (p : ℕ × ℕ) : (gcdStep p).1.gcd (gcdStep p).2 = p.1.gcd p.2 := by
  unfold gcdStep
  split_ifs with h
  · rfl
  · rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

/-- After `2 n` steps the second number is `0` if it was smaller than `2 ^ n`. -/
theorem gcdStep_iterate_snd (n : ℕ) (p : ℕ × ℕ) (h : p.2 < 2 ^ n) :
    ((gcdStep^[2 * n]) p).2 = 0 := by
  have h0 (p : ℕ × ℕ) (hp : p.2 = 0) (m : ℕ) : (gcdStep^[m]) p = p :=
    Function.iterate_fixed (by simp [gcdStep, hp]) m
  induction n generalizing p with
  | zero =>
    have : p.2 = 0 := by simpa using h
    simpa using this
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, Function.iterate_add_apply]
    refine ih _ ?_
    by_cases h1 : p.2 = 0
    · rw [h0 p h1, h1]
      positivity
    by_cases h2 : p.1 % p.2 = 0
    · simp [gcdStep, h1, h2]
    · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
        gcdStep, h1, h2, ite_false]
      have h3 := Nat.mod_lt p.1 (Nat.pos_of_ne_zero h1)
      have h4 := Nat.mod_lt p.2 (Nat.pos_of_ne_zero h2)
      have h5 := Nat.div_add_mod p.2 (p.1 % p.2)
      have h6 : 1 ≤ p.2 / (p.1 % p.2) := (Nat.one_le_div_iff (Nat.pos_of_ne_zero h2)).2 h3.le
      have h7 := Nat.mul_le_mul_left (p.1 % p.2) h6
      rw [pow_succ] at h
      omega

theorem gcd_eq_iterate (p : ℕ × ℕ) : p.1.gcd p.2 = ((gcdStep^[2 * p.2.size]) p).1 := by
  have h1 := gcdStep_iterate_snd p.2.size p (Nat.lt_size_self _)
  have h2 (n : ℕ) : ((gcdStep^[n]) p).1.gcd ((gcdStep^[n]) p).2 = p.1.gcd p.2 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', gcd_gcdStep, ih]
  rw [← h2 (2 * p.2.size), h1, Nat.gcd_zero_right]

/-- The greatest common divisor of numbers in binary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_gcd {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => (f a).gcd (g a)) enc encNat := by
  have hstep : ComputableInPolyTime gcdStep (encPair encNat encNat) (encPair encNat encNat) := by
    have := ComputableInPolyTime.binary_mod
    unfold gcdStep
    fun_prop
  have hle (p : ℕ × ℕ) (i : ℕ) : ((gcdStep^[i]) p).1 ≤ max p.1 p.2 ∧
      ((gcdStep^[i]) p).2 ≤ max p.1 p.2 := by
    induction i with
    | zero => exact ⟨le_max_left _ _, le_max_right _ _⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      set q := (gcdStep^[i]) p
      unfold gcdStep
      split_ifs with h
      · exact ih
      · exact ⟨ih.2, (Nat.mod_le _ _).trans ih.1⟩
  have h : ComputableInPolyTime (fun p : ℕ × ℕ => (gcdStep^[2 * p.2.size]) p)
      (encPair encNat encNat) (encPair encNat encNat) := by
    refine ComputableInPolyTime.iterate (init := fun p => p) (by fun_prop)
      ComputableInPolyTime.id' hstep
      (bound := fun p => 3 * (encPair encNat encNat p).length + 1)
      (((PolyBounded.const 3).mul .self).add (.const 1)) fun p i _ => ?_
    have h1 := hle p i
    have h2 : (max p.1 p.2).size ≤ p.1.size + p.2.size := by
      rcases le_total p.1 p.2 with h | h <;> simp [h]
    have h3 := (Nat.size_le_size h1.1).trans h2
    have h4 := (Nat.size_le_size h1.2).trans h2
    simp only [length_encPair, encNat_apply, Nat.size_eq_bits_len]
    omega
  refine (h.fst'.comp (hf.prod hg)).of_enc_eq fun a => ?_
  rw [Function.comp_apply, gcd_eq_iterate (f a, g a)]

/-! ### Rational numbers -/

/-- The binary encoding of rational numbers by the numerator and the positive denominator in lowest
terms. The length of the code is, up to a constant factor and summand, the sum of the numbers of
binary digits of the numerator and the denominator. -/
def encRat : ℚ ↪ List Bool :=
  ⟨fun q => encPair encInt encNat (q.num, q.den), fun a b h => by
    have h1 := (encPair encInt encNat).injective h
    exact Rat.ext (congrArg Prod.fst h1) (congrArg Prod.snd h1)⟩

@[fun_prop]
theorem computableInPolyTime_rat_num {f : α → ℚ} (hf : ComputableInPolyTime f enc encRat) :
    ComputableInPolyTime (fun a => (f a).num) enc encInt :=
  (ComputableInPolyTime.fst encInt encNat).comp
    (g := fun a => ((f a).num, (f a).den)) (hf.of_enc_eq fun _ => rfl)

@[fun_prop]
theorem computableInPolyTime_rat_den {f : α → ℚ} (hf : ComputableInPolyTime f enc encRat) :
    ComputableInPolyTime (fun a => (f a).den) enc encNat :=
  (ComputableInPolyTime.snd encInt encNat).comp
    (g := fun a => ((f a).num, (f a).den)) (hf.of_enc_eq fun _ => rfl)

/-- Division of natural numbers in binary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_nat_div {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => f a / g a) enc encNat :=
  ComputableInPolyTime.binary_div.comp (hf.prod hg)

/-- The quotient of an integer by a positive natural number, as a rational number in lowest terms,
is polynomial-time. -/
theorem computableInPolyTime_mkRat {f : α → ℤ} {g : α → ℕ} (hg0 : ∀ a, g a ≠ 0)
    (hf : ComputableInPolyTime f enc encInt) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => mkRat (f a) (g a)) enc encRat := by
  have h1 : ComputableInPolyTime (fun a => (f a) / (((f a).natAbs.gcd (g a) : ℕ) : ℤ)) enc
      encInt := by
    have h (a : α) : (f a) / (((f a).natAbs.gcd (g a) : ℕ) : ℤ) =
        if decide (f a < 0) then -(((f a).natAbs / (f a).natAbs.gcd (g a) : ℕ) : ℤ)
        else (((f a).natAbs / (f a).natAbs.gcd (g a) : ℕ) : ℤ) := by
      have hd : (((f a).natAbs.gcd (g a) : ℕ) : ℤ) ∣ ((f a).natAbs : ℤ) :=
        Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
      by_cases h0 : f a < 0
      · simp only [h0, decide_true, ite_true]
        rw [Int.natCast_div, ← Int.neg_ediv_of_dvd hd]
        congr 1
        omega
      · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
        rw [Int.natCast_div]
        congr 1
        omega
    simp only [h]
    fun_prop
  have h2 : ComputableInPolyTime (fun a => g a / (f a).natAbs.gcd (g a)) enc encNat := by
    fun_prop
  refine (h1.prod h2).of_enc_eq fun a => ?_
  change encPair encInt encNat ((mkRat (f a) (g a)).num, (mkRat (f a) (g a)).den) = _
  congr 2
  · rw [Rat.num_mkRat, ite_eq_right (hg0 a)]
    rw [Nat.gcd_comm]
  · rw [Rat.den_mkRat, ite_eq_right (hg0 a)]
    rw [Nat.gcd_comm]

end TopComb.Computability
