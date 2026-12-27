module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dense triple systems without complete subsystems

Divide a finite set into three classes `V 0`, `V 1`, `V 2` of almost equal sizes. Consider the
triples with one element in each class and the triples with two elements in `V i` and one element in
`V (i + 1)`, where the indices are taken modulo `3`. No four elements have the property that all
four triples among them are of this kind. For every `n` the number of these triples is at least
`5 / 9` of the number `C(n, 3)` of all triples.

* `TopComb.card_filter_color_eq`: the number of sets with a prescribed number of elements in each
  class.
* `TopComb.cyclicTriples`: the triple system.
* `TopComb.not_powersetCard_subset_cyclicTriples`: it contains no complete system on four elements.
* `TopComb.exists_dense_triples`: on every finite set there is a system of at least `5 / 9` of all
  triples without a complete system on four elements.

This is P. Turán's construction. It is a conjecture of Turán that it is the largest one.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 9.2.
-/

@[expose] public section

open Finset

namespace TopComb

variable {V : Type*} [DecidableEq V]

section Colors

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Sets `P i` of elements of color `i` are the color classes of their union. -/
private theorem filter_biUnion_color {χ : V → κ} {P : κ → Finset V}
    (hP : ∀ i, ∀ x ∈ P i, χ x = i) (i : κ) : {x ∈ univ.biUnion P | χ x = i} = P i := by
  ext x
  simp only [mem_filter, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, hj⟩, rfl⟩
    rwa [hP j x hj]
  · exact fun hx => ⟨⟨i, hx⟩, hP i x hx⟩

/-- Let the elements of `V` be colored. The number of subsets with `m i` elements of color `i` for
each `i` is the product of the binomial coefficients `C(|V i|, m i)`, where `V i` is the set of the
elements of color `i`. -/
theorem card_filter_color_eq [Fintype V] (χ : V → κ) (m : κ → ℕ) :
    #{S : Finset V | ∀ i, #{x ∈ S | χ x = i} = m i} = ∏ i, (#{x | χ x = i}).choose (m i) := by
  have h : ∏ i, (#{x | χ x = i}).choose (m i) =
      #(Fintype.piFinset fun i => powersetCard (m i) ({x | χ x = i} : Finset V)) := by
    simp [Fintype.card_piFinset]
  rw [h]
  have hP : ∀ P ∈ Fintype.piFinset fun i => powersetCard (m i) ({x | χ x = i} : Finset V),
      ∀ i, ∀ x ∈ P i, χ x = i := fun P hP i x hx =>
    (mem_filter.1 ((mem_powersetCard.1 (Fintype.mem_piFinset.1 hP i)).1 hx)).2
  refine card_nbij' (fun S i => {x ∈ S | χ x = i}) (fun P => univ.biUnion P) ?_ ?_ ?_ ?_
  · intro S hS
    refine mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_powersetCard.2 ⟨?_, ?_⟩)
    · exact filter_subset_filter _ (subset_univ S)
    · exact (mem_filter.1 (mem_coe.1 hS)).2 i
  · intro P hP'
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun i => ?_⟩)
    rw [filter_biUnion_color (hP P hP')]
    exact (mem_powersetCard.1 (Fintype.mem_piFinset.1 (mem_coe.1 hP') i)).2
  · intro S _
    ext x
    simp
  · intro P hP'
    funext i
    exact filter_biUnion_color (hP P hP') i

/-- A set with at least `m i` elements of each color `i` has a subset with exactly `m i` elements of
each color `i`. -/
theorem exists_subset_card_color_eq (χ : V → κ) {T : Finset V} {m : κ → ℕ}
    (h : ∀ i, m i ≤ #{x ∈ T | χ x = i}) : ∃ S ⊆ T, ∀ i, #{x ∈ S | χ x = i} = m i := by
  choose P hP hPc using fun i => exists_subset_card_eq (h i)
  refine ⟨univ.biUnion P, biUnion_subset.2 fun i _ => (hP i).trans (filter_subset _ _),
    fun i => ?_⟩
  rw [filter_biUnion_color fun i x hx => (mem_filter.1 (hP i hx)).2, hPc]

omit [DecidableEq V] in
/-- The number of elements of a set is the sum of the numbers of its elements of the different
colors. -/
private theorem card_eq_sum_card_color (χ : V → κ) (S : Finset V) :
    #S = ∑ i, #{x ∈ S | χ x = i} :=
  card_eq_sum_card_fiberwise fun _ _ => mem_coe.2 (mem_univ _)

omit [DecidableEq V] in
/-- There is a coloring with prescribed sizes of the color classes. -/
theorem exists_coloring_card_eq [Fintype V] (a : κ → ℕ) (ha : ∑ i, a i = Fintype.card V) :
    ∃ χ : V → κ, ∀ i, #{x | χ x = i} = a i := by
  let e : V ≃ Σ i, Fin (a i) := Fintype.equivOfCardEq (by simp [ha])
  refine ⟨fun x => (e x).1, fun i => ?_⟩
  have h : #{x | (e x).1 = i} = #((univ : Finset (Fin (a i))).map 
      (Function.Embedding.sigmaMk (β := fun i => Fin (a i)) i)) := by
    refine card_equiv e fun x => ?_
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.sigmaMk_apply]
    constructor
    · rintro rfl
      exact ⟨(e x).2, rfl⟩
    · rintro ⟨y, hy⟩
      rw [← hy]
  rw [h, card_map, card_univ, Fintype.card_fin]

end Colors

/-- The numbers of elements in the three classes, for the triples of the system `cyclicTriples`: one
element in each class, or two elements in a class and one element in the following class. -/
def cyclicTypes : Finset (Fin 3 → ℕ) := {![1, 1, 1], ![2, 1, 0], ![0, 2, 1], ![1, 0, 2]}

variable [Fintype V]

/-- The triples with one element in each of the three color classes, or with two elements of color
`i` and one element of color `i + 1`, where the colors are taken modulo `3`. -/
def cyclicTriples (χ : V → Fin 3) : Finset (Finset V) :=
  {S | (fun i => #{x ∈ S | χ x = i}) ∈ cyclicTypes}

omit [DecidableEq V] in
theorem mem_cyclicTriples {χ : V → Fin 3} {S : Finset V} :
    S ∈ cyclicTriples χ ↔ (fun i => #{x ∈ S | χ x = i}) ∈ cyclicTypes := by
  simp [cyclicTriples]

omit [DecidableEq V] in
/-- The members of `cyclicTriples χ` have three elements. -/
theorem card_of_mem_cyclicTriples {χ : V → Fin 3} {S : Finset V} (hS : S ∈ cyclicTriples χ) :
    #S = 3 := by
  have h : ∀ m ∈ cyclicTypes, ∑ i, m i = 3 := by decide
  rw [card_eq_sum_card_color χ S]
  exact h _ (mem_cyclicTriples.1 hS)

/-- The number of the triples in terms of the sizes `a`, `b`, `c` of the color classes. -/
theorem card_cyclicTriples (χ : V → Fin 3) {a b c : ℕ} (ha : #{x | χ x = 0} = a)
    (hb : #{x | χ x = 1} = b) (hc : #{x | χ x = 2} = c) : #(cyclicTriples χ) =
      a * b * c + a.choose 2 * b + b.choose 2 * c + c.choose 2 * a := by
  have h1 : #(cyclicTriples χ) = ∑ m ∈ cyclicTypes, #{S ∈ cyclicTriples χ |
      (fun i => #{x ∈ S | χ x = i}) = m} :=
    card_eq_sum_card_fiberwise fun S hS => mem_coe.2 (mem_cyclicTriples.1 (mem_coe.1 hS))
  have h2 : ∀ m ∈ cyclicTypes, #{S ∈ cyclicTriples χ | (fun i => #{x ∈ S | χ x = i}) = m} =
      a.choose (m 0) * b.choose (m 1) * c.choose (m 2) := by
    intro m hm
    rw [← ha, ← hb, ← hc, ← Fin.prod_univ_three fun i => (#{x | χ x = i}).choose (m i),
      ← card_filter_color_eq]
    congr 1
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_cyclicTriples, funext_iff]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rwa [show (fun i => #{x ∈ S | χ x = i}) = m from funext h]
  rw [h1, sum_congr rfl h2, cyclicTypes, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  simp
  ring

/-- **No four elements** have the property that all triples among them belong to the system. -/
theorem not_powersetCard_subset_cyclicTriples (χ : V → Fin 3) {T : Finset V} (hT : 4 ≤ #T) :
    ¬ powersetCard 3 T ⊆ cyclicTriples χ := by
  intro h
  have key : ∀ m : Fin 3 → ℕ, m ∉ cyclicTypes → ∑ i, m i = 3 →
      (∀ i, m i ≤ #{x ∈ T | χ x = i}) → False := by
    intro m hm hsum hle
    obtain ⟨S, hST, hS⟩ := exists_subset_card_color_eq χ hle
    refine hm (funext hS ▸ mem_cyclicTriples.1 (h (mem_powersetCard.2 ⟨hST, ?_⟩)))
    exact (card_eq_sum_card_color χ S).trans ((sum_congr rfl fun i _ => hS i).trans hsum)
  have h4 := card_eq_sum_card_color χ T
  rw [Fin.sum_univ_three] at h4
  have key' : ∀ m : Fin 3 → ℕ, m ∉ cyclicTypes → ∑ i, m i = 3 →
      ¬ (m 0 ≤ #{x ∈ T | χ x = 0} ∧ m 1 ≤ #{x ∈ T | χ x = 1} ∧ m 2 ≤ #{x ∈ T | χ x = 2}) := by
    rintro m hm hsum ⟨h0, h1, h2⟩
    refine key m hm hsum fun i => ?_
    fin_cases i
    exacts [h0, h1, h2]
  have k1 := key' ![3, 0, 0] (by decide) (by decide)
  have k2 := key' ![0, 3, 0] (by decide) (by decide)
  have k3 := key' ![0, 0, 3] (by decide) (by decide)
  have k4 := key' ![2, 0, 1] (by decide) (by decide)
  have k5 := key' ![1, 2, 0] (by decide) (by decide)
  have k6 := key' ![0, 1, 2] (by decide) (by decide)
  simp only [Matrix.cons_val] at k1 k2 k3 k4 k5 k6
  omega

private theorem two_mul_choose_two (n : ℕ) : 2 * (n + 1).choose 2 = (n + 1) * n := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n + 1) 2
  simpa [Nat.descFactorial, mul_comm] using h.symm

private theorem six_mul_choose_three (n : ℕ) :
    6 * (n + 2).choose 3 = (n + 2) * (n + 1) * n := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 3
  rw [show Nat.factorial 3 = 6 from rfl] at h
  rw [← h]
  simp [Nat.descFactorial]
  ring

/-- **Dense triple systems without a complete system on four elements**: every finite set `V` with
`n` elements has a system `F` of at least `(5 / 9) C(n, 3)` triples such that no set of four or more
elements has all its triples in `F`. -/
theorem exists_dense_triples (V : Type*) [Fintype V] [DecidableEq V] :
    ∃ F ⊆ powersetCard 3 (univ : Finset V),
      5 * (Fintype.card V).choose 3 ≤ 9 * #F ∧ ∀ T : Finset V, 4 ≤ #T → ¬ powersetCard 3 T ⊆ F := by
  set n := Fintype.card V with hn
  obtain ⟨a, b, c, hsum, hineq⟩ : ∃ a b c, a + b + c = n ∧
      5 * n.choose 3 ≤
        9 * (a * b * c + a.choose 2 * b + b.choose 2 * c + c.choose 2 * a) := by
    clear_value n
    obtain ⟨m, r, hr, h⟩ : ∃ m r, r < 3 ∧ 3 * m + r = n :=
      ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), Nat.div_add_mod n 3⟩
    rw [← h]
    rcases m with _ | m
    · exact ⟨r, 0, 0, by omega, by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp⟩
    have h1 := two_mul_choose_two m
    have h2 := two_mul_choose_two (m + 1)
    interval_cases r
    · refine ⟨m + 1, m + 1, m + 1, by omega, ?_⟩
      have h3 := six_mul_choose_three (3 * m + 1)
      rw [show 3 * (m + 1) + 0 = 3 * m + 1 + 2 by ring]
      nlinarith
    · refine ⟨m + 1 + 1, m + 1, m + 1, by omega, ?_⟩
      have h3 := six_mul_choose_three (3 * m + 2)
      rw [show 3 * (m + 1) + 1 = 3 * m + 2 + 2 by ring]
      nlinarith
    · refine ⟨m + 1 + 1, m + 1 + 1, m + 1, by omega, ?_⟩
      have h3 := six_mul_choose_three (3 * m + 3)
      rw [show 3 * (m + 1) + 2 = 3 * m + 3 + 2 by ring]
      nlinarith
  obtain ⟨χ, hχ⟩ := exists_coloring_card_eq (V := V) ![a, b, c]
    (by rw [Fin.sum_univ_three]; exact hsum)
  refine ⟨cyclicTriples χ, fun S hS => ?_, ?_, fun T hT => ?_⟩
  · exact mem_powersetCard.2 ⟨subset_univ _, card_of_mem_cyclicTriples hS⟩
  · rw [card_cyclicTriples χ (hχ 0) (hχ 1) (hχ 2)]
    exact hineq
  · exact not_powersetCard_subset_cyclicTriples χ hT

end TopComb
