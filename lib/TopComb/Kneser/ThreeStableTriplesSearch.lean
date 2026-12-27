module

public import TopComb.Kneser.StableReduction

/-!
# A search for the weight of intersecting families of `3`-stable triples

For small `n` the intersecting families of `3`-stable `3`-subsets of `[n]` without a common point
are bounded by a finite search that the kernel of Lean evaluates. This module defines the search and
proves that a positive answer gives the bound; the values are in
`TopComb.Kneser.ThreeStableTriplesCertificates`.

* `StableKneser.tripleSearch`: the search, a function with values in `Bool`.
* `StableKneser.sum_le_of_tripleSearch`: its soundness for lists of bit masks.
* `StableKneser.setMask`: the bit mask `∑_{i ∈ σ} 2 ^ i` of a subset `σ` of `Fin n`.
* `StableKneser.sum_le_of_tripleSearch_tripleList`: the bound for families of `3`-stable `3`-sets.

A set is stored as a bit mask together with its weight. A state of the search consists of the
weight `w` of the sets chosen so far, a mask `I` with the common points of these sets, and a list
`c` of candidates for the other members of the family. The search stops if the weight `w` and the
weights of all candidates together are at most the bound `W`, or if all candidates contain a point
of `I`, as the family has no common point. Otherwise it takes a candidate, one that misses the
largest point of `I` if there is such a point, and treats separately the families that contain it
and those that do not. In the first case the candidates disjoint from it are removed. No data
besides `n`, the weights and `W` are needed: the search tree is determined by the order of the
list.
-/

@[expose] public section

open Finset

namespace TopComb.StableKneser

/-- The total weight of a list of bit masks with weights. -/
def listWeight (c : List (ℕ × ℕ)) : ℕ := c.foldr (fun e s => e.2 + s) 0

/-- The search for intersecting families without a common point and with weight more than `W`. The
arguments are a bound for the depth, the bound `W`, the weight of the sets chosen so far, the bit
mask of their common points, and the list of the other candidates with their weights. The value is
`true` if no such family exists. -/
def tripleSearch : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, _, _ => false
  | f + 1, W, w, I, c =>
    Nat.ble (w + listWeight c) W ||
      match c.find? fun e => I == 0 || !e.1.testBit I.log2 with
      | none => I.testBit I.log2
      | some t =>
        tripleSearch f W (w + t.2) (I &&& t.1) (c.filter fun e => e != t && (e.1 &&& t.1) != 0) &&
          tripleSearch f W w I (c.filter fun e => e != t)

theorem sum_le_listWeight {c : List (ℕ × ℕ)} {R : Finset (ℕ × ℕ)} (h : ∀ e ∈ R, e ∈ c) :
    ∑ e ∈ R, e.2 ≤ listWeight c := by
  induction c generalizing R with
  | nil =>
    rw [eq_empty_of_forall_notMem fun e he => List.not_mem_nil (h e he)]
    simp
  | cons t c ih =>
    have h1 : ∑ e ∈ R.erase t, e.2 ≤ listWeight c := ih fun e he =>
      (List.mem_cons.1 (h e (mem_of_mem_erase he))).resolve_left (ne_of_mem_erase he)
    have h2 : listWeight (t :: c) = t.2 + listWeight c := rfl
    by_cases ht : t ∈ R
    · rw [← add_sum_erase R _ ht, h2]
      omega
    · rw [erase_eq_of_notMem ht] at h1
      omega

/-- **Soundness of the search**: if the answer is positive, every intersecting family `R` of members
of the list that has no common point in `I` has weight at most `W - w`. -/
theorem sum_le_of_tripleSearch {f W w I : ℕ} {c : List (ℕ × ℕ)}
    (hs : tripleSearch f W w I c = true) {R : Finset (ℕ × ℕ)} (hR : ∀ e ∈ R, e ∈ c)
    (hint : ∀ e ∈ R, ∀ e' ∈ R, e.1 &&& e'.1 ≠ 0)
    (hstar : ∀ x, I.testBit x = true → ∃ e ∈ R, e.1.testBit x = false) :
    w + ∑ e ∈ R, e.2 ≤ W := by
  induction f generalizing w I c R with
  | zero => simp [tripleSearch] at hs
  | succ f ih =>
    rw [tripleSearch, Bool.or_eq_true, Nat.ble_eq] at hs
    rcases hs with hs | hs
    · exact (Nat.add_le_add_left (sum_le_listWeight hR) w).trans hs
    split at hs
    · next h =>
      obtain ⟨e, he, hex⟩ := hstar _ hs
      have h1 := List.find?_eq_none.1 h e (hR e he)
      simp [hex] at h1
    · next t h =>
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hs
      by_cases ht : t ∈ R
      · have h3 := ih h1 (R := R.erase t) (fun e he => ?_)
          (fun e he e' he' => hint e (mem_of_mem_erase he) e' (mem_of_mem_erase he'))
          fun x hx => ?_
        · rwa [add_assoc, add_sum_erase R _ ht] at h3
        · obtain ⟨h4, h5⟩ := mem_erase.1 he
          exact List.mem_filter.2 ⟨hR e h5, by simp [h4, hint e h5 t ht]⟩
        · rw [Nat.testBit_and, Bool.and_eq_true] at hx
          obtain ⟨e, he, hex⟩ := hstar x hx.1
          exact ⟨e, mem_erase.2 ⟨fun h => by simp [h, hx.2] at hex, he⟩, hex⟩
      · refine ih h2 (fun e he => List.mem_filter.2 ⟨hR e he, ?_⟩) hint hstar
        have : e ≠ t := fun h => ht (h ▸ he)
        simp [this]

/-! ### Bit masks of `3`-stable triples -/

/-- The bit mask `∑_{i ∈ σ} 2 ^ i` of a subset `σ` of `Fin n`. -/
def setMask {n : ℕ} (σ : Finset (Fin n)) : ℕ := Nat.ofBits fun i => decide (i ∈ σ)

theorem testBit_setMask {n : ℕ} {σ : Finset (Fin n)} {x : ℕ} :
    (setMask σ).testBit x = true ↔ ∃ h : x < n, (⟨x, h⟩ : Fin n) ∈ σ := by
  by_cases h : x < n
  · simp [setMask, Nat.testBit_ofBits_lt _ x h, h]
  · simp [setMask, Nat.testBit_ofBits_ge _ x (not_lt.1 h), h]

theorem setMask_injective {n : ℕ} : Function.Injective (setMask (n := n)) := by
  intro σ τ h
  ext x
  have h1 : (setMask σ).testBit x = true ↔ (setMask τ).testBit x = true := by rw [h]
  rw [testBit_setMask, testBit_setMask] at h1
  simpa using h1

theorem setMask_and_ne_zero {n : ℕ} {σ τ : Finset (Fin n)} (h : ¬ Disjoint σ τ) :
    setMask σ &&& setMask τ ≠ 0 := by
  obtain ⟨x, h1, h2⟩ := not_disjoint_iff.1 h
  intro h0
  have h3 : (setMask σ &&& setMask τ).testBit x = true := by
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_setMask, testBit_setMask]
    exact ⟨⟨x.isLt, h1⟩, x.isLt, h2⟩
  rw [h0, Nat.zero_testBit] at h3
  cases h3

/-- The bit masks of the `3`-stable `3`-subsets of `[n]`, each with the weight given by `g`. -/
def tripleList (n : ℕ) (g : ℕ → ℕ) : List (ℕ × ℕ) :=
  ((List.range n).flatMap fun i => (List.range n).flatMap fun j => (List.range n).filterMap fun k =>
    if i + 3 ≤ j ∧ j + 3 ≤ k ∧ k + 3 ≤ n + i then some (2 ^ i ||| 2 ^ j ||| 2 ^ k)
      else none).map fun m => (m, g m)

/-- A `3`-stable `3`-subset of `[n]` consists of three elements with gaps at least three. -/
theorem exists_of_mem_stableSets_three {n : ℕ} {σ : Finset (Fin n)} (h : σ ∈ stableSets 3 n 3) :
    ∃ a b c : Fin n, σ = {a, b, c} ∧ a.val + 3 ≤ b.val ∧ b.val + 3 ≤ c.val ∧
      c.val + 3 ≤ n + a.val := by
  obtain ⟨h1, h2⟩ := mem_stableSets.1 h
  rw [isStable_iff] at h2
  let e := σ.orderEmbOfFin h1
  have hm := σ.orderEmbOfFin_mem h1
  have h01 : e 0 < e 1 := e.lt_iff_lt.2 (by decide)
  have h12 : e 1 < e 2 := e.lt_iff_lt.2 (by decide)
  refine ⟨e 0, e 1, e 2, ?_, (h2 _ (hm 0) _ (hm 1) h01).1, (h2 _ (hm 1) _ (hm 2) h12).1,
    (h2 _ (hm 0) _ (hm 2) (h01.trans h12)).2⟩
  have h3 := range_orderEmbOfFin σ h1
  ext x
  rw [← mem_coe, ← h3]
  simp only [Set.mem_range, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

theorem setMask_mem_tripleList {n : ℕ} (g : ℕ → ℕ) {σ : Finset (Fin n)}
    (h : σ ∈ stableSets 3 n 3) : (setMask σ, g (setMask σ)) ∈ tripleList n g := by
  obtain ⟨a, b, c, rfl, h1, h2, h3⟩ := exists_of_mem_stableSets_three h
  have h4 : setMask {a, b, c} = 2 ^ a.val ||| 2 ^ b.val ||| 2 ^ c.val := by
    refine Nat.eq_of_testBit_eq fun x => Bool.eq_iff_iff.2 ?_
    rw [testBit_setMask]
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, mem_insert,
      mem_singleton, Fin.ext_iff]
    have := a.isLt
    have := b.isLt
    have := c.isLt
    constructor
    · rintro ⟨h, h5⟩
      omega
    · intro h5
      exact ⟨by omega, by omega⟩
  refine List.mem_map.2 ⟨_, ?_, rfl⟩
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
  exact ⟨a, a.isLt, b, b.isLt, c, c.isLt, by rw [ite_eq_left ⟨h1, h2, h3⟩, h4]⟩

/-- **The bound from the search**: if the search for the `3`-stable `3`-subsets of `[n]` with the
weights `g` and the bound `W` has a positive answer, then every intersecting family of `3`-stable
`3`-subsets of `[n]` without a common point has weight at most `W`. -/
theorem sum_le_of_tripleSearch_tripleList {n f W : ℕ} {g : ℕ → ℕ}
    (hs : tripleSearch f W 0 (2 ^ n - 1) (tripleList n g) = true) {C : Finset (Finset (Fin n))}
    (hC : C ⊆ stableSets 3 n 3) (hint : (C : Set (Finset (Fin n))).Intersecting)
    (hstar : ∀ x, ∃ σ ∈ C, x ∉ σ) : ∑ σ ∈ C, g (setMask σ) ≤ W := by
  have h1 := sum_le_of_tripleSearch hs (R := C.image fun σ => (setMask σ, g (setMask σ))) ?_ ?_ ?_
  · rwa [zero_add, sum_image fun σ _ τ _ h => setMask_injective (congrArg Prod.fst h)] at h1
  · intro e he
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 he
    exact setMask_mem_tripleList g (hC hσ)
  · intro e he e' he'
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 he
    obtain ⟨τ, hτ, rfl⟩ := mem_image.1 he'
    exact setMask_and_ne_zero (hint hσ hτ)
  · intro x hx
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hx
    obtain ⟨σ, hσ, hxσ⟩ := hstar ⟨x, hx⟩
    refine ⟨_, mem_image_of_mem _ hσ, Bool.eq_false_iff.2 fun h => hxσ ?_⟩
    exact (testBit_setMask.1 h).2

end TopComb.StableKneser
