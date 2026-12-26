module

public import TopComb.SubgroupComplexes.Brown

/-!
# Euler characteristics of order complexes and weights

Let `P` be a finite poset and let `g : P → ℤ` be a function such that the values `g p` for `p ≤ q`
add up to one, for every `q`. Then the Euler characteristic of the order complex of `P` is the sum
of all values of `g`. For the face poset of a regular CW complex, the function `g p = (-1) ^ dim p`
has this property. Such functions are the coweightings of T. Leinster.

## Main results

* `TopComb.eulerChar_orderComplex_eq_sum`: the formula `χ(Δ(P)) = ∑ p, g p`.

## References

* T. Leinster, *The Euler characteristic of a category*, Doc. Math. 13 (2008), 21–49,
  arXiv:math/0610260.
-/

@[expose] public section

open Finset TauCeti TauCeti.AbstractSimplicialComplex

namespace TopComb

variable {P : Type*} [PartialOrder P]

/-- The chains of a poset that lie above an element have the alternating sum zero, if the empty
chain is counted. -/
theorem sum_chains_above_eq_zero [DecidableEq P] (p : P) (A : Finset (Finset P))
    (hA : ∀ c, c ∈ A ↔ IsChain (· ≤ ·) (c : Set P) ∧ ∀ x ∈ c, p ≤ x) :
    ∑ c ∈ A, (-1 : ℤ) ^ c.card = 0 := by
  refine sum_involution (fun c _ => if p ∈ c then c.erase p else insert p c) (fun c hc => ?_)
    (fun c hc _ h => ?_) (fun c hc => ?_) fun c hc => ?_
  · by_cases h : p ∈ c
    · rw [ite_eq_left h, ← card_erase_add_one h, pow_succ]
      ring
    · rw [ite_eq_right h, card_insert_of_notMem h, pow_succ]
      ring
  · by_cases h' : p ∈ c
    · rw [ite_eq_left h'] at h
      exact notMem_erase p c (h.symm ▸ h')
    · rw [ite_eq_right h'] at h
      exact h' (h ▸ mem_insert_self p c)
  · obtain ⟨h1, h2⟩ := (hA c).1 hc
    rw [hA]
    by_cases h : p ∈ c
    · rw [ite_eq_left h]
      exact ⟨h1.mono (by simp), fun x hx => h2 x (mem_of_mem_erase hx)⟩
    · rw [ite_eq_right h, coe_insert]
      refine ⟨h1.insert fun x hx _ => Or.inl (h2 x hx), fun x hx => ?_⟩
      rcases mem_insert.1 hx with rfl | hx
      exacts [le_rfl, h2 x hx]
  · by_cases h : p ∈ c
    · simp [h]
    · simp [h]

/-- **The Euler characteristic of an order complex as a sum of weights.** If the values `g p` for
`p ≤ q` add up to one for every element `q` of a finite poset, then the Euler characteristic of the
order complex is the sum of all values of `g`. -/
theorem eulerChar_orderComplex_eq_sum [Finite P] {g : P → ℤ}
    (hg : ∀ q, ∑ᶠ p : {p // p ≤ q}, g p.1 = 1) : (orderComplex P).eulerChar = ∑ᶠ p, g p := by
  classical
  let := Fintype.ofFinite P
  have hf : (orderComplex P).faces.Finite := Set.toFinite _
  rw [AbstractSimplicialComplex.eulerChar_def,
    PreAbstractSimplicialComplex.eulerChar_eq_sum_toFinset hf, finsum_eq_sum_of_fintype]
  have hg' : ∀ q, ∑ p with p ≤ q, g p = 1 := fun q => by
    rw [← hg q, finsum_eq_sum_of_fintype, sum_subtype _ (p := (· ≤ q)) (fun p => by simp)]
  have hmem : ∀ c, c ∈ hf.toFinset ↔ c.Nonempty ∧ IsChain (· ≤ ·) (c : Set P) := fun c => by
    rw [Set.Finite.mem_toFinset]
    exact mem_orderComplex_iff
  calc ∑ c ∈ hf.toFinset, (-1 : ℤ) ^ (c.card + 1)
      = ∑ c ∈ hf.toFinset, ∑ p with ∀ x ∈ c, p ≤ x, (-1 : ℤ) ^ (c.card + 1) * g p := by
        refine sum_congr rfl fun c hc => ?_
        obtain ⟨h1, h2⟩ := (hmem c).1 hc
        obtain ⟨m, hm, hm'⟩ := c.exists_minimal h1
        have h3 : ∀ x ∈ c, m ≤ x := fun x hx =>
          (h2.total hm hx).elim id fun h => hm' hx h
        rw [← mul_sum, show (univ.filter fun p => ∀ x ∈ c, p ≤ x) = univ.filter (· ≤ m) from
          filter_congr fun p _ => ⟨fun h => h m hm, fun h x hx => h.trans (h3 x hx)⟩, hg' m,
          mul_one]
    _ = ∑ p, ∑ c ∈ hf.toFinset with ∀ x ∈ c, p ≤ x, (-1 : ℤ) ^ (c.card + 1) * g p :=
        sum_comm' fun c p => by simp
    _ = ∑ p, g p := by
        refine sum_congr rfl fun p _ => ?_
        have h1 := sum_chains_above_eq_zero p
          (insert ∅ (hf.toFinset.filter fun c => ∀ x ∈ c, p ≤ x)) fun c => by
            rw [mem_insert, mem_filter, hmem]
            rcases c.eq_empty_or_nonempty with rfl | hc
            · simp
            · simp [hc, hc.ne_empty]
        rw [sum_insert fun h => by simpa using ((hmem _).1 (mem_filter.1 h).1).1] at h1
        rw [← sum_mul]
        simp only [pow_succ, mul_neg, mul_one, sum_neg_distrib]
        rw [card_empty, pow_zero] at h1
        rw [show -∑ c ∈ hf.toFinset with ∀ x ∈ c, p ≤ x, (-1 : ℤ) ^ c.card = 1 by linarith, one_mul]

end TopComb
