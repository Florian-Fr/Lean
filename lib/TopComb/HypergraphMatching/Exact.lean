module

public import TopComb.HypergraphMatching.Cover

/-! # The rainbow matching bound for uniform families

Theorem 3.3 of H. Huang, P.-S. Loh and B. Sudakov,
*The size of a hypergraph and its matching number*, arXiv:1107.5544.
-/

@[expose] public section
namespace TopComb.HypergraphMatching

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] {V : Finset α}
  {I : Finset ι} {F : ι → Finset (Finset α)} {G : Finset (Finset α)} {k t : ℕ}

private theorem shrink {v : α} (hv : v ∈ V) (hu : Uniform V k G) (hk : 1 ≤ k)
    (ht : 2 ≤ t) (hb : (#V).choose k - (#V-(t-1)).choose k < #G) :
    (#(V.erase v)).choose k - (#(V.erase v)-(t-1-1)).choose k < #(del v G) := by
  have hn := card_pos.mpr ⟨v,hv⟩
  have hp : (#V).choose k = (#V-1).choose (k-1) + (#V-1).choose k := by
    have := Nat.choose_succ_succ' (#V-1) (k-1)
    rwa [Nat.sub_add_cancel hn,Nat.sub_add_cancel hk] at this
  have hm := Nat.choose_le_choose k (show #V-(t-1) ≤ #V-1 by omega)
  rw [card_erase_of_mem hv,show #V-1-(t-1-1) = #V-(t-1) by omega]
  have := degree_le hu v
  have := card_split G v
  omega

omit [DecidableEq α] [DecidableEq ι] in
private theorem small (hb : ∀ i ∈ I, (#V).choose k - (#V-(#I-1)).choose k < #(F i))
    (ht : #I ≤ 1) : Rainbow I F := by
  rcases I.eq_empty_or_nonempty with rfl|hne
  · exact Rainbow.empty _
  obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm ht (card_pos.mpr hne))
  obtain ⟨e,he⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt (hb i (mem_singleton_self _)))
  refine ⟨fun _ => e,?_,?_⟩
  · simpa using he
  simp

/-- Theorem 3.3 of arXiv:1107.5544. All families are `k`-uniform, and
`3 * k^2 * #I < #V` expresses the strict range `t < n / (3k²)`. -/
theorem rainbow (hk : 1 ≤ k) (hn : 3 * k^2 * #I < #V)
    (hu : ∀ i ∈ I, Uniform V k (F i))
    (hb : ∀ i ∈ I, (#V).choose k - (#V-(#I-1)).choose k < #(F i)) :
    Rainbow I F := by
  induction I using Finset.strongInductionOn generalizing V F with
  | _ I ih =>
    by_cases ht : #I ≤ 1
    · exact small hb ht
    have hf := fits hk hn
    rcases hk.eq_or_lt with h|h
    · subst k
      refine rainbow_of_binomial (k := fun _ => 1) ?_ hu ?_
      · simpa using hf.le
      intro i hi
      have := hb i hi
      simp only [Nat.choose_one_right] at this
      simp
      omega
    have he (i : ι) (hi : i ∈ I) (v : α) (hv : v ∈ V) :
        Rainbow (I.erase i) (fun j => del v (F j)) := by
      apply ih _ (erase_ssubset hi) (V := V.erase v)
      · rw [card_erase_of_mem hi,card_erase_of_mem hv]
        have hp : 0 < 3 * k^2 := by positivity
        have := (Nat.le_mul_of_pos_left (#I) hp).trans_lt hn
        rw [Nat.mul_sub,mul_one]
        omega
      · exact fun j hj => (hu j (mem_erase.mp hj).2).del _
      intro j hj
      rw [card_erase_of_mem hi]
      exact shrink hv (hu j (mem_erase.mp hj).2) hk (by omega) (hb j (mem_erase.mp hj).2)
    by_contra hR
    have hm := many_large h (by omega) hn hu hb he hR
    obtain ⟨x,_⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hn)
    obtain ⟨v,hv,hinj⟩ := representatives x _ hm
    exact hR (rainbow_of_degrees hk hf.le hu (fun i hi => (mem_filter.mp (hv i hi)).1)
      hinj (fun i hi => (mem_filter.mp (hv i hi)).2))

end TopComb.HypergraphMatching
