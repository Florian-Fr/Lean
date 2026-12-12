module

public import ErdosKneser.Section3

/-!
# Section 4 of arXiv:1712.03456: a conjecture of Abyazi Sani and Alishahi

For `A ⊆ [n]`, `KG^r_A(n, k)` is the Kneser hypergraph of the `k`-subsets of `[n]` not contained
in `A`.

* `Conjecture_4_1`: Conjecture 4.1 (Abyazi Sani–Alishahi),
  `χ(KG^r_A(n, k)) = ⌈(n - max {r(k - 1), |A|}) / (r - 1)⌉` for `n ≥ 2 r k`, as a `Prop`;
* `theorem_4_2`: Theorem 4.2, Conjecture 4.1 for `|A| ≤ b(r)(k - 1)`.

The proof is the paper's: `A` is covered by `k - 1` parts of size at most `b(r)`, the other
elements are singleton parts, so a transversal `k`-set is not contained in `A`, and Theorem 3.6
gives the lower bound. The parts covering `A` are the pieces of `refineCol` from Lemma 3.2.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ErdosKneser

/-- **Conjecture 4.1 of arXiv:1712.03456** (Abyazi Sani and Alishahi): for `r ≥ 2`, `k ≥ 1`,
`n ≥ 2 r k` and `A ⊆ [n]`, the Kneser hypergraph `KG^r_A(n, k)` of the `k`-subsets of `[n]` not
contained in `A` has chromatic number `⌈(n - max {r(k - 1), |A|}) / (r - 1)⌉`. -/
def Conjecture_4_1 : Prop :=
  ∀ r k n : ℕ, 2 ≤ r → 1 ≤ k → 2 * r * k ≤ n → ∀ A : Finset (Fin n),
    familyChromatic r {σ | σ ∈ kSets n k ∧ ¬ σ ⊆ A} =
      (n - max (r * (k - 1)) A.card + r - 2) / (r - 1)

/-- **Theorem 4.2 of arXiv:1712.03456**: for `r ≥ 2`, Conjecture 4.1 holds whenever
`|A| ≤ b(r)(k - 1)`. -/
theorem theorem_4_2 {r k n : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : 2 * r * k ≤ n)
    (A : Finset (Fin n)) (hA : A.card ≤ b r * (k - 1)) :
    familyChromatic r {σ | σ ∈ kSets n k ∧ ¬ σ ⊆ A} =
      (n - max (r * (k - 1)) A.card + r - 2) / (r - 1) := by
  classical
  obtain ⟨hb1, hbr⟩ := one_le_b_and_b_le (r := r) (by omega)
  have hAr : A.card ≤ r * (k - 1) := hA.trans (Nat.mul_le_mul_right _ hbr)
  rw [max_eq_left hAr]
  have hn' : r * k ≤ n := le_trans (by rw [Nat.mul_assoc]; omega) hn
  refine familyChromatic_eq_of_subset_kSets hr hk hn' (fun _ hσ => hσ.1) fun L hL hcolor => ?_
  -- the partition: `A` is cut into pieces of size at most `b(r)`, the rest are singletons
  let col₀ : Fin n → ℕ := fun v => if v ∈ A then 0 else v.val + 1
  have hcol₀ : ∀ a, (univ.filter fun v => col₀ v = a).card ≤ b r * (k - 1) ∨ k = 1 := by
    intro a
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · left
      refine le_of_eq_of_le (congrArg card ?_) hA
      ext v
      by_cases hv : v ∈ A <;> simp [col₀, hv]
    · rcases Nat.lt_or_ge 1 k with hk2 | hk1
      · left
        refine le_trans (card_le_one.mpr fun u hu w hw => ?_) ?_
        · have hu' := (mem_filter.mp hu).2
          have hw' := (mem_filter.mp hw).2
          by_cases huA : u ∈ A <;> by_cases hwA : w ∈ A <;>
            simp only [col₀, huA, hwA, ite_true, ite_false] at hu' hw' <;> omega
        · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      · right; omega
  apply (partBound_b r (by omega)).not_familyColorable (refineCol col₀ (b r)) hk hn'
    (card_refineCol_le col₀ (by omega)) hL
  refine hcolor.mono fun σ hσ => ⟨hσ.1, fun hσA => ?_⟩
  have hσk : σ.card = k := hσ.1
  rcases Nat.lt_or_ge 1 k with hk2 | hk1
  · have h := card_filter_le_of_isTransversal_refineCol (b₂ := k - 1) (by omega)
      (fun a => (hcol₀ a).resolve_right (by omega)) hσ.2 0
    rw [filter_true_of_mem fun v hv => by simp [col₀, hσA hv]] at h
    omega
  · have hA0 : A = ∅ := card_eq_zero.mp (by
      have : k - 1 = 0 := by omega
      rw [this, Nat.mul_zero] at hA
      omega)
    rw [hA0, subset_empty] at hσA
    rw [hσA, card_empty] at hσk
    omega

end ErdosKneser
