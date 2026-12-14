module

public import AdmissiblePrescribable.If.Main
public import TopComb.Prime.Ozaydin
public import TopComb.Prescribable.TestMap
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# The balanced topological AP-conjecture (Theorem 8.1, Theorem 1.2 (i), Corollary 8.3)

**Theorem 8.1** [paper] (balanced AP, originally Jojić–Vrećica–Živaljević). Let `r` be a prime
power and `d₁, …, d_r` balanced with `∑ dᵢ = (r - 1)d`. Then every continuous map
`Δ_{(r-1)(d+2)} → ℝ^d` maps `r` pairwise disjoint faces of dimensions `≤ d₁, …, d_r` to sets with
a common point.

The paper's proof, which we follow:
* a counterexample `f` gives, via the test map, an `𝔖_r`-map `Π → W_r^{⊕d} ∖ 0`;
* the join lift turns it into an `𝔖_r`-map `Σ → W_r^{⊕(d+1)} ∖ 0`, which is extended
  equivariantly to the deleted join;
* pairing with the constraint map of Lemma 8.2 gives an `𝔖_r`-map
  `(Δ_N)^{*r}_Δ → W_r^{⊕(d+2)} ∖ 0`;
* this contradicts Özaydin's theorem (`OzaydinStatement r (d + 1)`; proved:
  `not_exists_srMap_of_isPrimePow`).

Steps 2–5 are `not_exists_srMap_PiSet_lower`, shared with the "if" direction of Theorem 1.3.

The core statement (`topPrescribableAt_of_le_sum_dhat`) assumes only `∑ d̂ᵢ ≥ (r - 1)d`, for an
arbitrary (unsorted) tuple. It gives:
* **Theorem 8.1** (`d̂ = dd` for balanced tuples);
* **Theorem 1.2 (i)** (`d̂` admissible);
* the remark after the proof of Theorem 8.1 (balanced with `∑ dᵢ ≥ (r - 1)d`).

**Corollary 8.3** is **unconditional**: apply Theorem 8.1 to a *prime* `q ≥ r`, where (OZ) is
proved (`ozaydinInput_of_prime`), and drop the last `q - r` faces.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable
open TopComb

variable {r d : ℕ}

/-- **Core of Theorems 8.1 and 1.2 (i).** If `r` is a prime power and the balanced replacement
satisfies `∑ d̂ᵢ ≥ (r - 1)d`, then (given (OZ_{r,d+1})) every continuous map
`Δ_{(r-1)(d+2)} → ℝ^d` maps `r` pairwise disjoint faces of dimensions `≤ dᵢ` to sets with a common
point. The tuple need not be sorted. -/
theorem topPrescribableAt_of_le_sum_dhat {dd : Fin r → ℕ} (hge : (r - 1) * d ≤ ∑ i, dhat dd i)
    (hpp : IsPrimePow r) (oz : OzaydinStatement r (d + 1)) :
    TopPrescribableAt r d ((r - 1) * (d + 2)) dd := by
  have hr := hpp.two_le
  -- Sort the tuple; then `d' = lower r ((r - 1) d) ≤ d̂ ≤ dd` pointwise (Lemma 2.2).
  refine TopPrescribableAt.of_perm (Tuple.sort dd) ?_
  have hmono : Monotone (dd ∘ Tuple.sort dd) := Tuple.monotone_sort dd
  have hge' : (r - 1) * d ≤ ∑ i, dhat (dd ∘ Tuple.sort dd) i := by
    rwa [sum_dhat_comp_perm]
  intro f hf
  by_contra hno
  -- The test map of a counterexample `f` contradicts Prop. 8.5, steps 2–5.
  refine not_exists_srMap_PiSet_lower hr hpp oz ⟨testPi f, ?_⟩
  exact (isSrMap_testPi (dd := dd ∘ Tuple.sort dd) hf fun σ hσ hm => hno ⟨σ, hσ, hm⟩).mono
    (PiSet_mono fun i => (lower_le_dhat hmono (by omega) hge' i).trans (dhat_le _ i)) subset_rfl

/-- **Theorem 8.1** [paper] (balanced AP-conjecture for prime powers). Let `r` be a prime power
and `d₁, …, d_r` balanced with `∑ dᵢ = (r - 1)d`. Then, given (OZ_{r,d+1}), every continuous map
`Δ_{(r-1)(d+2)} → ℝ^d` maps `r` pairwise disjoint faces of dimensions `≤ d₁, …, d_r` to sets with
a common point.

Superseded by `Final.theorem_8_1` (`Results/Final.lean`), the final form. -/
theorem theorem_8_1 (hpp : IsPrimePow r) (oz : OzaydinStatement r (d + 1)) {dd : Fin r → ℕ}
    (hbal : TopComb.Balanced dd) (hsum : ∑ i, dd i = (r - 1) * d) :
    TopPrescribableAt r d ((r - 1) * (d + 2)) dd := by
  refine topPrescribableAt_of_le_sum_dhat ?_ hpp oz
  rw [Finset.sum_congr rfl fun i _ => dhat_eq_self_of_balanced hbal i]
  exact hsum.ge

/-- Theorem 8.1 for balanced tuples with `∑ dᵢ ≥ (r - 1)d` (remark after its proof [paper]).

Superseded by `Final.theorem_8_1` (`Results/Final.lean`), the final form. -/
theorem theorem_8_1_of_le (hpp : IsPrimePow r) (oz : OzaydinStatement r (d + 1)) {dd : Fin r → ℕ}
    (hbal : TopComb.Balanced dd) (hsum : (r - 1) * d ≤ ∑ i, dd i) :
    TopPrescribableAt r d ((r - 1) * (d + 2)) dd := by
  refine topPrescribableAt_of_le_sum_dhat ?_ hpp oz
  rwa [Finset.sum_congr rfl fun i _ => dhat_eq_self_of_balanced hbal i]

/-- **Theorem 8.1 for prime `r`, unconditional**: (OZ) is proved for primes.

Superseded by `Final.theorem_8_1` (`Results/Final.lean`), the final form. -/
theorem theorem_8_1_prime {p : ℕ} (hp : p.Prime) {dd : Fin p → ℕ} (hbal : TopComb.Balanced dd)
    (hsum : ∑ i, dd i = (p - 1) * d) : TopPrescribableAt p d ((p - 1) * (d + 2)) dd :=
  theorem_8_1 hp.isPrimePow (ozaydinInput_of_prime hp (d + 1)) hbal hsum

/-- **Theorem 1.2 (i)** [paper]. If the balanced replacement `d̂` of `(d₁, …, d_r)` is admissible
and `r` is a prime power, then (given (OZ_{r,d+1})) the tuple is continuous Tverberg prescribable,
already with `N = (r - 1)(d + 2)`. Only the sum inequality in the admissibility of `d̂` is used;
the tuple itself need not be admissible or sorted.

Superseded by `Final.theorem_1_2_i` (`Results/Final.lean`), the final form. -/
theorem theorem_1_2_i {dd : Fin r → ℕ} (hhat : Admissible r d (dhat dd)) (hpp : IsPrimePow r)
    (oz : OzaydinStatement r (d + 1)) : TopPrescribable r d dd :=
  ⟨_, topPrescribableAt_of_le_sum_dhat hhat.2.2 hpp oz⟩

/-- **Theorem 1.2 (i) for prime `r`, unconditional.**

Superseded by `Final.theorem_1_2_i` (`Results/Final.lean`), the final form. -/
theorem theorem_1_2_i_prime {p : ℕ} (hp : p.Prime) {dd : Fin p → ℕ}
    (hhat : Admissible p d (dhat dd)) : TopPrescribable p d dd :=
  theorem_1_2_i hhat hp.isPrimePow (ozaydinInput_of_prime hp (d + 1))

/-- **Corollary 8.3** [paper], **unconditional**. For `r ≥ d`, the `r`-tuple
`(d - 1, …, d - 1, d, …, d)` with `d` entries equal to `d - 1` is continuous Tverberg
prescribable. (The paper assumes `d ≥ 2`; the proof does not need it.)

Proof: for a prime `q ≥ r`, the `q`-tuple of the same shape is balanced with sum `(q - 1)d`, so
Theorem 8.1 applies unconditionally (`theorem_8_1_prime`); then drop the last `q - r` faces.

Superseded by `Final.corollary_8_3` (`Results/Final.lean`), the final form. -/
theorem corollary_8_3 (hdr : d ≤ r) :
    TopPrescribable r d (fun i : Fin r => if (i : ℕ) < d then d - 1 else d) := by
  obtain ⟨q, hrq, hq⟩ := Nat.exists_infinite_primes r
  set dd' : Fin q → ℕ := fun j => if (j : ℕ) < d then d - 1 else d with hdd'
  have hbal : TopComb.Balanced dd' := by
    intro i j
    simp only [hdd']
    split_ifs <;> omega
  have hsum : ∑ j, dd' j = (q - 1) * d := by
    have h1 : ∀ j : Fin q, dd' j + (if (j : ℕ) < d then 1 else 0) = d := by
      intro j
      simp only [hdd']
      split_ifs <;> omega
    have h2 : ∑ j, dd' j + ∑ j : Fin q, (if (j : ℕ) < d then 1 else 0) = q * d := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => h1 j]
      simp
    have h3 : ∑ j : Fin q, (if (j : ℕ) < d then 1 else 0) = d := by
      rw [Finset.sum_boole, Nat.cast_id, Fin.card_filter_val_lt]
      omega
    rw [Nat.sub_one_mul]
    omega
  refine TopPrescribable.of_embedding (Fin.castLEEmb hrq) (fun i => le_of_eq ?_)
    ⟨_, theorem_8_1_prime hq hbal hsum⟩
  simp [hdd']

end AdmissiblePrescribable

end
