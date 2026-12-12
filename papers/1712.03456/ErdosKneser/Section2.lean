module

public import ErdosKneser.Defs
public import TopComb.Kneser.Transversal
public import TopComb.Kneser.AFL

/-!
# Section 2 of arXiv:1712.03456: partition Kneser hypergraphs for primes

* `lemma_2_1`: Lemma 2.1, Theorem 4.7 of arXiv:1710.09434: for a prime `r` and a partition of the
  ground set into parts of size at most `r - 1`, `χ(KG^r(F; P)) ≥ ⌈tcd^r(F) / (r - 1)⌉`, in
  colorability form and for every witness `w ≤ tcd^r(F)`;
* `lemma_2_2`: Lemma 2.2, `χ(KG^r(n, k; P)) = ⌈(n - r(k - 1)) / (r - 1)⌉` for a prime `r` and parts
  of size at most `r - 1`;
* `partBound_prime`: the lower bound of Lemma 2.2 as `PartBound r (r - 1)`.

The proofs are in the library: `TopComb.not_familyColorable_transversal_of_tcdWitness` (the optimal
colored Tverberg theorem and the color constraint theorem), `TopComb.tcdWitness_kSets` (the bound
`tcd^r` of the `k`-subsets of `[n]` is at least `n - r(k - 1)`) and `TopComb.familyColorable_kSets`
(the greedy coloring of Alon–Frankl–Lovász).
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ErdosKneser

variable {r n k : ℕ}

/-- **Lemma 2.1 of arXiv:1712.03456** (Theorem 4.7 of arXiv:1710.09434), in colorability form
and for a witness `w ≤ tcd^r(F)`: for a prime `r` and a partition of `[n]` into the classes of
`col`, each of size at most `r - 1`, the Kneser hypergraph of the members of `F` transversal to
the partition has no proper coloring with `c` colors when `(r - 1) c < w`. -/
theorem lemma_2_1 (hr : r.Prime) {ι : Type*} [DecidableEq ι] (col : Fin n → ι)
    (hcol : ∀ a, (univ.filter fun v => col v = a).card ≤ r - 1) {F : Set (Finset (Fin n))}
    {w c : ℕ} (h : TcdWitness r F w) (hc : (r - 1) * c < w) :
    ¬ FamilyColorable r c {σ | σ ∈ F ∧ IsTransversal col σ} :=
  not_familyColorable_transversal_of_tcdWitness hr col hcol h hc

/-- The lower bound of Lemma 2.2 of arXiv:1712.03456 in colorability form. -/
theorem lemma_2_2_lower (hr : r.Prime) (hk : 1 ≤ k) (hn : r * k ≤ n) {ι : Type*}
    [DecidableEq ι] (col : Fin n → ι)
    (hcol : ∀ a, (univ.filter fun v => col v = a).card ≤ r - 1) {c : ℕ}
    (hc : (r - 1) * c < n - r * (k - 1)) :
    ¬ FamilyColorable r c {σ | σ ∈ kSets n k ∧ IsTransversal col σ} :=
  lemma_2_1 hr col hcol (tcdWitness_kSets hr.two_le hk
    (le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hn)) hc

/-- **Lemma 2.2 of arXiv:1712.03456**: for a prime `r`, `k ≥ 1`, `n ≥ r k` and a partition `P` of
`[n]` into parts of size at most `r - 1` (the classes of `col`),
`χ(KG^r(n, k; P)) = ⌈(n - r(k - 1)) / (r - 1)⌉`. -/
theorem lemma_2_2 (hr : r.Prime) (hk : 1 ≤ k) (hn : r * k ≤ n) {ι : Type*} [DecidableEq ι]
    (col : Fin n → ι) (hcol : ∀ a, (univ.filter fun v => col v = a).card ≤ r - 1) :
    familyChromatic r {σ | σ ∈ kSets n k ∧ IsTransversal col σ} =
      (n - r * (k - 1) + r - 2) / (r - 1) :=
  familyChromatic_eq_of_subset_kSets hr.two_le hk hn (fun _ hσ => hσ.1)
    fun _ hc => lemma_2_2_lower hr hk hn col hcol hc

/-- The lower bound of Lemma 2.2 of arXiv:1712.03456 as a partition statement: for a prime `r`,
parts of size at most `r - 1`. -/
theorem partBound_prime (hr : r.Prime) : PartBound r (r - 1) :=
  fun _ _ _ col hk hn hcol hL => lemma_2_2_lower hr hk hn col hcol hL

end ErdosKneser
