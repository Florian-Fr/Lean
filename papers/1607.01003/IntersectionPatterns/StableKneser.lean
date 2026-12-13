module

public import TopComb.Kneser.StableConjecture
public import TopComb.Kneser.AlmostBounds

/-!
# Stable Kneser hypergraphs

The statements on stable Kneser hypergraphs at the beginning of Section 6 of arXiv:1607.01003:

* `Conjecture_6_1`: the conjecture of Ziegler and of Alon, Drewnowski and Łuczak, through the
  shared library proposition `TopComb.StableKneserConjecture` (also Conjecture 3.9 of
  arXiv:1710.09434);
* `conjecture_6_1_two` (Schrijver), `conjecture_6_1_mul` (Alon, Drewnowski and Łuczak),
  `conjecture_6_1_two_pow` and `conjecture_6_1_of_prime`;
* `meunier_almostStable`: restricting the Kneser hypergraph `KG^r(k, n)` to almost stable sets
  does not decrease its chromatic number;
* `theorem_6_2` (Alishahi and Hajiabolhassan): the `2`-stable Kneser hypergraphs have the
  Kneser chromatic number. The library proves this for every `r ≥ 2`
  (`TopComb.familyChromatic_two_stable_kSets`, Theorem 3.6 of arXiv:1710.09434).
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace IntersectionPatterns

variable {r n k : ℕ}

/-- **Conjecture 6.1 of arXiv:1607.01003** (Ziegler; Alon, Drewnowski and Łuczak) at uniformity
`r`: if `r ≥ 2`, then for all `k ≥ 1` and `n ≥ r k` the `r`-stable `k`-subsets of `[n]` have
`r`-uniform Kneser chromatic number `⌈(n - r(k - 1)) / (r - 1)⌉`. -/
def Conjecture_6_1 (r : ℕ) : Prop :=
  2 ≤ r → StableKneserConjecture r

/-- Conjecture 6.1 of arXiv:1607.01003 for `r = 2` is Schrijver's theorem. -/
theorem conjecture_6_1_two : Conjecture_6_1 2 :=
  fun _ => stableKneserConjecture_two

/-- **Alon, Drewnowski and Łuczak** (Section 6 of arXiv:1607.01003): Conjecture 6.1 for `p` and
for `q` implies it for `p q`. -/
theorem conjecture_6_1_mul {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hP : Conjecture_6_1 p) (hQ : Conjecture_6_1 q) : Conjecture_6_1 (p * q) :=
  fun _ => stableKneserConjecture_mul hp hq (hP hp) (hQ hq)

/-- Conjecture 6.1 of arXiv:1607.01003 holds for every power of two. -/
theorem conjecture_6_1_two_pow {a : ℕ} (ha : 1 ≤ a) : Conjecture_6_1 (2 ^ a) :=
  fun _ => stableKneserConjecture_two_pow ha

/-- It suffices to prove Conjecture 6.1 of arXiv:1607.01003 for primes. -/
theorem conjecture_6_1_of_prime (h : ∀ p, p.Prime → Conjecture_6_1 p) (r : ℕ) :
    Conjecture_6_1 r :=
  fun hr => stableKneserConjecture_of_prime (fun p hp => h p hp hp.two_le) r hr

/-- Cyclically `2`-stable sets are almost stable. -/
theorem isAlmostStable_of_isStable_two {σ : Finset (Fin n)} (h : IsStable 2 σ) :
    IsAlmostStable σ := by
  intro i hi j hj hij
  have hne : i ≠ j := fun h' => by rw [h'] at hij; omega
  have h2 := h i hi j hj hne
  have hjn := j.isLt
  rw [show j.val + n - i.val = 1 + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)] at h2
  omega

/-- **Meunier's theorem** as stated in Section 6 of arXiv:1607.01003: restricting the Kneser
hypergraph `KG^r(k, n)` to the almost stable `k`-sets does not decrease its chromatic number.
Stated for `r ≥ 2`, `k ≥ 1` and `n ≥ r k`; it follows from the `2`-stable case. -/
theorem meunier_almostStable (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * k ≤ n) :
    familyChromatic r {σ | σ ∈ kSets n k ∧ IsAlmostStable σ} =
      familyChromatic r (kSets n k) := by
  rw [familyChromatic_kSets hr hk hn]
  refine familyChromatic_eq_of_subset_kSets hr hk hn (fun _ h => h.1) fun c hc hcol => ?_
  have hbound : StableKneserBound r 2 k :=
    stableKneserBound_of_familyChromatic hr fun n hn => familyChromatic_two_stable_kSets hr hk hn
  exact hbound n c hn hc (hcol.mono fun σ hσ => ⟨hσ.1, isAlmostStable_of_isStable_two hσ.2⟩)

/-- **Theorem 6.2 of arXiv:1607.01003** (Alishahi and Hajiabolhassan): for `r` even or
`n ≢ k (mod r - 1)`, the `2`-stable `k`-subsets of `[n]` have `r`-uniform Kneser chromatic
number `⌈(n - r(k - 1)) / (r - 1)⌉`. Stated for `r ≥ 2`, `k ≥ 1` and `n ≥ r k`; the parity
condition is not needed (Theorem 3.6 of arXiv:1710.09434). -/
theorem theorem_6_2 (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * k ≤ n)
    (_hcase : Even r ∨ ¬ n ≡ k [MOD r - 1]) :
    familyChromatic r {σ | σ ∈ kSets n k ∧ IsStable 2 σ} =
      (n - r * (k - 1) + r - 2) / (r - 1) :=
  familyChromatic_two_stable_kSets hr hk hn

end IntersectionPatterns
