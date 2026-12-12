module

public import TopComb.Kneser.Stable
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Definitions for the generalized Erdős–Kneser conjecture (arXiv:1712.03456)

The objects of J. Aslam, S. Chen, E. Coldren, F. Frick, L. Setiabrata, *On the generalized
Erdős–Kneser conjecture: proofs and reductions*, on the ground set `[n] = Fin n`:

* `MultiColoringOn r s F c`: `c` properly colors the hypergraph `KG^r_s(F)` whose hyperedges are
  the `r`-tuples `(A_1, …, A_r)` of members of `F`, repetitions allowed, in which every element
  `i` lies in at most `s i` of the sets; `MultiColoring r s k c` is the case `F = kSets n k`, the
  hypergraph `KG^r_s(n, k)`;
* `blockCol s`: the partition of `[s_1 + ⋯ + s_n]` into consecutive blocks of sizes `s_1, …, s_n`;
* `b r = 2^{α₀} (p₁ - 1)^{α₁} ⋯ (p_t - 1)^{α_t}` for `r = 2^{α₀} p₁^{α₁} ⋯ p_t^{α_t}`;
* `PartBound r b`: the lower bound `χ(KG^r(n, k; P)) ≥ ⌈(n - r(k - 1)) / (r - 1)⌉` for every
  partition `P` of `[n]` into parts of size at most `b`, in colorability form;
* `IsWide t σ`: `σ` lies in no `t` consecutive elements `{i, …, i + t - 1}` of `[n]`.

The partition hypergraph `KG^r(n, k; P)` has as vertices the `k`-subsets of `[n]` that meet every
part of `P` in at most one element (`TopComb.IsTransversal`); a partition of `[n]` is given by the
coloring of `[n]` whose color classes are its parts. Lower bounds `χ ≥ ⌈a / (r - 1)⌉` are stated in
colorability form: no proper coloring with `L` colors exists when `(r - 1) L < a`.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ErdosKneser

/-- `c` is a proper coloring of `KG^r_s(F)`: every `r`-tuple of members of `F` (repetitions
allowed) in which each element `i` lies in at most `s i` of the sets receives at least two
colors. -/
def MultiColoringOn {n L : ℕ} (r : ℕ) (s : Fin n → ℕ) (F : Set (Finset (Fin n)))
    (c : Finset (Fin n) → Fin L) : Prop :=
  ∀ A : Fin r → Finset (Fin n), (∀ j, A j ∈ F) →
    (∀ i, (univ.filter fun j => i ∈ A j).card ≤ s i) → ∃ j j', c (A j) ≠ c (A j')

/-- `c` is a proper coloring of `KG^r_s(n, k)`, the hypergraph of `r`-tuples of `k`-subsets of
`[n]`, repetitions allowed, in which each element `i` lies in at most `s i` of the sets. -/
def MultiColoring {n L : ℕ} (r : ℕ) (s : Fin n → ℕ) (k : ℕ) (c : Finset (Fin n) → Fin L) :
    Prop :=
  MultiColoringOn r s (kSets n k) c

/-- The partition of `[s_1 + ⋯ + s_n]` into consecutive blocks of sizes `s_1, …, s_n`: the
element `x` lies in the block `blockCol s x`. -/
def blockCol {n : ℕ} (s : Fin n → ℕ) (x : Fin (∑ i, s i)) : Fin n :=
  (finSigmaFinEquiv.symm x).1

/-- The block of index `i` has `s i` elements. -/
theorem card_blockCol {n : ℕ} (s : Fin n → ℕ) (i : Fin n) :
    (univ.filter fun x => blockCol s x = i).card = s i := by
  rw [← Fintype.card_subtype, ← Fintype.card_fin (s i)]
  exact Fintype.card_congr ((finSigmaFinEquiv.symm.subtypeEquiv fun x => Iff.rfl).trans
    (Equiv.sigmaSubtype i))

/-- The factor of a prime `p` in `b`: `2` for `p = 2` and `p - 1` for odd `p`. -/
def bFactor (p : ℕ) : ℕ := if p = 2 then 2 else p - 1

/-- `b(r) = 2^{α₀} (p₁ - 1)^{α₁} ⋯ (p_t - 1)^{α_t}` for `r = 2^{α₀} p₁^{α₁} ⋯ p_t^{α_t}` with odd
primes `p_i` (arXiv:1712.03456, Section 1). -/
def b (r : ℕ) : ℕ := r.factorization.prod fun p a => bFactor p ^ a

@[simp] theorem b_one : b 1 = 1 := by simp [b]

theorem b_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : b (m * n) = b m * b n := by
  unfold b
  rw [Nat.factorization_mul hm hn, Finsupp.prod_add_index']
  · intro p; simp
  · intro p a a'; rw [pow_add]

theorem b_prime {p : ℕ} (hp : p.Prime) : b p = bFactor p := by
  simp [b, hp.factorization]

theorem b_two : b 2 = 2 := by
  rw [b_prime Nat.prime_two]; rfl

theorem b_two_pow (t : ℕ) : b (2 ^ t) = 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, b_mul (pow_ne_zero _ two_ne_zero) two_ne_zero, ih, b_two]

/-- `1 ≤ b r ≤ r` for `r ≥ 1`. -/
theorem one_le_b_and_b_le {r : ℕ} (hr : 1 ≤ r) : 1 ≤ b r ∧ b r ≤ r := by
  induction r using induction_on_primes with
  | zero => omega
  | one => simp
  | prime_mul p a hp ih =>
    have ha : a ≠ 0 := by rintro rfl; simp at hr
    obtain ⟨h1, h2⟩ := ih (Nat.one_le_iff_ne_zero.mpr ha)
    rw [b_mul hp.ne_zero ha, b_prime hp]
    have hp2 := hp.two_le
    have hf : 1 ≤ bFactor p ∧ bFactor p ≤ p := by
      unfold bFactor; split_ifs <;> omega
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
      Nat.mul_le_mul hf.2 h2⟩

/-- The partition statement for `r` and parts of size at most `b`: for all `k ≥ 1`, `n ≥ r k`
and partitions of `[n]` into parts of size at most `b` (the color classes of `col`), the Kneser
hypergraph `KG^r(n, k; P)` of the `k`-subsets of `[n]` transversal to the partition has no proper
coloring with `L` colors when `(r - 1) L < n - r(k - 1)`, that is,
`χ(KG^r(n, k; P)) ≥ ⌈(n - r(k - 1)) / (r - 1)⌉`. -/
def PartBound (r b : ℕ) : Prop :=
  ∀ (n k L : ℕ) (col : Fin n → ℕ), 1 ≤ k → r * k ≤ n →
    (∀ a, (univ.filter fun v => col v = a).card ≤ b) →
    (r - 1) * L < n - r * (k - 1) →
    ¬ FamilyColorable r L {σ | σ ∈ kSets n k ∧ IsTransversal col σ}

/-- A bound for parts of size at most `b` holds for parts of size at most `b' ≤ b`. -/
theorem PartBound.mono {r b b' : ℕ} (h : PartBound r b) (hb : b' ≤ b) : PartBound r b' :=
  fun n k L col hk hn hcol hL => h n k L col hk hn (fun a => (hcol a).trans hb) hL

/-- `σ` is `t`-wide (arXiv:1712.03456, Section 5): it is contained in none of the sets
`{i, i + 1, …, i + t - 1}` of `t` consecutive elements of `[n]` (in `Fin n`, numbered from `0`,
the sets with `i + t ≤ n`). -/
def IsWide {n : ℕ} (t : ℕ) (σ : Finset (Fin n)) : Prop :=
  ∀ i : ℕ, i + t ≤ n → ¬ ∀ v ∈ σ, i ≤ v.val ∧ v.val < i + t

end ErdosKneser
