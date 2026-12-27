module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TopComb.DavenportSchinzel.InverseAckermannBound
public import TopComb.LowerEnvelopes.Segments

/-!
# Chapter 7: The inverse Ackermann function and the upper bound for `λ_3`

J. Matoušek, *Lectures on Discrete Geometry*, Sections 7.3 and 7.4, pp. 173–181. The number `λ_3(n)`
is `maxLength 3 n`, the number `ψ(m, n)` of Section 7.4 is `maxBlockLength 3 1 m n`, and the largest
number `σ(n)` of pieces of the lower envelope of `n` segments is `maxSegmentPieces n`.
-/

public section

open Filter Asymptotics TopComb TopComb.DavenportSchinzel TopComb.LowerEnvelopes

namespace LecturesOnDiscreteGeometry

/-- **The Ackermann hierarchy** (p. 173): `A_1(n) = 2 n`, and `A_k(n)` for `k ≥ 2` is the value at
`1` of the `n`-fold iterate of `A_{k-1}`. In particular `A_2(n) = 2 ^ n`, and `A_3(n)` is a tower of
`n` twos: `A_3(0) = 1` and `A_3(n + 1) = 2 ^ A_3(n)`. The functions `A_k` increase strictly. -/
theorem page_173_hierarchy :
    (∀ n, ackermannHierarchy 1 n = 2 * n) ∧
    (∀ k, 2 ≤ k → ∀ n, ackermannHierarchy k n = (ackermannHierarchy (k - 1))^[n] 1) ∧
    (∀ n, ackermannHierarchy 2 n = 2 ^ n) ∧
    ackermannHierarchy 3 0 = 1 ∧
    (∀ n, ackermannHierarchy 3 (n + 1) = 2 ^ ackermannHierarchy 3 n) ∧
    ∀ k, StrictMono (ackermannHierarchy k) := by
  refine ⟨ackermannHierarchy_one, fun k hk n => ?_, ackermannHierarchy_two, rfl,
    ackermannHierarchy_three_succ, ackermannHierarchy_strictMono⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ackermannHierarchy_succ_eq_iterate (by omega) n

/-- **The Ackermann function** (p. 173): `A(n) = A_n(n)`. The first values are `2`, `4`, `16`, and
`A(4)` is a tower of `2 ^ 16` twos. -/
theorem page_173_ackermann :
    (∀ n, ackermannDiagonal n = ackermannHierarchy n n) ∧ ackermannDiagonal 1 = 2 ∧
    ackermannDiagonal 2 = 4 ∧ ackermannDiagonal 3 = 16 ∧
    ackermannDiagonal 4 = ackermannHierarchy 3 (2 ^ 16) ∧ StrictMono ackermannDiagonal :=
  ⟨fun _ => by rw [ackermannDiagonal], ackermannDiagonal_one, ackermannDiagonal_two,
    ackermannDiagonal_three, ackermannDiagonal_four, ackermannDiagonal_strictMono⟩

/-- **The inverse Ackermann function** (p. 173): `α(n)` is the least `k ≥ 1` with `A(k) ≥ n`. It is
monotone and tends to infinity, and `α(n) ≤ 4` for all `n` up to a tower of `2 ^ 16` twos. -/
theorem page_173_inverse :
    (∀ n, IsLeast {k | 1 ≤ k ∧ n ≤ ackermannDiagonal k} (inverseAckermann n)) ∧
    Monotone inverseAckermann ∧ Tendsto inverseAckermann atTop atTop ∧
    ∀ n ≤ ackermannHierarchy 3 (2 ^ 16), inverseAckermann n ≤ 4 :=
  ⟨fun n => ⟨⟨one_le_inverseAckermann n, le_ackermannDiagonal_inverseAckermann n⟩,
    fun _ hk => (inverseAckermann_le_iff hk.1).2 hk.2⟩, inverseAckermann_mono,
    tendsto_inverseAckermann, fun _ => inverseAckermann_le_four⟩

/-- **Versions of the Ackermann function** (p. 173, footnote). The hierarchy is related to the
two-argument Ackermann function `ack`, given by `ack 0 n = n + 1`, `ack (m + 1) 0 = ack m 1` and
`ack (m + 1) (n + 1) = ack m (ack (m + 1) n)`, by `A_k(n + 3) = ack (k + 1) n + 3` for `k ≥ 1`.
Hence `ack n n < A(n + 3)` and `A(n) ≤ ack (n + 1) (n + 1)`. -/
theorem page_173_versions :
    (∀ k, 1 ≤ k → ∀ n, ackermannHierarchy k (n + 3) = ack (k + 1) n + 3) ∧
    (∀ n, ack n n < ackermannDiagonal (n + 3)) ∧
    ∀ n, ackermannDiagonal n ≤ ack (n + 1) (n + 1) :=
  ⟨fun _ => ackermannHierarchy_add_three, ack_self_lt_ackermannDiagonal, ackermannDiagonal_le_ack⟩

/-- **Primitive recursive functions** (p. 174). For every primitive recursive function `f` one has
`f(n) < A(n)` for all sufficiently large `n`. In particular `A` is not primitive recursive. -/
theorem page_174_primitive_recursive :
    (∀ f : ℕ → ℕ, Primrec f → ∀ᶠ n in atTop, f n < ackermannDiagonal n) ∧
    ¬ Primrec ackermannDiagonal :=
  ⟨fun _ hf => eventually_atTop.2 (exists_forall_lt_ackermannDiagonal_of_primrec hf),
    not_primrec_ackermannDiagonal⟩

/-- **The numbers `ψ(m, n)`** (p. 178). A nonrepetitive segment is a word without repeated letters,
and a word is `m`-decomposable if it is the concatenation of at most `m` nonrepetitive segments. The
number `ψ(m, n)` is the largest length of an `m`-decomposable Davenport–Schinzel sequence of order
`3` over `n` letters. It is at most `m n`. -/
theorem page_178_decomposable (m n : ℕ) :
    IsGreatest {ℓ | ∃ w : List (Fin n), IsDavenportSchinzel 3 w ∧
      (∃ L : List (List (Fin n)), L.length ≤ m ∧ (∀ l ∈ L, l.Nodup) ∧ L.flatten = w) ∧
      w.length = ℓ} (maxBlockLength 3 1 m n) ∧ maxBlockLength 3 1 m n ≤ m * n := by
  refine ⟨⟨?_, ?_⟩, maxBlockLength_one_le_mul 3 m n⟩
  · obtain ⟨w, h1, h2, h3⟩ := exists_length_eq_maxBlockLength 3 1 m n
    exact ⟨w, h1, hasBlocks_one_iff.1 h2, h3⟩
  · rintro _ ⟨w, h1, h2, rfl⟩
    exact h1.length_le_maxBlockLength (hasBlocks_one_iff.2 h2) (S := Finset.univ)
      (fun x _ => Finset.mem_univ x) (by simp)

/-- **Lemma 7.4.1** (p. 178). Every Davenport–Schinzel sequence of order `3` over `n` letters is
`2 n`-decomposable, and even `(2 n - 1)`-decomposable. Consequently `λ_3(n) ≤ ψ(2 n, n)`; here
equality holds. -/
theorem lemma_7_4_1 (n : ℕ) :
    (∀ w : List (Fin n), IsDavenportSchinzel 3 w →
      ∃ L : List (List (Fin n)), L.length ≤ 2 * n - 1 ∧ (∀ l ∈ L, l.Nodup) ∧ L.flatten = w) ∧
    maxLength 3 n = maxBlockLength 3 1 (2 * n) n := by
  refine ⟨fun w hw => hasBlocks_one_iff.1 (hw.hasBlocks_one.mono ?_),
    maxLength_three_eq_maxBlockLength n⟩
  have : w.toFinset.card ≤ n := by simpa using Finset.card_le_univ w.toFinset
  omega

/-- **Proposition 7.4.2** (p. 179). Let `m = m_1 + ⋯ + m_p` with nonnegative integers `m_k`. Then
there is a partition `n = n_1 + ⋯ + n_p + N` with
`ψ(m, n) ≤ 4 m + 4 N + ψ(p, N) + ∑ k, ψ(m_k, n_k)`. -/
theorem proposition_7_4_2 {p : ℕ} (m n : ℕ) (a : Fin p → ℕ) (hm : m = ∑ k, a k) :
    ∃ (b : Fin p → ℕ) (N : ℕ), n = ∑ k, b k + N ∧
      maxBlockLength 3 1 m n ≤ 4 * m + 4 * N + maxBlockLength 3 1 p N +
        ∑ k, maxBlockLength 3 1 (a k) (b k) := by
  subst hm
  obtain ⟨b, N, h1, h2⟩ := maxBlockLength_three_recurrence n a
  exact ⟨b, N, h1.symm, h2⟩

/-- **The first bound from the recurrence** (p. 181): `ψ(m, n) ≤ 4 m log₂ m + 6 n` for every power
`m` of `2`. -/
theorem page_181_logarithm (m n : ℕ) (hm : ∃ j, m = 2 ^ j) :
    (maxBlockLength 3 1 m n : ℝ) ≤ 4 * m * Real.logb 2 m + 6 * n := by
  obtain ⟨j, rfl⟩ := hm
  have h : (maxBlockLength 3 1 (2 ^ j) n : ℝ) ≤ 4 * j * 2 ^ j + 6 * n := by
    exact_mod_cast maxBlockLength_three_two_pow_le j n
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  linarith

/-- **The bounds from the recurrence** (p. 181). For `m = A_k(r)` with `k ≥ 2` one has
`ψ(m, n) ≤ (4 k - 4) r m + (4 k - 2) n`; for `k = 3`, where `A_3` is the tower function, this is
`ψ(m, n) ≤ 8 r m + 10 n`. -/
theorem page_181_hierarchy :
    (∀ k, 2 ≤ k → ∀ r n, maxBlockLength 3 1 (ackermannHierarchy k r) n ≤
      (4 * k - 4) * r * ackermannHierarchy k r + (4 * k - 2) * n) ∧
    ∀ r n, maxBlockLength 3 1 (ackermannHierarchy 3 r) n ≤
      8 * r * ackermannHierarchy 3 r + 10 * n :=
  ⟨fun _ => maxBlockLength_three_ackermannHierarchy_le,
    maxBlockLength_three_ackermannHierarchy_le (k := 3) (by omega)⟩

/-- **The upper bound with the inverse Ackermann function** (p. 181). For all `m` and `n` one has
`ψ(m, n) ≤ 32 α(m) m + 6 α(m) n`, hence `ψ(m, n) = O((m + n) α(m))`, and `λ_3(n) ≤ 70 n α(n)`, hence
`λ_3(n) = O(n α(n))`. -/
theorem page_181_upper_bound :
    (∀ m n, maxBlockLength 3 1 m n ≤ 32 * inverseAckermann m * m + 6 * inverseAckermann m * n) ∧
    (∀ n, maxLength 3 n ≤ 70 * n * inverseAckermann n) ∧
    (fun n : ℕ => (maxLength 3 n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) * inverseAckermann n := by
  refine ⟨maxBlockLength_three_le_inverseAckermann, maxLength_three_le_inverseAckermann, ?_⟩
  refine IsBigO.of_bound 70 (Eventually.of_forall fun n => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact_mod_cast maxLength_three_le_inverseAckermann n

/-- **Lower envelopes of segments** (pp. 178–181). The lower envelope of `n` segments in the plane
has at most `70 n α(n)` pieces, hence `σ(n) = O(n α(n))`. -/
theorem page_181_lower_envelope :
    (∀ n, maxSegmentPieces n ≤ 70 * n * inverseAckermann n) ∧
    (fun n : ℕ => (maxSegmentPieces n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) * inverseAckermann n :=
  ⟨fun n => (maxSegmentPieces_le_maxLength n).trans (maxLength_three_le_inverseAckermann n),
    (IsBigO.of_bound' (Eventually.of_forall fun n => by
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact_mod_cast maxSegmentPieces_le_maxLength n)).trans page_181_upper_bound.2.2⟩

end LecturesOnDiscreteGeometry
