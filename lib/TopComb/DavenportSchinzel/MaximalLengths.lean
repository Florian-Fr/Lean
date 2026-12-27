module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.FinRange
public import Mathlib.Tactic.Linarith
public import TopComb.DavenportSchinzel.Basic

/-!
# The largest lengths of Davenport–Schinzel sequences

Elementary properties of the numbers `λ_s(n)`: they are monotone in `s` and in `n`, superadditive in
`n` for `s ≥ 1`, and `λ_1(n) = n`, `λ_2(n) = 2 n - 1`.

## Main results

* `TopComb.DavenportSchinzel.maxLength_mono`, `TopComb.DavenportSchinzel.maxLength_mono_order`.
* `TopComb.DavenportSchinzel.maxLength_add_le`: `λ_s(m) + λ_s(n) ≤ λ_s(m + n)` for `s ≥ 1`.
* `TopComb.DavenportSchinzel.mul_maxLength_le`: `n λ_s(j) ≤ 2 j λ_s(n)` for `1 ≤ j ≤ n`, that is,
  `λ_s(n) / n` is nondecreasing up to a factor `2`; the general form for superadditive functions is
  `TopComb.DavenportSchinzel.mul_le_two_mul_of_superadditive`.
* `TopComb.DavenportSchinzel.maxLength_one`, `TopComb.DavenportSchinzel.maxLength_two`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.1.
-/

@[expose] public section

open List

namespace TopComb.DavenportSchinzel

variable {α : Type*} {s t m n j k : ℕ}

/-- The numbers `λ_s(n)` are monotone in `n`. -/
theorem maxLength_mono (s : ℕ) : Monotone (maxLength s) := by
  intro m n h
  obtain ⟨w, hw, h1⟩ := exists_length_eq_maxLength s m
  rw [← h1]
  exact hw.length_le_maxLength (S := Finset.univ) (fun x _ => Finset.mem_univ x) (by simpa using h)

/-- The numbers `λ_s(n)` are monotone in the order `s`. -/
theorem maxLength_mono_order (h : s ≤ t) (n : ℕ) : maxLength s n ≤ maxLength t n := by
  obtain ⟨w, hw, h1⟩ := exists_length_eq_maxLength s n
  rw [← h1]
  simpa using (hw.mono h).length_le_maxLength_card

@[simp]
theorem maxLength_zero_right (s : ℕ) : maxLength s 0 = 0 := by
  obtain ⟨w, -, h⟩ := exists_length_eq_maxLength s 0
  rw [← h, length_eq_zero_iff]
  exact eq_nil_iff_forall_not_mem.2 fun x => x.elim0

/-- **Superadditivity**: `λ_s(m) + λ_s(n) ≤ λ_s(m + n)` for `s ≥ 1`. -/
theorem maxLength_add_le (hs : 1 ≤ s) (m n : ℕ) :
    maxLength s m + maxLength s n ≤ maxLength s (m + n) := by
  obtain ⟨v, hv, h1⟩ := exists_length_eq_maxLength s m
  obtain ⟨w, hw, h2⟩ := exists_length_eq_maxLength s n
  have h := (hv.map (f := Sum.inl (β := Fin n)) Sum.inl_injective.injOn).append hs
    (hw.map (f := Sum.inr (α := Fin m)) Sum.inr_injective.injOn) (by
      intro x hx hy
      obtain ⟨a, -, rfl⟩ := mem_map.1 hx
      obtain ⟨b, -, h⟩ := mem_map.1 hy
      exact Sum.inr_ne_inl h)
  simpa [h1, h2] using h.length_le_maxLength_card

/-- `n ≤ λ_s(n)` for `s ≥ 1`: a word without repeated letters. -/
theorem le_maxLength (hs : 1 ≤ s) (n : ℕ) : n ≤ maxLength s n := by
  simpa using ((nodup_finRange n).isDavenportSchinzel hs).length_le_maxLength_card

/-- `λ_s(1) = 1`. -/
@[simp]
theorem maxLength_one_right (s : ℕ) : maxLength s 1 = 1 := by
  refine le_antisymm (by simpa using maxLength_le_choose s 1) ?_
  simpa using (IsDavenportSchinzel.singleton s (0 : Fin 1)).length_le_maxLength_card

/-- A superadditive function `f` satisfies `n f(j) ≤ 2 j f(n)` for `1 ≤ j ≤ n`: the quotient
`f(n) / n` is nondecreasing up to a factor `2`. -/
theorem mul_le_two_mul_of_superadditive {f : ℕ → ℕ} (hf : ∀ m n, f m + f n ≤ f (m + n))
    (hj : 1 ≤ j) (hjn : j ≤ n) : n * f j ≤ 2 * j * f n := by
  have h1 : ∀ q, q * f j ≤ f (q * j) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Nat.succ_mul]
      exact (Nat.add_le_add_right ih _).trans (hf _ _)
  have h2 : f (n / j * j) ≤ f n := by
    have := hf (n / j * j) (n % j)
    rw [mul_comm, Nat.div_add_mod] at this
    rw [mul_comm]
    omega
  have h3 : n ≤ 2 * j * (n / j) := by
    have h4 := Nat.div_add_mod n j
    have h5 := Nat.mod_lt n hj
    have h6 : 1 ≤ n / j := (Nat.one_le_div_iff hj).2 hjn
    nlinarith
  calc n * f j ≤ 2 * j * (n / j) * f j := Nat.mul_le_mul_right _ h3
    _ = 2 * j * (n / j * f j) := by ring
    _ ≤ 2 * j * f n := Nat.mul_le_mul_left _ ((h1 _).trans h2)

/-- `n λ_s(j) ≤ 2 j λ_s(n)` for `1 ≤ j ≤ n` and `s ≥ 1`. -/
theorem mul_maxLength_le (hs : 1 ≤ s) (hj : 1 ≤ j) (hjn : j ≤ n) :
    n * maxLength s j ≤ 2 * j * maxLength s n :=
  mul_le_two_mul_of_superadditive (maxLength_add_le hs) hj hjn

/-- For `s ≥ 2` and `n ≥ 1`, one more letter gives length at least `λ_s(n) + 2`. -/
theorem maxLength_add_two_le (hs : 2 ≤ s) (hn : 1 ≤ n) :
    maxLength s n + 2 ≤ maxLength s (n + 1) := by
  obtain ⟨w, hw, h⟩ := exists_length_eq_maxLength s n
  have h0 : w.map some ≠ [] := by
    rw [Ne, map_eq_nil_iff, ← length_eq_zero_iff, h]
    have := le_maxLength (s := s) (by omega) n
    omega
  have h1 := ((hw.map (f := some) (Option.some_injective _).injOn).cons_append_singleton hs h0
    (z := none) (by simp)).length_le_maxLength_card
  simpa [h, add_assoc] using h1

/-! ### Orders `0`, `1` and `2` -/

/-- **`λ_1(n) = n`.** -/
theorem maxLength_one (n : ℕ) : maxLength 1 n = n := by
  refine le_antisymm ?_ (le_maxLength le_rfl n)
  obtain ⟨w, hw, h⟩ := exists_length_eq_maxLength 1 n
  rw [← h]
  simpa using hw.nodup.length_le_card

/-- A nonempty Davenport–Schinzel sequence of order `2` in which `n` different letters occur has
length at most `2 n - 1`. -/
theorem _root_.TopComb.IsDavenportSchinzel.length_add_one_le_two_mul [DecidableEq α] {w : List α}
    (h : IsDavenportSchinzel 2 w) (h0 : w ≠ []) : w.length + 1 ≤ 2 * w.toFinset.card := by
  induction hl : w.length using Nat.strong_induction_on generalizing w with
  | _ l ih =>
  subst hl
  obtain ⟨a, w, rfl⟩ := exists_cons_of_ne_nil h0
  by_cases ha : a ∈ w
  · -- the part between the first two occurrences of `a` has its own letters
    obtain ⟨u, v, rfl, hu⟩ := eq_append_cons_of_mem ha
    have hu0 : u ≠ [] := by
      rintro rfl
      exact (isChain_cons_cons.1 h.isChain).1 rfl
    have hd : Disjoint u.toFinset (a :: v).toFinset := by
      rw [Finset.disjoint_left]
      intro b hb hb'
      rw [mem_toFinset] at hb hb'
      have hab : a ≠ b := fun h => hu (h ▸ hb)
      have hbv := (mem_cons.1 hb').resolve_left hab.symm
      refine h.not_sublist a b hab ?_
      simp only [alternating_succ, alternating_zero]
      exact (((singleton_sublist.2 hb).append ((singleton_sublist.2 hbv).cons_cons a))).cons_cons a
    have h1 := ih u.length (by simp; omega) (h.of_infix ⟨[a], a :: v, by simp⟩) hu0 rfl
    have h2 := ih (a :: v).length (by simp; omega) (h.of_infix ⟨a :: u, [], by simp⟩)
      (cons_ne_nil _ _) rfl
    have h3 : (a :: (u ++ a :: v)).toFinset = u.toFinset ∪ (a :: v).toFinset := by
      ext x
      simp only [mem_toFinset, mem_cons, mem_append, Finset.mem_union]
      tauto
    rw [h3, Finset.card_union_of_disjoint hd]
    simp only [length_cons, length_append] at h2 ⊢
    omega
  · rw [toFinset_cons, Finset.card_insert_of_notMem (by simpa using ha), length_cons]
    rcases eq_or_ne w [] with rfl | hw
    · simp
    · have := ih w.length (by simp) h.of_cons hw rfl
      omega

/-- **`λ_2(n) = 2 n - 1`** for `n ≥ 1`. -/
theorem maxLength_two (hn : 1 ≤ n) : maxLength 2 n = 2 * n - 1 := by
  apply le_antisymm
  · obtain ⟨w, hw, h⟩ := exists_length_eq_maxLength 2 n
    rcases eq_or_ne w [] with rfl | h0
    · rw [← h]
      exact Nat.zero_le _
    · have h1 := hw.length_add_one_le_two_mul h0
      have h2 : w.toFinset.card ≤ n := by simpa using Finset.card_le_univ w.toFinset
      omega
  · induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have := maxLength_add_two_le (s := 2) le_rfl hn
      omega

/-- `λ_2(n) ≤ 2 n` for every `n`. -/
theorem maxLength_two_le (n : ℕ) : maxLength 2 n ≤ 2 * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [maxLength_two hn]
    omega

end TopComb.DavenportSchinzel
