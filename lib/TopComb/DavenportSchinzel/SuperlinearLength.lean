module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Order.Filter.AtTopBot.Field
public import TopComb.Combinatorics.InverseAckermann
public import TopComb.DavenportSchinzel.FanWordOperations
public import TopComb.DavenportSchinzel.MaximalLengths

/-!
# Davenport–Schinzel sequences of order `3` of superlinear length

The operations on fan words are applied in a double recursion. The word `fanWord k m` describes
`f_k(m) = fanCount k m` fans of `m` segments, where `f_1(m) = 1`, `f_k(1) = 2 f_{k-1}(2)`, and
`f_k(m) = M f_{k-1}(M)` with `M = f_k(m-1)`. It has `m f_k(m)` letters, and its length is at least
`k m f_k(m) / 2`. Hence `λ_3(n) / n` is not bounded.

The numbers `f_k(m)` are at most `A_k(2 m + 4)` for the Ackermann hierarchy `A_k`. Together with the
superadditivity of `λ_3` this gives `λ_3(n) ≥ n α(n) / 2 - 2 n` for all `n`, where `α` is the
inverse Ackermann function.

## Main definitions

* `TopComb.DavenportSchinzel.fanCount k m`: the number `f_k(m)`.
* `TopComb.DavenportSchinzel.fanWord k m`: the word.

## Main results

* `TopComb.DavenportSchinzel.fanWord_induction`: a property of fan words that is preserved by the
  three operations holds for all words `fanWord k m`.
* `TopComb.DavenportSchinzel.isFanWord_fanWord`.
* `TopComb.DavenportSchinzel.length_fanWord_add_two`: the recursion for the lengths.
* `TopComb.DavenportSchinzel.mul_fanCount_le_two_mul_length`: the lower bound for the length.
* `TopComb.DavenportSchinzel.fanCount_le_ackermannHierarchy`: `f_k(m) ≤ A_k(2 m + 4)`.
* `TopComb.DavenportSchinzel.mul_inverseAckermann_le_of_superadditive`: the conclusion for every
  superadditive function `g` with `g(f_k(1))` at least the length of `fanWord k 1`.
* `TopComb.DavenportSchinzel.mul_inverseAckermann_le_maxLength_three`: `n α(n) ≤ 2 λ_3(n) + 4 n`.
* `TopComb.DavenportSchinzel.tendsto_maxLength_three_div`: `λ_3(n) / n` tends to infinity.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Sections 7.2 and 7.3.
-/

@[expose] public section

open List Filter

namespace TopComb.DavenportSchinzel

variable {f k m M n : ℕ} {V W : List FanToken}

/-! ### The recursion -/

/-- The number `f_k(m)` of the fans in the construction: `f_1(m) = 1`, `f_k(1) = 2 f_{k-1}(2)`, and
`f_k(m) = M f_{k-1}(M)` with `M = f_k(m-1)`. The value `2` for `m = 0` and `k ≥ 2` leads to the same
recursion for `m = 1`. For `k = 0` the number is `1`. -/
def fanCount : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, _ => 1
  | _ + 2, 0 => 2
  | k + 2, m + 1 => fanCount (k + 1) (fanCount (k + 2) m) * fanCount (k + 2) m

/-- The word with `f_k(m)` fans of `m` segments: a single fan for `k = 1`, and for `k ≥ 2` the word
that arises by separation from the one for `k - 1` and `2` if `m = 1`, and the composition of the
word for `k - 1` and `M` with the word for `k` and `m - 1`, where `M = f_k(m-1)`, if `m ≥ 2`. -/
def fanWord : ℕ → ℕ → List FanToken
  | 0, m => singleFan m
  | 1, m => singleFan m
  | _ + 2, 0 => []
  | k + 2, 1 => separateFans (fanWord (k + 1) 2)
  | k + 2, m + 2 => composeFans (fanCount (k + 2) (m + 1)) (m + 1) (fanWord (k + 2) (m + 1))
      (fanWord (k + 1) (fanCount (k + 2) (m + 1)))

theorem fanCount_zero (m : ℕ) : fanCount 0 m = 1 := by rw [fanCount]

theorem fanCount_one (m : ℕ) : fanCount 1 m = 1 := by rw [fanCount]

theorem fanCount_add_two_zero (k : ℕ) : fanCount (k + 2) 0 = 2 := by rw [fanCount]

theorem fanCount_add_two_succ (k m : ℕ) : fanCount (k + 2) (m + 1) =
    fanCount (k + 1) (fanCount (k + 2) m) * fanCount (k + 2) m := by rw [fanCount]

theorem fanCount_add_two_one (k : ℕ) : fanCount (k + 2) 1 = fanCount (k + 1) 2 * 2 := by
  rw [fanCount_add_two_succ, fanCount_add_two_zero]

theorem fanWord_zero (m : ℕ) : fanWord 0 m = singleFan m := by rw [fanWord]

theorem fanWord_one (m : ℕ) : fanWord 1 m = singleFan m := by rw [fanWord]

theorem fanWord_add_two_one (k : ℕ) : fanWord (k + 2) 1 = separateFans (fanWord (k + 1) 2) := by
  rw [fanWord]

theorem fanWord_add_two_add_two (k m : ℕ) : fanWord (k + 2) (m + 2) =
    composeFans (fanCount (k + 2) (m + 1)) (m + 1) (fanWord (k + 2) (m + 1))
      (fanWord (k + 1) (fanCount (k + 2) (m + 1))) := by rw [fanWord]

theorem fanCount_pos (k m : ℕ) : 1 ≤ fanCount k m := by
  induction k, m using fanCount.induct with
  | case1 m => rw [fanCount_zero]
  | case2 m => rw [fanCount_one]
  | case3 k => rw [fanCount_add_two_zero]; omega
  | case4 k m ih1 ih2 => rw [fanCount_add_two_succ]; exact Nat.mul_pos ih2 ih1

/-- `f_k(m) ≥ 2` for `k ≥ 2`. -/
theorem two_le_fanCount (k m : ℕ) : 2 ≤ fanCount (k + 2) m := by
  induction m with
  | zero => rw [fanCount_add_two_zero]
  | succ m ih =>
    rw [fanCount_add_two_succ]
    exact ih.trans (Nat.le_mul_of_pos_left _ (fanCount_pos _ _))

/-- **Induction for the construction.** A property of words that describe `f` fans of `m` segments
holds for all words `fanWord k m`, `m ≥ 1`, if it holds for a single fan and is preserved by
separation and by composition. -/
theorem fanWord_induction {P : ℕ → ℕ → List FanToken → Prop}
    (single : ∀ m, 1 ≤ m → P 1 m (singleFan m))
    (separate : ∀ f W, 1 ≤ f → IsFanWord f 2 W → P f 2 W → P (f * 2) 1 (separateFans W))
    (compose : ∀ f M m V W, 1 ≤ f → 1 ≤ M → 1 ≤ m → IsFanWord M m V → IsFanWord f M W →
      P M m V → P f M W → P (f * M) (m + 1) (composeFans M m V W))
    (k m : ℕ) (hm : 1 ≤ m) : P (fanCount k m) m (fanWord k m) := by
  suffices h : IsFanWord (fanCount k m) m (fanWord k m) ∧ P (fanCount k m) m (fanWord k m) from h.2
  induction k, m using fanWord.induct with
  | case1 m =>
    rw [fanCount_zero, fanWord_zero]
    exact ⟨isFanWord_singleFan hm, single m hm⟩
  | case2 m =>
    rw [fanCount_one, fanWord_one]
    exact ⟨isFanWord_singleFan hm, single m hm⟩
  | case3 k => omega
  | case4 k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [fanCount_add_two_one, fanWord_add_two_one]
    exact ⟨h1.separate, separate _ _ (fanCount_pos _ _) h1 h2⟩
  | case5 k m ih1 ih2 =>
    have hM := fanCount_pos (k + 2) (m + 1)
    obtain ⟨h1, h2⟩ := ih1 (by omega)
    obtain ⟨h3, h4⟩ := ih2 hM
    rw [fanCount_add_two_succ, fanWord_add_two_add_two]
    exact ⟨h1.compose hM (by omega) h3,
      compose _ _ _ _ _ (fanCount_pos _ _) hM (by omega) h1 h3 h2 h4⟩

/-- The word `fanWord k m` describes `f_k(m)` fans of `m` segments. -/
theorem isFanWord_fanWord (k : ℕ) (hm : 1 ≤ m) : IsFanWord (fanCount k m) m (fanWord k m) :=
  fanWord_induction (P := IsFanWord) (fun _ => isFanWord_singleFan) (fun _ _ _ _ h => h.separate)
    (fun _ _ _ _ _ _ hM hm _ _ hV hW => hV.compose hM hm hW) k m hm

/-! ### The lengths -/

private theorem exists_count_start (W : List FanToken) (h : W.Pairwise FanToken.Precedes) :
    ∃ L : List ℕ, L.Pairwise (· < ·) ∧ (∀ F, F ∈ L ↔ FanToken.start F ∈ W) ∧
      ∀ (g : FanToken → List FanToken) (c : ℕ), (∀ F, (g (.start F)).length = c + 1) →
        (∀ F j, (g (.letter F j)).length = 1) → (W.flatMap g).length = W.length + L.length * c := by
  induction W with
  | nil => exact ⟨[], Pairwise.nil, by simp, by simp⟩
  | cons t W ih =>
    obtain ⟨h1, h2⟩ := pairwise_cons.1 h
    obtain ⟨L, h3, h4, h5⟩ := ih h2
    cases t with
    | start F =>
      refine ⟨F :: L, pairwise_cons.2 ⟨fun G hG => h1 _ ((h4 G).1 hG), h3⟩, fun G => ?_,
        fun g c hg hg' => ?_⟩
      · simp [h4]
      · rw [flatMap_cons, length_append, h5 g c hg hg', hg, length_cons, length_cons, Nat.succ_mul]
        omega
    | letter F j =>
      refine ⟨L, h3, fun G => by simp [h4], fun g c hg hg' => ?_⟩
      rw [flatMap_cons, length_append, h5 g c hg hg', hg', length_cons]
      omega

/-- The length of a word in which the left ends of the fans are replaced by words of length
`c + 1`. -/
private theorem IsFanWord.length_flatMap (h : IsFanWord f m W) (g : FanToken → List FanToken)
    (c : ℕ) (hg : ∀ F, (g (.start F)).length = c + 1) (hg' : ∀ F j, (g (.letter F j)).length = 1) :
    (W.flatMap g).length = W.length + f * c := by
  obtain ⟨L, h1, h2, h3⟩ := exists_count_start W h.pairwise
  have h4 : L.toFinset = Finset.range f := by
    ext F
    rw [mem_toFinset, h2, h.start_mem_iff, Finset.mem_range]
  have h5 := congrArg Finset.card h4
  rw [toFinset_card_of_nodup (h1.imp fun h => ne_of_lt h), Finset.card_range] at h5
  rw [h3 g c hg hg', h5]

theorem IsFanWord.length_separateFans (h : IsFanWord f m W) :
    (separateFans W).length = W.length + f * 2 :=
  h.length_flatMap _ 2 (fun _ => rfl) fun _ _ => rfl

theorem IsFanWord.length_composeFans (h : IsFanWord f m W) (hM : 1 ≤ M) (l : ℕ) :
    (composeFans M l V W).length = W.length + f * (V.length + (M - 1)) := by
  refine h.length_flatMap _ _ (fun F => ?_) fun _ _ => rfl
  simp only [composeStep, length_append, length_map, length_reverse, length_range]
  omega

theorem length_fanWord_one (hm : 1 ≤ m) : (fanWord 1 m).length = m := by
  rw [fanWord_one, singleFan, length_cons, length_map, length_range']
  omega

/-- The recursion for the lengths, `m = 1`. -/
theorem length_fanWord_add_two_one (k : ℕ) :
    (fanWord (k + 2) 1).length = (fanWord (k + 1) 2).length + fanCount (k + 1) 2 * 2 := by
  rw [fanWord_add_two_one, (isFanWord_fanWord (k + 1) (by omega)).length_separateFans]

/-- The recursion for the lengths, `m ≥ 2`: the left end of each of the `f_{k-1}(M)` fans is
replaced by a copy of `fanWord k (m-1)` and `M` letters. -/
theorem length_fanWord_add_two (k m : ℕ) :
    (fanWord (k + 2) (m + 2)).length =
      (fanWord (k + 1) (fanCount (k + 2) (m + 1))).length +
        fanCount (k + 1) (fanCount (k + 2) (m + 1)) *
          ((fanWord (k + 2) (m + 1)).length + (fanCount (k + 2) (m + 1) - 1)) := by
  have hM := fanCount_pos (k + 2) (m + 1)
  rw [fanWord_add_two_add_two, (isFanWord_fanWord (k + 1) hM).length_composeFans hM]

/-- **The lower bound for the length**: the word `fanWord k m` has length at least
`k m f_k(m) / 2`. -/
theorem mul_fanCount_le_two_mul_length (k : ℕ) (hm : 1 ≤ m) :
    k * m * fanCount k m ≤ 2 * (fanWord k m).length := by
  induction k, m using fanWord.induct with
  | case1 m => simp
  | case2 m =>
    rw [fanCount_one, length_fanWord_one hm]
    omega
  | case3 k => omega
  | case4 k ih =>
    have h := ih (by omega)
    rw [fanCount_add_two_one, length_fanWord_add_two_one]
    nlinarith
  | case5 k m ih1 ih2 =>
    have h1 := ih1 (by omega)
    have h2 := ih2 (fanCount_pos _ _)
    have h3 := two_le_fanCount k (m + 1)
    rw [length_fanWord_add_two, fanCount_add_two_succ k (m + 1)]
    generalize fanCount (k + 2) (m + 1) = M at *
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' h3
    rw [show N + 2 - 1 = N + 1 by omega]
    generalize fanCount (k + 1) (N + 2) = F at *
    have h4 := Nat.mul_le_mul_left F h1
    nlinarith

/-- The word `fanWord k m` is a Davenport–Schinzel sequence of order `3`. -/
theorem isDavenportSchinzel_fanWord (k : ℕ) (hm : 1 ≤ m) :
    IsDavenportSchinzel 3 ((fanWord k m).map FanToken.read) :=
  (isFanWord_fanWord k hm).isDavenportSchinzel hm

/-- The letters of the word `fanWord k m` are the pairs `(F, i)` with `F < f_k(m)` and `i < m`. -/
theorem mem_map_read_fanWord_iff (k : ℕ) (hm : 1 ≤ m) {x : ℕ × ℕ} :
    x ∈ (fanWord k m).map FanToken.read ↔ x.1 < fanCount k m ∧ x.2 < m := by
  constructor
  · intro hx
    obtain ⟨t, ht, rfl⟩ := mem_map.1 hx
    exact (isFanWord_fanWord k hm).read_lt hm ht
  · obtain ⟨X, l⟩ := x
    rintro ⟨hX, hl⟩
    refine fanWord_induction (P := fun f m W => ∀ X l, X < f → l < m → (X, l) ∈ W.map FanToken.read)
      (fun m hm X l hX hl => ?_) (fun f W _ _ ih X l hX hl => ?_)
      (fun f M m V W _ hM _ _ hW hV _ X l hX hl => ?_) k m hm X l hX hl
    · obtain rfl : X = 0 := by omega
      rcases Nat.eq_zero_or_pos l with rfl | h
      · exact mem_cons_self
      · refine mem_map.2 ⟨.letter 0 l, mem_cons_of_mem _ (mem_map.2 ⟨l, ?_, rfl⟩), rfl⟩
        rw [mem_range'_1]
        omega
    · obtain rfl : l = 0 := by omega
      obtain ⟨t, ht, h⟩ := mem_map.1 (ih (X / 2) (X % 2) (by omega) (by omega))
      refine mem_map.2 ⟨.letter X 0, mem_flatMap.2 ⟨t, ht, ?_⟩, rfl⟩
      cases t <;> simp only [FanToken.read_start, FanToken.read_letter, Prod.mk.injEq] at h <;>
        simp [separateStep] <;> omega
    · have h1 := Nat.div_add_mod' X M
      have h2 := Nat.mod_lt X hM
      have h3 := (hW.start_mem_iff _).2 ((Nat.div_lt_iff_lt_mul hM).2 hX)
      rcases Nat.lt_or_ge l m with h4 | h4
      · obtain ⟨v, hv, h⟩ := mem_map.1 (hV (X % M) l h2 h4)
        refine mem_map.2 ⟨shiftToken M (X / M) v, mem_flatMap.2 ⟨_, h3,
          mem_append_left _ (mem_map_of_mem hv)⟩, ?_⟩
        cases v <;> simp only [FanToken.read_start, FanToken.read_letter, Prod.mk.injEq] at h <;>
          simp only [shiftToken, FanToken.read_start, FanToken.read_letter, Prod.mk.injEq] <;>
          omega
      · refine mem_map.2 ⟨.letter X l, mem_flatMap.2 ⟨_, h3, mem_append_right _ (mem_map.2
          ⟨X % M, by simpa using h2, ?_⟩)⟩, rfl⟩
        rw [h1, show l = m by omega]

theorem length_fanWord_le_maxLength (k : ℕ) (hm : 1 ≤ m) :
    (fanWord k m).length ≤ maxLength 3 (fanCount k m * m) := by
  have h := (isDavenportSchinzel_fanWord k hm).length_le_maxLength
    (S := Finset.range (fanCount k m) ×ˢ Finset.range m) (n := fanCount k m * m) (fun x hx => by
      obtain ⟨t, ht, rfl⟩ := mem_map.1 hx
      have := (isFanWord_fanWord k hm).read_lt hm ht
      simpa using this) (by simp)
  simpa using h

/-! ### Comparison with the Ackermann hierarchy -/

theorem fanCount_two (m : ℕ) : fanCount 2 m = 2 := by
  induction m with
  | zero => exact fanCount_add_two_zero 0
  | succ m ih => rw [fanCount_add_two_succ, fanCount_one, one_mul, ih]

private theorem two_pow_mul_ackermannHierarchy_le (hk : 2 ≤ k) (n j : ℕ) :
    2 ^ j * ackermannHierarchy k n ≤ ackermannHierarchy k (n + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (Nat.mul_le_mul_left 2 ih).trans (two_mul_ackermannHierarchy_le_succ hk (n + j))

/-- **`f_k(m) ≤ A_k(2 m + 4)`** for `k ≥ 1`. -/
theorem fanCount_le_ackermannHierarchy (hk : 1 ≤ k) (m : ℕ) :
    fanCount k m ≤ ackermannHierarchy k (2 * m + 4) := by
  induction k, hk using Nat.le_induction generalizing m with
  | base =>
    rw [fanCount_one, ackermannHierarchy_one]
    omega
  | succ k hk ihk =>
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      rw [fanCount_two]
      exact (by omega : 2 ≤ 2 * m + 4).trans (le_ackermannHierarchy _ _)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero =>
      rw [fanCount_add_two_zero]
      exact (by omega : 2 ≤ 2 * 0 + 4).trans (le_ackermannHierarchy _ _)
    | succ m ihm =>
      rw [fanCount_add_two_succ, show 2 * (m + 1) + 4 = 2 * m + 4 + 1 + 1 by omega,
        ackermannHierarchy_succ_succ hk, ackermannHierarchy_succ_succ hk]
      have hY : 4 ≤ ackermannHierarchy (k + 2) (2 * m + 4) :=
        (by omega : 4 ≤ 2 * m + 4).trans (le_ackermannHierarchy _ _)
      change fanCount (k + 2) m ≤ ackermannHierarchy (k + 2) (2 * m + 4) at ihm
      change _ ≤ ackermannHierarchy (k + 1) (ackermannHierarchy (k + 1)
        (ackermannHierarchy (k + 2) (2 * m + 4)))
      generalize ackermannHierarchy (k + 2) (2 * m + 4) = Y at *
      have h1 : 3 * Y + 4 ≤ 2 ^ Y := by
        clear ihm
        induction Y, hY using Nat.le_induction with
        | base => norm_num
        | succ Y hY ih =>
          rw [pow_succ]
          omega
      calc fanCount (k + 1) (fanCount (k + 2) m) * fanCount (k + 2) m
          ≤ ackermannHierarchy (k + 1) (2 * Y + 4) * 2 ^ Y :=
            Nat.mul_le_mul ((ihk _).trans (ackermannHierarchy_mono_right _ (by omega)))
              (ihm.trans Nat.lt_two_pow_self.le)
        _ ≤ ackermannHierarchy (k + 1) (2 * Y + 4 + Y) := by
            rw [mul_comm]
            exact two_pow_mul_ackermannHierarchy_le h _ _
        _ ≤ ackermannHierarchy (k + 1) (ackermannHierarchy (k + 1) Y) :=
            ackermannHierarchy_mono_right _ (((by omega : 2 * Y + 4 + Y ≤ 3 * Y + 4).trans h1).trans
              (two_pow_le_ackermannHierarchy h Y))

private theorem le_fanCount (k m : ℕ) : m ≤ fanCount (k + 3) m := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m =>
    induction m with
    | zero => exact fanCount_pos _ _
    | succ m ih =>
      rw [fanCount_add_two_succ (k + 1)]
      have h1 := two_le_fanCount k (fanCount (k + 1 + 2) (m + 1))
      have h2 := Nat.mul_le_mul_right (fanCount (k + 1 + 2) (m + 1)) h1
      change m + 1 ≤ fanCount (k + 1 + 2) (m + 1) at ih
      change m + 1 + 1 ≤ fanCount (k + 2) _ * _
      omega

private theorem le_fanCount_one (k : ℕ) : k ≤ fanCount k 1 := by
  match k with
  | 0 => exact Nat.zero_le _
  | 1 => exact fanCount_pos _ _
  | k + 2 =>
    have ih := le_fanCount_one (k + 1)
    rw [fanCount_add_two_one]
    have h : fanCount (k + 1) 1 ≤ fanCount (k + 1) 2 := by
      cases k with
      | zero => rw [fanCount_one, fanCount_one]
      | succ k =>
        rw [fanCount_add_two_succ k 1]
        exact Nat.le_mul_of_pos_left _ (fanCount_pos _ _)
    omega

/-- `k f_k(1) ≤ f_{k+1}(1)`. -/
theorem mul_fanCount_one_le (k : ℕ) : k * fanCount k 1 ≤ fanCount (k + 1) 1 := by
  match k with
  | 0 => simp
  | 1 =>
    rw [fanCount_one, fanCount_two]
    omega
  | k + 2 =>
    rw [fanCount_add_two_one (k + 1), fanCount_add_two_succ k 1]
    have h : k + 2 ≤ fanCount (k + 1) (fanCount (k + 2) 1) * 2 := by
      match k with
      | 0 => rw [fanCount_one]
      | 1 => rw [fanCount_two]; omega
      | k + 2 =>
        have h1 := le_fanCount_one (k + 4)
        have h2 := le_fanCount k (fanCount (k + 4) 1)
        change k + 4 ≤ fanCount (k + 3) (fanCount (k + 4) 1) * 2
        omega
    calc (k + 2) * fanCount (k + 2) 1 ≤
        fanCount (k + 1) (fanCount (k + 2) 1) * 2 * fanCount (k + 2) 1 := Nat.mul_le_mul_right _ h
      _ = _ := by ring

/-! ### The lower bound with the inverse Ackermann function -/

/-- **The lower bound for superadditive functions**: if `g` is superadditive with `g(n) ≥ n`, and
`g(f_k(1))` is at least the length of the word `fanWord k 1` for every `k`, then
`g(n) ≥ n α(n) / 2 - 2 n` for every `n`. -/
theorem mul_inverseAckermann_le_of_superadditive {g : ℕ → ℕ} (hg : ∀ m n, g m + g n ≤ g (m + n))
    (h1 : ∀ n, n ≤ g n) (h2 : ∀ k, (fanWord k 1).length ≤ g (fanCount k 1)) (n : ℕ) :
    n * inverseAckermann n ≤ 2 * g n + 4 * n := by
  rcases Nat.lt_or_ge 6 (inverseAckermann n) with h | h
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ inverseAckermann n by omega)
    rw [hk] at h ⊢
    have h3 : ackermannDiagonal (k + 1) < n :=
      (lt_inverseAckermann_iff (by omega)).1 (by omega)
    have h4 : fanCount (k + 1) 1 ≤ ackermannDiagonal (k + 1) :=
      (fanCount_le_ackermannHierarchy (by omega) 1).trans
        (ackermannHierarchy_mono_right _ (by omega))
    have h5 : k * fanCount k 1 ≤ n := (mul_fanCount_one_le k).trans (h4.trans h3.le)
    have h6 : k * fanCount k 1 ≤ 2 * g (fanCount k 1) := by
      have h7 := mul_fanCount_le_two_mul_length k (le_refl 1)
      rw [mul_one] at h7
      exact h7.trans (Nat.mul_le_mul_left 2 (h2 k))
    have hj := fanCount_pos k 1
    generalize fanCount k 1 = j at *
    have h7 : ∀ q, q * g j ≤ g (q * j) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, Nat.succ_mul]
        exact (Nat.add_le_add_right ih _).trans (hg _ _)
    have h8 := Nat.div_add_mod n j
    have h9 := Nat.mod_lt n hj
    have h10 := h7 (n / j)
    have h11 := hg (n / j * j) (n % j)
    rw [mul_comm (n / j) j, h8, mul_comm j] at h11
    have h12 := Nat.mul_le_mul_left (n / j) h6
    have h13 : k * n ≤ k * (j * (n / j) + j) := Nat.mul_le_mul_left k (by omega)
    nlinarith
  · have h3 := Nat.mul_le_mul_left n h
    have h4 := h1 n
    omega

/-- **`λ_3(n) ≥ n α(n) / 2 - 2 n`** for every `n`, where `α` is the inverse Ackermann function.
Section 7.3 of J. Matoušek, *Lectures on Discrete Geometry*. -/
theorem mul_inverseAckermann_le_maxLength_three (n : ℕ) :
    n * inverseAckermann n ≤ 2 * maxLength 3 n + 4 * n :=
  mul_inverseAckermann_le_of_superadditive (maxLength_add_le (by omega)) (le_maxLength (by omega))
    (fun k => by simpa using length_fanWord_le_maxLength k (le_refl 1)) n

/-- `λ_3(n) ≥ n α(n) / 6`. -/
theorem mul_inverseAckermann_le_six_mul_maxLength_three (n : ℕ) :
    n * inverseAckermann n ≤ 6 * maxLength 3 n := by
  have h1 := mul_inverseAckermann_le_maxLength_three n
  have h2 := le_maxLength (s := 3) (by omega) n
  omega

/-- If `n α(n) ≤ 2 g(n) + 4 n`, then `g(n) / n` tends to infinity. -/
theorem tendsto_div_of_mul_inverseAckermann_le {g : ℕ → ℕ}
    (h : ∀ n, n * inverseAckermann n ≤ 2 * g n + 4 * n) :
    Tendsto (fun n : ℕ => (g n : ℝ) / n) atTop atTop := by
  have h1 : Tendsto (fun n => ((inverseAckermann n : ℝ) + -4) * (1 / 2)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp tendsto_inverseAckermann)).atTop_mul_const (by norm_num)
  refine tendsto_atTop_mono' _ ((eventually_ge_atTop 1).mono fun n hn => ?_) h1
  have h2 : (n : ℝ) * inverseAckermann n ≤ 2 * g n + 4 * n := by exact_mod_cast h n
  have h3 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ h3]
  linarith

/-- **The numbers `λ_3(n)` are superlinear**: `λ_3(n) / n` tends to infinity. Theorem 7.2.1 of
J. Matoušek, *Lectures on Discrete Geometry*, for sequences. -/
theorem tendsto_maxLength_three_div :
    Tendsto (fun n : ℕ => (maxLength 3 n : ℝ) / n) atTop atTop :=
  tendsto_div_of_mul_inverseAckermann_le mul_inverseAckermann_le_maxLength_three

end TopComb.DavenportSchinzel
