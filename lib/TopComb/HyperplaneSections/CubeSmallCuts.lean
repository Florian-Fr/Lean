module

public import TopComb.HyperplaneSections.CubeCounts

/-!
# The small cut numbers of the cube

The cut numbers of the cube of dimension `d` for a functional with nonnegative coefficients in
increasing order and a level that is not above the center.

* `TopComb.HyperplaneSections.cubeCut_square`: if the vertices of a square lie below the level, then
  the cut number is at least `4 d - 8`.
* `TopComb.HyperplaneSections.cubeCut_star`: if a vertex and three of its neighbors, but no square,
  lie below the level, then the cut number is at least `4 d - 9` for `d ≥ 6` and at least
  `4 d - 10` for `d = 4` and `d = 5`.
* `TopComb.HyperplaneSections.cubeCut_mem_or_le`: **the cut numbers up to `4 d - 10`**.
* `TopComb.HyperplaneSections.le_cubeCut_of_four_le`: for `d ≥ 6` **the cut number is at least
  `4 d - 9` if at least four vertices lie on each side of the level**.

## References

* J. A. De Loera, G. Lopez-Campos, A. J. Torres, *On the number of vertices in hyperplane
  cross-sections of convex polytopes*, arXiv:2412.12419v3, Lemmas 5.4, 5.5 and 5.6.
-/

@[expose] public section

namespace TopComb.HyperplaneSections

variable {L : List ℝ} {a b c t : ℝ}

theorem add_le_cubeCut_cons (ha : 0 ≤ a) (hL : ∀ a ∈ L, 0 ≤ a) (t : ℝ) :
    cubeCut L t + cubeCut L (t - a) ≤ cubeCut (a :: L) t := by
  rw [cubeCut_cons ha hL]
  omega

private theorem length_mul_le_sum {m : ℝ} (hL : ∀ a ∈ L, m ≤ a) : (L.length : ℝ) * m ≤ L.sum := by
  have := List.length_nsmul_le_sum L m hL
  rwa [nsmul_eq_mul] at this

/-- If four vertices of a square lie below a level that is not above the center, then the cut number
is at least `4 (d - 2)`. -/
theorem cubeCut_square (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : ∀ a ∈ L, 0 ≤ a) (hab : a + b < t)
    (ht : 2 * t ≤ (a :: b :: L).sum) : 4 * L.length ≤ cubeCut (a :: b :: L) t := by
  simp only [List.sum_cons] at ht
  have h1 := add_le_cubeCut_cons ha (L := b :: L) (by simpa using ⟨hb, hL⟩) t
  have h2 := add_le_cubeCut_cons hb hL t
  have h3 := add_le_cubeCut_cons hb hL (t - a)
  have k1 := length_le_cubeCut hL (t := t) (by linarith) (by linarith)
  have k2 := length_le_cubeCut hL (t := t - b) (by linarith) (by linarith)
  have k3 := length_le_cubeCut hL (t := t - a) (by linarith) (by linarith)
  have k4 := length_le_cubeCut hL (t := t - a - b) (by linarith) (by linarith)
  omega

/-- If a vertex and three of its neighbors, but no square, lie below the level, then the cut number
is at least `4 d - 9` for `d ≥ 6`, at least `10` for `d = 5` and at least `6` for `d = 4`. -/
theorem cubeCut_star (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hL : ∀ a ∈ L, c ≤ a) (hc : c < t)
    (ht : t ≤ a + b) (hL1 : 1 ≤ L.length) :
    4 * L.length + (if 3 ≤ L.length then 3 else 2) ≤ cubeCut (a :: b :: c :: L) t := by
  have hc0 : 0 < c := by linarith
  have hL0 : ∀ a ∈ L, 0 ≤ a := fun x hx => hc0.le.trans (hL x hx)
  have h1 := add_le_cubeCut_cons ha (L := b :: c :: L)
    (by simpa using ⟨ha.trans hab, hc0.le, hL0⟩) t
  have h2 := add_le_cubeCut_cons (ha.trans hab) (L := c :: L) (by simpa using ⟨hc0.le, hL0⟩) t
  have h3 := add_le_cubeCut_cons hc0.le hL0 t
  have hsum := length_mul_le_sum hL
  have hsum1 : c ≤ L.sum := by
    refine le_trans ?_ hsum
    have : (1 : ℝ) ≤ L.length := by exact_mod_cast hL1
    nlinarith
  have k1 := length_le_cubeCut (L := b :: c :: L) (t := t - a)
    (by simpa using ⟨ha.trans hab, hc0.le, hL0⟩) (by linarith)
    (by simp only [List.sum_cons]; linarith)
  have k2 := length_le_cubeCut (L := c :: L) (t := t - b) (by simpa using ⟨hc0.le, hL0⟩)
    (by linarith) (by simp only [List.sum_cons]; linarith)
  simp only [List.length_cons] at k1 k2
  -- the cut number is positive for every level between zero and the sum
  have hpos {s : ℝ} (hs : 0 < s) (hs' : s ≤ L.sum) :
      1 ≤ cubeCut L s ∧ (s < L.sum → L.length ≤ cubeCut L s) := by
    refine ⟨?_, length_le_cubeCut hL0 hs⟩
    rcases hs'.eq_or_lt with rfl | hs'
    · exact one_le_cubeCut_sum L
    · exact hL1.trans (length_le_cubeCut hL0 hs hs')
  rcases (by omega : L.length = 1 ∨ 2 ≤ L.length) with h4 | h4
  · have k3 := (hpos (s := t - c) (by linarith) (by linarith)).1
    rw [ite_eq_right (by omega)]
    omega
  · have h5 : 2 * c ≤ L.sum := by
      refine le_trans ?_ hsum
      have : (2 : ℝ) ≤ L.length := by exact_mod_cast h4
      nlinarith
    have k3 := (hpos (s := t - c) (by linarith) (by linarith)).2 (by linarith)
    have k4 := hpos (s := t) (by linarith) (by linarith)
    split_ifs with h6
    · have h7 : 3 * c ≤ L.sum := by
        refine le_trans ?_ hsum
        have : (3 : ℝ) ≤ L.length := by exact_mod_cast h6
        nlinarith
      have k5 := k4.2 (by linarith)
      omega
    · omega

/-- **The small cut numbers of the cube** (arXiv:2412.12419, Lemmas 5.5 and 5.6). Let `d ≥ 4` be the
number of coefficients, which are nonnegative and in increasing order, and let the level be at most
the value of the center. Then the cut number is zero, a power `2 ^ r` where `r` is the number of
zero coefficients, one of the numbers `d`, `2 d - 2`, `3 d - 5`, `3 d - 4`, or at least
`4 d - 9`. -/
theorem cubeCut_mem_or_le (h0 : ∀ a ∈ L, 0 ≤ a) (hs : L.Pairwise (· ≤ ·)) (hd : 4 ≤ L.length)
    (ht : 2 * t ≤ L.sum) :
    cubeCut L t ∈ ({0, 2 ^ L.count 0, L.length, 2 * L.length - 2, 3 * L.length - 5,
      3 * L.length - 4} : Set ℕ) ∨ 4 * L.length - 9 ≤ cubeCut L t := by
  obtain ⟨a, b, c, L, rfl⟩ : ∃ a b c L', L = a :: b :: c :: L' := by
    match L, hd with
    | a :: b :: c :: L, _ => exact ⟨a, b, c, L, rfl⟩
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hs h0
  obtain ⟨⟨hab, hac, haL⟩, ⟨hbc, hbL⟩, hcL, -⟩ := hs
  obtain ⟨ha, hb, hc, hL⟩ := h0
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hall : ∀ x ∈ a :: b :: c :: L, 0 ≤ x := by simpa using ⟨ha, hb, hc, hL⟩
  rcases lt_trichotomy t 0 with h | rfl | h
  · exact Or.inl (Or.inl (cubeCut_eq_zero hall h))
  · exact Or.inl (Or.inr (Or.inl (cubeCut_zero hall)))
  rcases le_or_gt t a with h1 | h1
  · have := cubeCut_eq_length (L := a :: b :: c :: L) h (by
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨h1, h1.trans hab, h1.trans hac, fun x hx => h1.trans (haL x hx)⟩)
    exact Or.inl (Or.inr (Or.inr (Or.inl this)))
  rcases le_or_gt t b with h2 | h2
  · have := cubeCut_two (L := b :: c :: L) ha h1 (by
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨h2, h2.trans hbc, fun x hx => h2.trans (hbL x hx)⟩)
    rw [this]
    simp only [List.length_cons]
    omega
  rcases lt_or_ge (a + b) t with h3 | h3
  · have := cubeCut_square (L := c :: L) ha hb (by simpa using ⟨hc, hL⟩) h3 ht
    simp only [List.length_cons] at this ⊢
    omega
  rcases le_or_gt t c with h4 | h4
  · have := cubeCut_three (L := c :: L) ha hab h2 h3 (by
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨h4, fun x hx => h4.trans (hcL x hx)⟩)
    rw [this]
    simp only [List.length_cons]
    split_ifs <;> omega
  · simp only [List.length_cons] at hd
    have := cubeCut_star (L := L) ha hab hbc hcL h4 h3 (by omega)
    simp only [List.length_cons]
    split_ifs at this <;> omega

/-- The number of vertices below a level that is not above the center: it is at most three, or the
cut number is at least `4 d - 9` for `d ≥ 6`. -/
private theorem le_cubeCut_of_sorted (h0 : ∀ a ∈ L, 0 ≤ a) (hs : L.Pairwise (· ≤ ·))
    (hd : 6 ≤ L.length) (ht : 2 * t ≤ L.sum) (h : 4 ≤ sumCount L fun s => decide (s < t)) :
    4 * L.length - 9 ≤ cubeCut L t := by
  obtain ⟨a, b, c, L, rfl⟩ : ∃ a b c L', L = a :: b :: c :: L' := by
    match L, hd with
    | a :: b :: c :: L, _ => exact ⟨a, b, c, L, rfl⟩
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hs h0
  obtain ⟨⟨hab, hac, haL⟩, ⟨hbc, hbL⟩, hcL, -⟩ := hs
  obtain ⟨ha, hb, hc, hL⟩ := h0
  have hall : ∀ x ∈ a :: b :: c :: L, 0 ≤ x := by simpa using ⟨ha, hb, hc, hL⟩
  rcases le_or_gt t 0 with h' | h'
  · rw [sumCount_eq_zero hall fun s hs _ => by simp [h'.trans hs]] at h
    omega
  -- the number of vertices of a face below the level
  have key {L : List ℝ} {t' : ℝ} (ht' : 0 ≤ t') (hL : ∀ x ∈ L, t' ≤ x) :
      (sumCount L fun s => decide (s + (t - t') < t)) ≤ 1 := by
    rw [sumCount_eq_toNat ht' hL fun s hs => by simp; linarith]
    exact Bool.toNat_le _
  rcases le_or_gt t c with h1 | h1
  · rcases lt_or_ge (a + b) t with h3 | h3
    · have := cubeCut_square (L := c :: L) ha hb (by simpa using ⟨hc, hL⟩) h3 ht
      simp only [List.length_cons] at this ⊢
      omega
    · have hcL' : ∀ x ∈ c :: L, t ≤ x := by
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨h1, fun x hx => h1.trans (hcL x hx)⟩
      have k1 := key h'.le hcL'
      have k2 : (sumCount (c :: L) fun s => decide (s + b < t)) ≤ 1 :=
        (sumCount_mono (fun x hx => h'.le.trans (hcL' x hx)) fun s _ _ h => by
          simp only [decide_eq_true_eq] at h ⊢; linarith).trans k1
      have k3 : (sumCount (c :: L) fun s => decide (s + a < t)) ≤ 1 :=
        (sumCount_mono (fun x hx => h'.le.trans (hcL' x hx)) fun s _ _ h => by
          simp only [decide_eq_true_eq] at h ⊢; linarith).trans k1
      have k4 : (sumCount (c :: L) fun s => decide (s + b + a < t)) = 0 :=
        sumCount_eq_zero (fun x hx => h'.le.trans (hcL' x hx)) fun s h0 _ => by
          simp only [decide_eq_false_iff_not]; linarith
      have k5 : (sumCount (c :: L) fun s => decide (s < t)) ≤ 1 := by simpa using k1
      have k6 : (sumCount (a :: b :: c :: L) fun s => decide (s < t)) =
          (sumCount (c :: L) fun s => decide (s < t)) +
            (sumCount (c :: L) fun s => decide (s + b < t)) +
              ((sumCount (c :: L) fun s => decide (s + a < t)) +
                sumCount (c :: L) fun s => decide (s + b + a < t)) := rfl
      omega
  · rcases lt_or_ge (a + b) t with h3 | h3
    · have := cubeCut_square (L := c :: L) ha hb (by simpa using ⟨hc, hL⟩) h3 ht
      simp only [List.length_cons] at this ⊢
      omega
    · simp only [List.length_cons] at hd
      have := cubeCut_star (L := L) ha hab hbc hcL h1 h3 (by omega)
      simp only [List.length_cons]
      rw [ite_eq_left (by omega)] at this
      omega

/-- **Cuts with at least four vertices on each side** (arXiv:2412.12419, Lemma 5.6; the range here
is `d ≥ 6`). If at least four vertices of the cube of dimension `d` lie below the level and at least
four vertices lie above it, then the cut number is at least `4 d - 9`. -/
theorem le_cubeCut_of_four_le (h0 : ∀ a ∈ L, 0 ≤ a) (hd : 6 ≤ L.length)
    (h1 : 4 ≤ sumCount L fun s => decide (s < t)) (h2 : 4 ≤ sumCount L fun s => decide (t < s)) :
    4 * L.length - 9 ≤ cubeCut L t := by
  have hp := L.perm_insertionSort (· ≤ ·)
  have hs := L.pairwise_insertionSort (· ≤ ·)
  have h0' : ∀ a ∈ L.insertionSort (· ≤ ·), 0 ≤ a := fun a ha => h0 a (hp.mem_iff.1 ha)
  rw [← cubeCut_perm hp, ← hp.length_eq]
  rw [← sumCount_perm hp] at h1 h2
  rw [← hp.length_eq] at hd
  rcases le_total (2 * t) (L.insertionSort (· ≤ ·)).sum with h | h
  · exact le_cubeCut_of_sorted h0' hs hd h h1
  · rw [← cubeCut_sum_sub h0']
    refine le_cubeCut_of_sorted h0' hs hd (by linarith) ?_
    rw [← sumCount_sub] at h2
    refine h2.trans (sumCount_mono h0' fun s _ _ h => ?_)
    simp only [decide_eq_true_eq] at h ⊢
    linarith

end TopComb.HyperplaneSections
