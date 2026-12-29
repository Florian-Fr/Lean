module

public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.List.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Counting vertices and edges of the cube by the values of a linear functional

A linear functional on the cube `[0, 1]^d` is given by the list `L` of its `d` coefficients. Its
values on the vertices are the sums of the sublists of `L`. The numbers of vertices and of edges
with prescribed values are computed by recursion on the list.

* `TopComb.HyperplaneSections.sumCount L p`: the number of the vertices whose value satisfies `p`.
* `TopComb.HyperplaneSections.edgeCount L p q`: the number of the edges with a value at the lower
  end that satisfies `p` and a value at the upper end that satisfies `q`.
* `TopComb.HyperplaneSections.cubeCut L t`: the number of vertices with the value `t` plus the
  number of edges with ends on different sides of `t`.
* `TopComb.HyperplaneSections.cubeCut_perm`, `TopComb.HyperplaneSections.exists_cubeCut_map_abs`:
  permutations of the coefficients, and changes of their signs.
* `TopComb.HyperplaneSections.length_le_cubeCut`: **if the level separates two vertices, then the
  cut number is at least `d`**.

## References

* J. A. De Loera, G. Lopez-Campos, A. J. Torres, *On the number of vertices in hyperplane
  cross-sections of convex polytopes*, arXiv:2412.12419v3, Section 5.
-/

@[expose] public section

namespace TopComb.HyperplaneSections

section Defs

variable {α β : Type*} [AddCommMonoid α] [AddCommMonoid β]

/-- The number of sublists of `L` (as sets of positions) whose sum satisfies `p`. This is the number
of vertices of the cube with a value that satisfies `p`. -/
def sumCount : List α → (α → Bool) → ℕ
  | [], p => (p 0).toNat
  | a :: L, p => sumCount L p + sumCount L fun s => p (s + a)

/-- The number of pairs of a sublist of `L` and a further element of `L` such that the sum of the
sublist satisfies `p` and the sum with the further element satisfies `q`. This is the number of
edges of the cube with the corresponding values at their lower and upper ends. -/
def edgeCount : List α → (α → Bool) → (α → Bool) → ℕ
  | [], _, _ => 0
  | a :: L, p, q => edgeCount L p q + edgeCount L (fun s => p (s + a)) (fun s => q (s + a)) +
      sumCount L fun s => p s && q (s + a)

theorem sumCount_map (f : α →+ β) (L : List α) (p : β → Bool) :
    sumCount (L.map f) p = sumCount L fun s => p (f s) := by
  induction L generalizing p with
  | nil => simp [sumCount]
  | cons a L ih => simp [sumCount, ih]

theorem edgeCount_map (f : α →+ β) (L : List α) (p q : β → Bool) :
    edgeCount (L.map f) p q = edgeCount L (fun s => p (f s)) fun s => q (f s) := by
  induction L generalizing p q with
  | nil => simp [edgeCount]
  | cons a L ih => simp [edgeCount, ih, sumCount_map]

theorem sumCount_perm {L L' : List α} (h : L.Perm L') (p : α → Bool) :
    sumCount L p = sumCount L' p := by
  induction h generalizing p with
  | nil => rfl
  | cons a _ ih => simp only [sumCount, ih]
  | swap a b L =>
    simp only [sumCount, add_right_comm _ b a]
    omega
  | trans _ _ h1 h2 => rw [h1, h2]

theorem edgeCount_perm {L L' : List α} (h : L.Perm L') (p q : α → Bool) :
    edgeCount L p q = edgeCount L' p q := by
  induction h generalizing p q with
  | nil => rfl
  | cons a h ih => simp only [edgeCount, ih, sumCount_perm h]
  | swap a b L =>
    simp only [edgeCount, sumCount, add_right_comm _ b a]
    omega
  | trans _ _ h1 h2 => rw [h1, h2]

theorem sumCount_true (L : List α) : sumCount L (fun _ => true) = 2 ^ L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [sumCount, ih, List.length_cons, pow_succ]; omega

theorem sumCount_false (L : List α) : sumCount L (fun _ => false) = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [sumCount, ih]

end Defs

/-- The number of vertices of the cube on the level `t` plus the number of edges with ends on
different sides of `t`, for the functional with the coefficients `L`. -/
noncomputable def cubeCut (L : List ℝ) (t : ℝ) : ℕ :=
  sumCount L (fun s => decide (s = t)) + edgeCount L (fun s => decide (s < t))
    (fun s => decide (t < s)) + edgeCount L (fun s => decide (t < s)) fun s => decide (s < t)

variable {L : List ℝ} {t a : ℝ}

theorem cubeCut_perm {L' : List ℝ} (h : L.Perm L') (t : ℝ) : cubeCut L t = cubeCut L' t := by
  simp only [cubeCut, sumCount_perm h, edgeCount_perm h]

private theorem exists_shift (L : List ℝ) : ∃ c : ℝ, ∀ p q : ℝ → Bool,
    sumCount (L.map fun a => |a|) p = sumCount L (fun s => p (s + c)) ∧
    edgeCount (L.map fun a => |a|) p q + edgeCount (L.map fun a => |a|) q p =
      edgeCount L (fun s => p (s + c)) (fun s => q (s + c)) +
        edgeCount L (fun s => q (s + c)) fun s => p (s + c) := by
  induction L with
  | nil => exact ⟨0, by simp [sumCount, edgeCount]⟩
  | cons a L ih =>
    obtain ⟨c, h⟩ := ih
    rcases le_or_gt 0 a with ha | ha
    · refine ⟨c, fun p q => ⟨?_, ?_⟩⟩
      · simp only [List.map_cons, sumCount, (h _ q).1, abs_of_nonneg ha, add_right_comm _ c a]
      · have h1 := (h p q).2
        have h2 := (h (fun s => p (s + a)) fun s => q (s + a)).2
        simp only [List.map_cons, edgeCount, (h _ q).1, abs_of_nonneg ha, add_right_comm _ c a]
          at h1 h2 ⊢
        omega
    · refine ⟨c - a, fun p q => ⟨?_, ?_⟩⟩
      · simp only [List.map_cons, sumCount, (h _ q).1, abs_of_neg ha]
        rw [add_comm]
        congr 2 <;> funext s <;> congr 1 <;> ring
      · have h1 := (h p q).2
        have h2 := (h (fun s => p (s + -a)) fun s => q (s + -a)).2
        simp only [List.map_cons, edgeCount, (h _ q).1, abs_of_neg ha]
        have e1 (s : ℝ) : s + a + (c - a) = s + c := by ring
        have e2 (s : ℝ) : s + (c - a) = s + c + -a := by ring
        simp only [e1, e2, Bool.and_comm (p _) (q _)] at h1 h2 ⊢
        omega

/-- **Reflections of the cube**: the cut numbers do not change if the coefficients are replaced by
their absolute values and the level is changed. -/
theorem exists_cubeCut_map_abs (L : List ℝ) (t : ℝ) :
    ∃ t', cubeCut (L.map fun a => |a|) t' = cubeCut L t := by
  obtain ⟨c, h⟩ := exists_shift L
  refine ⟨t + c, ?_⟩
  have h1 := h (fun s => decide (s < t + c)) fun s => decide (t + c < s)
  have h2 := (h (fun s => decide (s = t + c)) fun _ => true).1
  simp only [add_lt_add_iff_right, add_left_inj] at h1 h2
  rw [cubeCut, cubeCut, add_assoc, add_assoc, h1.2, h2]

/-! ### Functionals with nonnegative coefficients -/

theorem sumCount_le_add {p q r : ℝ → Bool} (hL : ∀ a ∈ L, 0 ≤ a)
    (h : ∀ s, 0 ≤ s → s ≤ L.sum → p s = true → q s = true ∨ r s = true) :
    sumCount L p ≤ sumCount L q + sumCount L r := by
  induction L generalizing p q r with
  | nil =>
    have := h 0 le_rfl (by simp)
    simp only [sumCount]
    revert this
    cases p 0 <;> cases q 0 <;> cases r 0 <;> simp
  | cons a L ih =>
    have ha := hL a (by simp)
    have hL' : ∀ a ∈ L, 0 ≤ a := fun b hb => hL b (by simp [hb])
    rw [List.sum_cons] at h
    have h1 := ih (p := p) (q := q) (r := r) hL' fun s h0 h1 => h s h0 (by linarith)
    have h2 := ih (p := fun s => p (s + a)) (q := fun s => q (s + a)) (r := fun s => r (s + a)) hL'
      fun s h0 h1 => h (s + a) (by linarith) (by linarith)
    simp only [sumCount]
    omega

theorem sumCount_mono {p q : ℝ → Bool} (hL : ∀ a ∈ L, 0 ≤ a)
    (h : ∀ s, 0 ≤ s → s ≤ L.sum → p s = true → q s = true) : sumCount L p ≤ sumCount L q := by
  have h1 := sumCount_le_add (r := fun _ => false) hL fun s h0 h1 h2 => Or.inl (h s h0 h1 h2)
  rwa [sumCount_false, add_zero] at h1

theorem sumCount_congr {p q : ℝ → Bool} (hL : ∀ a ∈ L, 0 ≤ a)
    (h : ∀ s, 0 ≤ s → s ≤ L.sum → (p s = true ↔ q s = true)) : sumCount L p = sumCount L q :=
  le_antisymm (sumCount_mono hL fun s h0 h1 => (h s h0 h1).1)
    (sumCount_mono hL fun s h0 h1 => (h s h0 h1).2)

theorem sumCount_eq_zero {p : ℝ → Bool} (hL : ∀ a ∈ L, 0 ≤ a)
    (h : ∀ s, 0 ≤ s → s ≤ L.sum → p s = false) : sumCount L p = 0 := by
  rw [← sumCount_false L]
  exact sumCount_congr hL fun s h0 h1 => by simp [h s h0 h1]

/-- The vertex with the value `0` contributes to a number of vertices. -/
theorem one_le_sumCount {p : ℝ → Bool} (h : p 0 = true) : 1 ≤ sumCount L p := by
  induction L with
  | nil => simp [sumCount, h]
  | cons a L ih => rw [sumCount]; omega

/-- The vertex with the largest value contributes to a number of vertices. -/
theorem one_le_sumCount_of_sum {p : ℝ → Bool} (h : p L.sum = true) : 1 ≤ sumCount L p := by
  induction L generalizing p with
  | nil =>
    rw [List.sum_nil] at h
    simp [sumCount, h]
  | cons a L ih =>
    have := ih (p := fun s => p (s + a)) (by rwa [add_comm, ← List.sum_cons])
    rw [sumCount]
    omega

/-- If all coefficients are at least `t`, then only the vertex with the value `0` is below `t`. -/
theorem sumCount_eq_toNat {p : ℝ → Bool} (ht : 0 ≤ t) (hL : ∀ a ∈ L, t ≤ a)
    (h : ∀ s, t ≤ s → p s = false) : sumCount L p = (p 0).toNat := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hL' : ∀ a ∈ L, t ≤ a := fun b hb => hL b (by simp [hb])
    rw [sumCount, ih hL', sumCount_eq_zero (fun b hb => ht.trans (hL' b hb)) fun s h0 _ =>
      h _ (by linarith [hL a (by simp)]), add_zero]

theorem edgeCount_eq_zero {p q : ℝ → Bool} (hL : ∀ a ∈ L, 0 ≤ a)
    (h : ∀ s a, 0 ≤ s → 0 ≤ a → s + a ≤ L.sum → p s = true → q (s + a) = false) :
    edgeCount L p q = 0 := by
  induction L generalizing p q with
  | nil => rfl
  | cons a L ih =>
    have ha := hL a (by simp)
    have hL' : ∀ a ∈ L, 0 ≤ a := fun b hb => hL b (by simp [hb])
    rw [List.sum_cons] at h
    rw [edgeCount, ih hL' fun s b h0 h1 h2 => h s b h0 h1 (by linarith),
      ih hL' fun s b h0 h1 h2 h3 => ?_, sumCount_eq_zero hL' fun s h0 h1 => ?_]
    · have := h s a h0 ha (by linarith)
      cases h2 : p s
      · rfl
      · simp [this h2]
    · rw [add_right_comm]
      exact h (s + a) b (by linarith) h1 (by linarith) h3

/-- For nonnegative coefficients the values increase along the edges. -/
theorem cubeCut_eq (hL : ∀ a ∈ L, 0 ≤ a) (t : ℝ) : cubeCut L t =
    sumCount L (fun s => decide (s = t)) + edgeCount L (fun s => decide (s < t))
      fun s => decide (t < s) := by
  rw [cubeCut, edgeCount_eq_zero (q := fun s => decide (s < t)) hL, add_zero]
  intro s a _ h1 _ h2
  simp only [decide_eq_true_eq] at h2
  simp only [decide_eq_false_iff_not, not_lt]
  linarith

/-- **The recursion for the cut numbers**: the two facets with a fixed first coordinate and the
edges between them. -/
theorem cubeCut_cons (ha : 0 ≤ a) (hL : ∀ a ∈ L, 0 ≤ a) (t : ℝ) : cubeCut (a :: L) t =
    cubeCut L t + cubeCut L (t - a) + sumCount L fun s => decide (s < t) && decide (t < s + a) := by
  rw [cubeCut_eq (by simpa using ⟨ha, hL⟩), cubeCut_eq hL, cubeCut_eq hL]
  simp only [sumCount, edgeCount, ← lt_sub_iff_add_lt, ← sub_lt_iff_lt_add, ← eq_sub_iff_add_eq]
  omega

theorem cubeCut_eq_zero (hL : ∀ a ∈ L, 0 ≤ a) (ht : t < 0) : cubeCut L t = 0 := by
  rw [cubeCut_eq hL, sumCount_eq_zero hL, edgeCount_eq_zero hL]
  · intro s a h0 _ _ h
    simp only [decide_eq_true_eq] at h
    linarith
  · intro s h0 _
    simp only [decide_eq_false_iff_not]
    linarith

/-- On the level `0` there are `2 ^ r` vertices, where `r` is the number of zero coefficients. -/
theorem cubeCut_zero (hL : ∀ a ∈ L, 0 ≤ a) : cubeCut L 0 = 2 ^ L.count 0 := by
  induction L with
  | nil => simp [cubeCut, sumCount, edgeCount]
  | cons a L ih =>
    have ha := hL a (by simp)
    have hL' : ∀ a ∈ L, 0 ≤ a := fun b hb => hL b (by simp [hb])
    rw [cubeCut_cons ha hL', ih hL', sumCount_eq_zero hL' fun s h0 _ => by simp [h0.not_gt],
      List.count_cons]
    rcases ha.eq_or_lt with rfl | ha
    · simp [ih hL', pow_succ, mul_two]
    · rw [cubeCut_eq_zero hL' (by linarith), ite_eq_right (by simpa using ha.ne'), add_zero,
        add_zero, add_zero]

/-- If exactly one vertex lies below the level, then the cut number is `d`. -/
theorem cubeCut_eq_length (ht : 0 < t) (hL : ∀ a ∈ L, t ≤ a) : cubeCut L t = L.length := by
  induction L with
  | nil => simp [cubeCut, sumCount, edgeCount, ht.ne]
  | cons a L ih =>
    have ha := hL a (by simp)
    have hL' : ∀ a ∈ L, t ≤ a := fun b hb => hL b (by simp [hb])
    have hL0 : ∀ a ∈ L, 0 ≤ a := fun b hb => ht.le.trans (hL' b hb)
    rw [cubeCut_cons (ht.le.trans ha) hL0, ih hL', sumCount_eq_toNat ht.le hL' fun s hs => by
      simp [hs.not_gt], List.length_cons]
    rcases ha.eq_or_lt with rfl | ha
    · rw [sub_self, cubeCut_zero hL0, List.count_eq_zero.2 fun h => (hL' 0 h).not_gt ht]
      simp
    · rw [cubeCut_eq_zero hL0 (by linarith)]
      simp [ht, ha]

/-- If exactly two vertices lie below the level, then the cut number is `2 d - 2`. -/
theorem cubeCut_two (h0 : 0 ≤ a) (ha : a < t) (hL : ∀ a ∈ L, t ≤ a) :
    cubeCut (a :: L) t = 2 * L.length := by
  have ht : 0 < t := h0.trans_lt ha
  rw [cubeCut_cons h0 fun b hb => ht.le.trans (hL b hb), cubeCut_eq_length ht hL,
    cubeCut_eq_length (sub_pos.2 ha) fun b hb => by linarith [hL b hb],
    sumCount_eq_toNat ht.le hL fun s hs => by simp [hs.not_gt]]
  simp [ha.not_gt]
  omega

/-- If exactly three vertices lie below the level, then the cut number is `3 d - 4` or `3 d - 5`. -/
theorem cubeCut_three {b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b < t) (hab' : t ≤ a + b)
    (hL : ∀ a ∈ L, t ≤ a) :
    cubeCut (a :: b :: L) t = 3 * L.length + 1 + if t < a + b then 1 else 0 := by
  have ht : 0 < t := (h0.trans hab).trans_lt hb
  have hL0 : ∀ c ∈ L, 0 ≤ c := fun c hc => ht.le.trans (hL c hc)
  rw [cubeCut_cons h0 (by simpa using ⟨h0.trans hab, hL0⟩), cubeCut_two (h0.trans hab) hb hL,
    cubeCut_eq_length (by linarith) (by
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨by linarith, fun c hc => by linarith [hL c hc]⟩), sumCount,
    sumCount_eq_toNat ht.le hL fun s hs => by simp [hs.not_gt],
    sumCount_eq_toNat ht.le hL fun s hs => by simp [(by linarith : ¬ s + b < t)], List.length_cons]
  simp only [ht, zero_add, hb, (hab.trans_lt hb).not_gt, add_comm b a, decide_true, decide_false,
    Bool.and_false, Bool.true_and, Bool.toNat_false]
  split_ifs with h <;> simp [h] <;> omega

/-- **The lower bound for the cut numbers of the cube**: if a level separates two vertices of the
cube of dimension `d`, then its cut number is at least `d`. -/
theorem length_le_cubeCut (hL : ∀ a ∈ L, 0 ≤ a) (ht : 0 < t) (ht' : t < L.sum) :
    L.length ≤ cubeCut L t := by
  induction L generalizing t with
  | nil => simp
  | cons a L ih =>
    have ha := hL a (by simp)
    have hL' : ∀ a ∈ L, 0 ≤ a := fun b hb => hL b (by simp [hb])
    rw [List.sum_cons] at ht'
    rw [cubeCut_cons ha hL', List.length_cons]
    rcases lt_or_ge t L.sum with h1 | h1 <;> rcases lt_or_ge a t with h2 | h2
    · have h3 := ih hL' ht h1
      have h4 := ih hL' (sub_pos.2 h2) (by linarith)
      have h5 : 1 ≤ L.length := by
        rw [Nat.one_le_iff_ne_zero, Ne, List.length_eq_zero_iff]
        rintro rfl
        rw [List.sum_nil] at h1
        linarith
      omega
    · have h3 := ih hL' ht h1
      have h4 : 1 ≤ cubeCut L (t - a) +
          sumCount L fun s => decide (s < t) && decide (t < s + a) := by
        rcases h2.eq_or_lt with rfl | h2
        · rw [sub_self, cubeCut_zero hL']
          have := Nat.one_le_two_pow (n := L.count 0)
          omega
        · have := one_le_sumCount (L := L) (p := fun s => decide (s < t) && decide (t < s + a))
            (by simp [ht, h2])
          omega
      omega
    · have h3 := ih hL' (sub_pos.2 h2) (by linarith)
      have h4 : 1 ≤ cubeCut L t + sumCount L fun s => decide (s < t) && decide (t < s + a) := by
        rcases h1.eq_or_lt with h1 | h1
        · have := one_le_sumCount_of_sum (L := L) (p := fun s => decide (s = t)) (by simp [h1])
          rw [cubeCut]
          omega
        · have := one_le_sumCount_of_sum (L := L)
            (p := fun s => decide (s < t) && decide (t < s + a)) (by simp [h1]; linarith)
          omega
      omega
    · -- every edge of the first direction contributes
      have h3 : sumCount L (fun _ => true) ≤ sumCount L (fun s => decide (s = t)) +
          sumCount L fun s => !decide (s = t) :=
        sumCount_le_add hL' fun s _ _ _ => by by_cases h : s = t <;> simp [h]
      have h4 : (sumCount L fun s => !decide (s = t)) ≤ sumCount L (fun s => decide (s = t - a)) +
          sumCount L fun s => decide (s < t) && decide (t < s + a) := by
        refine sumCount_le_add hL' fun s h0 hs h => ?_
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
        simp only [decide_eq_true_eq, Bool.and_eq_true]
        rcases (show t ≤ s + a by linarith).eq_or_lt with h5 | h5
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨lt_of_le_of_ne (hs.trans h1) h, h5⟩
      have h5 : sumCount L (fun s => decide (s = t)) ≤ cubeCut L t := by rw [cubeCut]; omega
      have h6 : sumCount L (fun s => decide (s = t - a)) ≤ cubeCut L (t - a) := by
        rw [cubeCut]; omega
      have h7 := Nat.lt_two_pow_self (n := L.length)
      rw [← sumCount_true L] at h7
      omega

/-- On the largest value there is a vertex. -/
theorem one_le_cubeCut_sum (L : List ℝ) : 1 ≤ cubeCut L L.sum := by
  have := one_le_sumCount_of_sum (L := L) (p := fun s => decide (s = L.sum)) (by simp)
  rw [cubeCut]
  omega

/-- The antipodal map of the cube. -/
theorem sumCount_sub (L : List ℝ) (p : ℝ → Bool) :
    (sumCount L fun s => p (L.sum - s)) = sumCount L p := by
  induction L generalizing p with
  | nil => simp [sumCount]
  | cons a L ih =>
    have h1 := ih p
    have h2 := ih fun s => p (s + a)
    have e1 : (fun s => p (a + L.sum - s)) = fun s => p (L.sum - s + a) := by
      funext s
      rw [add_sub_assoc, add_comm]
    have e2 : (fun s => p (a + L.sum - (s + a))) = fun s => p (L.sum - s) := by
      funext s
      rw [add_comm s a, add_sub_add_left_eq_sub]
    rw [sumCount, sumCount, List.sum_cons, e1, e2, h1, h2, add_comm]

/-- **Central symmetry**: opposite levels have the same cut number. -/
theorem cubeCut_sum_sub (hL : ∀ a ∈ L, 0 ≤ a) (t : ℝ) : cubeCut L (L.sum - t) = cubeCut L t := by
  induction L generalizing t with
  | nil =>
    simp only [List.sum_nil, zero_sub]
    simp [cubeCut, sumCount, edgeCount, eq_comm]
  | cons a L ih =>
    have ha := hL a (by simp)
    have hL' : ∀ a ∈ L, 0 ≤ a := fun b hb => hL b (by simp [hb])
    rw [cubeCut_cons ha hL', cubeCut_cons ha hL', List.sum_cons,
      show a + L.sum - t = L.sum - (t - a) by ring, ih hL',
      show L.sum - (t - a) - a = L.sum - t by ring, ih hL',
      ← sumCount_sub L fun s => decide (s < t) && decide (t < s + a)]
    have h : (fun s => decide (s < L.sum - (t - a)) && decide (L.sum - (t - a) < s + a)) =
        fun s => decide (L.sum - s < t) && decide (t < L.sum - s + a) := by
      funext s
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [h]
    omega

end TopComb.HyperplaneSections
