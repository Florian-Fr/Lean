module

public import TopComb.Polytopes.PilesOfCubes

/-!
# Maxima of convex and concave sequences

Let `φ` be a function that is strictly convex on the natural numbers. The functions
`c * m + s * φ m` on `{0, …, n}` attain their maximum on the following sets.

* `TopComb.Polytopes.maxSet g n`: the set of the maximum points of `g` on `{0, …, n}`.
* `s < 0`: a point or a pair `{k, k + 1}` (`TopComb.Polytopes.IsLowerLabel`).
* `s > 0`: the set `{0}`, `{n}` or `{0, n}` (`TopComb.Polytopes.IsUpperLabel`).
* `s = 0`: the set `{0}`, `{n}` or `{0, …, n}` (`TopComb.Polytopes.IsSideLabel`).
* `TopComb.Polytopes.maxSet_label` and `TopComb.Polytopes.exists_maxSet_eq_of_isLowerLabel`,
  `…_of_isUpperLabel`, `…_of_isSideLabel`: **all these sets and no others occur.**
-/

@[expose] public section

open Set Convex TopComb.GeometricPolyhedralComplex

namespace TopComb.Polytopes

variable {h g : ℕ → ℝ} {n : ℕ}

/-- The values of a strictly convex sequence between two points are less than one of the values at
these points. -/
theorem lt_or_lt_of_strictConvex (hh : ∀ k, 2 * h (k + 1) < h k + h (k + 2)) {a c b : ℕ}
    (hac : a < c) (hcb : c < b) : h c < h a ∨ h c < h b := by
  have hD : StrictMono fun k => h (k + 1) - h k := strictMono_nat_of_lt_succ fun k => by
    have := hh k
    change h (k + 1) - h k < h (k + 1 + 1) - h (k + 1)
    linarith
  obtain ⟨e, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
  rcases lt_or_ge (h (e + 1) - h e) 0 with h0 | h0
  · left
    have key : ∀ j, a ≤ j → j ≤ e → h (j + 1) < h a := by
      intro j haj
      induction j, haj using Nat.le_induction with
      | base =>
        intro hae
        have := (hD.monotone hae).trans_lt h0
        change h (a + 1) - h a < 0 at this
        linarith
      | succ j haj ih =>
        intro hje
        have h1 := (hD.monotone hje).trans_lt h0
        change h (j + 1 + 1) - h (j + 1) < 0 at h1
        have := ih (by omega)
        linarith
    exact key e (by omega) le_rfl
  · right
    have key : ∀ j, e + 2 ≤ j → h (e + 1) < h j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base =>
        have h1 : h (e + 1) - h e < h (e + 1 + 1) - h (e + 1) := hD (Nat.lt_succ_self e)
        change h (e + 1) < h (e + 1 + 1)
        linarith
      | succ j hj ih =>
        have h1 : h (e + 1) - h e < h (j + 1) - h j := hD (by omega)
        linarith
    exact key b (by omega)

open Classical in
/-- **The maximum points** of a function on `{0, …, n}`. -/
noncomputable def maxSet (g : ℕ → ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun k => ∀ m ≤ n, g m ≤ g k

theorem mem_maxSet {k : ℕ} : k ∈ maxSet g n ↔ k ≤ n ∧ ∀ m ≤ n, g m ≤ g k := by
  simp [maxSet]

theorem maxSet_nonempty : (maxSet g n).Nonempty := by
  obtain ⟨k, hk, h⟩ := (Finset.range (n + 1)).exists_max_image g ⟨0, by simp⟩
  exact ⟨k, mem_maxSet.2 ⟨by simpa [Nat.lt_succ_iff] using hk,
    fun m hm => h m (by simpa [Nat.lt_succ_iff] using hm)⟩⟩

/-- The sets `{k}` and `{k, k + 1}`. -/
def IsLowerLabel (n : ℕ) (A : Finset ℕ) : Prop :=
  (∃ k ≤ n, A = {k}) ∨ ∃ k < n, A = {k, k + 1}

/-- The sets `{0}`, `{n}` and `{0, n}`. -/
def IsUpperLabel (n : ℕ) (A : Finset ℕ) : Prop := A = {0} ∨ A = {n} ∨ A = {0, n}

/-- The sets `{0}`, `{n}` and `{0, …, n}`. -/
def IsSideLabel (n : ℕ) (A : Finset ℕ) : Prop := A = {0} ∨ A = {n} ∨ A = Finset.range (n + 1)

/-- The maximum points of a strictly concave sequence. -/
theorem isLowerLabel_maxSet (hg : ∀ k, g k + g (k + 2) < 2 * g (k + 1)) :
    IsLowerLabel n (maxSet g n) := by
  have key : ∀ a ∈ maxSet g n, ∀ b ∈ maxSet g n, a < b → b = a + 1 := by
    intro a ha b hb hab
    by_contra hne
    rw [mem_maxSet] at ha hb
    have h1 := lt_or_lt_of_strictConvex (h := fun k => -g k) (a := a) (c := a + 1) (b := b)
      (fun k => by have := hg k; linarith) (by omega) (by omega)
    have h2 := ha.2 (a + 1) (by omega)
    have h3 := hb.2 (a + 1) (by omega)
    rcases h1 with h1 | h1 <;> linarith
  obtain ⟨k, hk, hmin⟩ := (maxSet g n).exists_min_image id (maxSet_nonempty)
  by_cases h1 : k + 1 ∈ maxSet g n
  · refine .inr ⟨k, (mem_maxSet.1 h1).1, Finset.ext fun m => ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hm => ?_, by rintro (rfl | rfl) <;> assumption⟩
    rcases (show k ≤ m from hmin m hm).eq_or_lt with h2 | h2
    · exact .inl h2.symm
    · exact .inr (key k hk m hm h2)
  · refine .inl ⟨k, (mem_maxSet.1 hk).1, Finset.ext fun m => ?_⟩
    rw [Finset.mem_singleton]
    refine ⟨fun hm => ?_, by rintro rfl; exact hk⟩
    rcases (show k ≤ m from hmin m hm).eq_or_lt with h2 | h2
    · exact h2.symm
    · exact (h1 (key k hk m hm h2 ▸ hm)).elim

/-- The maximum points of a strictly convex sequence. -/
theorem isUpperLabel_maxSet (hg : ∀ k, 2 * g (k + 1) < g k + g (k + 2)) :
    IsUpperLabel n (maxSet g n) := by
  have key : ∀ m ∈ maxSet g n, m = 0 ∨ m = n := by
    intro m hm
    rw [mem_maxSet] at hm
    by_contra! hne
    rcases lt_or_lt_of_strictConvex hg (Nat.pos_of_ne_zero hne.1) (hm.1.lt_of_ne hne.2) with h | h
    · exact (hm.2 0 (Nat.zero_le n)).not_gt h
    · exact (hm.2 n le_rfl).not_gt h
  by_cases h0 : 0 ∈ maxSet g n <;> by_cases hn : n ∈ maxSet g n
  · refine .inr (.inr (Finset.ext fun m => ?_))
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨key m, by rintro (rfl | rfl) <;> assumption⟩
  · refine .inl (Finset.ext fun m => ?_)
    rw [Finset.mem_singleton]
    exact ⟨fun hm => (key m hm).resolve_right fun h => hn (h ▸ hm), by rintro rfl; exact h0⟩
  · refine .inr (.inl (Finset.ext fun m => ?_))
    rw [Finset.mem_singleton]
    exact ⟨fun hm => (key m hm).resolve_left fun h => h0 (h ▸ hm), by rintro rfl; exact hn⟩
  · obtain ⟨m, hm⟩ := maxSet_nonempty (g := g) (n := n)
    rcases key m hm with rfl | rfl <;> contradiction

/-- The maximum points of a linear function. -/
theorem maxSet_linear (c : ℝ) (n : ℕ) : maxSet (fun m => c * m) n =
    if c < 0 then {0} else if c = 0 then Finset.range (n + 1) else {n} := by
  ext k
  rw [mem_maxSet]
  split_ifs with h1 h2
  · rw [Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      have := h 0 (Nat.zero_le n)
      by_contra hk
      have hk' : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
      push_cast at this
      nlinarith
    · rintro rfl
      refine ⟨Nat.zero_le n, fun m _ => ?_⟩
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast
      nlinarith
  · rw [h2, Finset.mem_range]
    simp
  · have hc : 0 < c := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
    rw [Finset.mem_singleton]
    constructor
    · rintro ⟨hk, h⟩
      exact hk.antisymm (Nat.cast_le.1 (le_of_mul_le_mul_left (h n le_rfl) hc))
    · rintro rfl
      exact ⟨le_rfl, fun m hm => mul_le_mul_of_nonneg_left (Nat.cast_le.2 hm) hc.le⟩

variable {φ : ℝ → ℝ}

/-- **The maximum points of `c * m + s * φ m`** for the three signs of `s`. -/
theorem maxSet_label (hφ : ∀ k : ℕ, 2 * φ (k + 1) < φ k + φ (k + 2)) (c s : ℝ) (n : ℕ) :
    (s < 0 → IsLowerLabel n (maxSet (fun m => c * m + s * φ m) n)) ∧
    (0 < s → IsUpperLabel n (maxSet (fun m => c * m + s * φ m) n)) ∧
    (s = 0 → IsSideLabel n (maxSet (fun m => c * m + s * φ m) n)) := by
  refine ⟨fun hs => isLowerLabel_maxSet fun k => ?_, fun hs => isUpperLabel_maxSet fun k => ?_,
    fun hs => ?_⟩
  · have := mul_lt_mul_of_neg_left (hφ k) hs
    push_cast
    linarith
  · have := mul_lt_mul_of_pos_left (hφ k) hs
    push_cast
    linarith
  · have h1 : (fun m : ℕ => c * (m : ℝ) + s * φ m) = fun m : ℕ => c * m := by
      funext m
      rw [hs, zero_mul, add_zero]
    rw [h1, maxSet_linear]
    split_ifs
    exacts [.inl rfl, .inr (.inr rfl), .inr (.inl rfl)]

/-- Every lower label is a set of maximum points for `s = -1`. -/
theorem exists_maxSet_eq_of_isLowerLabel (hn : 1 ≤ n)
    (hφ : ∀ k : ℕ, 2 * φ (k + 1) < φ k + φ (k + 2)) {A : Finset ℕ} (hA : IsLowerLabel n A) :
    ∃ c, maxSet (fun m => c * m + -1 * φ m) n = A := by
  obtain ⟨P, hP, hPA, hAne, hAn⟩ : ∃ P ∈ (unitIntervals n).cells, (∀ m : ℕ, (m : ℝ) ∈ P ↔ m ∈ A) ∧
      A.Nonempty ∧ ∀ m ∈ A, m ≤ n := by
    rcases hA with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact ⟨_, (mem_cells_unitIntervals hn).2 (.inl ⟨k, hk, rfl⟩), by simp, by simp, by simpa⟩
    · refine ⟨_, (mem_cells_unitIntervals hn).2 (.inr ⟨k, hk, rfl⟩), fun m => ?_, by simp, ?_⟩
      · rw [Set.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        norm_cast
        omega
      · intro m hm
        rw [Finset.mem_insert, Finset.mem_singleton] at hm
        omega
  obtain ⟨ℓ, hℓ⟩ := exists_affineMap_unitIntervals hn hφ hP
  rw [vertices_unitIntervals hn] at hℓ
  have hℓ' : ∀ m : ℕ, m ≤ n → ℓ m ≤ φ m ∧ (ℓ m = φ m ↔ m ∈ A) := fun m hm => by
    rw [← hPA]
    exact hℓ _ ⟨m, hm, rfl⟩
  have hc : ∀ x, ℓ x = ℓ.linear 1 * x + ℓ 0 := fun x => by
    have := ℓ.map_vadd 0 x
    rw [vadd_eq_add, add_zero, vadd_eq_add] at this
    rw [this, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  refine ⟨ℓ.linear 1, Finset.ext fun k => ?_⟩
  rw [mem_maxSet]
  constructor
  · rintro ⟨hk, h⟩
    obtain ⟨a, ha⟩ := hAne
    have h1 := h a (hAn a ha)
    have h2 := (hℓ' a (hAn a ha)).2.2 ha
    have h3 := hℓ' k hk
    rw [hc] at h2 h3
    exact h3.2.1 (by linarith [h3.1])
  · intro hk
    refine ⟨hAn k hk, fun m hm => ?_⟩
    have h2 := (hℓ' k (hAn k hk)).2.2 hk
    have h3 := (hℓ' m hm).1
    rw [hc] at h2 h3
    linarith

/-- Every upper label is a set of maximum points for `s = 1`. -/
theorem exists_maxSet_eq_of_isUpperLabel (hn : 1 ≤ n)
    (hφ : ∀ k : ℕ, 2 * φ (k + 1) < φ k + φ (k + 2)) {A : Finset ℕ} (hA : IsUpperLabel n A) :
    ∃ c, maxSet (fun m => c * m + 1 * φ m) n = A := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let c₀ : ℝ := (φ 0 - φ n) / n
  have hc₀ : c₀ * n + φ n = φ 0 := by
    have : c₀ * n = φ 0 - φ n := div_mul_cancel₀ _ hn'.ne'
    linarith
  have hint : ∀ m : ℕ, 0 < m → m < n → c₀ * m + φ m < φ 0 := fun m h0 hm => by
    have h1 := lt_or_lt_of_strictConvex (h := fun m : ℕ => c₀ * m + φ m) (fun k => by
      have := hφ k
      push_cast
      linarith) h0 hm
    simp only [Nat.cast_zero, mul_zero, zero_add, hc₀, or_self] at h1
    exact h1
  have hle : ∀ m : ℕ, m ≤ n → c₀ * m + φ m ≤ φ 0 := fun m hm => by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simp
    rcases hm.eq_or_lt with rfl | h
    · exact hc₀.le
    · exact (hint m h0 h).le
  rcases hA with rfl | rfl | rfl
  · refine ⟨c₀ - 1, Finset.ext fun k => ?_⟩
    rw [mem_maxSet, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, h⟩
      have h1 := h 0 (Nat.zero_le n)
      have h2 := hle k hk
      push_cast at h1
      have h3 : (k : ℝ) ≤ 0 := by linarith
      exact Nat.le_zero.1 (Nat.cast_le.1 (by push_cast; exact h3))
    · rintro rfl
      refine ⟨Nat.zero_le n, fun m hm => ?_⟩
      have h2 := hle m hm
      have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast
      linarith
  · refine ⟨c₀ + 1, Finset.ext fun k => ?_⟩
    rw [mem_maxSet, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, h⟩
      have h1 := h n le_rfl
      have h2 := hle k hk
      have h3 : (n : ℝ) ≤ k := by linarith
      exact hk.antisymm (Nat.cast_le.1 h3)
    · rintro rfl
      refine ⟨le_rfl, fun m hm => ?_⟩
      have h2 := hle m hm
      have h3 : (m : ℝ) ≤ k := Nat.cast_le.2 hm
      linarith
  · refine ⟨c₀, Finset.ext fun k => ?_⟩
    rw [mem_maxSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, h⟩
      by_contra! hne
      have h1 := h 0 (Nat.zero_le n)
      have h2 := hint k (Nat.pos_of_ne_zero hne.1) (hk.lt_of_ne hne.2)
      push_cast at h1
      linarith
    · rintro (rfl | rfl)
      · refine ⟨Nat.zero_le n, fun m hm => ?_⟩
        have h2 := hle m hm
        push_cast
        linarith
      · refine ⟨le_rfl, fun m hm => ?_⟩
        have h2 := hle m hm
        linarith

/-- Every side label is a set of maximum points for `s = 0`. -/
theorem exists_maxSet_eq_of_isSideLabel (φ : ℝ → ℝ) {A : Finset ℕ} (hA : IsSideLabel n A) :
    ∃ c, maxSet (fun m => c * m + 0 * φ m) n = A := by
  have h1 : ∀ c, (fun m : ℕ => c * (m : ℝ) + 0 * φ m) = fun m : ℕ => c * m := fun c => by
    funext m
    rw [zero_mul, add_zero]
  rcases hA with rfl | rfl | rfl
  · exact ⟨-1, by rw [h1, maxSet_linear, ite_eq_left (by norm_num)]⟩
  · exact ⟨1, by rw [h1, maxSet_linear, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]⟩
  · exact ⟨0, by rw [h1, maxSet_linear, ite_eq_right (by norm_num), ite_eq_left rfl]⟩

/-- **Maximum points of a sum of functions of one coordinate.** -/
theorem forall_sum_le_iff {ι : Type*} [Fintype ι] {z : ι → ℕ} {g : ι → ℕ → ℝ} {m : ι → ℕ}
    (hm : ∀ i, m i ≤ z i) :
    (∀ m' : ι → ℕ, (∀ i, m' i ≤ z i) → ∑ i, g i (m' i) ≤ ∑ i, g i (m i)) ↔
      ∀ i, m i ∈ maxSet (g i) (z i) := by
  classical
  constructor
  · intro h i
    rw [mem_maxSet]
    refine ⟨hm i, fun k hk => ?_⟩
    by_contra! hlt
    have h1 := h (Function.update m i k) fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact hm j
    refine h1.not_gt (Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩)
    · rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]
        exact hlt.le
      · rw [Function.update_of_ne hj]
    · rwa [Function.update_self]
  · exact fun h m' hm' => Finset.sum_le_sum fun i _ => (mem_maxSet.1 (h i)).2 _ (hm' i)

end TopComb.Polytopes
