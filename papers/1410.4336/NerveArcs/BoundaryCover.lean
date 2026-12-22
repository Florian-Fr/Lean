module

public import NerveArcs.BoundaryFaces

/-!
# Windows on the integers

The universal cover of `N(n, k)` has vertex set `ℤ` and maximal faces the windows
`[i, i + k] ⊆ ℤ`. A point of a window is a nonnegative function `ξ : ℤ → ℝ` supported in the
window (`InWin`). Its *label masses* `lmass` sum the weights over the residue classes modulo `k`,
and its *mean* is `∑ ξ v · v`.

* `eq_of_lmass_mean`: a point of a window is determined by its label masses and its mean.
* `exists_of_lmass_mean`: every probability vector on `ℤ/k` with a zero entry and every real
  number are the label masses and the mean of a point of some window `[i, i + k]` that vanishes
  at an interior vertex `i + c`, `1 ≤ c ≤ k - 1`.
* `lmass_eq_zero_of_eq_zero`: a point of `[i, i + k]` that vanishes at `i + c`,
  `1 ≤ c ≤ k - 1`, has a label of mass zero.

This is the staircase triangulation of `∂Δ^{k-1} × ℝ` behind Remark 3.7 of arXiv:1410.4336.
-/

@[expose] public section

noncomputable section

open Finset

namespace NerveArcs.BdLift

variable {k : ℕ}

/-- The window `[i, i + k] ⊆ ℤ`. -/
def win (k : ℕ) (i : ℤ) : Finset ℤ := Icc i (i + k)

/-- `ξ` is supported in the window `[i, i + k]`. -/
def InWin (k : ℕ) (i : ℤ) (ξ : ℤ → ℝ) : Prop := ∀ v, ξ v ≠ 0 → i ≤ v ∧ v ≤ i + k

/-- The vertices of `S` in the residue class `l` modulo `k`. -/
def fib (k : ℕ) (S : Finset ℤ) (l : ZMod k) : Finset ℤ := S.filter fun v : ℤ => (v : ZMod k) = l

/-- The total weight of the residue class `l` modulo `k`, summed over `S`. -/
def lmass (k : ℕ) (S : Finset ℤ) (ξ : ℤ → ℝ) (l : ZMod k) : ℝ :=
  ∑ v ∈ fib k S l, ξ v

/-- The mean `∑ ξ v · v`, summed over `S`. -/
def mean (S : Finset ℤ) (ξ : ℤ → ℝ) : ℝ := ∑ v ∈ S, ξ v * v

theorem mem_win {i v : ℤ} : v ∈ win k i ↔ i ≤ v ∧ v ≤ i + k := mem_Icc

theorem eq_zero_of_notMem {i : ℤ} {ξ : ℤ → ℝ} (h : InWin k i ξ) {v : ℤ} (hv : v ∉ win k i) :
    ξ v = 0 := by
  by_contra hne
  exact hv (mem_win.2 (h v hne))

/-- Sums of a point of a window do not depend on the box containing the window. -/
theorem sum_eq_of_subset {i : ℤ} {ξ : ℤ → ℝ} (h : InWin k i ξ) {S : Finset ℤ}
    (hS : win k i ⊆ S) (g : ℤ → ℝ → ℝ) (hg : ∀ v, g v 0 = 0) :
    ∑ v ∈ S, g v (ξ v) = ∑ v ∈ win k i, g v (ξ v) :=
  (sum_subset hS fun v _ hv => by rw [eq_zero_of_notMem h hv, hg]).symm

theorem lmass_eq_of_subset {i : ℤ} {ξ : ℤ → ℝ} (h : InWin k i ξ) {S : Finset ℤ}
    (hS : win k i ⊆ S) (l : ZMod k) : lmass k S ξ l = lmass k (win k i) ξ l := by
  rw [lmass, lmass, fib, fib, sum_filter, sum_filter]
  exact sum_eq_of_subset h hS (fun v r => if (v : ZMod k) = l then r else 0) (by simp)

theorem mean_eq_of_subset {i : ℤ} {ξ : ℤ → ℝ} (h : InWin k i ξ) {S : Finset ℤ}
    (hS : win k i ⊆ S) : mean S ξ = mean (win k i) ξ :=
  sum_eq_of_subset h hS (fun v r => r * v) (by simp)

theorem intCast_eq_intCast_iff {a b : ℤ} : (a : ZMod k) = b ↔ (k : ℤ) ∣ b - a :=
  ZMod.intCast_eq_intCast_iff_dvd_sub a b k

/-- Two vertices of `[i, i + k]` in the same residue class are equal or the two endpoints. -/
theorem eq_or_endpoints (hk : 1 ≤ k) {i v w : ℤ} (hv : v ∈ win k i) (hw : w ∈ win k i)
    (h : (v : ZMod k) = w) : v = w ∨ (v = i ∧ w = i + k) ∨ (v = i + k ∧ w = i) := by
  rw [mem_win] at hv hw
  obtain ⟨q, hq⟩ := intCast_eq_intCast_iff.1 h
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hq1 : q ≤ 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hq2 : -1 ≤ q := by
    by_contra hc
    push Not at hc
    nlinarith
  interval_cases q <;> omega

theorem cast_add_k (v : ℤ) : (((v + k : ℤ)) : ZMod k) = (v : ZMod k) := by
  push_cast
  rw [ZMod.natCast_self, add_zero]

/-- The position of the residue class `l` in `[i, i + k - 1]`. -/
def rpos (k : ℕ) (i : ℤ) (l : ZMod k) : ℤ := i + ((l.val : ℤ) - i) % k

section NeZero

variable [NeZero k]

theorem rpos_ge (i : ℤ) (l : ZMod k) : i ≤ rpos k i l := by
  have : 0 ≤ ((l.val : ℤ) - i) % k := Int.emod_nonneg _ (by exact_mod_cast NeZero.ne k)
  rw [rpos]
  omega

theorem rpos_lt (i : ℤ) (l : ZMod k) : rpos k i l < i + k := by
  have : ((l.val : ℤ) - i) % k < k :=
    Int.emod_lt_of_pos _ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k))
  rw [rpos]
  omega

theorem cast_rpos (i : ℤ) (l : ZMod k) : ((rpos k i l : ℤ) : ZMod k) = l := by
  rw [rpos, Int.cast_add, ZMod.intCast_mod, Int.cast_sub, add_sub_cancel, Int.cast_natCast,
    ZMod.natCast_zmod_val]

theorem rpos_mem_win (i : ℤ) (l : ZMod k) : rpos k i l ∈ win k i :=
  mem_win.2 ⟨rpos_ge i l, (rpos_lt i l).le⟩

theorem rpos_eq_iff (i : ℤ) (l : ZMod k) : rpos k i l = i ↔ (i : ZMod k) = l := by
  have hl : (((l.val : ℤ)) : ZMod k) = l := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_rhs => rw [← hl, intCast_eq_intCast_iff]
  rw [rpos]
  constructor
  · intro h
    exact Int.dvd_of_emod_eq_zero (by omega)
  · intro h
    rw [Int.emod_eq_zero_of_dvd h, add_zero]

/-- The fiber of a residue class in `[i, i + k]`. -/
theorem mem_fiber_iff (hk : 1 ≤ k) {i v : ℤ} {l : ZMod k} :
    (v ∈ win k i ∧ (v : ZMod k) = l) ↔
      v = rpos k i l ∨ ((i : ZMod k) = l ∧ v = i + k) := by
  constructor
  · rintro ⟨hv, rfl⟩
    rcases eq_or_endpoints hk hv (rpos_mem_win i _) (cast_rpos i _).symm with h | h | h
    · exact Or.inl h
    · have := rpos_lt i (v : ZMod k)
      omega
    · obtain ⟨rfl, h2⟩ := h
      exact Or.inr ⟨(congrArg (fun z : ℤ => (z : ZMod k)) h2).symm.trans (cast_rpos i _), rfl⟩
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact ⟨rpos_mem_win i l, cast_rpos i l⟩
    · refine ⟨mem_win.2 ⟨by omega, le_rfl⟩, cast_add_k i⟩

/-- A sum over the residue class `l` in `[i, i + k]`. -/
theorem sum_fiber (hk : 1 ≤ k) (i : ℤ) (l : ZMod k) (g : ℤ → ℝ) :
    ∑ v ∈ fib k (win k i) l, g v =
      if (i : ZMod k) = l then g i + g (i + k) else g (rpos k i l) := by
  have hfib : fib k (win k i) l =
      if (i : ZMod k) = l then {i, i + k} else {rpos k i l} := by
    ext v
    rw [fib, mem_filter, mem_fiber_iff hk]
    split_ifs with h
    · rw [mem_insert, mem_singleton, (rpos_eq_iff i l).2 h]
      tauto
    · rw [mem_singleton]
      tauto
  rw [hfib]
  split_ifs with h
  · rw [sum_pair (by omega)]
  · rw [sum_singleton]

/-- Summing over all residue classes. -/
theorem sum_fiber_mul (S : Finset ℤ) (g : ℤ → ℝ) :
    ∑ l : ZMod k, ∑ v ∈ fib k S l, g v = ∑ v ∈ S, g v :=
  sum_fiberwise S (fun v : ℤ => (v : ZMod k)) g

theorem sum_lmass (S : Finset ℤ) (ξ : ℤ → ℝ) : ∑ l, lmass k S ξ l = ∑ v ∈ S, ξ v :=
  sum_fiber_mul S ξ

/-- A point of `[i, i + k]` vanishing at `i + c`, `1 ≤ c ≤ k - 1`, gives the residue class of
`i + c` mass zero. -/
theorem lmass_eq_zero_of_eq_zero (hk : 1 ≤ k) {i : ℤ} {ξ : ℤ → ℝ} {c : ℕ} (hc1 : 1 ≤ c)
    (hck : c + 1 ≤ k) (h0 : ξ (i + c) = 0) :
    lmass k (win k i) ξ ((i + c : ℤ) : ZMod k) = 0 := by
  have hne : ¬ ((i : ZMod k) = ((i + c : ℤ) : ZMod k)) := by
    rw [intCast_eq_intCast_iff, add_sub_cancel_left]
    intro hd
    have := Int.le_of_dvd (by omega) hd
    omega
  have hr : rpos k i ((i + c : ℤ) : ZMod k) = i + c := by
    rcases (mem_fiber_iff hk (i := i) (v := i + c) (l := ((i + c : ℤ) : ZMod k))).1
      ⟨mem_win.2 ⟨by omega, by omega⟩, rfl⟩ with h | h
    · exact h.symm
    · exact absurd h.1 hne
  rw [lmass, sum_fiber hk, ite_eq_right hne, hr, h0]

/-- The positions of the residue classes in the window `[i, i + k]`, weighted by `p`. -/
def tsum (k : ℕ) [NeZero k] (p : ZMod k → ℝ) (i : ℤ) : ℝ := ∑ l, p l * (rpos k i l : ℝ)

theorem rpos_succ (hk : 2 ≤ k) (i : ℤ) (l : ZMod k) :
    rpos k (i + 1) l = if (i : ZMod k) = l then rpos k i l + k else rpos k i l := by
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (by omega : 0 < k)
  set a := ((l.val : ℤ) - i) % k with ha
  have ha0 : 0 ≤ a := Int.emod_nonneg _ hk0.ne'
  have hak : a < k := Int.emod_lt_of_pos _ hk0
  have hsub : ((l.val : ℤ) - (i + 1)) % k = (a - 1) % k := by
    have h1 := Int.emod_add_mul_ediv ((l.val : ℤ) - i) k
    rw [show (l.val : ℤ) - (i + 1) = (a - 1) + k * (((l.val : ℤ) - i) / k) by rw [ha]; linarith,
      Int.add_mul_emod_self_left]
  simp only [rpos]
  rw [hsub, ← ha]
  split_ifs with h
  · have : a = 0 := by
      have := (rpos_eq_iff i l).2 h
      rw [rpos] at this
      omega
    rw [this, show (0 : ℤ) - 1 = (k - 1) + k * (-1) by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)]
    ring
  · have : a ≠ 0 := by
      intro h0
      apply h
      apply (rpos_eq_iff i l).1
      rw [rpos, ← ha, h0, add_zero]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    ring

theorem tsum_succ (hk : 2 ≤ k) (p : ZMod k → ℝ) (i : ℤ) :
    tsum k p (i + 1) = tsum k p i + k * p (i : ZMod k) := by
  have h : ∀ l, p l * (rpos k (i + 1) l : ℝ) =
      p l * (rpos k i l : ℝ) + if (i : ZMod k) = l then k * p l else 0 := by
    intro l
    rw [rpos_succ hk]
    split_ifs <;> push_cast <;> ring
  simp only [tsum, h, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]

theorem tsum_bounds (p : ZMod k → ℝ) (hp0 : ∀ l, 0 ≤ p l) (hp1 : ∑ l, p l = 1) (i : ℤ) :
    (i : ℝ) ≤ tsum k p i ∧ tsum k p i ≤ i + k - 1 := by
  have hlo : ∀ l, (i : ℝ) ≤ rpos k i l := fun l => by exact_mod_cast rpos_ge i l
  have hhi : ∀ l, (rpos k i l : ℝ) ≤ i + k - 1 := fun l => by
    have := rpos_lt i l
    have : rpos k i l ≤ i + k - 1 := by omega
    exact_mod_cast this
  unfold tsum
  constructor
  · calc (i : ℝ) = ∑ l, p l * i := by rw [← sum_mul, hp1, one_mul]
      _ ≤ ∑ l, p l * (rpos k i l : ℝ) :=
          sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hlo l) (hp0 l)
  · calc ∑ l, p l * (rpos k i l : ℝ) ≤ ∑ l, p l * (i + k - 1) :=
          sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hhi l) (hp0 l)
      _ = i + k - 1 := by rw [← sum_mul, hp1, one_mul]

/-- **Surjectivity on the cover.** -/
theorem exists_of_lmass_mean (hk : 2 ≤ k) (p : ZMod k → ℝ) (hp0 : ∀ l, 0 ≤ p l)
    (hp1 : ∑ l, p l = 1) {m : ZMod k} (hm : p m = 0) (t : ℝ) :
    ∃ (i : ℤ) (ξ : ℤ → ℝ) (c : ℕ), 1 ≤ c ∧ c + 1 ≤ k ∧ InWin k i ξ ∧ (∀ v, 0 ≤ ξ v) ∧
      ξ (i + c) = 0 ∧ (∀ l, lmass k (win k i) ξ l = p l) ∧ mean (win k i) ξ = t := by
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  -- the step `i` with `tsum i ≤ t < tsum (i + 1)`
  set a : ℤ := ⌊t⌋ - k
  set b : ℤ := ⌊t⌋ + 1
  have hta : tsum k p a ≤ t := by
    have h1 := (tsum_bounds p hp0 hp1 a).2
    have h2 := Int.floor_le t
    have : (a : ℝ) + k - 1 ≤ t := by
      simp only [a]
      push_cast
      linarith
    linarith
  have htb : t < tsum k p b := by
    have h1 := (tsum_bounds p hp0 hp1 b).1
    have h2 := Int.lt_floor_add_one t
    simp only [b] at h1 ⊢
    push_cast at h1 ⊢
    linarith
  set S := (Icc a b).filter (fun j => tsum k p j ≤ t) with hS
  have haS : a ∈ S := mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, by omega⟩, hta⟩
  set i := S.max' ⟨a, haS⟩ with hi
  have hiS : i ∈ S := max'_mem _ _
  obtain ⟨hiab, hti⟩ := mem_filter.1 hiS
  rw [mem_Icc] at hiab
  have hib : i ≠ b := fun h => by rw [h] at hti; linarith
  have hti1 : t < tsum k p (i + 1) := by
    by_contra hc
    push Not at hc
    have : i + 1 ∈ S := mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hc⟩
    have := le_max' S _ this
    omega
  set L : ZMod k := (i : ZMod k) with hL
  have hstep := tsum_succ hk p i
  have hpL : 0 < p L := by
    by_contra hc
    push Not at hc
    have : p L = 0 := le_antisymm hc (hp0 L)
    rw [hstep, ← hL, this, mul_zero, add_zero] at hti1
    linarith
  set f : ℝ := (t - tsum k p i) / (k * p L) with hf
  have hkp : 0 < (k : ℝ) * p L := mul_pos hkpos hpL
  have hf0 : 0 ≤ f := div_nonneg (by linarith) hkp.le
  have hf1 : f < 1 := by
    rw [hf, div_lt_one hkp]
    rw [hstep, ← hL] at hti1
    linarith
  have hmL : m ≠ L := fun h => by rw [h] at hm; linarith
  -- the point
  let ξ : ℤ → ℝ := fun v => if v = i then (1 - f) * p L else if v = i + k then f * p L else
    if i < v ∧ v < i + k then p (v : ZMod k) else 0
  have hξi : ξ i = (1 - f) * p L := by simp [ξ]
  have hξk : ξ (i + k) = f * p L := by
    simp only [ξ]
    split_ifs <;> first | rfl | omega
  have hξint : ∀ v, i < v → v < i + k → ξ v = p (v : ZMod k) := by
    intro v h1 h2
    simp only [ξ]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨h1, h2⟩]
  have hrposL : ∀ l, l ≠ L → i < rpos k i l := by
    intro l hl
    have := rpos_ge i l
    have hne : rpos k i l ≠ i := fun h => hl ((rpos_eq_iff i l).1 h).symm
    omega
  refine ⟨i, ξ, (rpos k i m - i).toNat, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hrposL m hmL
    omega
  · have := rpos_lt i m
    omega
  · intro v hv
    simp only [ξ] at hv
    split_ifs at hv with h1 h2 h3
    · omega
    · omega
    · omega
    · exact absurd rfl hv
  · intro v
    simp only [ξ]
    split_ifs
    · exact mul_nonneg (by linarith) hpL.le
    · exact mul_nonneg hf0 hpL.le
    · exact hp0 _
    · exact le_rfl
  · have h1 := hrposL m hmL
    have h2 := rpos_lt i m
    rw [show i + ((rpos k i m - i).toNat : ℤ) = rpos k i m by omega, hξint _ h1 h2, cast_rpos,
      hm]
  · intro l
    rw [lmass, sum_fiber hk1]
    split_ifs with h
    · rw [hξi, hξk, ← h]
      ring
    · rw [hξint _ (hrposL l fun h' => h (h' ▸ hL.symm)) (rpos_lt i l), cast_rpos]
  · rw [mean, ← sum_fiber_mul (k := k)]
    have : ∀ l : ZMod k, ∑ v ∈ fib k (win k i) l, ξ v * v =
        p l * (rpos k i l : ℝ) + if L = l then f * p L * k else 0 := by
      intro l
      rw [sum_fiber hk1]
      split_ifs with h
      · rw [hξi, hξk, ← h, (rpos_eq_iff i L).2 rfl]
        push_cast
        ring
      · rw [hξint _ (hrposL l fun h' => h h'.symm) (rpos_lt i l), cast_rpos, add_zero]
    rw [sum_congr rfl fun l _ => this l, sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ _)]
    change tsum k p i + _ = t
    rw [hf]
    field_simp
    ring

omit [NeZero k] in
/-- Two points of windows `[i, i + k]` and `[i', i' + k]` in the same residue class with nonzero
weights lie in order when `i < i'`. -/
theorem le_of_cast_eq (hk : 1 ≤ k) {i i' v w : ℤ} (hii : i < i') {ξ ξ' : ℤ → ℝ}
    (hw : InWin k i ξ) (hw' : InWin k i' ξ') (hv : ξ v ≠ 0) (hw0 : ξ' w ≠ 0)
    (h : (v : ZMod k) = w) : v ≤ w := by
  obtain ⟨hv1, hv2⟩ := hw v hv
  obtain ⟨hw1, hw2⟩ := hw' w hw0
  by_contra hc
  push Not at hc
  obtain ⟨q, hq⟩ := intCast_eq_intCast_iff.1 h.symm
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hq1 : 1 ≤ q := by
    by_contra hq'
    push Not at hq'
    nlinarith
  nlinarith

/-- **Injectivity on the cover**: a point of a window `[i, i + k] ⊆ ℤ` is determined by its label
masses and its mean. -/
theorem eq_of_lmass_mean (hk : 1 ≤ k) {i i' : ℤ} {ξ ξ' : ℤ → ℝ} (h0 : ∀ v, 0 ≤ ξ v)
    (h0' : ∀ v, 0 ≤ ξ' v) (hw : InWin k i ξ) (hw' : InWin k i' ξ')
    (hp : ∀ l, lmass k (win k i) ξ l = lmass k (win k i') ξ' l)
    (hM : mean (win k i) ξ = mean (win k i') ξ') : ξ = ξ' := by
  wlog hii : i ≤ i' generalizing i i' ξ ξ'
  · exact (this h0' h0 hw' hw (fun l => (hp l).symm) hM.symm (by omega)).symm
  rcases hii.lt_or_eq with hlt | rfl
  · -- different windows: compare the positions of each residue class
    set S := Icc i (i' + k)
    have hS : win k i ⊆ S := fun v hv => by
      rw [mem_win] at hv; exact mem_Icc.2 ⟨hv.1, by omega⟩
    have hS' : win k i' ⊆ S := fun v hv => by
      rw [mem_win] at hv; exact mem_Icc.2 ⟨by omega, hv.2⟩
    have hpS : ∀ l, lmass k S ξ l = lmass k S ξ' l := fun l => by
      rw [lmass_eq_of_subset hw hS, lmass_eq_of_subset hw' hS', hp]
    have hMS : mean S ξ = mean S ξ' := by
      rw [mean_eq_of_subset hw hS, mean_eq_of_subset hw' hS', hM]
    set F : ZMod k → Finset ℤ := fun l => fib k S l
    have hkey : ∀ l, ∀ v ∈ F l, ∀ w ∈ F l, 0 ≤ ξ v * ξ' w * ((w : ℝ) - v) := by
      intro l v hv w hw2
      simp only [F, fib, mem_filter] at hv hw2
      by_cases hv0 : ξ v = 0
      · rw [hv0]; simp
      by_cases hw0 : ξ' w = 0
      · rw [hw0]; simp
      have := le_of_cast_eq hk hlt hw hw' hv0 hw0 (hv.2.trans hw2.2.symm)
      exact mul_nonneg (mul_nonneg (h0 v) (h0' w)) (sub_nonneg.2 (by exact_mod_cast this))
    have hdouble : ∀ l, ∑ v ∈ F l, ∑ w ∈ F l, ξ v * ξ' w * ((w : ℝ) - v) =
        lmass k S ξ l * (∑ w ∈ F l, ξ' w * w) - lmass k S ξ' l * (∑ v ∈ F l, ξ v * v) := by
      intro l
      simp only [lmass, F]
      rw [sum_mul_sum, sum_mul_sum, sum_comm (s := fib k S l) (t := fib k S l)
        (f := fun w v => ξ' w * (ξ v * v)), ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun w _ => ?_
      ring
    set A : ZMod k → ℝ := fun l => ∑ v ∈ F l, ξ v * v
    set A' : ZMod k → ℝ := fun l => ∑ w ∈ F l, ξ' w * w
    have hAle : ∀ l, A l ≤ A' l := by
      intro l
      have hnn : 0 ≤ lmass k S ξ l * (A' l - A l) := by
        have h1 := hdouble l
        rw [← hpS l] at h1
        have h2 : 0 ≤ ∑ v ∈ F l, ∑ w ∈ F l, ξ v * ξ' w * ((w : ℝ) - v) :=
          sum_nonneg fun v hv => sum_nonneg fun w hw2 => hkey l v hv w hw2
        have h3 : lmass k S ξ l * (A' l - A l) =
            ∑ v ∈ F l, ∑ w ∈ F l, ξ v * ξ' w * ((w : ℝ) - v) := by
          rw [h1]; ring
        linarith
      rcases (sum_nonneg fun v _ => h0 v : 0 ≤ lmass k S ξ l).lt_or_eq with hpos | hzero
      · have := (mul_nonneg_iff_of_pos_left hpos).1 hnn
        linarith
      · have hz : ∀ v ∈ F l, ξ v = 0 :=
          (sum_eq_zero_iff_of_nonneg fun v _ => h0 v).1 hzero.symm
        have hz' : ∀ v ∈ F l, ξ' v = 0 :=
          (sum_eq_zero_iff_of_nonneg fun v _ => h0' v).1 (hzero.trans (hpS l)).symm
        have : A l = 0 := sum_eq_zero fun v hv => by rw [hz v hv, zero_mul]
        have : A' l = 0 := sum_eq_zero fun v hv => by rw [hz' v hv, zero_mul]
        linarith
    have hsumA : ∑ l, A l = ∑ l, A' l := by
      simp only [A, A', F]
      rw [sum_fiber_mul, sum_fiber_mul]
      exact hMS
    have hAeq : ∀ l, A l = A' l := by
      have := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun l => A' l - A l)
        fun l _ => sub_nonneg.2 (hAle l)).1 (by rw [sum_sub_distrib, hsumA, sub_self])
      exact fun l => by linarith [this l (mem_univ _)]
    -- every pair of weighted vertices in one residue class coincides
    have hpair : ∀ l, ∀ v ∈ F l, ∀ w ∈ F l, ξ v ≠ 0 → ξ' w ≠ 0 → v = w := by
      intro l v hv w hw2 hv0 hw0
      have hz : ∑ v ∈ F l, ∑ w ∈ F l, ξ v * ξ' w * ((w : ℝ) - v) = 0 := by
        rw [hdouble, ← hpS l]
        change lmass k S ξ l * A' l - lmass k S ξ l * A l = 0
        rw [hAeq l, sub_self]
      have h1 := (sum_eq_zero_iff_of_nonneg fun v hv => sum_nonneg fun w hw2 =>
        hkey l v hv w hw2).1 hz v hv
      have h2 := (sum_eq_zero_iff_of_nonneg fun w hw2 => hkey l v hv w hw2).1 h1 w hw2
      have hpos : 0 < ξ v * ξ' w := mul_pos ((h0 v).lt_of_ne' hv0) ((h0' w).lt_of_ne' hw0)
      have : ((w : ℝ) - v) = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · exact absurd h hpos.ne'
        · exact h
      have : (w : ℝ) = v := by linarith
      exact_mod_cast this.symm
    have hmemF : ∀ v : ℤ, (ξ v ≠ 0 ∨ ξ' v ≠ 0) → v ∈ F (v : ZMod k) := by
      intro v hv
      show v ∈ fib k S (v : ZMod k)
      refine mem_filter.2 ⟨?_, rfl⟩
      rcases hv with hv | hv
      · exact hS (mem_win.2 (hw v hv))
      · exact hS' (mem_win.2 (hw' v hv))
    have hpos_of : ∀ (η : ℤ → ℝ), (∀ v, 0 ≤ η v) → ∀ v : ℤ, v ∈ F (v : ZMod k) → η v ≠ 0 →
        0 < ∑ w ∈ F (v : ZMod k), η w := by
      intro η hη v hvF hv0
      exact lt_of_lt_of_le ((hη v).lt_of_ne' hv0) (single_le_sum (fun w _ => hη w) hvF)
    have hcore : ∀ v, ξ v ≠ 0 → ξ v = ξ' v := by
      intro v hv0
      have hvF := hmemF v (Or.inl hv0)
      have hP := hpos_of ξ h0 v hvF hv0
      have hP' : 0 < ∑ w ∈ F (v : ZMod k), ξ' w := by
        have := hpS (v : ZMod k)
        simp only [lmass] at this
        change 0 < lmass k S ξ' (v : ZMod k)
        rw [← hpS]
        exact hP
      obtain ⟨w, hwF, hw0⟩ := exists_ne_zero_of_sum_ne_zero hP'.ne'
      have hvw := hpair _ v hvF w hwF hv0 hw0
      have e1 : ∑ u ∈ F (v : ZMod k), ξ u = ξ v := by
        refine sum_eq_single v (fun u huF hu => ?_) (fun h => absurd hvF h)
        by_contra hu0
        exact hu (hpair _ u huF w hwF hu0 hw0 ▸ hvw.symm ▸ rfl)
      have e2 : ∑ u ∈ F (v : ZMod k), ξ' u = ξ' v := by
        refine sum_eq_single v (fun u huF hu => ?_) (fun h => absurd hvF h)
        by_contra hu0
        exact hu (hpair _ v hvF u huF hv0 hu0).symm
      have := hpS (v : ZMod k)
      simp only [lmass] at this
      change ∑ u ∈ F (v : ZMod k), ξ u = ∑ u ∈ F (v : ZMod k), ξ' u at this
      rw [e1, e2] at this
      exact this
    funext v
    by_cases hv0 : ξ v = 0
    · by_cases hv0' : ξ' v = 0
      · rw [hv0, hv0']
      · exfalso
        have hvF := hmemF v (Or.inr hv0')
        have hP' := hpos_of ξ' h0' v hvF hv0'
        have hP : 0 < ∑ w ∈ F (v : ZMod k), ξ w := by
          change 0 < lmass k S ξ (v : ZMod k)
          rw [hpS]
          exact hP'
        obtain ⟨u, huF, hu0⟩ := exists_ne_zero_of_sum_ne_zero hP.ne'
        have := hpair _ u huF v hvF hu0 hv0'
        rw [this] at hu0
        exact hu0 hv0
    · exact hcore v hv0
  · -- the same window
    set S := win k i
    have hint : ∀ v ∈ S, v ≠ i → v ≠ i + k → ∀ η : ℤ → ℝ,
        lmass k S η (v : ZMod k) = η v := by
      intro v hv hvi hvk η
      refine sum_eq_single v (fun w hw hwv => ?_)
        (fun h => absurd (show v ∈ fib k S (v : ZMod k) from mem_filter.2 ⟨hv, rfl⟩) h)
      rw [fib, mem_filter] at hw
      rcases eq_or_endpoints hk hv hw.1 hw.2.symm with h | h | h
      · exact absurd h.symm hwv
      · exact absurd h.1 hvi
      · exact absurd h.1 hvk
    have hend : ∀ η : ℤ → ℝ, lmass k S η (i : ZMod k) = η i + η (i + k) := by
      intro η
      rw [lmass, sum_fiber hk, ite_eq_left rfl]
    have heq_int : ∀ v ∈ S, v ≠ i → v ≠ i + k → ξ v = ξ' v := fun v hv h1 h2 => by
      rw [← hint v hv h1 h2 ξ, ← hint v hv h1 h2 ξ', hp]
    have hsum : ξ i + ξ (i + k) = ξ' i + ξ' (i + k) := by
      rw [← hend, ← hend, hp]
    have hmean : ∑ v ∈ S, (ξ v - ξ' v) * v = 0 := by
      simp only [sub_mul]
      rw [sum_sub_distrib]
      exact sub_eq_zero.2 hM
    have hik : i ≠ i + k := by omega
    have hmS : i ∈ S := mem_win.2 ⟨le_rfl, by omega⟩
    have hmS' : i + k ∈ S := mem_win.2 ⟨by omega, le_rfl⟩
    rw [sum_eq_add_of_mem i (i + k) hmS hmS' hik fun v hv hne => by
      rw [heq_int v hv hne.1 hne.2, sub_self, zero_mul]] at hmean
    have hkk : (ξ (i + k) - ξ' (i + k)) * k = 0 := by
      push_cast at hmean
      have hd : ξ i - ξ' i = -(ξ (i + k) - ξ' (i + k)) := by linarith
      have : (ξ (i + k) - ξ' (i + k)) * k =
          (ξ i - ξ' i) * i + (ξ (i + k) - ξ' (i + k)) * (i + k) := by rw [hd]; ring
      linarith
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have e1 : ξ (i + k) = ξ' (i + k) := by
      rcases mul_eq_zero.1 hkk with h | h
      · linarith
      · exact absurd h hk0
    have e2 : ξ i = ξ' i := by linarith
    funext v
    by_cases hv : v ∈ S
    · by_cases h1 : v = i
      · rw [h1, e2]
      by_cases h2 : v = i + k
      · rw [h2, e1]
      exact heq_int v hv h1 h2
    · rw [eq_zero_of_notMem hw hv, eq_zero_of_notMem hw' hv]

end NeZero

end NerveArcs.BdLift
