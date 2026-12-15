module

public import FairDivisionKKM.Necklace.Defs
public import Mathlib.Tactic.IntervalCases

/-!
# Examples 2.5 and 2.10 and Conjecture 2.11

**Example 2.5** of arXiv:1701.04955: splittings of size `(k - 1) q` that give the pieces to the
thieves in the order `1, 2, …, k, 1, 2, …` (`inOrder`) need not exist. The paper gives the
necklace `G³R³G³` for three thieves and `G³R⁴G⁵` for four thieves (`example_2_5_four`), and states
that the reasoning for three thieves generalizes to every odd number of thieves. The necklace
`GᵏRᵏGᵏ` has no such splitting for any `k ≥ 3` (`example_2_5`): thief `k` gets a single piece,
holding three beads, either `GGR` or `RGG`. In the first case thief `k - 1` gets no red bead, in the
second case the first piece holds `k` green beads.

**Example 2.10**: the necklace `gray³ red³ gray³ green³`, followed by blocks of three beads of
each further kind, has no binary splitting (Definition 2.6) among three thieves of size `2q`
(`example_2_10`). The cuts are forced: two inside each block of three beads of a kind other than
gray, and one inside each gray block. The three pieces with a red bead and the three pieces with a
green bead go to three different thieves each, and the binary condition then forces the two gray
pieces in the middle to the same thief, who receives three gray beads.

**Conjecture 2.11** (`Conjecture_2_11`): binary splittings of size `(k - 1) q` exist for every
`k ≥ 4`.

The proofs read bead counts through `natCut`, the cut sequence indexed by natural numbers.
-/

@[expose] public section

noncomputable section

open Finset

namespace FairDivisionKKM

variable {N q k s : ℕ}

/-! ### Counting beads in blocks -/

theorem card_filter_range_Ico (y a c : ℕ) :
    #{n ∈ range y | a ≤ n ∧ n < c} = min y c - a := by
  have : (range y).filter (fun n ↦ a ≤ n ∧ n < c) = Ico a (min y c) := by
    ext n
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [this, Nat.card_Ico]

theorem beadsBelow_eq_card_range (b : Fin N → Fin q) (i : Fin q) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ m : Fin N, b m = i ↔ P m) (x : ℕ) :
    beadsBelow b i x = #{n ∈ range (min x N) | P n} := by
  unfold beadsBelow
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext n
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨m, ⟨hm, hb⟩, rfl⟩
    exact ⟨lt_min hm m.isLt, (hP m).1 hb⟩
  · rintro ⟨h, hn⟩
    have hN : n < N := lt_of_lt_of_le h (min_le_right _ _)
    exact ⟨⟨n, hN⟩, ⟨lt_of_lt_of_le h (min_le_left _ _), (hP ⟨n, hN⟩).2 hn⟩, rfl⟩

/-- The beads of type `i` form the block `[a, c)`. -/
theorem beadsBelow_block (b : Fin N → Fin q) (i : Fin q) {a c : ℕ} (hc : c ≤ N)
    (hP : ∀ m : Fin N, b m = i ↔ a ≤ (m : ℕ) ∧ (m : ℕ) < c) (x : ℕ) :
    beadsBelow b i x = min x c - a := by
  rw [beadsBelow_eq_card_range b i (fun n ↦ a ≤ n ∧ n < c) hP, card_filter_range_Ico]
  omega

/-- The beads of type `i` form the blocks `[a, c)` and `[a', c')`. -/
theorem beadsBelow_two_blocks (b : Fin N → Fin q) (i : Fin q) {a c a' c' : ℕ} (hca : c ≤ a')
    (hac' : a' ≤ c') (hc : c' ≤ N)
    (hP : ∀ m : Fin N, b m = i ↔ (a ≤ (m : ℕ) ∧ (m : ℕ) < c) ∨ (a' ≤ (m : ℕ) ∧ (m : ℕ) < c'))
    (x : ℕ) : beadsBelow b i x = (min x c - a) + (min x c' - a') := by
  rw [beadsBelow_eq_card_range b i (fun n ↦ (a ≤ n ∧ n < c) ∨ (a' ≤ n ∧ n < c')) hP, filter_or,
    card_union_of_disjoint,
    card_filter_range_Ico, card_filter_range_Ico]
  · omega
  · rw [disjoint_filter]
    intro n _ h1 h2
    omega

theorem beadCount_eq_beadsBelow (b : Fin N → Fin q) (i : Fin q) :
    beadCount b i = beadsBelow b i N :=
  (beadsBelow_of_le b i le_rfl).symm

/-! ### Cut sequences indexed by natural numbers -/

/-- The cut sequence `c` indexed by natural numbers, constant after the last cut. -/
def natCut (c : Fin (s + 2) → ℕ) (n : ℕ) : ℕ := c ⟨min n (s + 1), by omega⟩

/-- The distribution `T` indexed by natural numbers, constant after the last piece. -/
def natOwner (T : Fin (s + 1) → Fin k) (n : ℕ) : Fin k := T ⟨min n s, by omega⟩

theorem natCut_succ (c : Fin (s + 2) → ℕ) (p : Fin (s + 1)) : c p.succ = natCut c (p + 1) :=
  congrArg c (Fin.ext (by simp only [Fin.val_succ]; have := p.isLt; omega))

theorem natCut_castSucc (c : Fin (s + 2) → ℕ) (p : Fin (s + 1)) : c p.castSucc = natCut c p :=
  congrArg c (Fin.ext (by simp only [Fin.val_castSucc]; have := p.isLt; omega))

theorem natOwner_eq (T : Fin (s + 1) → Fin k) (p : Fin (s + 1)) : T p = natOwner T p :=
  congrArg T (Fin.ext (by have := p.isLt; simp only; omega))

theorem natCut_mono {c : Fin (s + 2) → ℕ} (hc : Monotone c) : Monotone (natCut c) := by
  intro m n hmn
  exact hc (by rw [Fin.le_def]; simp only; omega)

theorem IsBeadCutSeq.natCut_zero {c : Fin (s + 2) → ℕ} (hc : IsBeadCutSeq N c) :
    natCut c 0 = 0 :=
  (congrArg c (Fin.ext (by simp))).trans hc.2.1

theorem IsBeadCutSeq.natCut_last {c : Fin (s + 2) → ℕ} (hc : IsBeadCutSeq N c) :
    natCut c (s + 1) = N :=
  (congrArg c (Fin.ext (by simp))).trans hc.2.2

theorem IsBeadCutSeq.natCut_le {c : Fin (s + 2) → ℕ} (hc : IsBeadCutSeq N c) (n : ℕ) :
    natCut c n ≤ N := by
  rw [← IsBeadCutSeq.natCut_last hc]
  exact hc.1 (by rw [Fin.le_def]; simp only; omega)

theorem pieceNonempty_iff (c : Fin (s + 2) → ℕ) (p : Fin (s + 1)) :
    PieceNonempty c p ↔ natCut c p < natCut c (p + 1) := by
  rw [PieceNonempty, natCut_succ c, natCut_castSucc c]

/-- If every thief gets `a` beads of type `i`, then every piece holds at most `a` of them. -/
theorem IsSplitting.piece_le {b : Fin N → Fin q} {c : Fin (s + 2) → ℕ} {T : Fin (s + 1) → Fin k}
    (h : IsSplitting b c T) (hk : 0 < k) {i : Fin q} {a : ℕ} (hcount : beadCount b i = k * a)
    (n m : ℕ) (hm : n + 1 = m) (hn : n ≤ s) :
    beadsBelow b i (natCut c m) - beadsBelow b i (natCut c n) ≤ a := by
  have h1 := le_beadShare h.1.1 b T i ⟨n, by omega⟩
  have h2 : beadShare b c T (T ⟨n, by omega⟩) i = a :=
    Nat.eq_of_mul_eq_mul_left hk ((h.mul_beadShare _ i).trans hcount)
  rw [natCut_succ c, natCut_castSucc c, h2] at h1
  simpa [hm] using h1

/-- Two pieces given to the same thief hold together at most `a` beads of type `i`. -/
theorem IsSplitting.two_pieces_le {b : Fin N → Fin q} {c : Fin (s + 2) → ℕ}
    {T : Fin (s + 1) → Fin k} (h : IsSplitting b c T) (hk : 0 < k) {i : Fin q} {a : ℕ}
    (hcount : beadCount b i = k * a) (n m n' m' : ℕ) (hm : n + 1 = m) (hm' : n' + 1 = m')
    (hn : n ≤ s) (hn' : n' ≤ s) (hnn : n ≠ n') (hT : natOwner T n = natOwner T n') :
    (beadsBelow b i (natCut c m) - beadsBelow b i (natCut c n)) +
      (beadsBelow b i (natCut c m') - beadsBelow b i (natCut c n')) ≤ a := by
  set p : Fin (s + 1) := ⟨n, by omega⟩
  set p' : Fin (s + 1) := ⟨n', by omega⟩
  have hpp : p ≠ p' := by simp [p, p', Fin.ext_iff, hnn]
  have hTp : T p' = T p := by
    rw [natOwner_eq T p, natOwner_eq T p']
    simpa [p, p'] using hT.symm
  have h2 : beadShare b c T (T p) i = a :=
    Nat.eq_of_mul_eq_mul_left hk ((h.mul_beadShare _ i).trans hcount)
  let f : Fin (s + 1) → ℕ := fun p ↦ beadsBelow b i (c p.succ) - beadsBelow b i (c p.castSucc)
  have hsum : f p + f p' ≤ beadShare b c T (T p) i := by
    rw [beadShare_eq_sum h.1.1, ← sum_pair hpp]
    refine sum_le_sum_of_subset (fun x hx ↦ ?_)
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hTp]
  simp only [f, natCut_succ c, natCut_castSucc c, h2] at hsum
  simpa [p, p', hm, hm'] using hsum

/-! ### Example 2.5 -/

/-- The distribution of the pieces to the thieves in the order `1, 2, …, k, 1, 2, …`. -/
def inOrder {n : ℕ} (hk : 0 < k) (p : Fin n) : Fin k := ⟨p % k, Nat.mod_lt _ hk⟩

theorem natOwner_inOrder (hk : 0 < k) (n : ℕ) (hn : n ≤ s) :
    (natOwner (inOrder hk : Fin (s + 1) → Fin k) n : ℕ) = n % k := by
  simp only [natOwner, inOrder]
  rw [min_eq_left hn]

/-- The shares of thief `j` in an in-order splitting: pieces `j` and `j + k`. -/
theorem IsSplitting.inOrder_pair {b : Fin N → Fin q} {c : Fin (s + 2) → ℕ} (hk : 0 < k)
    (h : IsSplitting b c (inOrder hk)) {i : Fin q} {a : ℕ} (hcount : beadCount b i = k * a)
    (hs : s + 2 = 2 * k) (j : ℕ) (hj : j + 1 < k) :
    (beadsBelow b i (natCut c (j + 1)) - beadsBelow b i (natCut c j)) +
      (beadsBelow b i (natCut c (j + k + 1)) - beadsBelow b i (natCut c (j + k))) = a := by
  have hc := h.1.1
  set jj : Fin k := ⟨j, by omega⟩
  have h2 : beadShare b c (inOrder hk) jj i = a :=
    Nat.eq_of_mul_eq_mul_left hk ((h.mul_beadShare _ i).trans hcount)
  rw [beadShare_eq_sum hc] at h2
  have hfilt : univ.filter (fun p : Fin (s + 1) ↦ inOrder hk p = jj) =
      {⟨j, by omega⟩, ⟨j + k, by omega⟩} := by
    ext p
    have := p.isLt
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, inOrder, jj,
      Fin.ext_iff]
    constructor
    · intro hp
      rcases lt_or_ge (p : ℕ) k with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at hp
        exact Or.inl hp
      · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at hp
        right
        omega
    · rintro (hp | hp)
      · rw [hp, Nat.mod_eq_of_lt (by omega)]
      · rw [hp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hfilt, sum_pair (by simp only [ne_eq, Fin.ext_iff]; omega)] at h2
  simpa only [natCut_succ c, natCut_castSucc c] using h2

/-- The share of thief `k`, who gets the single piece `k - 1` of an in-order splitting. -/
theorem IsSplitting.inOrder_last {b : Fin N → Fin q} {c : Fin (s + 2) → ℕ} (hk : 0 < k)
    (h : IsSplitting b c (inOrder hk)) {i : Fin q} {a : ℕ} (hcount : beadCount b i = k * a)
    (hs : s + 2 = 2 * k) :
    beadsBelow b i (natCut c k) - beadsBelow b i (natCut c (k - 1)) = a := by
  have hc := h.1.1
  set jj : Fin k := ⟨k - 1, by omega⟩
  have h2 : beadShare b c (inOrder hk) jj i = a :=
    Nat.eq_of_mul_eq_mul_left hk ((h.mul_beadShare _ i).trans hcount)
  rw [beadShare_eq_sum hc] at h2
  have hfilt : univ.filter (fun p : Fin (s + 1) ↦ inOrder hk p = jj) = {⟨k - 1, by omega⟩} := by
    ext p
    have := p.isLt
    simp only [mem_filter, mem_univ, true_and, mem_singleton, inOrder, jj, Fin.ext_iff]
    constructor
    · intro hp
      rcases lt_or_ge (p : ℕ) k with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at hp
        exact hp
      · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at hp
        omega
    · intro hp
      rw [hp, Nat.mod_eq_of_lt (by omega)]
  rw [hfilt, sum_singleton] at h2
  simp only [natCut_succ c, natCut_castSucc c] at h2
  rwa [show k - 1 + 1 = k by omega] at h2

/-- The necklace `GᵏRᵏGᵏ`: green beads (type `0`) and a block of red beads (type `1`). -/
def greenRedGreen (k : ℕ) : Fin (3 * k) → Fin 2 :=
  fun m ↦ if k ≤ (m : ℕ) ∧ (m : ℕ) < 2 * k then 1 else 0

theorem greenRedGreen_eq_one (m : Fin (3 * k)) :
    greenRedGreen k m = 1 ↔ k ≤ (m : ℕ) ∧ (m : ℕ) < 2 * k := by
  unfold greenRedGreen
  split_ifs with h <;> simp [h]

theorem greenRedGreen_eq_zero (m : Fin (3 * k)) :
    greenRedGreen k m = 0 ↔ (0 ≤ (m : ℕ) ∧ (m : ℕ) < k) ∨ (2 * k ≤ (m : ℕ) ∧ (m : ℕ) < 3 * k) := by
  have := m.isLt
  unfold greenRedGreen
  split_ifs with h
  · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, false_iff]
    omega
  · simp only [true_iff]
    omega

/-- **Example 2.5** of arXiv:1701.04955, for every `k ≥ 3`: the necklace `GᵏRᵏGᵏ` has no
`k`-splitting of size `2 (k - 1)` that gives the pieces to the thieves in the order
`1, 2, …, k, 1, 2, …`. For `k = 3` this is the first necklace of the example. -/
theorem example_2_5 (hk : 3 ≤ k) :
    ¬ ∃ c : Fin ((k - 1) * 2 + 2) → ℕ,
      IsSplitting (greenRedGreen k) c (inOrder (by omega : 0 < k)) := by
  rintro ⟨c, h⟩
  have hk0 : 0 < k := by omega
  have hs : (k - 1) * 2 + 2 = 2 * k := by omega
  set b := greenRedGreen k
  have hR : ∀ x, beadsBelow b 1 x = min x (2 * k) - k :=
    beadsBelow_block b 1 (by omega) greenRedGreen_eq_one
  have hG : ∀ x, beadsBelow b 0 x = (min x k - 0) + (min x (3 * k) - 2 * k) :=
    beadsBelow_two_blocks b 0 (by omega) (by omega) le_rfl greenRedGreen_eq_zero
  have hcR : beadCount b 1 = k * 1 := by rw [beadCount_eq_beadsBelow, hR]; omega
  have hcG : beadCount b 0 = k * 2 := by rw [beadCount_eq_beadsBelow, hG]; omega
  have hcut := h.1
  have hmono := natCut_mono hcut.1
  have h0 := IsBeadCutSeq.natCut_zero hcut
  have hlast : natCut c (2 * k - 1) = 3 * k := by
    rw [← IsBeadCutSeq.natCut_last hcut]; congr 1; omega
  -- thief `k` gets the single piece `[c (k - 1), c k)`
  have hAG := IsSplitting.inOrder_last hk0 h hcG hs
  have hAR := IsSplitting.inOrder_last hk0 h hcR hs
  have hle1 := hmono (show k - 1 ≤ k by omega)
  have hle2 := IsBeadCutSeq.natCut_le hcut k
  rw [hG, hG] at hAG
  rw [hR, hR] at hAR
  have hcase : (natCut c (k - 1) = k - 2 ∧ natCut c k = k + 1) ∨
      (natCut c (k - 1) = 2 * k - 1 ∧ natCut c k = 2 * k + 2) := by
    clear hR hG hcR hcG hmono hlast h
    generalize natCut c (k - 1) = x at *
    generalize natCut c k = y at *
    omega
  rcases hcase with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · -- thief `k - 1` gets no red bead
    have hBG := IsSplitting.inOrder_pair hk0 h hcG hs (k - 2) (by omega)
    have hBR := IsSplitting.inOrder_pair hk0 h hcR hs (k - 2) (by omega)
    rw [show k - 2 + 1 = k - 1 by omega, show k - 2 + k + 1 = 2 * k - 1 by omega,
      show k - 2 + k = 2 * k - 2 by omega, hlast] at hBG hBR
    have hm1 := hmono (show k - 2 ≤ k - 1 by omega)
    have e1 := hR (natCut c (k - 2))
    have e2 := hR (natCut c (k - 1))
    have e3 := hR (natCut c (2 * k - 2))
    have e4 := hR (3 * k)
    have e5 := hG (natCut c (2 * k - 2))
    have e6 := hG (3 * k)
    clear hR hG hcR hcG hmono hlast h hAG hAR hcut
    generalize natCut c (k - 2) = x at *
    generalize natCut c (k - 1) = y at *
    generalize natCut c (2 * k - 2) = z at *
    have f1 : beadsBelow b 1 x = 0 := by clear * - e1 hm1 hx; omega
    have f2 : beadsBelow b 1 y = 0 := by clear * - e2 hx; omega
    have f3 : beadsBelow b 1 (3 * k) = k := by clear * - e4; omega
    have f4 : beadsBelow b 1 z = k - 1 := by clear * - hBR f1 f2 f3 hk; omega
    have f5 : z ≤ 2 * k - 1 := by clear * - e3 f4 hk; omega
    have f6 : beadsBelow b 0 z ≤ k := by clear * - e5 f5 hk; omega
    have f7 : beadsBelow b 0 (3 * k) = 2 * k := by clear * - e6; omega
    clear * - hBG f6 f7 hk
    omega
  · -- the first piece holds `k` green beads
    have hBG := IsSplitting.inOrder_pair hk0 h hcG hs 0 (by omega)
    have hBR := IsSplitting.inOrder_pair hk0 h hcR hs 0 (by omega)
    rw [zero_add, zero_add, h0] at hBG hBR
    have hm1 := hmono (show 1 ≤ k - 1 by omega)
    have hm2 := hmono (show k ≤ k + 1 by omega)
    have hm3 := IsBeadCutSeq.natCut_le hcut (k + 1)
    have e1 := hR (natCut c 1)
    have e2 := hR (natCut c k)
    have e3 := hR (natCut c (k + 1))
    have e4 := hR 0
    have e5 := hG (natCut c 1)
    have e6 := hG 0
    clear hR hG hcR hcG hmono hlast h hAG hAR hcut
    generalize natCut c 1 = x at *
    generalize natCut c (k - 1) = y at *
    generalize natCut c (k + 1) = z at *
    generalize natCut c k = w at *
    have f1 : beadsBelow b 1 z = k := by clear * - e3 hm2 hy hm3; omega
    have f2 : beadsBelow b 1 w = k := by clear * - e2 hy; omega
    have f3 : beadsBelow b 1 0 = 0 := by clear * - e4; omega
    have f4 : beadsBelow b 1 x = 1 := by clear * - hBR f1 f2 f3; omega
    have f5 : k + 1 ≤ x := by clear * - e1 f4 hk; omega
    have f6 : k ≤ beadsBelow b 0 x := by clear * - e5 f5 hm1 hx hk; omega
    have f7 : beadsBelow b 0 0 = 0 := by clear * - e6; omega
    clear * - hBG f6 f7 hk
    omega

/-- The necklace `G³R⁴G⁵` of Example 2.5: green beads (type `0`) and red beads (type `1`). -/
def greenRedGreenFour : Fin 12 → Fin 2 :=
  fun m ↦ if 3 ≤ (m : ℕ) ∧ (m : ℕ) < 7 then 1 else 0

/-- **Example 2.5** of arXiv:1701.04955, second necklace: `G³R⁴G⁵` has no `4`-splitting of size
`6` that gives the pieces to the thieves in the order `1, 2, 3, 4, 1, 2, 3`. -/
theorem example_2_5_four :
    ¬ ∃ c : Fin ((4 - 1) * 2 + 2) → ℕ,
      IsSplitting greenRedGreenFour c (inOrder (by omega : 0 < 4)) := by
  rintro ⟨c, h⟩
  have hs : (4 - 1) * 2 + 2 = 2 * 4 := by omega
  set b := greenRedGreenFour
  have hR : ∀ x, beadsBelow b 1 x = min x 7 - 3 := by
    refine beadsBelow_block b 1 (by omega) (fun m ↦ ?_)
    simp only [b, greenRedGreenFour]
    split_ifs with h <;> simp [h]
  have hG : ∀ x, beadsBelow b 0 x = (min x 3 - 0) + (min x 12 - 7) := by
    refine beadsBelow_two_blocks b 0 (by omega) (by omega) le_rfl (fun m ↦ ?_)
    have := m.isLt
    simp only [b, greenRedGreenFour]
    split_ifs with h
    · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, false_iff]
      omega
    · simp only [true_iff]
      omega
  have hcR : beadCount b 1 = 4 * 1 := by rw [beadCount_eq_beadsBelow, hR]; rfl
  have hcG : beadCount b 0 = 4 * 2 := by rw [beadCount_eq_beadsBelow, hG]; rfl
  have hcut := h.1
  have hmono := natCut_mono hcut.1
  have h0 := IsBeadCutSeq.natCut_zero hcut
  have hlast : natCut c 7 = 12 := IsBeadCutSeq.natCut_last hcut
  have hAG := IsSplitting.inOrder_last (by omega) h hcG hs
  have hAR := IsSplitting.inOrder_last (by omega) h hcR hs
  have hle1 := hmono (show 3 ≤ 4 by omega)
  have hle2 := IsBeadCutSeq.natCut_le hcut 4
  simp only [Nat.reduceSub] at hAG hAR
  rw [hG, hG] at hAG
  rw [hR, hR] at hAR
  have hcase : (natCut c 3 = 1 ∧ natCut c 4 = 4) ∨ (natCut c 3 = 6 ∧ natCut c 4 = 9) := by omega
  rcases hcase with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hBG := IsSplitting.inOrder_pair (by omega) h hcG hs 2 (by omega)
    have hBR := IsSplitting.inOrder_pair (by omega) h hcR hs 2 (by omega)
    simp only [Nat.reduceAdd] at hBG hBR
    rw [hlast] at hBG hBR
    have hm1 := hmono (show 2 ≤ 3 by omega)
    have hm2 := hmono (show 4 ≤ 6 by omega)
    have hm3 := IsBeadCutSeq.natCut_le hcut 6
    rw [hG, hG, hG, hG] at hBG
    rw [hR, hR, hR, hR] at hBR
    omega
  · have hBG := IsSplitting.inOrder_pair (by omega) h hcG hs 0 (by omega)
    have hBR := IsSplitting.inOrder_pair (by omega) h hcR hs 0 (by omega)
    simp only [Nat.reduceAdd] at hBG hBR
    rw [h0] at hBG hBR
    have hm1 := hmono (show 1 ≤ 3 by omega)
    have hm2 := hmono (show 4 ≤ 5 by omega)
    have hm3 := IsBeadCutSeq.natCut_le hcut 5
    rw [hG, hG, hG, hG] at hBG
    rw [hR, hR, hR, hR] at hBR
    omega

/-! ### Example 2.10 -/

theorem hammingDist_fin_two (x y : Fin 2 → Bool) :
    hammingDist x y = (if x 0 = y 0 then 0 else 1) + (if x 1 = y 1 then 0 else 1) := by
  unfold hammingDist
  rw [card_filter, Fin.sum_univ_two]
  split_ifs <;> simp_all

theorem fin_two_ne_iff (x y : Fin 2 → Bool) : x ≠ y ↔ ¬ (x 0 = y 0 ∧ x 1 = y 1) := by
  rw [Ne, funext_iff, Fin.forall_fin_two]

/-- Two steps along edges of the square between distinct corners lead to the opposite corner. -/
theorem hammingDist_square {x y z : Fin 2 → Bool} (hxy : hammingDist x y = 1)
    (hyz : hammingDist y z = 1) (hxz : x ≠ z) : hammingDist x z = 2 := by
  rw [hammingDist_fin_two] at *
  rw [fin_two_ne_iff] at hxz
  revert hxy hyz hxz
  cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> cases z 0 <;> cases z 1 <;> decide

theorem fin_three_cases {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : Fin 3) :
    x = a ∨ x = b ∨ x = c := by
  omega

/-- Three thieves on corners of the square, assigned to the pieces `1, …, 6` with distinct
thieves on pieces `1, 2, 3` and on pieces `4, 5, 6`: a binary distribution gives pieces `3` and
`4` to the same thief. -/
theorem square_middle (σ : Fin 3 → Fin 2 → Bool) (hσ : Function.Injective σ)
    {t₁ t₂ t₃ t₄ t₅ t₆ : Fin 3} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) (h45 : t₄ ≠ t₅)
    (h46 : t₄ ≠ t₆) (h56 : t₅ ≠ t₆) (d12 : hammingDist (σ t₁) (σ t₂) = 1)
    (d23 : hammingDist (σ t₂) (σ t₃) = 1) (d45 : hammingDist (σ t₄) (σ t₅) = 1)
    (d56 : hammingDist (σ t₅) (σ t₆) = 1) (d34 : t₃ ≠ t₄ → hammingDist (σ t₃) (σ t₄) = 1) :
    t₃ = t₄ := by
  by_contra h34
  have d34 := d34 h34
  have a46 := hammingDist_square d45 d56 (hσ.ne h46)
  rcases fin_three_cases h45 h46 h56 t₃ with h | h | h
  · exact h34 h
  · subst h
    rcases fin_three_cases h12 h13 h23 t₄ with h4 | h4 | h4
    · rcases fin_three_cases h12 h13 h23 t₆ with h6 | h6 | h6
      · exact h46 (h4.trans h6.symm)
      · subst h4 h6
        omega
      · exact h56 h6.symm
    · rcases fin_three_cases h12 h13 h23 t₆ with h6 | h6 | h6
      · subst h4 h6
        rw [hammingDist_comm] at a46
        omega
      · exact h46 (h4.trans h6.symm)
      · exact h56 h6.symm
    · exact h45 h4
  · subst h
    rw [hammingDist_comm] at a46
    omega

/-- The necklace of Example 2.10: three gray beads (type `0`), three red beads (type `1`), three
gray beads, three green beads (type `2`), followed by three beads of each type `3, …, q - 1`. -/
def grayRedGrayGreen (q : ℕ) (hq : 3 ≤ q) : Fin (3 * q + 3) → Fin q := fun m ↦
  ⟨if (m : ℕ) < 3 then 0 else if (m : ℕ) < 6 then 1 else if (m : ℕ) < 9 then 0 else m / 3 - 1,
    by have := m.isLt; split_ifs <;> omega⟩

theorem grayRedGrayGreen_eq_zero (hq : 3 ≤ q) (m : Fin (3 * q + 3)) :
    grayRedGrayGreen q hq m = ⟨0, by omega⟩ ↔
      (0 ≤ (m : ℕ) ∧ (m : ℕ) < 3) ∨ (6 ≤ (m : ℕ) ∧ (m : ℕ) < 9) := by
  simp only [grayRedGrayGreen, Fin.ext_iff]
  split_ifs <;> constructor <;> intro h <;> first | exact h.elim | omega

theorem grayRedGrayGreen_eq_one (hq : 3 ≤ q) (m : Fin (3 * q + 3)) :
    grayRedGrayGreen q hq m = ⟨1, by omega⟩ ↔ 3 ≤ (m : ℕ) ∧ (m : ℕ) < 6 := by
  simp only [grayRedGrayGreen, Fin.ext_iff]
  split_ifs <;> constructor <;> intro h <;> first | exact h.elim | omega

theorem grayRedGrayGreen_eq (hq : 3 ≤ q) (m : Fin (3 * q + 3)) {t : ℕ} (ht : 2 ≤ t)
    (htq : t < q) :
    grayRedGrayGreen q hq m = ⟨t, htq⟩ ↔ 3 * t + 3 ≤ (m : ℕ) ∧ (m : ℕ) < 3 * t + 6 := by
  simp only [grayRedGrayGreen, Fin.ext_iff]
  split_ifs <;> constructor <;> intro h <;> omega

/-- **Example 2.10** of arXiv:1701.04955: for `q ≥ 3` kinds of beads, the necklace
`gray³ red³ gray³ green³` followed by blocks of three beads of each further kind has no binary
`3`-splitting of size `(3 - 1) q`. -/
theorem example_2_10 (hq : 3 ≤ q) :
    ¬ ∃ c : Fin ((3 - 1) * q + 2) → ℕ, ∃ T : Fin ((3 - 1) * q + 1) → Fin 3,
      IsSplitting (grayRedGrayGreen q hq) c T ∧ IsBinary c T := by
  rintro ⟨c, T, h, hbin⟩
  set b := grayRedGrayGreen q hq
  have h3 : (0 : ℕ) < 3 := by omega
  have hB0 : ∀ x, beadsBelow b ⟨0, by omega⟩ x = (min x 3 - 0) + (min x 9 - 6) :=
    beadsBelow_two_blocks b _ (by omega) (by omega) (by omega) (grayRedGrayGreen_eq_zero hq)
  have hB1 : ∀ x, beadsBelow b ⟨1, by omega⟩ x = min x 6 - 3 :=
    beadsBelow_block b _ (by omega) (grayRedGrayGreen_eq_one hq)
  have hBt : ∀ t (ht : 2 ≤ t) (htq : t < q) x,
      beadsBelow b ⟨t, htq⟩ x = min x (3 * t + 6) - (3 * t + 3) := fun t ht htq ↦
    beadsBelow_block b _ (by omega) (fun m ↦ grayRedGrayGreen_eq hq m ht htq)
  have hc0 : beadCount b ⟨0, by omega⟩ = 3 * 2 := by rw [beadCount_eq_beadsBelow, hB0]; omega
  have hc1 : beadCount b ⟨1, by omega⟩ = 3 * 1 := by rw [beadCount_eq_beadsBelow, hB1]; omega
  have hct : ∀ t (ht : 2 ≤ t) (htq : t < q), beadCount b ⟨t, htq⟩ = 3 * 1 := by
    intro t ht htq
    rw [beadCount_eq_beadsBelow, hBt t ht htq]
    omega
  have hcut := h.1
  have hmono := natCut_mono hcut.1
  have h0 := IsBeadCutSeq.natCut_zero hcut
  have hlast : natCut c (2 * q + 1) = 3 * q + 3 := by
    rw [← IsBeadCutSeq.natCut_last hcut]
  -- the cuts in the blocks of the types `3, …, q - 1` are forced
  have htail : ∀ u, u ≤ q - 3 → ∀ n, n = 2 * q - 2 * u →
      3 * (q - u) + 2 ≤ natCut c n ∧ 3 * (q - u) + 3 ≤ natCut c (n + 1) := by
    intro u
    induction u with
    | zero =>
      intro _ n hn
      have ht : 2 ≤ q - 1 := by omega
      have hp := IsSplitting.piece_le h h3 (hct (q - 1) ht (by omega)) n (2 * q + 1) (by omega)
        (by omega)
      rw [hlast] at hp
      have e1 := hBt (q - 1) ht (by omega) (natCut c n)
      have e2 := hBt (q - 1) ht (by omega) (3 * q + 3)
      have := IsBeadCutSeq.natCut_le hcut n
      rw [show n + 1 = 2 * q + 1 by omega, hlast]
      clear * - hp e1 e2 this hn hq
      omega
    | succ u ih =>
      intro hu n hn
      obtain ⟨ih1, -⟩ := ih (by omega) (n + 1 + 1) (by omega)
      have ht1 : 2 ≤ q - u - 1 := by omega
      have ht2 : 2 ≤ q - u - 2 := by omega
      have hp1 := IsSplitting.piece_le h h3 (hct (q - u - 1) ht1 (by omega)) (n + 1) (n + 1 + 1)
        rfl (by omega)
      have hp2 :=
        IsSplitting.piece_le h h3 (hct (q - u - 2) ht2 (by omega)) n (n + 1) rfl (by omega)
      have e1 := hBt (q - u - 1) ht1 (by omega) (natCut c (n + 1 + 1))
      have e2 := hBt (q - u - 1) ht1 (by omega) (natCut c (n + 1))
      have e3 := hBt (q - u - 2) ht2 (by omega) (natCut c (n + 1))
      have e4 := hBt (q - u - 2) ht2 (by omega) (natCut c n)
      have f1 : 3 * (q - u) + 1 ≤ natCut c (n + 1) := by
        clear * - hp1 e1 e2 ih1 hu hq
        omega
      have f2 : 3 * (q - u) - 1 ≤ natCut c n := by
        clear * - hp2 e3 e4 f1 hu hq
        omega
      constructor <;> omega
  obtain ⟨hx6, hx7⟩ := htail (q - 3) le_rfl 6 (by omega)
  rw [show 3 * (q - (q - 3)) = 9 by omega] at hx6 hx7
  simp only [Nat.reduceAdd] at hx6 hx7
  -- the cuts up to the green block are forced
  have hx : (1 ≤ natCut c 1 ∧ natCut c 1 ≤ 2) ∧ natCut c 2 = 4 ∧ natCut c 3 = 5 ∧
      (7 ≤ natCut c 4 ∧ natCut c 4 ≤ 8) ∧ natCut c 5 = 10 ∧ natCut c 6 = 11 := by
    have pc0 := fun n m (hm : n + 1 = m) (hn : n ≤ (3 - 1) * q) ↦
      IsSplitting.piece_le h h3 hc0 n m hm hn
    have pc1 := fun n m (hm : n + 1 = m) (hn : n ≤ (3 - 1) * q) ↦
      IsSplitting.piece_le h h3 hc1 n m hm hn
    have pc2 := fun n m (hm : n + 1 = m) (hn : n ≤ (3 - 1) * q) ↦
      IsSplitting.piece_le h h3 (hct 2 le_rfl (by omega)) n m hm hn
    have g1 := pc0 0 1 rfl (by omega)
    have g2 := pc0 1 2 rfl (by omega)
    have g4 := pc0 3 4 rfl (by omega)
    have g5 := pc0 4 5 rfl (by omega)
    have r2 := pc1 1 2 rfl (by omega)
    have r3 := pc1 2 3 rfl (by omega)
    have r4 := pc1 3 4 rfl (by omega)
    have e5 := pc2 4 5 rfl (by omega)
    have e6 := pc2 5 6 rfl (by omega)
    simp only [hB0] at g1 g2 g4 g5
    simp only [hB1] at r2 r3 r4
    simp only [hBt 2 le_rfl (by omega)] at e5 e6
    clear htail hbin hmono hlast pc0 pc1 pc2 hct hBt hB0 hB1 hc0 hc1 h
    generalize natCut c 0 = x0 at *
    generalize natCut c 1 = x1 at *
    generalize natCut c 2 = x2 at *
    generalize natCut c 3 = x3 at *
    generalize natCut c 4 = x4 at *
    generalize natCut c 5 = x5 at *
    generalize natCut c 6 = x6 at *
    have hx1 : x1 ≤ 2 := by clear * - g1 h0; omega
    have hx2 : x2 ≤ 4 := by clear * - r2 hx1; omega
    have hx3 : x3 ≤ 5 := by clear * - r3 hx2; omega
    have hx4 : x4 ≤ 8 := by clear * - g4 hx3; omega
    have hx5 : x5 ≤ 10 := by clear * - e5 hx4; omega
    have hx6' : x6 = 11 := by clear * - e6 hx5 hx6; omega
    have hx5' : x5 = 10 := by clear * - e6 hx5 hx6'; omega
    have hx4' : 7 ≤ x4 := by clear * - g5 hx5'; omega
    have hx3' : x3 = 5 := by clear * - r4 hx4' hx3; omega
    have hx2' : x2 = 4 := by clear * - r3 hx3' hx2; omega
    have hx1' : 1 ≤ x1 := by clear * - g2 hx2'; omega
    omega
  obtain ⟨⟨hx1, hx1'⟩, hx2, hx3, ⟨hx4, hx4'⟩, hx5, hx6'⟩ := hx
  -- pieces `1, 2, 3` hold a red bead each, pieces `4, 5, 6` a green bead each
  set t := natOwner T
  have hred : ∀ n n', 1 ≤ n → n ≤ 3 → 1 ≤ n' → n' ≤ 3 → n ≠ n' → t n ≠ t n' := by
    intro n n' h1 h2 h1' h2' hnn hT
    have := IsSplitting.two_pieces_le h h3 hc1 n (n + 1) n' (n' + 1) rfl rfl (by omega) (by omega)
      hnn hT
    simp only [hB1] at this
    interval_cases n <;> interval_cases n' <;> simp only [Nat.reduceAdd] at this <;> omega
  have hgreen : ∀ n n', 4 ≤ n → n ≤ 6 → 4 ≤ n' → n' ≤ 6 → n ≠ n' → t n ≠ t n' := by
    intro n n' h1 h2 h1' h2' hnn hT
    have := IsSplitting.two_pieces_le h h3 (hct 2 le_rfl (by omega)) n (n + 1) n' (n' + 1) rfl rfl
      (by omega) (by omega) hnn hT
    simp only [hBt 2 le_rfl (by omega)] at this
    interval_cases n <;> interval_cases n' <;> simp only [Nat.reduceAdd] at this <;> omega
  have hgray : t 3 ≠ t 4 := by
    intro hT
    have := IsSplitting.two_pieces_le h h3 hc0 3 4 4 5 rfl rfl (by omega) (by omega) (by omega) hT
    simp only [hB0] at this
    omega
  -- the binary condition
  obtain ⟨σ, hσ, hadj⟩ := hbin
  have hadj' : ∀ n, 1 ≤ n → n ≤ 5 → t n ≠ t (n + 1) →
      hammingDist (σ (t n)) (σ (t (n + 1))) = 1 := by
    intro n h1 h2 hT
    have hn : n < (3 - 1) * q := by omega
    have hA := hadj ⟨n, hn⟩
    rw [pieceNonempty_iff, pieceNonempty_iff, natOwner_eq T, natOwner_eq T] at hA
    simp only [Fin.val_castSucc, Fin.val_succ] at hA
    refine hA ?_ ?_ hT
    · interval_cases n <;> simp only [Nat.reduceAdd] <;> omega
    · interval_cases n <;> simp only [Nat.reduceAdd] <;> omega
  have hclog : Nat.clog 2 3 = 2 := by decide
  clear hadj
  revert σ
  rw [hclog]
  intro σ hσ hadj'
  exact hgray (square_middle σ hσ (hred 1 2 (by omega) (by omega) (by omega) (by omega) (by omega))
    (hred 1 3 (by omega) (by omega) (by omega) (by omega) (by omega))
    (hred 2 3 (by omega) (by omega) (by omega) (by omega) (by omega))
    (hgreen 4 5 (by omega) (by omega) (by omega) (by omega) (by omega))
    (hgreen 4 6 (by omega) (by omega) (by omega) (by omega) (by omega))
    (hgreen 5 6 (by omega) (by omega) (by omega) (by omega) (by omega))
    (hadj' 1 (by omega) (by omega) (hred 1 2 (by omega) (by omega) (by omega) (by omega)
      (by omega)))
    (hadj' 2 (by omega) (by omega) (hred 2 3 (by omega) (by omega) (by omega) (by omega)
      (by omega)))
    (hadj' 4 (by omega) (by omega) (hgreen 4 5 (by omega) (by omega) (by omega) (by omega)
      (by omega)))
    (hadj' 5 (by omega) (by omega) (hgreen 5 6 (by omega) (by omega) (by omega) (by omega)
      (by omega)))
    (hadj' 3 (by omega) (by omega)))

/-! ### Conjecture 2.11 -/

/-- **Conjecture 2.11** of arXiv:1701.04955: a necklace with `q` kinds of beads, whose number of
beads of each kind is divisible by the number `k ≥ 4` of thieves, has a binary `k`-splitting of
size `(k - 1) q`. -/
def Conjecture_2_11 : Prop :=
  ∀ (N q k : ℕ) (b : Fin N → Fin q), 4 ≤ k → (∀ i, k ∣ beadCount b i) →
    ∃ c : Fin ((k - 1) * q + 2) → ℕ, ∃ T : Fin ((k - 1) * q + 1) → Fin k,
      IsSplitting b c T ∧ IsBinary c T

end FairDivisionKKM
