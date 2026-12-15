module

public import TopComb.Necklace.Splitting
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Discrete necklaces and their splittings

Necklaces of beads and their `k`-splittings, moved from Section 2 of arXiv:1701.04955 (the paper
package `FairDivisionKKM`) for Theorem 3.2.2 of J. Matoušek, *Using the Borsuk–Ulam Theorem*
(Universitext, 2003).

* A **necklace** with `N` beads of `q` types is a map `b : Fin N → Fin q`; bead `m` (counted from
  `0`) has type `b m`. `beadCount b i` is the number of beads of type `i`, and `beadsBelow b i x`
  the number of beads of type `i` among the first `x` beads.
* A **discrete cut sequence** with `s` cuts is a monotone `c : Fin (s + 2) → ℕ` from `0` to `N`
  (`IsBeadCutSeq`). Cuts lie between beads: piece `p` consists of the beads `m` with
  `c p.castSucc ≤ m < c p.succ` (`InPiece`). Repeated cuts give empty pieces, so a splitting with
  at most `s` cuts is one with exactly `s` cuts.
* A **`k`-splitting** (`IsSplitting`) is a discrete cut sequence together with an assignment
  `T : Fin (s + 1) → Fin k` of the pieces to the `k` thieves, such that all thieves receive the
  same number of beads of each type (`beadShare`).
* The **continuous model** of the necklace places bead `m` on the interval `[m/N, (m+1)/N]`. The
  measure `μ_i` of the beads of type `i` has the cumulative function `beadCDF b i`, with
  `μ_i([0, x]) = beadCDF b i x`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Necklace

variable {N q k s : ℕ}

/-! ### Necklaces and discrete splittings -/

/-- The number of beads of type `i` of the necklace `b`. -/
def beadCount (b : Fin N → Fin q) (i : Fin q) : ℕ := #{m | b m = i}

/-- The number of beads of type `i` among the first `x` beads of the necklace `b`. -/
def beadsBelow (b : Fin N → Fin q) (i : Fin q) (x : ℕ) : ℕ := #{m : Fin N | (m : ℕ) < x ∧ b m = i}

/-- A discrete cut sequence with `s` cuts of a necklace with `N` beads: the cut positions
`0 = c 0 ≤ c 1 ≤ … ≤ c (s + 1) = N` between beads. Repeated cuts are allowed. -/
def IsBeadCutSeq (N : ℕ) (c : Fin (s + 2) → ℕ) : Prop :=
  Monotone c ∧ c 0 = 0 ∧ c (Fin.last (s + 1)) = N

/-- Bead `m` lies in piece `p` of the discrete cut sequence `c`. -/
def InPiece (c : Fin (s + 2) → ℕ) (p : Fin (s + 1)) (m : ℕ) : Prop :=
  c p.castSucc ≤ m ∧ m < c p.succ

instance (c : Fin (s + 2) → ℕ) (p : Fin (s + 1)) (m : ℕ) : Decidable (InPiece c p m) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The number of beads of type `i` that thief `j` receives when the pieces of the cut sequence
`c` are distributed by `T`. -/
def beadShare (b : Fin N → Fin q) (c : Fin (s + 2) → ℕ) (T : Fin (s + 1) → Fin k) (j : Fin k)
    (i : Fin q) : ℕ :=
  #{m : Fin N | b m = i ∧ ∃ p, T p = j ∧ InPiece c p m}

/-- A `k`-splitting of the necklace `b` with `s` cuts (of size `s`): a discrete cut sequence `c`
and a distribution `T` of its pieces to `k` thieves such that each thief receives the same number
of beads of each type. -/
def IsSplitting (b : Fin N → Fin q) (c : Fin (s + 2) → ℕ) (T : Fin (s + 1) → Fin k) : Prop :=
  IsBeadCutSeq N c ∧ ∀ i j j', beadShare b c T j i = beadShare b c T j' i

/-! ### The continuous model -/

/-- The distribution function of the uniform measure on `[0, 1]`. -/
def unitRamp (y : ℝ) : ℝ := max 0 (min 1 y)

/-- The cumulative function `x ↦ μ_i([0, x])` of the beads of type `i`, where bead `m` occupies
the interval `[m/N, (m+1)/N]` with density one. -/
def beadCDF (b : Fin N → Fin q) (i : Fin q) (x : ℝ) : ℝ :=
  (∑ m with b m = i, unitRamp (N * x - m)) / N

/-! ### Adjacency, cyclic and binary splittings -/

/-- Piece `p` of the cut sequence `c` is nonempty. -/
def PieceNonempty {α : Type*} [Preorder α] (c : Fin (s + 2) → α) (p : Fin (s + 1)) : Prop :=
  c p.castSucc < c p.succ

/-! ### Basic facts -/

theorem beadsBelow_zero (b : Fin N → Fin q) (i : Fin q) : beadsBelow b i 0 = 0 := by
  simp [beadsBelow]

theorem beadsBelow_of_le (b : Fin N → Fin q) (i : Fin q) {x : ℕ} (hx : N ≤ x) :
    beadsBelow b i x = beadCount b i := by
  unfold beadsBelow beadCount
  congr 1
  ext m
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  intro _
  omega

theorem beadsBelow_mono (b : Fin N → Fin q) (i : Fin q) : Monotone (beadsBelow b i) := by
  intro x y hxy
  apply card_le_card
  intro m
  simp only [mem_filter, mem_univ, true_and]
  omega

/-- The beads of type `i` in the window `[x, y)` are counted by the difference of `beadsBelow`. -/
theorem card_window (b : Fin N → Fin q) (i : Fin q) {x y : ℕ} (hxy : x ≤ y) :
    #{m : Fin N | x ≤ (m : ℕ) ∧ (m : ℕ) < y ∧ b m = i} = beadsBelow b i y - beadsBelow b i x := by
  unfold beadsBelow
  have hsplit : univ.filter (fun m : Fin N ↦ (m : ℕ) < y ∧ b m = i) =
      univ.filter (fun m : Fin N ↦ x ≤ (m : ℕ) ∧ (m : ℕ) < y ∧ b m = i) ∪
        univ.filter (fun m : Fin N ↦ (m : ℕ) < x ∧ b m = i) := by
    ext m
    simp only [mem_filter, mem_univ, true_and, mem_union]
    omega
  have hdisj : Disjoint (univ.filter (fun m : Fin N ↦ x ≤ (m : ℕ) ∧ (m : ℕ) < y ∧ b m = i))
      (univ.filter (fun m : Fin N ↦ (m : ℕ) < x ∧ b m = i)) := by
    rw [disjoint_filter]
    intro m _ h1 h2
    omega
  rw [hsplit, card_union_of_disjoint hdisj]
  omega

section CutSeq

variable {c : Fin (s + 2) → ℕ}

/-- Every bead lies in a piece of a discrete cut sequence. -/
theorem IsBeadCutSeq.exists_inPiece (hc : IsBeadCutSeq N c) {m : ℕ} (hm : m < N) :
    ∃ p, InPiece c p m := by
  classical
  let F : Finset (Fin (s + 1)) := univ.filter (fun p ↦ c p.castSucc ≤ m)
  have hne : F.Nonempty := ⟨0, by simp [F, hc.2.1]⟩
  refine ⟨F.max' hne, (mem_filter.mp (F.max'_mem hne)).2, ?_⟩
  by_contra hlt
  push Not at hlt
  set p := F.max' hne
  by_cases hp : (p : ℕ) < s
  · have hmem : (⟨p + 1, by omega⟩ : Fin (s + 1)) ∈ F := by
      simp only [F, mem_filter, mem_univ, true_and]
      convert hlt using 2
      ext
      simp
    have := F.le_max' _ hmem
    rw [Fin.le_def] at this
    simp only at this
    omega
  · have : p.succ = Fin.last (s + 1) := by
      ext
      simp
      omega
    rw [this, hc.2.2] at hlt
    omega

/-- A bead lies in at most one piece of a monotone cut sequence. -/
theorem inPiece_unique (hc : Monotone c) {m : ℕ} {p p' : Fin (s + 1)} (h : InPiece c p m)
    (h' : InPiece c p' m) : p = p' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : c p.succ ≤ c p'.castSucc := hc (by rw [Fin.le_def]; simp; omega)
    exact absurd (h.2.trans_le this) (not_lt.mpr h'.1)
  · have : c p'.succ ≤ c p.castSucc := hc (by rw [Fin.le_def]; simp; omega)
    exact absurd (h'.2.trans_le this) (not_lt.mpr h.1)

/-- The number of beads of type `i` in piece `p`. -/
theorem card_inPiece (hc : Monotone c) (b : Fin N → Fin q) (i : Fin q) (p : Fin (s + 1)) :
    #{m : Fin N | b m = i ∧ InPiece c p m} =
      beadsBelow b i (c p.succ) - beadsBelow b i (c p.castSucc) := by
  rw [← card_window b i (hc (Fin.castSucc_le_succ p))]
  refine congrArg Finset.card ?_
  ext m
  simp only [mem_filter, mem_univ, true_and]
  unfold InPiece
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h3, h1⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h3, h1, h2⟩

/-- The share of a thief is the sum of the counts in its pieces. -/
theorem beadShare_eq_sum (hc : Monotone c) (b : Fin N → Fin q) (T : Fin (s + 1) → Fin k)
    (j : Fin k) (i : Fin q) :
    beadShare b c T j i =
      ∑ p with T p = j, (beadsBelow b i (c p.succ) - beadsBelow b i (c p.castSucc)) := by
  classical
  have hset : (univ.filter fun m : Fin N ↦ b m = i ∧ ∃ p, T p = j ∧ InPiece c p m) =
      (univ.filter fun p ↦ T p = j).biUnion
        (fun p ↦ univ.filter fun m : Fin N ↦ b m = i ∧ InPiece c p m) := by
    ext m
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨hb, p, hp, hm⟩
      exact ⟨p, hp, hb, hm⟩
    · rintro ⟨p, hp, hb, hm⟩
      exact ⟨hb, p, hp, hm⟩
  unfold beadShare
  rw [hset, card_biUnion]
  · exact sum_congr rfl (fun p _ ↦ card_inPiece hc b i p)
  · intro p _ p' _ hne
    simp only [Function.onFun]
    rw [disjoint_filter]
    intro m _ h h'
    exact hne (inPiece_unique hc h.2 h'.2)

/-- The share of a thief is at least the count of each of its pieces. -/
theorem le_beadShare (hc : Monotone c) (b : Fin N → Fin q) (T : Fin (s + 1) → Fin k)
    (i : Fin q) (p : Fin (s + 1)) :
    beadsBelow b i (c p.succ) - beadsBelow b i (c p.castSucc) ≤ beadShare b c T (T p) i := by
  rw [beadShare_eq_sum hc]
  exact single_le_sum
    (f := fun p : Fin (s + 1) ↦ beadsBelow b i (c p.succ) - beadsBelow b i (c p.castSucc))
    (fun _ _ ↦ Nat.zero_le _) (by simp)

/-- The shares of all thieves add up to the number of beads. -/
theorem sum_beadShare (hc : IsBeadCutSeq N c) (b : Fin N → Fin q) (T : Fin (s + 1) → Fin k)
    (i : Fin q) : ∑ j, beadShare b c T j i = beadCount b i := by
  classical
  unfold beadShare beadCount
  rw [← card_biUnion]
  · congr 1
    ext m
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨j, hb, _⟩
      exact hb
    · intro hb
      obtain ⟨p, hp⟩ := hc.exists_inPiece m.isLt
      exact ⟨T p, hb, p, rfl, hp⟩
  · intro j _ j' _ hne
    simp only [Function.onFun]
    rw [disjoint_filter]
    rintro m _ ⟨_, p, hp, hm⟩ ⟨_, p', hp', hm'⟩
    exact hne (hp ▸ hp' ▸ congrArg T (inPiece_unique hc.1 hm hm'))

/-- In a `k`-splitting every thief receives `1/k` of the beads of each type. -/
theorem IsSplitting.mul_beadShare {b : Fin N → Fin q} {T : Fin (s + 1) → Fin k}
    (h : IsSplitting b c T) (j : Fin k) (i : Fin q) : k * beadShare b c T j i = beadCount b i := by
  rw [← sum_beadShare h.1 b T i, sum_congr rfl (fun j' _ ↦ h.2 i j' j)]
  simp

end CutSeq

end TopComb.Necklace
