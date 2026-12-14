module

public import TopComb.Kneser.Complex
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Dist

/-!
# Partitions and almost fair splittings

The finite-set definitions of arXiv:1809.03268. A partition is represented by a map to its
set of labels. The sets of a splitting may be empty. Path stability uses distance between
vertex positions, and balance means that the cardinalities differ by at most one.
-/

@[expose] public section

noncomputable section

open Finset TopComb
open scoped BigOperators

namespace FairSplittings

variable {V : Type*} [Fintype V] [DecidableEq V] {m q : ℕ}

/-- The part with label `j` in a finite partition. -/
def part (c : V → Fin m) (j : Fin m) : Finset V :=
  univ.filter fun v => c v = j

omit [DecidableEq V] in
@[simp] theorem mem_part {c : V → Fin m} {j : Fin m} {v : V} :
    v ∈ part c j ↔ c v = j := by
  simp [part]

/-- Almost fair splitting, as defined in Section 1 of arXiv:1809.03268. -/
structure IsAlmostFairSplitting (c : V → Fin m) (S : Fin q → Finset V) : Prop where
  disjoint : ∀ i j, i ≠ j → Disjoint (S i) (S j)
  large : ∀ i j, ((part c j).card + 1) / q - 1 ≤ (S i ∩ part c j).card
  covers : ∀ j, (part c j \ univ.biUnion S).card ≤ q - 1

/-- The sizes of the sets differ by at most one (Section 1 of arXiv:1809.03268). -/
def IsBalanced (S : Fin q → Finset V) : Prop :=
  ∀ i j, (S i).card ≤ (S j).card + 1

/-- Independence of a finite vertex set. -/
def IsIndep (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ v ∈ s, ∀ w ∈ s, ¬ G.Adj v w

/-- Stability in the ordered path, as in Section 6 of arXiv:1809.03268. -/
def IsPathStable {n : ℕ} (s : ℕ) (σ : Finset (Fin n)) : Prop :=
  ∀ i ∈ σ, ∀ j ∈ σ, i ≠ j → s ≤ Nat.dist i.val j.val

theorem IsPathStable.mono {n s : ℕ} {σ τ : Finset (Fin n)}
    (h : IsPathStable s σ) (hτ : τ ⊆ σ) : IsPathStable s τ :=
  fun i hi j hj hij => h i (hτ hi) j (hτ hj) hij

omit [Fintype V] [DecidableEq V] in
theorem IsIndep.mono {G : SimpleGraph V} {σ τ : Finset V}
    (h : IsIndep G σ) (hτ : τ ⊆ σ) : IsIndep G τ :=
  fun i hi j hj => h i (hτ hi) j (hτ hj)

omit [DecidableEq V] in
theorem disjoint_part (c : V → Fin m) {i j : Fin m} (hij : i ≠ j) :
    Disjoint (part c i) (part c j) := by
  apply disjoint_left.mpr
  intro v hi hj
  exact hij ((mem_part.mp hi).symm.trans (mem_part.mp hj))

@[simp] theorem biUnion_part (c : V → Fin m) : univ.biUnion (part c) = univ := by
  ext v
  simp [part]

/-- Counting a finite set by its intersections with the parts. -/
theorem sum_card_inter_part (c : V → Fin m) (s : Finset V) :
    ∑ j, (s ∩ part c j).card = s.card := by
  have h (j : Fin m) : s ∩ part c j = s.filter (fun v => c v = j) := by
    ext v
    simp
  simp only [h]
  exact (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm

theorem sum_card_part (c : V → Fin m) : ∑ j, (part c j).card = Fintype.card V := by
  simpa using sum_card_inter_part c univ

omit [Fintype V] in
/-- Counting covered vertices in a part of a pairwise disjoint splitting. -/
theorem card_inter_biUnion (S : Fin q → Finset V)
    (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (t : Finset V) :
    (t ∩ univ.biUnion S).card = ∑ i, (S i ∩ t).card := by
  have heq : t ∩ univ.biUnion S = univ.biUnion (fun i => S i ∩ t) := by
    ext v
    simp only [mem_inter, mem_biUnion, mem_univ, true_and]
    aesop
  rw [heq]
  exact card_biUnion (fun i _ j _ hij => (hS i j hij).mono inter_subset_left
    inter_subset_left)

theorem uncovered_add_sum (c : V → Fin m) (S : Fin q → Finset V)
    (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (j : Fin m) :
    (part c j \ univ.biUnion S).card + ∑ i, (S i ∩ part c j).card =
      (part c j).card := by
  rw [← card_inter_biUnion S hS]
  exact card_sdiff_add_card_inter _ _

/-- Equal counts in each part give the splitting and balance of Remark 4.1. -/
theorem almostFair_balanced_of_exact (hq : 1 ≤ q) (c : V → Fin m)
    (a : Fin m → ℕ) (S : Fin q → Finset V)
    (hpart : ∀ j, (part c j).card = q * (a j + 1) - 1)
    (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hcount : ∀ i j, (S i ∩ part c j).card = a j) :
    IsAlmostFairSplitting c S ∧ IsBalanced S := by
  have hpos (j : Fin m) : 1 ≤ q * (a j + 1) := by
    nlinarith
  refine ⟨⟨hS, ?_, ?_⟩, ?_⟩
  · intro i j
    rw [hpart j, Nat.sub_add_cancel (hpos j), Nat.mul_div_right _ (by omega), hcount]
    omega
  · intro j
    have hsum : ∑ i, (S i ∩ part c j).card = q * a j := by simp [hcount]
    have ht := uncovered_add_sum c S hS j
    rw [hsum, hpart j] at ht
    have : q * (a j + 1) = q * a j + q := by ring
    omega
  · intro i j
    have hi := sum_card_inter_part c (S i)
    have hj := sum_card_inter_part c (S j)
    simp only [hcount] at hi hj
    omega

/-- The independence complex, encoded by its forbidden edges as in Remark 8.1. -/
def indCx {N : ℕ} (G : SimpleGraph (Fin (N + 1))) : Cx N :=
  Cx.ofMissing {σ | ∃ v w, G.Adj v w ∧ σ = {v, w}}

@[simp] theorem mem_indCx {N : ℕ} {G : SimpleGraph (Fin (N + 1))}
    {σ : Finset (Fin (N + 1))} : σ ∈ (indCx G).faces ↔ σ.Nonempty ∧ IsIndep G σ := by
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun v hv w hw hadj => ?_⟩
    exact h {v, w} ⟨v, w, hadj, rfl⟩ (by simp [insert_subset_iff, hv, hw])
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rintro τ ⟨v, w, hadj, rfl⟩ hsub
    exact h v (hsub (by simp)) w (hsub (by simp)) hadj

/-- The complex imposing an upper bound on each part of a partition. -/
def quotaCx {N : ℕ} (c : Fin (N + 1) → Fin m) (a : Fin m → ℕ) : Cx N where
  faces := {σ | σ.Nonempty ∧ ∀ j, (σ ∩ part c j).card ≤ a j}
  nonempty_of_mem _ h := h.1
  down_closed _ h _ hsub hne := ⟨hne, fun j =>
    (card_le_card (inter_subset_inter hsub subset_rfl)).trans (h.2 j)⟩

@[simp] theorem mem_quotaCx {N : ℕ} {c : Fin (N + 1) → Fin m} {a : Fin m → ℕ}
    {σ : Finset (Fin (N + 1))} :
    σ ∈ (quotaCx c a).faces ↔ σ.Nonempty ∧ ∀ j, (σ ∩ part c j).card ≤ a j := Iff.rfl

end FairSplittings
