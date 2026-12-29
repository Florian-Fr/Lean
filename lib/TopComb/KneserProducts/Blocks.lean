module

public import TopComb.KneserProducts.Scores

@[expose] public section

/-!
# Combining the level and the direction of several blocks

The sum of the block scores is monotone. If it stays constant, the score
of every block stays constant, so any fixed choice of a positive-score
block yields a consistent direction.
-/

noncomputable section

namespace TopComb.KneserProducts

open Finset

variable {ι : Type} {X : ι → Type} {p : ℕ}

/-- Families on the ground sets of the factors. -/
abbrev Families (X : ι → Type) := ∀ i, Set (Finset (X i))

/-- A tuple selecting one subset of each ground set. -/
abbrev Tuple (X : ι → Type) := ∀ i, Finset (X i)

/-- A vertex of the product. -/
def Member (F : Families X) (x : Tuple X) : Prop := ∀ i, x i ∈ F i

/-- A matching in every coordinate of a product. -/
def Matching {r : ℕ} (z : Fin r → Tuple X) : Prop :=
  ∀ j k, j ≠ k → ∀ i, Disjoint (z j i) (z k i)

/-- An arbitrary coloring with no monochromatic matching. -/
structure Proper (r c : ℕ) (F : Families X) (f : Tuple X → ℕ) : Prop where
  lt : ∀ x, Member F x → f x < c
  diff : ∀ z : Fin r → Tuple X, (∀ j, Member F (z j)) → Matching z →
    ∃ j k, f (z j) ≠ f (z k)

/-- The parts of the partial labelling, one block per factor. -/
abbrev Blocks (p : ℕ) (X : ι → Type) := ∀ i, C p → Finset (X i)

variable [Fact p.Prime] [Fintype ι] [∀ i, Fintype (X i)] [∀ i, LinearOrder (X i)]
variable {A B : Blocks p X} {F : Families X}

/-- A high face has all labels available in every block. -/
def High (F : Families X) (A : Blocks p X) : Prop :=
  ∀ i, available (F i) (A i) = univ

/-- Scores of all blocks, as a vector. -/
def scores (F : Families X) (A : Blocks p X) (i : ι) := score (F i) (A i)

omit [Fintype ι] in
lemma High.mono (full : High F A) (sub : A ≤ B) : High F B :=
  fun i => eq_univ_of_forall fun g => available_mono (sub i) ((full i).symm ▸ mem_univ g)

omit [Fintype ι] in
lemma high_move (F : Families X) {g : C p} (m : ∀ i h, B i (g * h) = A i h) :
    High F B ↔ High F A := forall_congr' fun i => full_move (F i) (m i)

omit [Fintype ι] in
lemma scores_move (F : Families X) {g : C p} (m : ∀ i h, B i (g * h) = A i h) :
    scores F B = scores F A := funext fun i => score_move (F i) (m i)

lemma scores_mono (F : Families X) (sub : A ≤ B) :
    ∑ i, scores F A i ≤ ∑ i, scores F B i :=
  sum_le_sum fun i _ => score_mono _ (sub i)

lemma scores_eq (sub : A ≤ B) (e : ∑ i, scores F A i = ∑ i, scores F B i) :
    scores F A = scores F B := by
  funext i
  by_contra ne
  exact e.not_lt (sum_lt_sum (fun j _ => score_mono _ (sub j))
    ⟨i, mem_univ _, lt_of_le_of_ne (score_mono _ (sub i)) ne⟩)

lemma score_sum_lt {t : ℕ} (gap : ∀ i, (p - 1) * (t + 1) <
    Fintype.card (X i) - orderAlternation p 0 (F i))
    (sep : ∀ i, Separate (A i)) (lo : ¬High F A) :
    (∑ i, scores F A i) + t * (p - 1) < Fintype.card (Sigma X) := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp lo
  have g := gap i
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at g
  have bd := score_le hi
  rw [show Fintype.card (C p) = p by simp [C, ZMod.card]] at bd
  rw [Fintype.card_sigma, ← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add univ (fun i => Fintype.card (X i)) (mem_univ i), add_assoc]
  apply Nat.add_lt_add_of_le_of_lt
  · exact sum_le_sum fun j _ => (score_le_size _ _).trans (size_bound (sep j))
  · unfold scores
    omega

/-- Select an index by the scores alone. -/
def index (s : ι → ℕ) (pos : 0 < ∑ i, s i) : ι :=
  (show ∃ i, 0 < s i from by
    by_contra! h
    exact pos.ne' (sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h i))).choose

lemma index_pos (s : ι → ℕ) (pos : 0 < ∑ i, s i) : 0 < s (index s pos) :=
  by unfold index; exact Classical.choose_spec (p := fun i => 0 < s i) _

/-- Direction in a block selected by the vector of scores. -/
def direction (F : Families X) (A : Blocks p X) (pos : 0 < ∑ i, scores F A i) : C p :=
  sign _ _ (index_pos (scores F A) pos)

omit [Fintype ι] in
lemma sign_index {i j : ι} (e : i = j) (u : 0 < score (F i) (A i))
    (v : 0 < score (F j) (A j)) : sign _ _ u = sign _ _ v := by subst j; rfl

lemma index_eq {u v : ι → ℕ} (e : u = v) (pu : 0 < ∑ i, u i)
    (pv : 0 < ∑ i, v i) : index u pu = index v pv := by subst v; rfl

lemma direction_eq (sub : A ≤ B) (sep : ∀ i, Separate (B i))
    (e : ∑ i, scores F A i = ∑ i, scores F B i)
    (ha : 0 < ∑ i, scores F A i) (hb : 0 < ∑ i, scores F B i) :
    direction F A ha = direction F B hb := by
  let i := index (scores F A) ha
  let j := index (scores F B) hb
  have eq : scores F A = scores F B := scores_eq sub e
  have hi : i = j := index_eq eq ha hb
  have pos : 0 < score (F i) (B i) :=
    (index_pos (scores F A) ha).trans_eq (congrFun eq i)
  exact (sign_eq (sub i) (sep i) (congrFun eq i) (index_pos (scores F A) ha) pos).trans
    (sign_index (F := F) (A := B) hi pos (index_pos (scores F B) hb))

lemma direction_move {g : C p} (m : ∀ i h, B i (g * h) = A i h) (sep : ∀ i, Separate (B i))
    (ha : 0 < ∑ i, scores F A i) (hb : 0 < ∑ i, scores F B i) :
    direction F B hb = g * direction F A ha := by
  let i := index (scores F B) hb
  let j := index (scores F A) ha
  have eq := scores_move F m
  have hi : i = j := index_eq eq hb ha
  have q : 0 < score (F i) (A i) :=
    (index_pos (scores F B) hb).trans_eq (congrFun eq i)
  exact (sign_move (m i) (sep i) q (index_pos (scores F B) hb)).trans
    (congrArg (g * ·) (sign_index (F := F) (A := A) hi q (index_pos (scores F A) ha)))

end TopComb.KneserProducts
