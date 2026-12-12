module

public import TopComb.Combinatorics.Chessboard.Hole
public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.OfFn
public import Mathlib.Order.Prod.Lex.Basic

/-!
# A recursive order on multiple chessboard placements

The first column is compared in colexicographic order. Within a block with fixed first column,
the least unused ground label is compared first, followed by the column sets below that label.
The remaining columns above the least unused label are compared recursively.

Moving an occupied label below the least unused label into an unused position decreases this
order. This supplies the exchanges in the shelling of arXiv:1412.0386, Theorem 4.4, cited as
Theorem 3.1 of arXiv:1702.05466.
-/

@[expose] public section

open Finset Colex

namespace TopComb.Chessboard

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- The part of each remaining column below a cut. -/
def prefixRows (h : WithTop α) (A : Fin (n + 1) → Finset α) : Fin n → Finset α :=
  fun i => (A i.succ).filter fun a => (a : WithTop α) < h

/-- The part of each remaining column above a cut. -/
def residualRows (h : WithTop α) (A : Fin (n + 1) → Finset α) : Fin n → Finset α :=
  fun i => (A i.succ).filter fun a => h < (a : WithTop α)

/-- The ground set after removing the first column and every label at or below a cut. -/
def residualGround (U A₀ : Finset α) (h : WithTop α) : Finset α :=
  (U \ A₀).filter fun a => h < (a : WithTop α)

@[simp]
theorem mem_prefixRows {h : WithTop α} {A : Fin (n + 1) → Finset α}
    {i : Fin n} {a : α} :
    a ∈ prefixRows h A i ↔ a ∈ A i.succ ∧ (a : WithTop α) < h :=
  mem_filter

@[simp]
theorem mem_residualRows {h : WithTop α} {A : Fin (n + 1) → Finset α}
    {i : Fin n} {a : α} :
    a ∈ residualRows h A i ↔ a ∈ A i.succ ∧ h < (a : WithTop α) :=
  mem_filter

@[simp]
theorem mem_residualGround {U A₀ : Finset α} {h : WithTop α} {a : α} :
    a ∈ residualGround U A₀ h ↔ a ∈ U ∧ a ∉ A₀ ∧ h < (a : WithTop α) := by
  simp only [residualGround, mem_filter, mem_sdiff, and_assoc]

/-- A row-by-row record of the portion below the least unused label. -/
def prefixKey (h : WithTop α) (A : Fin (n + 1) → Finset α) :
    List (Colex (Finset α)) :=
  List.ofFn fun i => toColex (prefixRows h A i)

/-- One level of the recursive ordering data. -/
abbrev ShellingHead (α : Type*) :=
  Colex (Finset α) ×ₗ (WithTop α ×ₗ List (Colex (Finset α)))

/-- The first-column and least-unused-label data at one level. -/
def shellingHead (U : Finset α) (A : Fin (n + 1) → Finset α) : ShellingHead α :=
  toLex (toColex (A 0), toLex (firstHole U A, prefixKey (firstHole U A) A))

/-- A linearly ordered key for a placement, obtained by successively removing first columns. -/
def shellingKey (U : Finset α) : {n : ℕ} → (Fin n → Finset α) → List (ShellingHead α)
  | 0, _ => []
  | _ + 1, A =>
    shellingHead U A ::
      shellingKey (residualGround U (A 0) (firstHole U A))
        (residualRows (firstHole U A) A)

@[simp]
theorem prefixKey_eq_iff {h g : WithTop α} {A B : Fin (n + 1) → Finset α} :
    prefixKey h A = prefixKey g B ↔ prefixRows h A = prefixRows g B := by
  simp only [prefixKey, List.ofFn_inj]
  constructor
  · intro heq
    funext i
    exact toColex.injective (congrFun heq i)
  · intro heq
    funext i
    exact congrArg toColex (congrFun heq i)

@[simp]
theorem shellingHead_eq_iff {U V : Finset α} {A B : Fin (n + 1) → Finset α} :
    shellingHead U A = shellingHead V B ↔
      A 0 = B 0 ∧ firstHole U A = firstHole V B ∧
        prefixRows (firstHole U A) A = prefixRows (firstHole V B) B := by
  change (toColex (A 0), toLex (firstHole U A, prefixKey (firstHole U A) A)) =
      (toColex (B 0), toLex (firstHole V B, prefixKey (firstHole V B) B)) ↔ _
  simp only [Prod.mk.injEq, toColex.injective.eq_iff, toLex.injective.eq_iff,
    prefixKey_eq_iff]

/-- A smaller first column makes the whole recursive key smaller. -/
theorem shellingKey_lt_of_first_lt {U V : Finset α} {A B : Fin (n + 1) → Finset α}
    (h : toColex (A 0) < toColex (B 0)) : shellingKey U A < shellingKey V B := by
  apply List.Lex.rel
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

/-- With equal first columns, a smaller least unused label makes the key smaller. -/
theorem shellingKey_lt_of_hole_lt {U V : Finset α} {A B : Fin (n + 1) → Finset α}
    (h₀ : A 0 = B 0) (hh : firstHole U A < firstHole V B) :
    shellingKey U A < shellingKey V B := by
  apply List.Lex.rel
  exact Prod.Lex.toLex_lt_toLex.mpr
    (Or.inr ⟨congrArg toColex h₀, Prod.Lex.toLex_lt_toLex.mpr (Or.inl hh)⟩)

/-- Equality at the first level reduces comparison to the residual placement. -/
theorem shellingKey_lt_of_head_eq {U V : Finset α} {A B : Fin (n + 1) → Finset α}
    (hh : shellingHead U A = shellingHead V B)
    (ht : shellingKey (residualGround U (A 0) (firstHole U A))
        (residualRows (firstHole U A) A) <
      shellingKey (residualGround V (B 0) (firstHole V B))
        (residualRows (firstHole V B) B)) :
    shellingKey U A < shellingKey V B := by
  simp only [shellingKey, List.cons_lt_cons_iff]
  exact Or.inr ⟨hh, ht⟩

/-- The four possible places where two recursive keys first differ. -/
theorem shellingKey_lt_cases {U V : Finset α} {A B : Fin (n + 1) → Finset α}
    (h : shellingKey U A < shellingKey V B) :
    toColex (A 0) < toColex (B 0) ∨
      (A 0 = B 0 ∧ firstHole U A < firstHole V B) ∨
      (A 0 = B 0 ∧ firstHole U A = firstHole V B ∧
        prefixKey (firstHole U A) A < prefixKey (firstHole V B) B) ∨
      (shellingHead U A = shellingHead V B ∧
        shellingKey (residualGround U (A 0) (firstHole U A))
            (residualRows (firstHole U A) A) <
          shellingKey (residualGround V (B 0) (firstHole V B))
            (residualRows (firstHole V B) B)) := by
  rcases List.cons_lt_cons_iff.mp h with hhead | ⟨heq, htail⟩
  · rcases Prod.Lex.toLex_lt_toLex.mp hhead with hfirst | ⟨hfirst, hrest⟩
    · exact Or.inl hfirst
    · have hfirst' := toColex.injective hfirst
      rcases Prod.Lex.toLex_lt_toLex.mp hrest with hhole | ⟨hhole, hprefix⟩
      · exact Or.inr (Or.inl ⟨hfirst', hhole⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hfirst', hhole, hprefix⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨heq, htail⟩))

theorem firstHole_ne_coe_of_mem {U : Finset α} {A : Fin n → Finset α}
    {a : α} {i : Fin n} (ha : a ∈ A i) : firstHole U A ≠ (a : WithTop α) := by
  intro heq
  exact (mem_holes.mp (firstHole_mem heq)).2 i ha

/-- Every occupied position lies on one side of the least unused label. -/
theorem row_eq_prefix_union_residual (U : Finset α) (A : Fin (n + 1) → Finset α)
    (i : Fin n) :
    A i.succ = prefixRows (firstHole U A) A i ∪ residualRows (firstHole U A) A i := by
  ext a
  simp only [mem_union, mem_prefixRows, mem_residualRows]
  constructor
  · intro ha
    rcases lt_or_gt_of_ne (firstHole_ne_coe_of_mem ha).symm with hlt | hgt
    · exact Or.inl ⟨ha, hlt⟩
    · exact Or.inr ⟨ha, hgt⟩
  · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha

theorem residualRows_subset_ground {U : Finset α} {A : Fin (n + 1) → Finset α}
    (hground : ∀ i, A i ⊆ U) (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (h : WithTop α) (i : Fin n) :
    residualRows h A i ⊆ residualGround U (A 0) h := by
  intro a ha
  obtain ⟨ha, hlt⟩ := mem_residualRows.mp ha
  exact mem_residualGround.mpr ⟨hground _ ha,
    fun ha₀ => disjoint_left.mp (hdisj i.succ_ne_zero) ha ha₀, hlt⟩

theorem residualRows_pairwise {A : Fin (n + 1) → Finset α}
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j))) (h : WithTop α) :
    Pairwise (fun i j => Disjoint (residualRows h A i) (residualRows h A j)) := by
  intro i j hij
  exact (hdisj (fun heq => hij (Fin.succ_injective _ heq))).mono
    (filter_subset _ _) (filter_subset _ _)

/-- The recursive ordering data determine a placement on its finite ground set. -/
theorem shellingKey_injective_of_grounded_disjoint {U : Finset α}
    {A B : Fin n → Finset α}
    (hAground : ∀ i, A i ⊆ U) (hAdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hBground : ∀ i, B i ⊆ U) (hBdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (heq : shellingKey U A = shellingKey U B) : A = B := by
  induction n generalizing U with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨hhead, htail⟩ := List.cons.inj heq
    obtain ⟨hfirst, hhole, hprefix⟩ := shellingHead_eq_iff.mp hhead
    have hground : residualGround U (A 0) (firstHole U A) =
        residualGround U (B 0) (firstHole U B) := by rw [hfirst, hhole]
    rw [hground] at htail
    have hAground' := residualRows_subset_ground hAground hAdisj (firstHole U A)
    rw [hground] at hAground'
    have hres := ih hAground' (residualRows_pairwise hAdisj (firstHole U A))
      (residualRows_subset_ground hBground hBdisj (firstHole U B))
      (residualRows_pairwise hBdisj (firstHole U B)) htail
    funext i
    refine Fin.cases hfirst (fun j => ?_) i
    rw [row_eq_prefix_union_residual U A j, row_eq_prefix_union_residual U B j,
      congrFun hprefix j, congrFun hres j]

/-- Full placements have distinct recursive keys. -/
theorem Placement.shellingKey_injective {U : Finset α} {k : Fin n → ℕ} :
    Function.Injective (fun A : Placement U k => shellingKey U A) := by
  intro A B heq
  apply Subtype.ext
  exact shellingKey_injective_of_grounded_disjoint A.property.1 A.property.2.2
    B.property.1 B.property.2.2 heq

end TopComb.Chessboard
