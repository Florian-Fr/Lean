module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Trees of points and their boundary

A tree of level `0` with labels in `α` is an element of `α`; a tree of level `d + 1` is a word (a
list) of trees of level `d`. Trees of level `d` describe the ways in which points of `ℝ^d` in
lexicographic order are divided into groups with the same first coordinates.

* `splits t`: the ways to write a word `t` as a shuffle of two words;
* `wordBoundary bd sp t`: the words that arise from `t` if one letter `x` is replaced by a letter of
  `bd x` or by the two letters of an element of `sp x`;
* `CellTree.splitting`, `CellTree.boundary`: the trees that arise if one group is divided into two;
* `splits_perm_swap`, `even_count_splits_self`, `exists_bind_splits_wordBoundary`: the divisions are
  symmetric, and modulo `2` they are compatible with the boundary;
* `CellTree.labels`, `CellTree.dim`, `CellTree.IsFull`: the labels, the number of the groups, and
  the condition that no group is empty.
-/

namespace TopComb.ConfigurationCells

/-! ### Words -/

section Words

variable {X Y : Type}

/-- The pairs of complementary subwords of a word. -/
def splits : List X → List (List X × List X)
  | [] => [([], [])]
  | x :: t => (splits t).map (fun p ↦ (x :: p.1, p.2)) ++ (splits t).map fun p ↦ (p.1, x :: p.2)

open Classical in
/-- The pairs of complementary nonempty subwords of a word. -/
noncomputable def properSplits (t : List X) : List (List X × List X) :=
  (splits t).filter fun p ↦ p.1 ≠ [] ∧ p.2 ≠ []

theorem mem_properSplits {t : List X} {p : List X × List X} :
    p ∈ properSplits t ↔ p ∈ splits t ∧ p.1 ≠ [] ∧ p.2 ≠ [] := by
  simp [properSplits]

/-- The words in which one letter is replaced by a letter in `bd` or by the two letters of a pair
in `sp`. -/
def wordBoundary (bd : X → List X) (sp : X → List (X × X)) : List X → List (List X)
  | [] => []
  | x :: t => (bd x).map (· :: t) ++ (sp x).map (fun p ↦ p.1 :: p.2 :: t) ++
      (wordBoundary bd sp t).map (x :: ·)

theorem mem_splits_cons {x : X} {t : List X} {p : List X × List X} : p ∈ splits (x :: t) ↔
    (∃ u, p.1 = x :: u ∧ (u, p.2) ∈ splits t) ∨ ∃ v, p.2 = x :: v ∧ (p.1, v) ∈ splits t := by
  obtain ⟨u, v⟩ := p
  simp only [splits, List.mem_append, List.mem_map, Prod.mk.injEq, Prod.exists]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨a, b, h, rfl, rfl⟩
    exact ⟨a, rfl, h⟩
  · rintro ⟨a, rfl, h⟩
    exact ⟨a, _, h, rfl, rfl⟩
  · rintro ⟨a, b, h, rfl, rfl⟩
    exact ⟨b, rfl, h⟩
  · rintro ⟨b, rfl, h⟩
    exact ⟨_, b, h, rfl, rfl⟩

theorem mem_wordBoundary_cons {bd : X → List X} {sp : X → List (X × X)} {x : X} {t w : List X} :
    w ∈ wordBoundary bd sp (x :: t) ↔ (∃ y ∈ bd x, w = y :: t) ∨
      (∃ p ∈ sp x, w = p.1 :: p.2 :: t) ∨ ∃ v ∈ wordBoundary bd sp t, w = x :: v := by
  simp only [wordBoundary, List.mem_append, List.mem_map, or_assoc, eq_comm (a := w)]

theorem splits_map (f : X → Y) (t : List X) :
    splits (t.map f) = (splits t).map (Prod.map (List.map f) (List.map f)) := by
  induction t with
  | nil => rfl
  | cons x t ih => simp [splits, ih, List.map_map, Function.comp_def]

theorem properSplits_map (f : X → Y) (t : List X) :
    properSplits (t.map f) = (properSplits t).map (Prod.map (List.map f) (List.map f)) := by
  classical
  simp only [properSplits, splits_map, List.filter_map]
  congr 1
  refine List.filter_congr fun p _ ↦ ?_
  simp

theorem wordBoundary_map {f : X → Y} {bd : X → List X} {sp : X → List (X × X)}
    {bd' : Y → List Y} {sp' : Y → List (Y × Y)} (h : ∀ x, bd' (f x) = (bd x).map f)
    (h' : ∀ x, sp' (f x) = (sp x).map (Prod.map f f)) (t : List X) :
    wordBoundary bd' sp' (t.map f) = (wordBoundary bd sp t).map (List.map f) := by
  induction t with
  | nil => rfl
  | cons x t ih => simp [wordBoundary, ih, h, h', List.map_map, Function.comp_def]

theorem sublist_of_mem_splits {t : List X} {p : List X × List X} (h : p ∈ splits t) :
    p.1.Sublist t ∧ p.2.Sublist t := by
  induction t generalizing p with
  | nil =>
    obtain rfl : p = ([], []) := by simpa [splits] using h
    simp
  | cons x t ih =>
    obtain ⟨u, v⟩ := p
    rcases mem_splits_cons.mp h with ⟨w, h₁, h₂⟩ | ⟨w, h₁, h₂⟩
    · obtain rfl := h₁
      exact ⟨(ih h₂).1.cons_cons x, (ih h₂).2.cons x⟩
    · obtain rfl := h₁
      exact ⟨(ih h₂).1.cons x, (ih h₂).2.cons_cons x⟩

/-- An additive function has on a word the sum of its values on the two subwords. -/
theorem sum_of_mem_splits (f : X → ℕ) {t : List X} {p : List X × List X} (h : p ∈ splits t) :
    (p.1.map f).sum + (p.2.map f).sum = (t.map f).sum := by
  induction t generalizing p with
  | nil =>
    obtain rfl : p = ([], []) := by simpa [splits] using h
    simp
  | cons x t ih =>
    obtain ⟨u, v⟩ := p
    rcases mem_splits_cons.mp h with ⟨w, h₁, h₂⟩ | ⟨w, h₁, h₂⟩ <;> obtain rfl := h₁ <;>
      have := ih h₂ <;> simp only [List.map_cons, List.sum_cons] at this ⊢ <;> omega

theorem mem_or_of_mem_splits {t : List X} {p : List X × List X} (h : p ∈ splits t) {x : X} :
    x ∈ t ↔ x ∈ p.1 ∨ x ∈ p.2 := by
  induction t generalizing p with
  | nil =>
    obtain rfl : p = ([], []) := by simpa [splits] using h
    simp
  | cons y t ih =>
    obtain ⟨u, v⟩ := p
    rcases mem_splits_cons.mp h with ⟨w, h₁, h₂⟩ | ⟨w, h₁, h₂⟩ <;> obtain rfl := h₁ <;>
      simp only [List.mem_cons, ih h₂] <;> tauto

theorem nodup_splits {t : List X} (h : t.Nodup) : (splits t).Nodup := by
  induction t with
  | nil => simp [splits]
  | cons x t ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp h
    refine List.nodup_append.mpr ⟨(ih ht).map fun p q h ↦ ?_, (ih ht).map fun p q h ↦ ?_, ?_⟩
    · simpa [Prod.ext_iff] using h
    · simpa [Prod.ext_iff] using h
    · rintro _ hp _ hq rfl
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp
      obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hq
      have h₁ : q.1 = x :: p.1 := congrArg Prod.fst hqp
      exact hx ((sublist_of_mem_splits hq).1.subset (h₁ ▸ List.mem_cons_self))

/-! ### Symmetry of the divisions -/

theorem splits_perm_swap (t : List X) : (splits t).Perm ((splits t).map Prod.swap) := by
  induction t with
  | nil => exact .refl _
  | cons x t ih =>
    rw [splits, List.map_append, List.map_map, List.map_map]
    exact List.perm_append_comm.trans (.append ((ih.map _).trans (.of_eq List.map_map))
      ((ih.map _).trans (.of_eq List.map_map)))

theorem properSplits_perm_swap (t : List X) :
    (properSplits t).Perm ((properSplits t).map Prod.swap) := by
  classical
  refine ((splits_perm_swap t).filter _).trans ?_
  rw [List.filter_map]
  exact .of_eq (congrArg _ (List.filter_congr fun p _ ↦ by simp [Bool.and_comm]))

open Classical in
/-- A nonempty word is a shuffle of a word `u` and the same word `u` in an even number of ways. -/
theorem even_count_splits_self {t : List X} (ht : t ≠ []) (u : List X) :
    Even ((splits t).count (u, u)) := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil ht
  have h : ((splits t).map fun p ↦ (p.1, x :: p.2)).Perm
      (((splits t).map fun p ↦ (x :: p.1, p.2)).map Prod.swap) := by
    rw [List.map_map]
    exact ((splits_perm_swap t).map _).trans (.of_eq List.map_map)
  have h' := List.count_map_of_injective (splits t |>.map fun p ↦ (x :: p.1, p.2)) _
    (Prod.swap_injective (α := List X) (β := List X)) (u, u)
  rw [splits, List.count_append, h.count_eq]
  exact ⟨_, congrArg _ h'⟩

/-- The divisions of the words in `wordBoundary bd sp t` are, up to pairs of equal items, the pairs
`(w, v)` and `(u, w)`, where `(u, v)` is a division of `t` and `w` belongs to the boundary of `u`
or `v`. -/
theorem exists_bind_splits_wordBoundary {bd : X → List X} {sp : X → List (X × X)}
    (h : ∀ x, (sp x).Perm ((sp x).map Prod.swap)) (t : List X) : ∃ C : Multiset (List X × List X),
      (wordBoundary bd sp t : Multiset (List X)).bind (fun w ↦ (splits w : Multiset _)) =
        (splits t : Multiset (List X × List X)).bind (fun p ↦
          (wordBoundary bd sp p.1 : Multiset (List X)).map (·, p.2) +
            (wordBoundary bd sp p.2 : Multiset (List X)).map (p.1, ·)) + (C + C) := by
  induction t with
  | nil => exact ⟨0, by simp [wordBoundary, splits]⟩
  | cons x t ih =>
    obtain ⟨C, hC⟩ := ih
    have hs : (sp x : Multiset (X × X)) = (sp x : Multiset (X × X)).map Prod.swap :=
      Multiset.coe_eq_coe.mpr (h x)
    have e₁ := congrArg (Multiset.map fun p : List X × List X ↦ (x :: p.1, p.2)) hC
    have e₂ := congrArg (Multiset.map fun p : List X × List X ↦ (p.1, x :: p.2)) hC
    have e₃ : (sp x : Multiset (X × X)).bind (fun p ↦
        (splits t : Multiset (List X × List X)).map fun q ↦ (p.2 :: q.1, p.1 :: q.2)) =
        (sp x : Multiset (X × X)).bind fun p ↦
          (splits t : Multiset (List X × List X)).map fun q ↦ (p.1 :: q.1, p.2 :: q.2) := by
      conv_lhs => rw [hs, Multiset.bind_map]
      rfl
    refine ⟨C.map (fun p ↦ (x :: p.1, p.2)) + C.map (fun p ↦ (p.1, x :: p.2)) +
      (sp x : Multiset (X × X)).bind fun p ↦ (splits t : Multiset (List X × List X)).map fun q ↦
        (p.1 :: q.1, p.2 :: q.2), ?_⟩
    simp only [wordBoundary, splits, ← Multiset.coe_add, ← Multiset.map_coe, Multiset.add_bind,
      Multiset.map_add, Multiset.bind_add, Multiset.bind_map, Multiset.map_bind,
      Multiset.map_map, Function.comp_def,
      Multiset.bind_map_comm (splits t : Multiset (List X × List X))] at e₁ e₂ ⊢
    rw [e₁, e₂, e₃]
    abel

end Words

/-! ### Trees -/

/-- Trees of level `d` with labels in `α`: words of trees of level `d - 1`. -/
abbrev CellTree (α : Type) : ℕ → Type
  | 0 => α
  | d + 1 => List (CellTree α d)

namespace CellTree

variable {α β : Type}

/-- The labels of a tree. -/
def labels : {d : ℕ} → CellTree α d → List α
  | 0, x => List.cons (show α from x) []
  | _ + 1, t => List.flatMap labels t

/-- The number of groups of all levels. -/
def dim : {d : ℕ} → CellTree α d → ℕ
  | 0, _ => 0
  | _ + 1, t => (List.map (fun x ↦ dim x + 1) t).sum

/-- No group of the tree is empty. -/
def IsFull : {d : ℕ} → CellTree α d → Prop
  | 0, _ => True
  | _ + 1, (t : List _) => t ≠ [] ∧ ∀ x ∈ t, IsFull x

/-- Replace the labels of a tree. -/
def map (f : α → β) : {d : ℕ} → CellTree α d → CellTree β d
  | 0, x => f x
  | _ + 1, t => List.map (map f) t

/-- The divisions of a tree of positive level into two trees that are not empty. -/
noncomputable def splitting : {d : ℕ} → CellTree α d → List (CellTree α d × CellTree α d)
  | 0, _ => []
  | _ + 1, t => properSplits t

/-- The trees that arise from a tree if one group is divided into two groups. -/
noncomputable def boundary : {d : ℕ} → CellTree α d → List (CellTree α d)
  | 0, _ => []
  | _ + 1, t => wordBoundary boundary splitting t

variable {d : ℕ}

theorem labels_word (t : List (CellTree α d)) : labels (d := d + 1) t = t.flatMap labels := rfl

theorem labels_cons (x : CellTree α d) (t : List (CellTree α d)) :
    labels (d := d + 1) (x :: t) = labels x ++ labels (d := d + 1) t := rfl

theorem dim_word (t : List (CellTree α d)) :
    dim (d := d + 1) t = (t.map fun x ↦ dim x + 1).sum := rfl

theorem dim_cons (x : CellTree α d) (t : List (CellTree α d)) :
    dim (d := d + 1) (x :: t) = dim x + 1 + dim (d := d + 1) t := by
  simp [dim_word]

theorem isFull_word {t : List (CellTree α d)} :
    IsFull (d := d + 1) t ↔ t ≠ [] ∧ ∀ x ∈ t, IsFull x := Iff.rfl

theorem map_splitting (f : α → β) (t : CellTree α d) :
    splitting (map f t) = (splitting t).map (Prod.map (map f) (map f)) := by
  cases d with
  | zero => rfl
  | succ d => exact properSplits_map (map f) t

theorem map_boundary (f : α → β) (t : CellTree α d) :
    boundary (map f t) = (boundary t).map (map f) := by
  induction d with
  | zero => rfl
  | succ d ih => exact wordBoundary_map ih (map_splitting f) t

theorem labels_map (f : α → β) (t : CellTree α d) : labels (map f t) = (labels t).map f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    exact (List.flatMap_map (map f) labels _).trans
      ((List.flatMap_congr fun x _ ↦ ih x).trans List.map_flatMap.symm)

theorem dim_map (f : α → β) (t : CellTree α d) : dim (map f t) = dim t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    exact congrArg List.sum (List.map_map.trans
      (List.map_congr_left fun x _ ↦ congrArg (· + 1) (ih x)))

theorem isFull_map (f : α → β) (t : CellTree α d) : IsFull (map f t) ↔ IsFull t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    exact and_congr List.map_eq_nil_iff.not
      (List.forall_mem_map.trans (forall₂_congr fun x _ ↦ ih x))

theorem IsFull.labels_ne_nil {t : CellTree α d} (h : IsFull t) : labels t ≠ [] := by
  induction d with
  | zero => exact List.cons_ne_nil _ _
  | succ d ih =>
    obtain ⟨h₁, h₂⟩ := h
    cases t with
    | nil => exact absurd rfl h₁
    | cons x t =>
      exact fun h ↦ ih (h₂ x List.mem_cons_self) (List.append_eq_nil_iff.mp h).1

theorem dim_pos {t : List (CellTree α d)} (h : t ≠ []) : 0 < dim (d := d + 1) t := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [dim_cons]
  omega

/-! ### Dimension and labels of the trees in the boundary -/

theorem dim_of_mem_splitting {t : CellTree α d} {p : CellTree α d × CellTree α d}
    (h : p ∈ splitting t) : dim p.1 + dim p.2 = dim t := by
  cases d with
  | zero => simp [splitting] at h
  | succ d => exact sum_of_mem_splits _ (mem_properSplits.mp h).1

theorem dim_pos_of_mem_splitting {t : CellTree α d} {p : CellTree α d × CellTree α d}
    (h : p ∈ splitting t) : 0 < dim p.1 ∧ 0 < dim p.2 := by
  cases d with
  | zero => simp [splitting] at h
  | succ d =>
    obtain ⟨-, h₁, h₂⟩ := mem_properSplits.mp h
    exact ⟨dim_pos h₁, dim_pos h₂⟩

theorem dim_of_mem_boundary {t s : CellTree α d} (h : s ∈ boundary t) : dim s = dim t + 1 := by
  induction d with
  | zero => simp [boundary] at h
  | succ d ih =>
    change s ∈ wordBoundary boundary splitting t at h
    induction t generalizing s with
    | nil => exact absurd h List.not_mem_nil
    | cons x t iht =>
      rcases mem_wordBoundary_cons.mp h with ⟨y, hy, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨v, hv, rfl⟩
      · rw [dim_cons, dim_cons, ih hy]
        omega
      · have := dim_of_mem_splitting hp
        rw [dim_cons, dim_cons, dim_cons]
        omega
      · rw [dim_cons, dim_cons, iht hv]
        omega

theorem isFull_of_mem_splitting {t : CellTree α d} {p : CellTree α d × CellTree α d}
    (h : p ∈ splitting t) (ht : IsFull t) : IsFull p.1 ∧ IsFull p.2 := by
  cases d with
  | zero => simp [splitting] at h
  | succ d =>
    obtain ⟨h, h₁, h₂⟩ := mem_properSplits.mp h
    have hs := sublist_of_mem_splits h
    exact ⟨⟨h₁, fun x hx ↦ ht.2 x (hs.1.subset hx)⟩, ⟨h₂, fun x hx ↦ ht.2 x (hs.2.subset hx)⟩⟩

theorem isFull_of_mem_boundary {t s : CellTree α d} (h : s ∈ boundary t) (ht : IsFull t) :
    IsFull s := by
  induction d with
  | zero => trivial
  | succ d ih =>
    have hs := dim_of_mem_boundary h
    change s ∈ wordBoundary boundary splitting t at h
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact Nat.succ_ne_zero _ hs.symm
    replace ht := ht.2
    clear hs
    induction t generalizing s with
    | nil => exact absurd h List.not_mem_nil
    | cons x t iht =>
      obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp ht
      rcases mem_wordBoundary_cons.mp h with ⟨y, hy, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨v, hv, rfl⟩
      · exact List.forall_mem_cons.mpr ⟨ih hy hx, ht⟩
      · have := isFull_of_mem_splitting hp hx
        exact List.forall_mem_cons.mpr ⟨this.1, List.forall_mem_cons.mpr ⟨this.2, ht⟩⟩
      · exact List.forall_mem_cons.mpr ⟨hx, iht hv ht⟩

theorem perm_of_mem_splits {t : List (CellTree α d)} {p : List (CellTree α d) × List (CellTree α d)}
    (h : p ∈ splits t) : (labels (d := d + 1) p.1 ++ labels (d := d + 1) p.2).Perm
      (labels (d := d + 1) t) := by
  induction t generalizing p with
  | nil =>
    obtain rfl : p = ([], []) := by simpa [splits] using h
    exact .refl _
  | cons x t ih =>
    obtain ⟨u, v⟩ := p
    rcases mem_splits_cons.mp h with ⟨w, h₁, h₂⟩ | ⟨w, h₁, h₂⟩ <;> obtain rfl := h₁
    · simpa only [labels_cons, List.append_assoc] using (ih h₂).append_left (labels x)
    · refine .trans ?_ ((ih h₂).append_left (labels x))
      simpa only [labels_cons, List.append_assoc] using
        (List.perm_append_comm (l₁ := labels (d := d + 1) u) (l₂ := labels x)).append_right
          (labels (d := d + 1) w)

theorem perm_of_mem_splitting {t : CellTree α d} {p : CellTree α d × CellTree α d}
    (h : p ∈ splitting t) : (labels p.1 ++ labels p.2).Perm (labels t) := by
  cases d with
  | zero => simp [splitting] at h
  | succ d => exact perm_of_mem_splits (mem_properSplits.mp h).1

theorem perm_of_mem_boundary {t s : CellTree α d} (h : s ∈ boundary t) :
    (labels s).Perm (labels t) := by
  induction d with
  | zero => simp [boundary] at h
  | succ d ih =>
    change s ∈ wordBoundary boundary splitting t at h
    induction t generalizing s with
    | nil => exact absurd h List.not_mem_nil
    | cons x t iht =>
      rcases mem_wordBoundary_cons.mp h with ⟨y, hy, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨v, hv, rfl⟩
      · exact (ih hy).append_right _
      · rw [labels_cons, labels_cons, labels_cons, ← List.append_assoc]
        exact (perm_of_mem_splitting hp).append_right _
      · exact (iht hv).append_left _

/-- A tree with different labels has no repetition in its boundary. -/
theorem nodup_boundary {t : CellTree α d} (hl : (labels t).Nodup) (hf : IsFull t) :
    (boundary t).Nodup := by
  induction d with
  | zero => exact List.nodup_nil
  | succ d ih =>
    change (wordBoundary boundary splitting t).Nodup
    replace hf := hf.2
    induction t with
    | nil => exact List.nodup_nil
    | cons x t iht =>
      obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp hf
      obtain ⟨hlx, hlt, -⟩ := List.nodup_append.mp hl
      have hs : (splitting x).Nodup := by
        cases d with
        | zero => exact List.nodup_nil
        | succ d =>
          refine (nodup_splits ?_).filter _
          -- different places of the word have different labels
          have hx₂ := hx.2
          clear iht hl ih hx hf
          induction x with
          | nil => exact List.nodup_nil
          | cons y x ihx =>
            obtain ⟨hy, hx⟩ := List.forall_mem_cons.mp hx₂
            obtain ⟨-, h₂, h₃⟩ := List.nodup_append.mp hlx
            refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, ihx h₂ hx⟩
            obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hy.labels_ne_nil
            exact h₃ a ha a (List.mem_flatMap.mpr ⟨y, hm, ha⟩) rfl
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨(ih hlx hx).map fun _ _ h ↦
        (List.cons_eq_cons.mp h).1, hs.map fun p q h ↦ ?_, ?_⟩, (iht hlt ht).map fun _ _ h ↦
        (List.cons_eq_cons.mp h).2, ?_⟩
      · have h₁ := List.cons_eq_cons.mp h
        exact Prod.ext h₁.1 (List.cons_eq_cons.mp h₁.2).1
      · rintro _ h₁ _ h₂ rfl
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp h₁
        obtain ⟨p, -, h₂⟩ := List.mem_map.mp h₂
        simpa using congrArg List.length h₂
      · rintro _ h₁ _ h₂ rfl
        obtain ⟨v, -, hv⟩ := List.mem_map.mp h₂
        rcases List.mem_append.mp h₁ with h₁ | h₁
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h₁
          have := dim_of_mem_boundary hy
          rw [(List.cons_eq_cons.mp hv).1] at this
          omega
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h₁
          have h₁ := dim_of_mem_splitting hp
          have h₂ := dim_pos_of_mem_splitting hp
          rw [(List.cons_eq_cons.mp hv).1] at h₁
          omega

end CellTree

end TopComb.ConfigurationCells
