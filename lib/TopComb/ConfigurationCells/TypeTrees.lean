module

public import TopComb.ConfigurationCells.Charts
public import TopComb.ConfigurationCells.CellTreeFaces

@[expose] public section

/-!
# The tree of a cell

A map `l : Fin N → Fin d` describes the type of a cell of the space of unordered configurations of
`N + 1` points of `ℝ^d`. Its tree of level `d` has the numbers `0, …, N` or other elements `p i` as
labels: two neighbours `k`, `k + 1` are separated on the level `l k`.

* `treeOf l p`: this tree;
* `labels_treeOf`, `isFull_treeOf`, `dim_treeOf_add_codim`;
* `eq_of_treeOf_eq`, `exists_treeOf_eq`: `(l, p) ↦ treeOf l p` is a bijection onto the trees with
  `N + 1` labels in which no group is empty;
* `rel_treeOf_iff`: the labels of `i < j` are separated on the level that is the minimum of the
  numbers `l k` for the gaps `k` between `i` and `j` (`GapLevel`).
-/

namespace TopComb.ConfigurationCells

open CellTree

variable {α : Type} {d N : ℕ}

/-- The tree with one label. -/
def CellTree.single : (d : ℕ) → α → CellTree α d
  | 0, p => p
  | d + 1, p => [single d p]

/-- Insert a new label before all other labels, separated from the first one on level `g`. -/
def CellTree.insertFirst (p : α) : {d : ℕ} → ℕ → CellTree α d → CellTree α d
  | 0, _, t => t
  | _ + 1, _, [] => []
  | d + 1, 0, b :: t => single d p :: b :: t
  | _ + 1, g + 1, b :: t => insertFirst p g b :: t

/-- The tree of the type `l` with the labels `p`. -/
def treeOf : {N : ℕ} → (Fin N → Fin d) → (Fin (N + 1) → α) → CellTree α d
  | 0, _, p => single d (p 0)
  | _ + 1, l, p => insertFirst (p 0) (l 0) (treeOf (Fin.tail l) (Fin.tail p))

theorem treeOf_succ (l : Fin (N + 1) → Fin d) (p : Fin (N + 2) → α) :
    treeOf l p = insertFirst (p 0) (l 0) (treeOf (Fin.tail l) (Fin.tail p)) := rfl

/-! ### Inserting a label -/

theorem labels_single (d : ℕ) (p : α) : labels (single d p) = [p] := by
  induction d with
  | zero => rfl
  | succ d ih => exact (List.append_nil _).trans ih

theorem isFull_single (d : ℕ) (p : α) : IsFull (single d p) := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨List.cons_ne_nil _ _, by simpa [single] using ih⟩

theorem dim_single (d : ℕ) (p : α) : dim (single d p) = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [single, dim_word, ih]

theorem insertFirst_properties (p : α) {g : ℕ} {t : CellTree α d} (hg : g < d) (ht : IsFull t) :
    labels (insertFirst p g t) = p :: labels t ∧ IsFull (insertFirst p g t) ∧
      dim (insertFirst p g t) + g = dim t + d := by
  induction d generalizing g with
  | zero => omega
  | succ d ih =>
    obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil ht.1
    obtain ⟨hb, ht'⟩ := List.forall_mem_cons.mp ht.2
    cases g with
    | zero =>
      refine ⟨congrArg (· ++ _) (labels_single d p), ⟨List.cons_ne_nil _ _,
        List.forall_mem_cons.mpr ⟨isFull_single d p, ht.2⟩⟩, ?_⟩
      rw [insertFirst, dim_cons, dim_single]
      omega
    | succ g =>
      obtain ⟨h₁, h₂, h₃⟩ := ih (Nat.lt_of_succ_lt_succ hg) hb
      refine ⟨congrArg (· ++ _) h₁, ⟨List.cons_ne_nil _ _,
        List.forall_mem_cons.mpr ⟨h₂, ht'⟩⟩, ?_⟩
      rw [insertFirst, dim_cons, dim_cons]
      omega

theorem isFull_treeOf (l : Fin N → Fin d) (p : Fin (N + 1) → α) : IsFull (treeOf l p) := by
  induction N with
  | zero => exact isFull_single d _
  | succ N ih => exact (insertFirst_properties _ (l 0).2 (ih _ _)).2.1

theorem labels_treeOf (l : Fin N → Fin d) (p : Fin (N + 1) → α) :
    labels (treeOf l p) = List.ofFn p := by
  induction N with
  | zero => simp [treeOf, labels_single]
  | succ N ih =>
    rw [treeOf_succ, (insertFirst_properties _ (l 0).2 (isFull_treeOf _ _)).1, ih,
      List.ofFn_succ (f := p)]
    rfl

theorem dim_treeOf_add_codim (l : Fin N → Fin d) (p : Fin (N + 1) → α) :
    dim (treeOf l p) + codim l = (N + 1) * d := by
  induction N with
  | zero => simp [treeOf, dim_single, codim]
  | succ N ih =>
    have h₁ := (insertFirst_properties (p 0) (l 0).2
      (isFull_treeOf (Fin.tail l) (Fin.tail p))).2.2
    have h₂ := ih (Fin.tail l) (Fin.tail p)
    have h₃ : codim l = l 0 + codim (Fin.tail l) := Fin.sum_univ_succ _
    rw [treeOf_succ, h₃, Nat.succ_mul]
    omega

theorem map_single {β : Type} (f : α → β) (d : ℕ) (p : α) :
    map f (single d p) = single d (f p) := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg (fun x ↦ [x]) ih

theorem map_insertFirst {β : Type} (f : α → β) (p : α) (g : ℕ) (t : CellTree α d) :
    map f (insertFirst p g t) = insertFirst (f p) g (map f t) := by
  induction d generalizing g with
  | zero => rfl
  | succ d ih =>
    match t, g with
    | [], 0 => rfl
    | [], _ + 1 => rfl
    | b :: t, 0 => exact congrArg (· :: _) (map_single f d p)
    | b :: t, g + 1 => exact congrArg (· :: _) (ih g b)

theorem map_treeOf {β : Type} (f : α → β) (l : Fin N → Fin d) (p : Fin (N + 1) → α) :
    map f (treeOf l p) = treeOf l (f ∘ p) := by
  induction N with
  | zero => exact map_single f d _
  | succ N ih => rw [treeOf_succ, map_insertFirst, ih]; rfl

/-! ### The bijection -/

theorem insertFirst_injective {p p' : α} {g g' : ℕ} {t t' : CellTree α d} (hg : g < d)
    (hg' : g' < d) (ht : IsFull t) (ht' : IsFull t')
    (h : insertFirst p g t = insertFirst p' g' t') : g = g' ∧ t = t' := by
  induction d generalizing g g' with
  | zero => omega
  | succ d ih =>
    obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil ht.1
    obtain ⟨b', t', rfl⟩ := List.exists_cons_of_ne_nil ht'.1
    have hb := ht.2 b List.mem_cons_self
    have hb' := ht'.2 b' List.mem_cons_self
    -- a tree with an inserted label has at least two labels
    have key {g} {b : CellTree α d} {p p' : α} (hg : g + 1 < d + 1) (hb : IsFull b)
        (h : single d p = insertFirst p' g b) : False := by
      have h₁ := congrArg labels h
      rw [labels_single, (insertFirst_properties p' (Nat.lt_of_succ_lt_succ hg) hb).1] at h₁
      exact hb.labels_ne_nil (List.cons_eq_cons.mp h₁).2.symm
    cases g with
    | zero =>
      cases g' with
      | zero => exact ⟨rfl, (List.cons_eq_cons.mp h).2⟩
      | succ g' => exact (key hg' hb' (List.cons_eq_cons.mp h).1).elim
    | succ g =>
      cases g' with
      | zero => exact (key hg hb (List.cons_eq_cons.mp h).1.symm).elim
      | succ g' =>
        obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp h
        obtain ⟨rfl, rfl⟩ := ih (Nat.lt_of_succ_lt_succ hg) (Nat.lt_of_succ_lt_succ hg') hb hb' h₁
        exact ⟨rfl, rfl⟩

/-- The tree determines the type of the cell. -/
theorem eq_of_treeOf_eq {l l' : Fin N → Fin d} {p p' : Fin (N + 1) → α}
    (h : treeOf l p = treeOf l' p') : l = l' ∧ p = p' := by
  refine ⟨?_, List.ofFn_injective (by rw [← labels_treeOf l p, h, labels_treeOf])⟩
  induction N with
  | zero => exact Subsingleton.elim _ _
  | succ N ih =>
    obtain ⟨h₁, h₂⟩ := insertFirst_injective (l 0).2 (l' 0).2 (isFull_treeOf _ _)
      (isFull_treeOf _ _) h
    rw [← Fin.cons_self_tail l, ← Fin.cons_self_tail l', ih h₂, Fin.ext h₁]

theorem eq_single_of_labels {t : CellTree α d} (ht : IsFull t) {p : α} (h : labels t = [p]) :
    t = single d p := by
  induction d with
  | zero => exact (List.cons_eq_cons.mp h).1
  | succ d ih =>
    obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil ht.1
    obtain ⟨hb, ht⟩ := List.forall_mem_cons.mp ht.2
    rcases List.append_eq_singleton_iff.mp ((labels_cons b t).symm.trans h) with ⟨h, -⟩ | ⟨h, h'⟩
    · exact absurd h hb.labels_ne_nil
    · cases t with
      | nil => exact congrArg (fun x ↦ [x]) (ih hb ((List.append_nil _).symm.trans h))
      | cons b' t =>
        exact absurd (List.append_eq_nil_iff.mp h').1 (ht b' List.mem_cons_self).labels_ne_nil

theorem exists_insertFirst_eq {t : CellTree α d} (ht : IsFull t) {p q : α} {s : List α}
    (h : labels t = p :: q :: s) :
    ∃ g < d, ∃ t', IsFull t' ∧ labels t' = q :: s ∧ insertFirst p g t' = t := by
  induction d generalizing s with
  | zero => simp [labels] at h
  | succ d ih =>
    obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil ht.1
    obtain ⟨hb, ht₂⟩ := List.forall_mem_cons.mp ht.2
    have h₀ := (labels_cons b t).symm.trans h
    clear h
    match hl : labels b with
    | [] => exact absurd hl hb.labels_ne_nil
    | [p'] =>
      rw [hl] at h₀
      obtain ⟨rfl, h⟩ := List.cons_eq_cons.mp h₀
      cases t with
      | nil => exact absurd h (List.cons_ne_nil _ _).symm
      | cons b' t =>
        refine ⟨0, Nat.succ_pos d, b' :: t, ⟨List.cons_ne_nil _ _, ht₂⟩, h, ?_⟩
        rw [eq_single_of_labels hb hl]
        rfl
    | p' :: q' :: s' =>
      rw [hl] at h₀
      obtain ⟨rfl, h₁⟩ := List.cons_eq_cons.mp h₀
      obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp h₁
      obtain ⟨g, hg, b', hb', hl', rfl⟩ := ih hb hl
      refine ⟨g + 1, Nat.succ_lt_succ hg, b' :: t, ⟨List.cons_ne_nil _ _,
        List.forall_mem_cons.mpr ⟨hb', ht₂⟩⟩, ?_, rfl⟩
      rw [labels_cons, hl']
      rfl

/-- Every tree with `N + 1` labels in which no group is empty is the tree of a type. -/
theorem exists_treeOf_eq {t : CellTree α d} (ht : IsFull t) (h : (labels t).length = N + 1) :
    ∃ (l : Fin N → Fin d) (p : Fin (N + 1) → α), treeOf l p = t := by
  induction N generalizing t with
  | zero =>
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp h
    exact ⟨Fin.elim0, fun _ ↦ p, (eq_single_of_labels ht hp).symm⟩
  | succ N ih =>
    match hl : labels t with
    | [] => rw [hl] at h; simp at h
    | [p] => rw [hl] at h; simp at h
    | p :: q :: s =>
      obtain ⟨g, hg, t', ht', hl', rfl⟩ := exists_insertFirst_eq ht hl
      obtain ⟨l, p', rfl⟩ := ih ht' (by
        rw [hl] at h
        rw [hl']
        exact Nat.succ_injective h)
      exact ⟨Fin.cons ⟨g, hg⟩ l, Fin.cons p p', by
        rw [treeOf_succ, Fin.tail_cons, Fin.tail_cons, Fin.cons_zero, Fin.cons_zero]⟩

/-! ### Levels -/

/-- The minimum of the numbers `l k` for the gaps `k` between `i` and `j`, `i < j`, is `r`. -/
def GapLevel (l : Fin N → Fin d) (i j : Fin (N + 1)) (r : ℕ) : Prop :=
  i < j ∧ (∃ k : Fin N, i.1 ≤ k.1 ∧ k.1 < j.1 ∧ (l k).1 = r) ∧
    ∀ k : Fin N, i.1 ≤ k.1 → k.1 < j.1 → r ≤ (l k).1

theorem exists_gapLevel (l : Fin N → Fin d) {i j : Fin (N + 1)} (h : i < j) :
    ∃ r, GapLevel l i j r := by
  obtain ⟨k, h₁, h₂, h₃⟩ := exists_min_gap l h
  exact ⟨l k, h, ⟨k, h₁, h₂, rfl⟩, h₃⟩

theorem rel_insertFirst (p : α) {g : ℕ} {t : CellTree α d} (hg : g < d) (ht : IsFull t)
    {a b : α} {r : ℕ} (h : Rel t a b r) : Rel (insertFirst p g t) a b r := by
  induction d generalizing g r with
  | zero => omega
  | succ d ih =>
    match t, g, r with
    | [], _, 0 => exact h.elim
    | [], _, r + 1 => obtain ⟨x, hx, -⟩ := h; exact absurd hx List.not_mem_nil
    | c :: t, 0, 0 => exact .inr h
    | c :: t, 0, r + 1 =>
      obtain ⟨x, hx, h⟩ := h
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
    | c :: t, g + 1, 0 =>
      refine h.imp_left fun h ↦ ⟨?_, h.2⟩
      rw [(insertFirst_properties p (Nat.lt_of_succ_lt_succ hg) (ht.2 c List.mem_cons_self)).1]
      exact List.mem_cons_of_mem _ h.1
    | c :: t, g + 1, r + 1 =>
      obtain ⟨x, hx, h⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, List.mem_cons_self, ih (Nat.lt_of_succ_lt_succ hg) (ht.2 _ List.mem_cons_self) h⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- The new label is separated from the first label `f` on level `g`, and from a label that is
separated from `f` on level `m` on level `min g m`. -/
theorem rel_insertFirst_first (p : α) {g : ℕ} {t : CellTree α d} (hg : g < d) (ht : IsFull t)
    (hn : (labels t).Nodup) {f : α} {s : List α} (hf : labels t = f :: s) :
    Rel (insertFirst p g t) p f g ∧
      ∀ b m, Rel t f b m → Rel (insertFirst p g t) p b (min g m) := by
  induction d generalizing g s with
  | zero => omega
  | succ d ih =>
    obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil ht.1
    have hc := ht.2 c List.mem_cons_self
    have hs : p ∈ labels (single d p) := by simp [labels_single]
    cases g with
    | zero =>
      refine ⟨.inl ⟨hs, by rw [hf]; exact List.mem_cons_self⟩, fun b m h ↦ ?_⟩
      rw [Nat.zero_min]
      exact .inl ⟨hs, h.mem.2⟩
    | succ g =>
      have hg := Nat.lt_of_succ_lt_succ hg
      obtain ⟨hcn, -, hct⟩ := List.nodup_append.mp hn
      obtain ⟨f', s', hs'⟩ := List.exists_cons_of_ne_nil hc.labels_ne_nil
      obtain rfl : f' = f := by
        rw [labels_cons, hs'] at hf
        exact (List.cons_eq_cons.mp hf).1
      have hfc : f' ∈ labels c := by rw [hs']; exact List.mem_cons_self
      obtain ⟨h₁, h₂⟩ := ih hg hc hcn hs'
      refine ⟨⟨_, List.mem_cons_self, h₁⟩, fun b m h ↦ ?_⟩
      cases m with
      | zero =>
        refine .inl ⟨by simp [(insertFirst_properties p hg hc).1], ?_⟩
        exact h.elim (·.2) (·.mem.2)
      | succ m =>
        rw [Nat.succ_min_succ]
        obtain ⟨x, hx, h⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, List.mem_cons_self, h₂ b m h⟩
        · exact absurd rfl (hct f' hfc f' (mem_labels_word.mpr ⟨x, hx, h.mem.1⟩))

/-- In the tree of the type `l` the labels of `i` and `j` are separated on the level
`r = min l k`, where `k` runs through the gaps between `i` and `j`, and the label of the smaller
one comes first. -/
theorem rel_treeOf {l : Fin N → Fin d} {p : Fin (N + 1) → α} (hp : Function.Injective p)
    {i j : Fin (N + 1)} {r : ℕ} (h : GapLevel l i j r) : Rel (treeOf l p) (p i) (p j) r := by
  induction N generalizing r with
  | zero => exact absurd h.1 (by omega)
  | succ N ih =>
    obtain ⟨hij, ⟨k, h₁, h₂, h₃⟩, h₄⟩ := h
    have hp' : Function.Injective (Fin.tail p) := hp.comp (Fin.succ_injective _)
    have hfull := isFull_treeOf (Fin.tail l) (Fin.tail p)
    have hlab := labels_treeOf (Fin.tail l) (Fin.tail p)
    cases j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero i)
    | succ j =>
      cases i using Fin.cases with
      | succ i =>
        refine rel_insertFirst _ (l 0).2 hfull (ih hp' ⟨Fin.succ_lt_succ_iff.mp hij, ?_, ?_⟩)
        · cases k using Fin.cases with
          | zero => simp at h₁
          | succ k => exact ⟨k, by simpa using h₁, by simpa using h₂, h₃⟩
        · exact fun k h₁ h₂ ↦ h₄ k.succ (by simpa using h₁) (by simpa using h₂)
      | zero =>
        obtain ⟨h₅, h₆⟩ := rel_insertFirst_first (p 0) (l 0).2 hfull
          (by rw [hlab]; exact List.nodup_ofFn.mpr hp') (hlab.trans List.ofFn_succ)
        have h₀ : r ≤ (l 0).1 := h₄ 0 le_rfl (by simp)
        by_cases hj : j = 0
        · subst hj
          obtain rfl : k = 0 := Fin.ext (by simpa using h₂)
          rw [← h₃]
          exact h₅
        · obtain ⟨m, hm⟩ := exists_gapLevel (Fin.tail l) (Fin.pos_of_ne_zero hj)
          have h₇ := h₆ _ _ (ih hp' hm)
          have h₈ : min (l 0).1 m = r := by
            obtain ⟨-, ⟨k', h₁', h₂', h₃'⟩, h₄'⟩ := hm
            have h₉ : r ≤ m := h₃' ▸ h₄ k'.succ (by simp) (by simpa using h₂')
            cases k using Fin.cases with
            | zero => omega
            | succ k =>
              have := h₄' k (by simp) (by simpa using h₂)
              change _ ≤ (l k.succ).1 at this
              omega
          rw [h₈] at h₇
          exact h₇

theorem rel_treeOf_iff {l : Fin N → Fin d} {p : Fin (N + 1) → α} (hp : Function.Injective p)
    {i j : Fin (N + 1)} {r : ℕ} : Rel (treeOf l p) (p i) (p j) r ↔ GapLevel l i j r := by
  refine ⟨fun h ↦ ?_, rel_treeOf hp⟩
  have hn : (labels (treeOf l p)).Nodup := by rw [labels_treeOf]; exact List.nodup_ofFn.mpr hp
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain ⟨m, hm⟩ := exists_gapLevel l hij
    rwa [((rel_treeOf hp hm).unique hn).1 h] at hm
  · exact absurd h (h.unique hn).2
  · obtain ⟨m, hm⟩ := exists_gapLevel l hij
    exact absurd (rel_treeOf hp hm) (h.unique hn).2

end TopComb.ConfigurationCells
