module

public import TopComb.MergeTrees.Tree

import Mathlib.Tactic.Linarith

/-!
# Removing and attaching a leaf

The tree operations behind the induction of L. Kanari, A. Garin, K. Hess, *From trees to barcodes
and back again*, arXiv:2010.11620 ([KGH]), Lemmas 3.2 and 3.3, which is also the sketch after
Proposition 2.20 of J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari, B. Mallery, *From trees to
barcodes and back again II*, arXiv:2107.11212. The bar with the largest birth `b` and death `d`
of a canonical tree is the branch of the leaf `b`, whose parent has height `d`.

* `HTree.ins b d e`: attaches a leaf of height `b` at height `d` to the branch of the leaf `e`;
  it adds the bar `[b, d)` (`finiteBars_ins`) and keeps the tree canonical and increasing.
* `HTree.erase b` removes the leaf `b` and its parent, and `HTree.elder b` is the birth of the bar
  to whose branch the leaf `b` is attached.
* `erase_ins`, `elder_ins`: attaching and removing again gives back the tree and the bar `e`,
  provided the bar of `e` is alive at `d`; `ins_erase`, `elder_spec`: removing and attaching again
  gives back the tree, and the elder bar contains the bar `[b, d)`.

The counting consequences are in `TopComb.MergeTrees.RealizationNumber`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.MergeTrees

namespace HTree

open scoped Classical in
/-- Removes the leaf of height `b`, where it is the right child of its parent, together with its
parent. -/
def erase (b : ℝ) : HTree → HTree
  | leaf x => leaf x
  | node h l r => if r = leaf b then l else node h (erase b l) (erase b r)

open scoped Classical in
/-- The birth of the bar to whose branch the leaf of height `b` is attached: the smallest leaf of
its sibling. -/
def elder (b : ℝ) : HTree → ℝ
  | leaf x => x
  | node _ l r => if r = leaf b then l.minLeaf else if b ∈ l.leaves then elder b l else elder b r

open scoped Classical in
/-- Attaches a leaf of height `b` at height `d` to the branch of the leaf `e`: on the way from the
root to the leaf `e`, at the first vertex below height `d`. -/
def ins (b d e : ℝ) : HTree → HTree
  | leaf x => if x < d then node d (leaf x) (leaf b) else leaf x
  | node h l r => if h < d then node d (node h l r) (leaf b)
      else if e ∈ l.leaves then node h (ins b d e l) r else node h l (ins b d e r)

variable {b d e : ℝ}

lemma erase_of_notMem : ∀ {t : HTree}, b ∉ t.leaves → t.erase b = t
  | leaf _, _ => rfl
  | node h l r, hb => by
    simp only [leaves, Multiset.mem_add, not_or] at hb
    have hr : r ≠ leaf b := by rintro rfl; exact hb.2 (by simp [leaves])
    simp only [erase, hr, ↓reduceIte, erase_of_notMem hb.1, erase_of_notMem hb.2]

lemma ins_of_height_lt {t : HTree} (ht : t.height < d) : t.ins b d e = node d t (leaf b) := by
  cases t <;> simp_all [ins, height]

lemma ins_node_of_not_lt {h : ℝ} {l r : HTree} (hd : ¬ h < d) :
    (node h l r).ins b d e = if e ∈ l.leaves then node h (l.ins b d e) r
      else node h l (r.ins b d e) := by
  simp only [ins, hd, ↓reduceIte]

/-! ### Attaching a leaf -/

section Ins

/-- The induction scheme for `ins` when all leaves are below `b < d`. -/
lemma ins_induction (hbd : b < d) (P : HTree → Prop)
    (attach : ∀ t : HTree, (∀ x ∈ t.leaves, x < b) → t.height < d → P t)
    (left : ∀ h l r, (∀ x ∈ (node h l r).leaves, x < b) → ¬ h < d → e ∈ l.leaves → P l →
      P (node h l r))
    (right : ∀ h l r, (∀ x ∈ (node h l r).leaves, x < b) → ¬ h < d → e ∉ l.leaves → P r →
      P (node h l r)) :
    ∀ t : HTree, (∀ x ∈ t.leaves, x < b) → P t
  | leaf x, hx => attach _ hx ((hx x (by simp [leaves])).trans hbd)
  | node h l r, hx => by
    have hx' := hx
    simp only [leaves, Multiset.mem_add] at hx'
    by_cases hh : h < d
    · exact attach _ hx hh
    · by_cases he : e ∈ l.leaves
      · exact left h l r hx hh he (ins_induction hbd P attach left right l fun x hx'' => hx' x
          (Or.inl hx''))
      · exact right h l r hx hh he (ins_induction hbd P attach left right r fun x hx'' => hx' x
          (Or.inr hx''))

lemma minLeaf_lt {t : HTree} (hb : ∀ x ∈ t.leaves, x < b) : t.minLeaf < b :=
  hb _ t.minLeaf_mem_leaves

lemma forall_lt_left {h : ℝ} {l r : HTree} (hb : ∀ x ∈ (node h l r).leaves, x < b) :
    ∀ x ∈ l.leaves, x < b := fun x hx => hb x (Multiset.mem_add.2 (Or.inl hx))

lemma forall_lt_right {h : ℝ} {l r : HTree} (hb : ∀ x ∈ (node h l r).leaves, x < b) :
    ∀ x ∈ r.leaves, x < b := fun x hx => hb x (Multiset.mem_add.2 (Or.inr hx))

lemma leaves_ins (hbd : b < d) (t : HTree) (hb : ∀ x ∈ t.leaves, x < b) :
    (t.ins b d e).leaves = b ::ₘ t.leaves := by
  refine ins_induction (e := e) (P := fun t => (t.ins b d e).leaves = b ::ₘ t.leaves) hbd
    ?_ ?_ ?_ t hb
  · intro t _ ht; rw [ins_of_height_lt ht, leaves, leaves, add_comm, Multiset.singleton_add]
  · intro h l r _ hh he ih; rw [ins_node_of_not_lt hh]; simp [he, leaves, ih]
  · intro h l r _ hh he ih; rw [ins_node_of_not_lt hh]; simp [he, leaves, ih]

lemma minLeaf_ins (hbd : b < d) (t : HTree) (hb : ∀ x ∈ t.leaves, x < b) :
    (t.ins b d e).minLeaf = t.minLeaf := by
  refine ins_induction (e := e) (P := fun t => (t.ins b d e).minLeaf = t.minLeaf) hbd ?_ ?_ ?_ t hb
  · intro t hb ht
    rw [ins_of_height_lt ht, minLeaf, minLeaf, min_eq_left (minLeaf_lt hb).le]
  · intro h l r _ hh he ih; rw [ins_node_of_not_lt hh]; simp [he, minLeaf, ih]
  · intro h l r _ hh he ih; rw [ins_node_of_not_lt hh]; simp [he, minLeaf, ih]

/-- Attaching the leaf `b` at height `d` adds the bar `[b, d)`. -/
lemma finiteBars_ins (hbd : b < d) (t : HTree) (hb : ∀ x ∈ t.leaves, x < b) :
    (t.ins b d e).finiteBars = (b, d) ::ₘ t.finiteBars := by
  refine ins_induction (e := e)
    (P := fun t => (t.ins b d e).finiteBars = (b, d) ::ₘ t.finiteBars) hbd
    ?_ ?_ ?_ t hb
  · intro t hb ht
    rw [ins_of_height_lt ht, finiteBars, minLeaf, max_eq_right (minLeaf_lt hb).le]
    simp [finiteBars]
  · intro h l r hb hh he ih
    rw [ins_node_of_not_lt hh]
    simp only [he, ↓reduceIte, finiteBars, ih, minLeaf_ins hbd l (forall_lt_left hb),
      Multiset.cons_add]
    exact Multiset.cons_swap _ _ _
  · intro h l r hb hh he ih
    rw [ins_node_of_not_lt hh]
    simp only [he, ↓reduceIte, finiteBars, ih, minLeaf_ins hbd r (forall_lt_right hb),
      Multiset.add_cons]
    exact Multiset.cons_swap _ _ _

lemma height_ins (hbd : b < d) (t : HTree) (hb : ∀ x ∈ t.leaves, x < b) :
    (t.ins b d e).height = if t.height < d then d else t.height := by
  refine ins_induction (e := e) (P := fun t => (t.ins b d e).height = if t.height < d then d
    else t.height) hbd ?_ ?_ ?_ t hb
  · intro t _ ht; rw [ins_of_height_lt ht]; simp only [ht, ↓reduceIte]; rfl
  · intro h l r _ hh he _; rw [ins_node_of_not_lt hh]; simp [he, height, hh]
  · intro h l r _ hh he _; rw [ins_node_of_not_lt hh]; simp [he, height, hh]

lemma canonical_ins (hbd : b < d) (t : HTree) (hb : ∀ x ∈ t.leaves, x < b) (ht : t.Canonical) :
    (t.ins b d e).Canonical := by
  refine ins_induction (e := e) (P := fun t => t.Canonical → (t.ins b d e).Canonical) hbd
    ?_ ?_ ?_ t hb ht
  · intro t hb ht hc; rw [ins_of_height_lt ht]; exact ⟨minLeaf_lt hb, hc, trivial⟩
  · intro h l r hb hh he ih hc; rw [ins_node_of_not_lt hh]; simp only [he, ↓reduceIte]
    exact ⟨by rw [minLeaf_ins hbd l (forall_lt_left hb)]; exact hc.1, ih hc.2.1, hc.2.2⟩
  · intro h l r hb hh he ih hc; rw [ins_node_of_not_lt hh]; simp only [he, ↓reduceIte]
    exact ⟨by rw [minLeaf_ins hbd r (forall_lt_right hb)]; exact hc.1, hc.2.1, ih hc.2.2⟩

lemma increasing_ins (hbd : b < d) (t : HTree) (hb : ∀ x ∈ t.leaves, x < b)
    (ht : t.Increasing) : (t.ins b d e).Increasing := by
  refine ins_induction (e := e) (P := fun t => t.Increasing → (t.ins b d e).Increasing) hbd
    ?_ ?_ ?_ t
    hb ht
  · intro t _ ht hi; rw [ins_of_height_lt ht]; exact ⟨ht.le, hbd.le, hi, trivial⟩
  · intro h l r hb hh he ih hi; rw [ins_node_of_not_lt hh]; simp only [he, ↓reduceIte]
    refine ⟨?_, hi.2.1, ih hi.2.2.1, hi.2.2.2⟩
    rw [height_ins hbd l (forall_lt_left hb)]; split_ifs
    · exact le_of_not_gt hh
    · exact hi.1
  · intro h l r hb hh he ih hi; rw [ins_node_of_not_lt hh]; simp only [he, ↓reduceIte]
    refine ⟨hi.1, ?_, hi.2.2.1, ih hi.2.2.2⟩
    rw [height_ins hbd r (forall_lt_right hb)]; split_ifs
    · exact le_of_not_gt hh
    · exact hi.2.1

lemma ins_ne_leaf (hbd : b < d) (t : HTree) (hb : ∀ x ∈ t.leaves, x < b) :
    t.ins b d e ≠ leaf b := fun h => by
  have := congrArg (Multiset.card ∘ leaves) h
  simp only [Function.comp_apply, leaves_ins hbd t hb, Multiset.card_cons, leaves,
    Multiset.card_singleton, add_eq_right, Multiset.card_eq_zero] at this
  exact t.leaves_ne_zero this

lemma erase_ins (hbd : b < d) (t : HTree) (hb : ∀ x ∈ t.leaves, x < b) :
    (t.ins b d e).erase b = t := by
  refine ins_induction (e := e) (P := fun t => (t.ins b d e).erase b = t) hbd ?_ ?_ ?_ t hb
  · intro t _ ht; rw [ins_of_height_lt ht]; simp [erase]
  · intro h l r hb hh he ih
    have hr : r ≠ leaf b := by
      rintro rfl; exact lt_irrefl b (forall_lt_right hb b (by simp [leaves]))
    have hbr : b ∉ r.leaves := fun h' => lt_irrefl b (forall_lt_right hb b h')
    rw [ins_node_of_not_lt hh]; simp [he, erase, hr, ih, erase_of_notMem hbr]
  · intro h l r hb hh he ih
    have hbl : b ∉ l.leaves := fun h' => lt_irrefl b (forall_lt_left hb b h')
    rw [ins_node_of_not_lt hh]
    simp [he, erase, ins_ne_leaf hbd r (forall_lt_right hb), ih, erase_of_notMem hbl]

/-- A leaf that is not the smallest one is the birth of a finite bar that dies at or below the
top vertex. -/
lemma exists_finiteBar_of_ne_minLeaf {t : HTree} (ht : t.Increasing) {x : ℝ} (hx : x ∈ t.leaves)
    (hne : x ≠ t.minLeaf) : ∃ y, (x, y) ∈ t.finiteBars ∧ y ≤ t.height := by
  rw [t.leaves_eq, Multiset.mem_cons] at hx
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 (hx.resolve_left hne)
  exact ⟨p.2, hp, t.le_height_of_mem_nodes ht _ (t.snd_mem_nodes_of_mem_finiteBars hp)⟩

lemma finiteBars_le_left {h : ℝ} {l r : HTree} : l.finiteBars ≤ (node h l r).finiteBars :=
  (Multiset.le_add_right _ _).trans (Multiset.le_cons_self _ _)

lemma finiteBars_le_right {h : ℝ} {l r : HTree} : r.finiteBars ≤ (node h l r).finiteBars :=
  (Multiset.le_add_left _ _).trans (Multiset.le_cons_self _ _)

/-- The attached leaf hangs on the branch of `e`, provided the bar of `e` is alive at `d`. -/
lemma elder_ins (hbd : b < d) (t : HTree) (hb : ∀ x ∈ t.leaves, x < b) (ht : t.Increasing)
    (he : e ∈ t.leaves) (halive : ∀ y, (e, y) ∈ t.finiteBars → d < y) :
    (t.ins b d e).elder b = e := by
  refine ins_induction (e := e) (P := fun t => t.Increasing → e ∈ t.leaves →
    (∀ y, (e, y) ∈ t.finiteBars → d < y) → (t.ins b d e).elder b = e) hbd ?_ ?_ ?_ t hb ht he
    halive
  · intro t _ ht hi he halive
    rw [ins_of_height_lt ht]; simp only [elder, ↓reduceIte]
    by_contra hne
    obtain ⟨y, hy, hyt⟩ := exists_finiteBar_of_ne_minLeaf hi he (Ne.symm hne)
    exact lt_irrefl _ ((halive y hy).trans_le hyt |>.trans ht)
  · intro h l r hb hh hel ih hi _ halive
    have hr : r ≠ leaf b := by
      rintro rfl; exact lt_irrefl b (forall_lt_right hb b (by simp [leaves]))
    rw [ins_node_of_not_lt hh]
    simp only [hel, ↓reduceIte, elder, hr, leaves_ins hbd l (forall_lt_left hb),
      Multiset.mem_cons_self]
    exact ih hi.2.2.1 hel fun y hy => halive y (Multiset.mem_of_le finiteBars_le_left hy)
  · intro h l r hb hh hel ih hi he halive
    have hbl : b ∉ l.leaves := fun h' => lt_irrefl b (forall_lt_left hb b h')
    have her : e ∈ r.leaves := by
      simp only [leaves, Multiset.mem_add] at he; exact he.resolve_left hel
    rw [ins_node_of_not_lt hh]
    simp only [hel, ↓reduceIte, elder, ins_ne_leaf hbd r (forall_lt_right hb), hbl]
    exact ih hi.2.2.2 her fun y hy => halive y (Multiset.mem_of_le finiteBars_le_right hy)

end Ins

/-! ### Removing the largest leaf -/

/-- The hypotheses under which the largest leaf `b` of a tree can be removed: the tree is
canonical and increasing, its leaves and its internal nodes have distinct heights, and `b` is an
upper bound of the leaves. -/
def Erasable (b : ℝ) (t : HTree) : Prop :=
  t.Canonical ∧ t.Increasing ∧ t.leaves.Nodup ∧ t.nodes.Nodup ∧ ∀ x ∈ t.leaves, x ≤ b

lemma Erasable.left {h : ℝ} {l r : HTree} (hE : Erasable b (node h l r)) : Erasable b l :=
  ⟨hE.1.2.1, hE.2.1.2.2.1, (Multiset.nodup_add.1 hE.2.2.1).1,
    (Multiset.nodup_add.1 (Multiset.nodup_cons.1 hE.2.2.2.1).2).1,
    fun x hx => hE.2.2.2.2 x (Multiset.mem_add.2 (Or.inl hx))⟩

lemma Erasable.right {h : ℝ} {l r : HTree} (hE : Erasable b (node h l r)) : Erasable b r :=
  ⟨hE.1.2.2, hE.2.1.2.2.2, (Multiset.nodup_add.1 hE.2.2.1).2.1,
    (Multiset.nodup_add.1 (Multiset.nodup_cons.1 hE.2.2.2.1).2).2.1,
    fun x hx => hE.2.2.2.2 x (Multiset.mem_add.2 (Or.inr hx))⟩

lemma Erasable.disjoint {h : ℝ} {l r : HTree} (hE : Erasable b (node h l r)) {x : ℝ}
    (hl : x ∈ l.leaves) (hr : x ∈ r.leaves) : False :=
  Multiset.disjoint_left.1 (Multiset.nodup_add.1 hE.2.2.1).2.2 hl hr

lemma Erasable.lt_of_mem_nodes_left {h : ℝ} {l r : HTree} (hE : Erasable b (node h l r))
    {x : ℝ} (hx : x ∈ l.nodes) : x < h :=
  (l.le_height_of_mem_nodes hE.2.1.2.2.1 x hx |>.trans hE.2.1.1).lt_of_ne fun he =>
    (Multiset.nodup_cons.1 hE.2.2.2.1).1 (Multiset.mem_add.2 (Or.inl (he ▸ hx)))

lemma Erasable.lt_of_mem_nodes_right {h : ℝ} {l r : HTree} (hE : Erasable b (node h l r))
    {x : ℝ} (hx : x ∈ r.nodes) : x < h :=
  (r.le_height_of_mem_nodes hE.2.1.2.2.2 x hx |>.trans hE.2.1.2.1).lt_of_ne fun he =>
    (Multiset.nodup_cons.1 hE.2.2.2.1).1 (Multiset.mem_add.2 (Or.inr (he ▸ hx)))

lemma fst_mem_leaves_of_mem_finiteBars (t : HTree) {p : ℝ × ℝ} (hp : p ∈ t.finiteBars) :
    p.1 ∈ t.leaves := by
  rw [t.leaves_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hp)

lemma minLeaf_lt_of_ne_leaf {t : HTree} (hE : Erasable b t) (hb : b ∈ t.leaves)
    (hne : t ≠ leaf b) : t.minLeaf < b := by
  refine (hE.2.2.2.2 _ t.minLeaf_mem_leaves).lt_of_ne fun he => ?_
  cases t with
  | leaf x => simp_all [leaves]
  | node h l r =>
    have h1 := hE.2.2.2.2 _ (Multiset.mem_add.2 (Or.inl l.minLeaf_mem_leaves))
    have h2 := hE.2.2.2.2 _ (Multiset.mem_add.2 (Or.inr r.minLeaf_mem_leaves))
    simp only [minLeaf] at he
    have : l.minLeaf = r.minLeaf := by
      have := min_le_left l.minLeaf r.minLeaf; have := min_le_right l.minLeaf r.minLeaf
      linarith
    exact hE.disjoint l.minLeaf_mem_leaves (this ▸ r.minLeaf_mem_leaves)

/-- The left child of an erasable node is not the leaf `b`. -/
lemma Erasable.left_ne {h : ℝ} {l r : HTree} (hE : Erasable b (node h l r)) : l ≠ leaf b := by
  rintro rfl
  exact (hE.2.2.2.2 _ (Multiset.mem_add.2 (Or.inr r.minLeaf_mem_leaves))).not_gt hE.1.1

lemma leaves_erase : ∀ {t : HTree}, Erasable b t → b ∈ t.leaves → t ≠ leaf b →
    (t.erase b).leaves = t.leaves.erase b
  | leaf x, _, hb, hne => by simp_all [leaves]
  | node h l r, hE, hb, _ => by
    by_cases hr : r = leaf b
    · subst hr
      simp only [erase, ↓reduceIte, leaves]
      rw [Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self b)]; simp
    · simp only [erase, hr, ↓reduceIte, leaves]
      rcases Multiset.mem_add.1 hb with hbl | hbr
      · have hbr : b ∉ r.leaves := fun h' => hE.disjoint hbl h'
        rw [leaves_erase hE.left hbl hE.left_ne, erase_of_notMem hbr,
          Multiset.erase_add_left_pos _ hbl]
      · have hbl : b ∉ l.leaves := fun h' => hE.disjoint h' hbr
        rw [leaves_erase hE.right hbr hr, erase_of_notMem hbl, Multiset.erase_add_right_pos _ hbr]

lemma minLeaf_erase : ∀ {t : HTree}, Erasable b t → t ≠ leaf b → (t.erase b).minLeaf = t.minLeaf
  | leaf _, _, _ => rfl
  | node h l r, hE, _ => by
    by_cases hr : r = leaf b
    · subst hr; simp only [erase, ↓reduceIte, minLeaf]; exact (min_eq_left hE.1.1.le).symm
    · simp only [erase, hr, ↓reduceIte, minLeaf, minLeaf_erase hE.left hE.left_ne,
        minLeaf_erase hE.right hr]

lemma canonical_erase : ∀ {t : HTree}, Erasable b t → (t.erase b).Canonical
  | leaf _, _ => trivial
  | node h l r, hE => by
    by_cases hr : r = leaf b
    · subst hr; simp only [erase, ↓reduceIte]; exact hE.1.2.1
    · simp only [erase, hr, ↓reduceIte]
      exact ⟨by rw [minLeaf_erase hE.left hE.left_ne, minLeaf_erase hE.right hr]; exact hE.1.1,
        canonical_erase hE.left, canonical_erase hE.right⟩

lemma height_erase_le : ∀ {t : HTree}, t.Increasing → (t.erase b).height ≤ t.height
  | leaf _, _ => le_rfl
  | node h l r, ht => by
    by_cases hr : r = leaf b
    · subst hr; simp only [erase, ↓reduceIte]; exact ht.1
    · simp only [erase, hr, ↓reduceIte, height, le_refl]

lemma increasing_erase : ∀ {t : HTree}, t.Increasing → (t.erase b).Increasing
  | leaf _, _ => trivial
  | node h l r, ht => by
    by_cases hr : r = leaf b
    · subst hr; simp only [erase, ↓reduceIte]; exact ht.2.2.1
    · simp only [erase, hr, ↓reduceIte]
      exact ⟨(height_erase_le ht.2.2.1).trans ht.1, (height_erase_le ht.2.2.2).trans ht.2.1,
        increasing_erase ht.2.2.1, increasing_erase ht.2.2.2⟩

/-- The position of the bar `(b, d)` in an erasable node. -/
lemma Erasable.mem_finiteBars_cases {h : ℝ} {l r : HTree} (hE : Erasable b (node h l r))
    (hbd : (b, d) ∈ (node h l r).finiteBars) :
    (r = leaf b ∧ d = h) ∨ (r ≠ leaf b ∧ b ∈ l.leaves ∧ (b, d) ∈ l.finiteBars) ∨
      (r ≠ leaf b ∧ b ∉ l.leaves ∧ b ∈ r.leaves ∧ (b, d) ∈ r.finiteBars) := by
  simp only [finiteBars, Multiset.mem_cons, Multiset.mem_add, max_eq_right hE.1.1.le,
    Prod.mk.injEq] at hbd
  rcases hbd with ⟨hb, hd⟩ | hl | hr
  · by_cases hr : r = leaf b
    · exact Or.inl ⟨hr, hd⟩
    · have := minLeaf_lt_of_ne_leaf hE.right (hb ▸ r.minLeaf_mem_leaves) hr
      exact absurd hb this.ne'
  · have hbl := l.fst_mem_leaves_of_mem_finiteBars hl
    refine Or.inr (Or.inl ⟨?_, hbl, hl⟩)
    rintro rfl; exact hE.disjoint hbl (by simp [leaves])
  · have hbr := r.fst_mem_leaves_of_mem_finiteBars hr
    refine Or.inr (Or.inr ⟨?_, fun h' => hE.disjoint h' hbr, hbr, hr⟩)
    rintro rfl; simp [finiteBars] at hr

/-- The bar to which the leaf `b` is attached: its birth is a leaf other than `b`, smaller than
`b`, and the bar is alive at the height `d` of the parent of `b`. -/
lemma elder_spec : ∀ {t : HTree}, Erasable b t → (b, d) ∈ t.finiteBars →
    t.elder b ∈ (t.erase b).leaves ∧ t.elder b < b ∧ ∀ y, (t.elder b, y) ∈ t.finiteBars → d < y
  | leaf _, _, hbd => by simp [finiteBars] at hbd
  | node h l r, hE, hbd => by
    rcases hE.mem_finiteBars_cases hbd with ⟨rfl, rfl⟩ | ⟨hr, hbl, hl⟩ | ⟨hr, hbl, hbr, hr'⟩
    · simp only [elder, erase, ↓reduceIte]
      refine ⟨l.minLeaf_mem_leaves, hE.1.1, fun y hy => ?_⟩
      have hmax : max l.minLeaf b = b := max_eq_right hE.1.1.le
      simp only [finiteBars, minLeaf, hmax, Multiset.mem_cons, Prod.mk.injEq, add_zero] at hy
      rcases hy with ⟨h1, _⟩ | hy
      · exact absurd h1 hE.1.1.ne
      · have hnd := hE.left.2.2.1; rw [l.leaves_eq] at hnd
        exact absurd (Multiset.mem_map_of_mem Prod.fst hy) (Multiset.nodup_cons.1 hnd).1
    · obtain ⟨ih1, ih2, ih3⟩ := elder_spec hE.left hl
      have hel : l.elder b ∈ l.leaves := by
        rw [leaves_erase hE.left hbl hE.left_ne] at ih1; exact Multiset.mem_of_mem_erase ih1
      simp only [elder, hr, hbl, ↓reduceIte, erase, leaves, Multiset.mem_add]
      refine ⟨Or.inl ih1, ih2, fun y hy => ?_⟩
      simp only [finiteBars, Multiset.mem_cons, Multiset.mem_add, Prod.mk.injEq] at hy
      rcases hy with ⟨_, rfl⟩ | hy | hy
      · exact hE.lt_of_mem_nodes_left (l.snd_mem_nodes_of_mem_finiteBars hl)
      · exact ih3 y hy
      · exact absurd (r.fst_mem_leaves_of_mem_finiteBars hy) fun h' => hE.disjoint hel h'
    · obtain ⟨ih1, ih2, ih3⟩ := elder_spec hE.right hr'
      have her : r.elder b ∈ r.leaves := by
        rw [leaves_erase hE.right hbr hr] at ih1; exact Multiset.mem_of_mem_erase ih1
      simp only [elder, hr, hbl, ↓reduceIte, erase, leaves, Multiset.mem_add]
      refine ⟨Or.inr ih1, ih2, fun y hy => ?_⟩
      simp only [finiteBars, Multiset.mem_cons, Multiset.mem_add, Prod.mk.injEq] at hy
      rcases hy with ⟨_, rfl⟩ | hy | hy
      · exact hE.lt_of_mem_nodes_right (r.snd_mem_nodes_of_mem_finiteBars hr')
      · exact absurd (l.fst_mem_leaves_of_mem_finiteBars hy) fun h' => hE.disjoint h' her
      · exact ih3 y hy

/-- Attaching the leaf `b` again, at height `d`, to the branch of its elder recovers the tree. -/
lemma ins_erase : ∀ {t : HTree}, Erasable b t → (b, d) ∈ t.finiteBars →
    (t.erase b).ins b d (t.elder b) = t
  | leaf _, _, hbd => by simp [finiteBars] at hbd
  | node h l r, hE, hbd => by
    rcases hE.mem_finiteBars_cases hbd with ⟨rfl, rfl⟩ | ⟨hr, hbl, hl⟩ | ⟨hr, hbl, hbr, hr'⟩
    · simp only [elder, erase, ↓reduceIte]
      refine ins_of_height_lt (lt_of_le_of_ne hE.2.1.1 fun he => ?_)
      have hbh : b ≤ d := (node d l (leaf b)).fst_le_snd_of_mem_finiteBars hE.2.1 (b, d) hbd
      cases l with
      | leaf x =>
        have hx : x < b := (hE.2.2.2.2 x (by simp [leaves])).lt_of_ne fun hxb =>
          hE.disjoint (x := x) (by simp [leaves]) (by simp [leaves, hxb])
        simp only [height] at he; linarith
      | node h' _ _ =>
        simp only [height] at he; subst he
        exact (Multiset.nodup_cons.1 hE.2.2.2.1).1 (by simp [nodes])
    · have hd : ¬ h < d := not_lt.2 (hE.lt_of_mem_nodes_left
        (l.snd_mem_nodes_of_mem_finiteBars hl)).le
      have hbr : b ∉ r.leaves := fun h' => hE.disjoint hbl h'
      simp only [elder, hr, hbl, ↓reduceIte, erase, erase_of_notMem hbr]
      rw [ins_node_of_not_lt hd]
      simp only [(elder_spec hE.left hl).1, ↓reduceIte, ins_erase hE.left hl]
    · have hd : ¬ h < d := not_lt.2 (hE.lt_of_mem_nodes_right
        (r.snd_mem_nodes_of_mem_finiteBars hr')).le
      have hel : r.elder b ∉ l.leaves := fun h' => by
        have := (elder_spec hE.right hr').1
        rw [leaves_erase hE.right hbr hr] at this
        exact hE.disjoint h' (Multiset.mem_of_mem_erase this)
      simp only [elder, hr, hbl, ↓reduceIte, erase, erase_of_notMem hbl]
      rw [ins_node_of_not_lt hd]
      simp only [hel, ↓reduceIte, ins_erase hE.right hr']

end HTree

end TopComb.MergeTrees
