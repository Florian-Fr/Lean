module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith

/-!
# Dissections and triangulations of convex polygons

The vertices of a convex `k`-gon are numbered `0, …, k - 1`. A diagonal is a pair `(a, b)` with
`a + 2 ≤ b < k` other than `(0, k - 1)`, and two diagonals cross if their ends alternate. A dissection
is a set of diagonals no two of which cross.

* `TopComb.Polytopes.dissectionComplex k`: the simplicial complex of the nonempty dissections of the
  `k`-gon.
* `TopComb.Polytopes.card_le_of_noncrossing`: a dissection of an `(m + 2)`-gon has at most `m - 1`
  diagonals; here the edge `(0, m + 1)` is counted too, and the bound is `m`.
* `TopComb.Polytopes.ncard_triangulations`: **the number of the dissections of the `(m + 2)`-gon with
  `m - 1` diagonals, the triangulations, is the Catalan number `C_m`**. The proof is a bijection with
  the binary trees with `m` nodes (`TopComb.Polytopes.chords`).
-/

@[expose] public section

namespace TopComb.Polytopes

/-- Two chords `(a, b)`, `(c, d)` cross, with `a` the first of the four ends. -/
def Crosses (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2

/-- The **diagonals** of the convex `k`-gon with the vertices `0, …, k - 1`. -/
abbrev Diagonal (k : ℕ) : Type := {p : ℕ × ℕ // p.1 + 2 ≤ p.2 ∧ p.2 < k ∧ p ≠ (0, k - 1)}

/-- A set of diagonals is a **dissection** if no two of them cross. -/
def IsDissection {k : ℕ} (N : Finset (Diagonal k)) : Prop := ∀ p ∈ N, ∀ q ∈ N, ¬Crosses p.1 q.1

theorem IsDissection.mono {k : ℕ} {M N : Finset (Diagonal k)} (h : IsDissection N) (hM : M ⊆ N) :
    IsDissection M := fun p hp q hq => h p (hM hp) q (hM hq)

/-- **The dissection complex** of the convex `k`-gon: its vertices are the diagonals, its faces the
nonempty sets of pairwise noncrossing diagonals. -/
def dissectionComplex (k : ℕ) : AbstractSimplicialComplex (Diagonal k) where
  faces := {N | N.Nonempty ∧ IsDissection N}
  isRelLowerSet_faces := fun _ hN => ⟨hN.1, fun _ hM hMne => ⟨hMne, hN.2.mono hM⟩⟩
  singleton_mem p := ⟨Finset.singleton_nonempty p, fun q hq r hr h => by
    rw [Finset.mem_singleton.1 hq, Finset.mem_singleton.1 hr] at h
    exact h.1.false⟩

theorem mem_dissectionComplex {k : ℕ} {N : Finset (Diagonal k)} :
    N ∈ dissectionComplex k ↔ N.Nonempty ∧ IsDissection N := Iff.rfl

/-! ### Chord sets -/

/-- A set of noncrossing chords of the polygon with the vertices `a, …, b`; the edge `(a, b)` is
allowed. -/
structure IsChordSet (a b : ℕ) (N : Finset (ℕ × ℕ)) : Prop where
  le : ∀ p ∈ N, a ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 ≤ b
  noncrossing : ∀ p ∈ N, ∀ q ∈ N, ¬Crosses p q

namespace IsChordSet

variable {a b : ℕ} {N : Finset (ℕ × ℕ)}

theorem filter_left (h : IsChordSet a b N) (r : ℕ) :
    IsChordSet a r (N.filter fun p => p.2 ≤ r) where
  le p hp := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    exact ⟨(h.le p h1).1, (h.le p h1).2.1, h2⟩
  noncrossing p hp q hq := h.noncrossing p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1

theorem filter_right (h : IsChordSet a b N) (r : ℕ) :
    IsChordSet r b (N.filter fun p => r ≤ p.1) where
  le p hp := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    exact ⟨h2, (h.le p h1).2⟩
  noncrossing p hp q hq := h.noncrossing p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1

/-- The apex of the cell at the edge `(a, b)`: no other chord separates it from `a` or `b`. -/
theorem exists_apex (h : IsChordSet a b N) (hab : a + 2 ≤ b) :
    ∃ r, a < r ∧ r < b ∧ ∀ p ∈ N, p ≠ (a, b) → p.2 ≤ r ∨ r ≤ p.1 := by
  let S := (N.filter fun p => p.1 = a ∧ p ≠ (a, b)).image Prod.snd
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨a + 1, by omega, by omega, fun p hp hpab => Or.inr ?_⟩
    have h1 := h.le p hp
    by_contra hcon
    have h2 : p.2 ∈ S :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp, by omega, hpab⟩)
    exact Finset.notMem_empty _ (hS ▸ h2)
  · obtain ⟨q, hq, hqr⟩ := Finset.mem_image.1 (S.max'_mem hS)
    obtain ⟨hqN, hqa, hqab⟩ := Finset.mem_filter.1 hq
    have h1 := h.le q hqN
    have h2 : q.2 ≠ b := fun h2 => hqab (Prod.ext hqa h2)
    refine ⟨q.2, by omega, by omega, fun p hp hpab => ?_⟩
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    have h3 := h.le p hp
    by_cases hpa : p.1 = a
    · have h4 : p.2 ∈ S := Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp, hpa, hpab⟩)
      have h5 := S.le_max' _ h4
      omega
    · exact h.noncrossing q hqN p hp ⟨by omega, hcon.2, hcon.1⟩

private theorem card_split (h : IsChordSet a b N) {r : ℕ} (har : a < r) (hrb : r < b)
    (hr : ∀ p ∈ N, p ≠ (a, b) → p.2 ≤ r ∨ r ≤ p.1) :
    N.erase (a, b) = (N.filter fun p => p.2 ≤ r) ∪ (N.filter fun p => r ≤ p.1) ∧
      (N.erase (a, b)).card =
        (N.filter fun p => p.2 ≤ r).card + (N.filter fun p => r ≤ p.1).card := by
  have h1 : N.erase (a, b) = (N.filter fun p => p.2 ≤ r) ∪ (N.filter fun p => r ≤ p.1) := by
    ext p
    rw [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hp⟩
      exact (hr p hp hne).imp (fun h => ⟨hp, h⟩) fun h => ⟨hp, h⟩
    · rintro (⟨hp, hpr⟩ | ⟨hp, hpr⟩)
      · refine ⟨?_, hp⟩
        rintro rfl
        exact hrb.not_ge hpr
      · refine ⟨?_, hp⟩
        rintro rfl
        exact har.not_ge hpr
  refine ⟨h1, ?_⟩
  rw [h1, Finset.card_union_of_disjoint]
  refine Finset.disjoint_left.2 fun p hp hp' => ?_
  have h2 := h.le p (Finset.mem_filter.1 hp).1
  have h3 := (Finset.mem_filter.1 hp).2
  have h4 := (Finset.mem_filter.1 hp').2
  omega

end IsChordSet

/-- **A set of noncrossing chords** of the polygon with the vertices `a, …, b` has at most `b - a - 1`
elements, the edge `(a, b)` included. -/
theorem card_le_of_noncrossing {a b : ℕ} {N : Finset (ℕ × ℕ)} (h : IsChordSet a b N) :
    N.card ≤ b - a - 1 := by
  induction hn : b - a using Nat.strong_induction_on generalizing a b N with
  | _ n ih =>
    by_cases hab : a + 2 ≤ b
    · obtain ⟨r, har, hrb, hr⟩ := h.exists_apex hab
      have h1 := (h.card_split har hrb hr).2
      have h2 := ih (r - a) (by omega) (h.filter_left r) rfl
      have h3 := ih (b - r) (by omega) (h.filter_right r) rfl
      have h4 := Finset.pred_card_le_card_erase (s := N) (a := (a, b))
      omega
    · rw [Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun p hp => by
        have := h.le p hp
        omega)]
      exact Nat.zero_le _

/-- The largest sets of noncrossing chords contain the edge `(a, b)`, and split at an apex. -/
theorem IsChordSet.exists_split {a b : ℕ} {N : Finset (ℕ × ℕ)} (h : IsChordSet a b N)
    (hab : a + 2 ≤ b) (hc : N.card = b - a - 1) :
    (a, b) ∈ N ∧ ∃ r, a < r ∧ r < b ∧
      N = insert (a, b) ((N.filter fun p => p.2 ≤ r) ∪ (N.filter fun p => r ≤ p.1)) ∧
      (N.filter fun p => p.2 ≤ r).card = r - a - 1 ∧
      (N.filter fun p => r ≤ p.1).card = b - r - 1 := by
  obtain ⟨r, har, hrb, hr⟩ := h.exists_apex hab
  obtain ⟨h0, h1⟩ := h.card_split har hrb hr
  have h2 := card_le_of_noncrossing (h.filter_left r)
  have h3 := card_le_of_noncrossing (h.filter_right r)
  have hmem : (a, b) ∈ N := by
    by_contra hcon
    rw [Finset.erase_eq_of_notMem hcon] at h1
    omega
  rw [Finset.card_erase_of_mem hmem] at h1
  have h4 := Finset.card_pos.2 ⟨_, hmem⟩
  refine ⟨hmem, r, har, hrb, ?_, by omega, by omega⟩
  rw [← h0, Finset.insert_erase hmem]

/-! ### Binary trees -/

open BinaryTree

/-- The chords of the triangulation of the polygon with the vertices `a, …, a + m + 1` given by a
binary tree with `m` nodes: the root is the triangle at the edge `(a, a + m + 1)`. -/
def chords : BinaryTree Unit → ℕ → Finset (ℕ × ℕ)
  | nil, _ => ∅
  | node _ l r, a => insert (a, a + l.numNodes + r.numNodes + 2)
      (chords l a ∪ chords r (a + l.numNodes + 1))

theorem isChordSet_chords (t : BinaryTree Unit) (a : ℕ) :
    IsChordSet a (a + t.numNodes + 1) (chords t a) ∧ (chords t a).card = t.numNodes := by
  induction t generalizing a with
  | nil => exact ⟨⟨by simp [chords], by simp [chords]⟩, rfl⟩
  | node _ l r ihl ihr =>
    obtain ⟨hl, hlc⟩ := ihl a
    obtain ⟨hr, hrc⟩ := ihr (a + l.numNodes + 1)
    have hroot : (a, a + l.numNodes + r.numNodes + 2) ∉
        chords l a ∪ chords r (a + l.numNodes + 1) := by
      intro h
      rcases Finset.mem_union.1 h with h | h
      · have := hl.le _ h
        simp only at this
        omega
      · have := hr.le _ h
        simp only at this
        omega
    have hdisj : Disjoint (chords l a) (chords r (a + l.numNodes + 1)) := by
      refine Finset.disjoint_left.2 fun p hp hp' => ?_
      have h1 := hl.le _ hp
      have h2 := hr.le _ hp'
      omega
    refine ⟨⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩, ?_⟩
    · rw [numNodes]
      rcases Finset.mem_insert.1 hp with rfl | hp
      · simp only
        omega
      · rcases Finset.mem_union.1 hp with hp | hp
        · have := hl.le _ hp
          omega
        · have := hr.le _ hp
          omega
    · unfold Crosses at hpq
      rcases Finset.mem_insert.1 hp with rfl | hp <;> rcases Finset.mem_insert.1 hq with rfl | hq
      · simp only at hpq
        omega
      · rcases Finset.mem_union.1 hq with hq | hq
        · have := hl.le _ hq
          simp only at hpq
          omega
        · have := hr.le _ hq
          simp only at hpq
          omega
      · rcases Finset.mem_union.1 hp with hp | hp
        · have := hl.le _ hp
          simp only at hpq
          omega
        · have := hr.le _ hp
          simp only at hpq
          omega
      · rcases Finset.mem_union.1 hp with hp | hp <;> rcases Finset.mem_union.1 hq with hq | hq
        · exact hl.noncrossing p hp q hq hpq
        · have := hl.le _ hp
          have := hr.le _ hq
          omega
        · have := hr.le _ hp
          have := hl.le _ hq
          omega
        · exact hr.noncrossing p hp q hq hpq
    · rw [chords, Finset.card_insert_of_notMem hroot, Finset.card_union_of_disjoint hdisj, hlc, hrc,
        numNodes]

private theorem filter_chords (l r : BinaryTree Unit) (a : ℕ) :
    (chords (node () l r) a).filter (fun p => p.2 ≤ a + l.numNodes + 1) = chords l a ∧
      (chords (node () l r) a).filter (fun p => a + l.numNodes + 1 ≤ p.1) =
        chords r (a + l.numNodes + 1) := by
  have hl := (isChordSet_chords l a).1
  have hr := (isChordSet_chords r (a + l.numNodes + 1)).1
  constructor
  · ext p
    rw [Finset.mem_filter, chords, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | hp | hp, h⟩
      · simp only at h
        omega
      · exact hp
      · have := hr.le _ hp
        omega
    · exact fun hp => ⟨Or.inr (Or.inl hp), (hl.le _ hp).2.2⟩
  · ext p
    rw [Finset.mem_filter, chords, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | hp | hp, h⟩
      · simp only at h
        omega
      · have := hl.le _ hp
        omega
      · exact hp
    · exact fun hp => ⟨Or.inr (Or.inr hp), (hr.le _ hp).1⟩

private theorem numNodes_le_of_chords_eq {l r l' r' : BinaryTree Unit} {a : ℕ}
    (h : chords (node () l r) a = chords (node () l' r') a) : l'.numNodes ≤ l.numNodes := by
  have hc : (node () l r).numNodes = (node () l' r').numNodes := by
    rw [← (isChordSet_chords _ a).2, h, (isChordSet_chords _ a).2]
  rw [numNodes, numNodes] at hc
  by_contra hlt
  obtain ⟨l₁, l₂, rfl⟩ : ∃ l₁ l₂, l' = node () l₁ l₂ := by
    cases l' with
    | nil => exact absurd (Nat.zero_le _) hlt
    | node _ l₁ l₂ => exact ⟨l₁, l₂, rfl⟩
  have h1 : (a, a + l₁.numNodes + l₂.numNodes + 2) ∈ chords (node () l r) a := by
    rw [h, chords, chords]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  rw [numNodes] at hlt hc
  rw [chords, Finset.mem_insert, Finset.mem_union] at h1
  rcases h1 with h1 | h1 | h1
  · have := congrArg Prod.snd h1
    simp only at this
    omega
  · have := (isChordSet_chords l a).1.le _ h1
    simp only at this
    omega
  · have := (isChordSet_chords r _).1.le _ h1
    simp only at this
    omega

theorem chords_injective (a : ℕ) : Function.Injective fun t => chords t a := by
  intro t t' h
  induction t generalizing t' a with
  | nil =>
    have h1 := (isChordSet_chords t' a).2
    rw [← show chords nil a = chords t' a from h] at h1
    cases t' with
    | nil => rfl
    | node _ l r => exact absurd h1 (by simp [chords, numNodes])
  | node _ l r ihl ihr =>
    cases t' with
    | nil =>
      have h1 := (isChordSet_chords (node () l r) a).2
      rw [show chords (node () l r) a = chords nil a from h] at h1
      exact absurd h1 (by simp [chords, numNodes])
    | node _ l' r' =>
      have h' : chords (node () l r) a = chords (node () l' r') a := h
      have hn : l.numNodes = l'.numNodes :=
        le_antisymm (numNodes_le_of_chords_eq h'.symm) (numNodes_le_of_chords_eq h')
      have h1 := filter_chords l r a
      have h2 := filter_chords l' r' a
      rw [h', hn] at h1
      rw [ihl a (h1.1.symm.trans h2.1), ihr (a + l'.numNodes + 1) (h1.2.symm.trans h2.2)]

/-- Every largest set of noncrossing chords is given by a binary tree. -/
theorem exists_chords_eq {a b : ℕ} {N : Finset (ℕ × ℕ)} (h : IsChordSet a b N) (hab : a < b)
    (hc : N.card = b - a - 1) : ∃ t : BinaryTree Unit, t.numNodes = b - a - 1 ∧ chords t a = N := by
  induction hn : b - a using Nat.strong_induction_on generalizing a b N with
  | _ n ih =>
    by_cases hab2 : a + 2 ≤ b
    · obtain ⟨-, r, har, hrb, hN, hl, hr⟩ := h.exists_split hab2 hc
      obtain ⟨tl, hl1, hl2⟩ := ih (r - a) (by omega) (h.filter_left r) har hl rfl
      obtain ⟨tr, hr1, hr2⟩ := ih (b - r) (by omega) (h.filter_right r) hrb hr rfl
      refine ⟨node () tl tr, by rw [numNodes]; omega, ?_⟩
      rw [chords, hl2, show a + tl.numNodes + 1 = r by omega, hr2,
        show a + tl.numNodes + tr.numNodes + 2 = b by omega]
      exact hN.symm
    · refine ⟨nil, by rw [numNodes]; omega, ?_⟩
      rw [chords]
      exact (Finset.card_eq_zero.1 (by omega)).symm

/-- **The number of triangulations of a convex `(m + 2)`-gon**, the dissections with `m - 1`
diagonals, is the Catalan number `C_m`. -/
theorem ncard_triangulations {m : ℕ} (hm : 1 ≤ m) :
    {N : Finset (Diagonal (m + 2)) | IsDissection N ∧ N.card = m - 1}.ncard = catalan m := by
  classical
  let φ : Finset (Diagonal (m + 2)) → Finset (ℕ × ℕ) := fun N =>
    insert (0, m + 1) (N.map (Function.Embedding.subtype _))
  have hroot : ∀ N : Finset (Diagonal (m + 2)), (0, m + 1) ∉ N.map (Function.Embedding.subtype _) := by
    intro N h
    obtain ⟨p, -, hp⟩ := Finset.mem_map.1 h
    exact p.2.2.2 hp
  have hφ : Function.Injective φ := fun M N h => by
    have h1 := congrArg (fun S => Finset.erase S (0, m + 1)) h
    simp only [φ] at h1
    rw [Finset.erase_insert (hroot M), Finset.erase_insert (hroot N)] at h1
    exact Finset.map_injective _ h1
  have himage : φ '' {N | IsDissection N ∧ N.card = m - 1} =
      ((treesOfNumNodesEq m).image fun t => chords t 0 : Finset (Finset (ℕ × ℕ))) := by
    ext S
    rw [Finset.coe_image, Set.mem_image, Set.mem_image]
    constructor
    · rintro ⟨N, ⟨hN, hc⟩, rfl⟩
      have hch : IsChordSet 0 (m + 1) (φ N) := by
        constructor
        · intro p hp
          rcases Finset.mem_insert.1 hp with rfl | hp
          · simp only
            omega
          · obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hp
            have := q.2.2.1
            exact ⟨Nat.zero_le _, q.2.1, by simp only [Function.Embedding.subtype_apply]; omega⟩
        · intro p hp q hq hpq
          unfold Crosses at hpq
          rcases Finset.mem_insert.1 hp with rfl | hp <;> rcases Finset.mem_insert.1 hq with rfl | hq
          · simp only at hpq
            omega
          · obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hq
            have := q.2.2.1
            simp only [Function.Embedding.subtype_apply] at hpq
            omega
          · simp only at hpq
            omega
          · obtain ⟨p, hp', rfl⟩ := Finset.mem_map.1 hp
            obtain ⟨q, hq', rfl⟩ := Finset.mem_map.1 hq
            exact hN p hp' q hq' hpq
      have hcard : (φ N).card = m + 1 - 0 - 1 := by
        rw [Finset.card_insert_of_notMem (hroot N), Finset.card_map, hc]
        omega
      obtain ⟨t, ht, htN⟩ := exists_chords_eq hch (by omega) hcard
      exact ⟨t, Finset.mem_coe.2 (mem_treesOfNumNodesEq.2 (by omega)), htN⟩
    · rintro ⟨t, ht, rfl⟩
      have ht' : t.numNodes = m := mem_treesOfNumNodesEq.1 (Finset.mem_coe.1 ht)
      obtain ⟨h1, h2⟩ := isChordSet_chords t 0
      rw [ht', zero_add] at h1
      rw [ht'] at h2
      have hmem := (h1.exists_split (by omega) (by omega)).1
      let N : Finset (Diagonal (m + 2)) := ((chords t 0).erase (0, m + 1)).subtype _
      have hN : N.map (Function.Embedding.subtype _) = (chords t 0).erase (0, m + 1) := by
        rw [Finset.subtype_map, Finset.filter_true_of_mem]
        intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_erase.1 hp
        have := h1.le p hp2
        exact ⟨this.2.1, by omega, hp1⟩
      refine ⟨N, ⟨fun p hp q hq => ?_, ?_⟩, ?_⟩
      · exact h1.noncrossing _ (Finset.mem_of_mem_erase (Finset.mem_subtype.1 hp)) _
          (Finset.mem_of_mem_erase (Finset.mem_subtype.1 hq))
      · rw [← Finset.card_map (Function.Embedding.subtype _), hN, Finset.card_erase_of_mem hmem, h2]
      · simp only [φ]
        rw [hN, Finset.insert_erase hmem]
  rw [← Set.ncard_image_of_injective _ hφ, himage, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (chords_injective 0), treesOfNumNodesEq_card_eq_catalan]

end TopComb.Polytopes
