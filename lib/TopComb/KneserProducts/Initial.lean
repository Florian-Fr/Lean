module

public import TopComb.Kneser.AlternationNumber

@[expose] public section

/-!
# Initial labels and alternating subtuples

The first label of a nonempty ordered tuple is preserved by enlargement
if the longest alternating subsequence does not grow.
-/

noncomputable section

namespace TopComb.KneserProducts

open Finset

variable {G X : Type} [Fintype G] [Fintype X] [LinearOrder X]
variable {A B : G → Finset X}

/-- Number of labelled entries in one block. -/
abbrev size (A : G → Finset X) := ∑ g, (A g).card

/-- The entries carrying different labels are disjoint. -/
def Separate (A : G → Finset X) : Prop := ∀ g h, g ≠ h → Disjoint (A g) (A h)

omit [Fintype X] [LinearOrder X] in
lemma size_mono (h : A ≤ B) : size A ≤ size B :=
  sum_le_sum fun g _ => card_le_card (h g)

omit [Fintype X] [LinearOrder X] in
lemma size_strict (h : A ≤ B) (ne : A ≠ B) : size A < size B := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  exact sum_lt_sum (fun g _ => card_le_card (h g))
    ⟨i, mem_univ _, card_lt_card ((h i).ssubset_of_ne hi)⟩

lemma size_bound (h : Separate A) : size A ≤ Fintype.card X := by
  rw [size, ← card_biUnion (show (↑(univ : Finset G) : Set G).PairwiseDisjoint A from
    fun _ _ _ _ ne => h _ _ ne)]
  exact card_le_univ _

/-- Largest alternating subtuple of this partial labelling. -/
def longest (A : G → Finset X) : ℕ := by
  classical
  exact (univ.filter fun B => B ≤ A ∧ IsAlternatingTuple B).sup size

lemma longest_le (q : ℕ) (h : ∀ B ≤ A, IsAlternatingTuple B → size B ≤ q) :
    longest A ≤ q := by
  classical
  unfold longest
  apply Finset.sup_le
  intro B m
  exact h B (mem_filter.mp m).2.1 (mem_filter.mp m).2.2

lemma le_longest (h : B ≤ A) (a : IsAlternatingTuple B) : size B ≤ longest A := by
  classical
  exact le_sup (f := size) (mem_filter.mpr ⟨mem_univ _, h, a⟩)

lemma longest_mono (h : A ≤ B) : longest A ≤ longest B :=
  longest_le _ fun _ sub a => le_longest (sub.trans h) a

lemma longest_le_size (A : G → Finset X) : longest A ≤ size A :=
  longest_le _ fun _ sub _ => size_mono sub

lemma longest_witness (A : G → Finset X) :
    ∃ B ≤ A, IsAlternatingTuple B ∧ size B = longest A := by
  classical
  obtain ⟨B, h, e⟩ := exists_mem_eq_sup (univ.filter fun B => B ≤ A ∧ IsAlternatingTuple B)
    ⟨fun _ => ∅, mem_filter.mpr ⟨mem_univ _, fun _ => empty_subset _, by
      simp [IsAlternatingTuple]⟩⟩ size
  exact ⟨B, (mem_filter.mp h).2.1, (mem_filter.mp h).2.2, e.symm⟩

/-- A label of a least entry of the partial labelling. -/
def Begins (A : G → Finset X) (g : G) : Prop :=
  ∃ x ∈ A g, ∀ h, ∀ y ∈ A h, x ≤ y

omit [Fintype X] in
lemma begins_exists (ha : 0 < size A) : ∃ g, Begins A g := by
  have pos : (univ.biUnion A).Nonempty := by
    by_contra! he
    have hem (g : G) : A g = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have : x ∈ univ.biUnion A := mem_biUnion.mpr ⟨g, mem_univ _, hx⟩
      simp [he] at this
    simp [size, hem] at ha
  obtain ⟨g, _, m⟩ := mem_biUnion.mp (min'_mem _ pos)
  exact ⟨g, _, m, fun h y hy => min'_le _ _ (mem_biUnion.mpr ⟨h, mem_univ _, hy⟩)⟩

omit [Fintype G] [Fintype X] in
lemma Begins.unique {g h : G} (a : Begins A g) (b : Begins A h) (hA : Separate A) : g = h := by
  obtain ⟨x, mx, hx⟩ := a
  obtain ⟨y, my, hy⟩ := b
  have eq := le_antisymm (hx _ _ my) (hy _ _ mx)
  subst y
  exact by_contra fun ne => disjoint_left.mp (hA g h ne) mx my

lemma longest_pos (h : 0 < size A) : 0 < longest A := by
  classical
  obtain ⟨g, x, hx, _⟩ := begins_exists h
  let B : G → Finset X := fun i => if i = g then {x} else ∅
  have sub : B ≤ A := by
    intro i
    by_cases hi : i = g <;> simp [B, hi, hx]
  have alt : IsAlternatingTuple B := by
    constructor
    · intro i j e
      by_cases hi : i = g <;> by_cases hj : j = g <;> simp_all [B]
    · intro i
      by_cases hi : i = g <;> simp [B, hi]
  apply lt_of_lt_of_le _ (le_longest sub alt)
  simp [size, B, apply_ite Finset.card]

/-- Prepending a different label to an alternating tuple lengthens it. -/
lemma prepend {T : G → Finset X} {g h : G} {x : X} (a : IsAlternatingTuple T)
    (hx : ∀ i, ∀ y ∈ T i, x < y) (hb : Begins T h) (ne : g ≠ h)
    (s : T ≤ B) (m : x ∈ B g) : size T < longest B := by
  classical
  obtain ⟨y, my, hy⟩ := hb
  let V := fun i => if i = g then insert x (T i) else T i
  have sub : T ≤ V := by intro i; unfold V; split <;> simp
  have sup : V ≤ B := by
    intro i
    by_cases e : i = g
    · subst i
      exact (show V g = insert x (T g) by simp [V]) ▸ insert_subset m (s g)
    · simpa [V, e] using s i
  have old (i : G) {z : X} (mz : z ∈ V i) : z ∈ T i ∨ i = g ∧ z = x := by
    by_cases e : i = g
    · simp only [V, e, ↓reduceIte, mem_insert] at mz
      subst i
      exact mz.elim (fun eq => Or.inr ⟨rfl, eq⟩) Or.inl
    · exact Or.inl (by simpa [V, e] using mz)
  have alt : IsAlternatingTuple V := by
    constructor
    · intro i j e
      apply disjoint_left.mpr
      intro z mi mj
      rcases old i mi with ai | ⟨ig, zi⟩ <;> rcases old j mj with aj | ⟨jg, zj⟩
      · exact disjoint_left.mp (a.1 i j e) ai aj
      · exact (hx _ _ ai).ne zj.symm
      · exact (hx _ _ aj).ne zi.symm
      · exact e (ig.trans jg.symm)
    · intro i u mu v mv lt
      rcases old i mv with tv | ⟨_, rfl⟩
      · rcases old i mu with mu | ⟨rfl, rfl⟩
        · obtain ⟨j, ej, z, mz, l, r⟩ := a.2 i u mu v tv lt
          exact ⟨j, ej, z, sub j mz, l, r⟩
        · have neq : y ≠ v := fun e => disjoint_left.mp (a.1 _ _ ne) tv (e ▸ my)
          exact ⟨h, ne.symm, y, sub h my, hx _ _ my, (hy _ _ tv).lt_of_ne neq⟩
      · rcases old i mu with mu | ⟨_, rfl⟩
        · exact ((hx _ _ mu).not_ge lt.le).elim
        · exact lt.false.elim
  have neTV : T ≠ V := by
    intro e
    have mx : x ∈ T g := by rw [e]; simp [V]
    exact (hx _ _ mx).false
  exact (size_strict sub neTV).trans_le (le_longest sup alt)

lemma Begins.stable {g h : G} (ag : Begins A g) (bh : Begins B h)
    (sub : A ≤ B) (ne : Separate B) (eq : longest A = longest B) : g = h := by
  obtain ⟨T, st, alt, et⟩ := longest_witness A
  have p : 0 < size A := by
    obtain ⟨x, m, _⟩ := ag
    exact (card_pos.mpr (show (A g).Nonempty from ⟨x, m⟩)).trans_le
      (single_le_sum (f := fun j => (A j).card) (fun _ _ => Nat.zero_le _) (mem_univ g))
  obtain ⟨l, hl⟩ := begins_exists (A := T) ((longest_pos p).trans_eq et.symm)
  have unique {Y : G → Finset X} {j : G} (b : Begins Y j) (sy : T ≤ Y) (n : Separate Y)
      (e : size T = longest Y) : j = l := by
    by_contra diff
    obtain ⟨x, m, hmin⟩ := b
    have low : ∀ i, ∀ y ∈ T i, x < y := by
      intro i y my
      refine (hmin i y (sy i my)).lt_of_ne ?_
      intro xy
      have eqi : j = i := by
        by_contra ji
        exact disjoint_left.mp (n j i ji) m (xy.symm ▸ sy i my)
      apply diff
      rw [eqi]
      exact Begins.unique ⟨y, my, fun k z mz => xy ▸ hmin k z (sy k mz)⟩ hl alt.1
    exact (prepend alt low hl diff sy m).ne e
  exact (unique ag st (fun i j h => (ne i j h).mono (sub i) (sub j)) et).trans
    (unique bh (st.trans sub) ne (et.trans eq)).symm

end TopComb.KneserProducts
