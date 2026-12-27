module

public import TopComb.Kneser.IntersectingTriples
public import TopComb.Kneser.ThreeStableTriplesSearch

/-!
# Intersecting families of `3`-stable triples without a common point

For `n ≥ 15` an intersecting family of `3`-stable `3`-subsets of the cycle `[n]` whose members have
no common point has at most `3 n - 28` members (`StableKneser.card_le_of_intersecting_triples`).
This is the bound of Theorem 1.10 of arXiv:2607.12912 for `s = 3`, an analog of the theorem of
Hilton and Milner.

* `StableKneser.card_pair_le`: two points with arcs of length `d` and `n - d` between them lie
  together in at most `(d - 5) + (n - d - 5)` stable triples, with subtraction in `ℕ`; the number is
  zero if one of the arcs has length less than three. (Lemma 2.1 of arXiv:2607.12912.)

In particular two points lie in at most `n - 8` stable triples, and
`StableKneser.card_le_or_exists_of_intersecting` leaves two families besides those with at most
`2 (n - 8) + 3 ≤ 3 n - 28` members. In the first all members contain two of three points. In the
second all members but one, `Y`, contain a point `x` and a point of `Y`. In both cases the members
are counted by the three pairs. If the points of one pair are too close, two pairs remain. Otherwise
the triples that belong to two pairs are counted once, and the bound follows since not all three
pairs can be close to each other.
-/

@[expose] public section

open Finset

namespace TopComb.StableKneser

variable {n : ℕ}

/-- The `3`-stable triples that contain `u` and `v`. -/
def pairTriples (u v : Fin n) : Finset (Finset (Fin n)) :=
  (stableSets 3 n 3).filter fun A => u ∈ A ∧ v ∈ A

theorem mem_pairTriples {u v : Fin n} {A : Finset (Fin n)} :
    A ∈ pairTriples u v ↔ A ∈ stableSets 3 n 3 ∧ u ∈ A ∧ v ∈ A := mem_filter

theorem pairTriples_comm (u v : Fin n) : pairTriples u v = pairTriples v u := by
  ext A
  simp only [mem_pairTriples, and_comm (a := u ∈ A)]

/-- Two points of the cycle have distance at least three. -/
def Far (u v : Fin n) : Prop :=
  u.val + 3 ≤ v.val ∧ v.val + 3 ≤ n + u.val ∨ v.val + 3 ≤ u.val ∧ u.val + 3 ≤ n + v.val

/-- Points of a stable set have distance at least three. -/
theorem far_of_mem_stableSets {k : ℕ} {A : Finset (Fin n)} (hA : A ∈ stableSets 3 n k) {u v : Fin n}
    (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) : Far u v := by
  have h1 := isStable_iff.1 (mem_stableSets.1 hA).2
  rcases lt_or_gt_of_ne huv with h | h
  exacts [Or.inl (h1 u hu v hv h), Or.inr (h1 v hv u hu h)]

/-- Three points with pairwise distances at least three form a stable triple. -/
theorem triple_mem_stableSets {u v w : Fin n} (huv : Far u v) (huw : Far u w) (hvw : Far v w) :
    {u, v, w} ∈ stableSets 3 n 3 := by
  unfold Far at *
  have h1 : u ≠ v := fun h => by subst h; omega
  have h2 : u ≠ w := fun h => by subst h; omega
  have h3 : v ≠ w := fun h => by subst h; omega
  refine mem_stableSets.2 ⟨card_eq_three.2 ⟨u, v, w, h1, h2, h3, rfl⟩, isStable_iff.2 ?_⟩
  intro i hi j hj hij
  rw [mem_insert, mem_insert, mem_singleton] at hi hj
  rw [Fin.lt_def] at hij
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> omega

/-- The stable triples through two points `u < v`: the third element lies on one of the two arcs
and has distance at least three from both ends. -/
theorem card_pair_le_of_lt {u v : Fin n} (h : u < v) :
    (pairTriples u v).card ≤ (v.val - u.val - 5) + (n + u.val - v.val - 5) := by
  have hn : 0 < n := u.pos
  let S := Ico (u.val + 3) (v.val - 2) ∪ Ico (v.val + 3) (n + u.val - 2)
  have h1 : pairTriples u v ⊆ S.image fun z => {u, v, ⟨z % n, Nat.mod_lt z hn⟩} := by
    intro A hA
    obtain ⟨hA, hu, hv⟩ := mem_pairTriples.1 hA
    obtain ⟨a, b, c, rfl, h1, h2, h3⟩ := exists_of_mem_stableSets_three hA
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    rw [Fin.lt_def] at h
    rw [mem_insert, mem_insert, mem_singleton] at hu hv
    simp only [S, mem_image, mem_union, mem_Ico]
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> try omega
    · refine ⟨c, by omega, ?_⟩
      congr 3
      exact Fin.ext (Nat.mod_eq_of_lt hc)
    · refine ⟨b, by omega, ?_⟩
      rw [pair_comm b v]
      congr 3
      exact Fin.ext (Nat.mod_eq_of_lt hb)
    · refine ⟨a + n, by omega, ?_⟩
      have h4 : (⟨(a + n) % n, Nat.mod_lt _ hn⟩ : Fin n) = a :=
        Fin.ext ((Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt ha))
      rw [h4]
      ext x
      simp only [mem_insert, mem_singleton]
      tauto
  refine (card_le_card h1).trans (card_image_le.trans ((card_union_le _ _).trans ?_))
  rw [Nat.card_Ico, Nat.card_Ico]
  omega

/-- **The stable triples through two points** (Lemma 2.1 of arXiv:2607.12912 for `s = 3`). For two
points of the cycle with arcs of length `d` and `n - d` between them there are at most
`(d - 5) + (n - d - 5)` stable triples that contain both, with subtraction in `ℕ`. -/
theorem card_pair_le {u v : Fin n} (h : u ≠ v) : (pairTriples u v).card ≤
    ((v.val - u.val) + (u.val - v.val) - 5) +
      (n - ((v.val - u.val) + (u.val - v.val)) - 5) := by
  have hu := u.isLt
  have hv := v.isLt
  rcases lt_or_gt_of_ne h with h | h
  · refine (card_pair_le_of_lt h).trans ?_
    rw [Fin.lt_def] at h
    omega
  · rw [pairTriples_comm]
    refine (card_pair_le_of_lt h).trans ?_
    have h := Fin.lt_def.1 h
    omega

theorem card_pair_eq_zero {u v : Fin n} (h : u ≠ v) (hf : ¬ Far u v) :
    (pairTriples u v).card = 0 :=
  card_eq_zero.2 (eq_empty_of_forall_notMem fun A hA => by
    obtain ⟨h1, h2, h3⟩ := mem_pairTriples.1 hA
    exact hf (far_of_mem_stableSets h1 h2 h3 h))

/-- Two points lie together in at most `n - 8` stable triples. -/
theorem card_pair_le_sub_eight (hn : 15 ≤ n) {u v : Fin n} (h : u ≠ v) :
    (pairTriples u v).card ≤ n - 8 := by
  by_cases hf : Far u v
  · have h1 := card_pair_le h
    have hu := u.isLt
    have hv := v.isLt
    unfold Far at hf
    omega
  · rw [card_pair_eq_zero h hf]
    exact Nat.zero_le _

variable {F : Finset (Finset (Fin n))}

/-- Stable triples that contain two of three given points (Proposition 2.3 of arXiv:2607.12912 for
`s = 3`). -/
theorem card_le_of_two_of_three (hn : 15 ≤ n) (hF : F ⊆ stableSets 3 n 3) {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ∀ A ∈ F, x ∈ A ∧ y ∈ A ∨ x ∈ A ∧ z ∈ A ∨ y ∈ A ∧ z ∈ A) : F.card ≤ 3 * n - 28 := by
  have h1 := card_pair_le_sub_eight hn hxy
  have h2 := card_pair_le_sub_eight hn hxz
  have h3 := card_pair_le_sub_eight hn hyz
  have hsub : F ⊆ (pairTriples x y ∪ pairTriples x z) ∪ pairTriples y z := by
    intro A hA
    simp only [mem_union, mem_pairTriples, hF hA, true_and]
    have := h A hA
    tauto
  by_cases hf : Far x y ∧ Far x z ∧ Far y z
  · obtain ⟨f1, f2, f3⟩ := hf
    have hT := triple_mem_stableSets f1 f2 f3
    have t1 : {x, y, z} ∈ pairTriples x y := mem_pairTriples.2 ⟨hT, by simp, by simp⟩
    have t2 : {x, y, z} ∈ pairTriples x z := mem_pairTriples.2 ⟨hT, by simp, by simp⟩
    have t3 : {x, y, z} ∈ pairTriples y z := mem_pairTriples.2 ⟨hT, by simp, by simp⟩
    have h4 : F ⊆ (pairTriples x y ∪ (pairTriples x z).erase {x, y, z}) ∪
        (pairTriples y z).erase {x, y, z} := by
      intro A hA
      have h5 := hsub hA
      simp only [mem_union, mem_erase] at h5 ⊢
      by_cases h6 : A = {x, y, z}
      · exact Or.inl (Or.inl (h6 ▸ t1))
      · tauto
    have h5 := (card_le_card h4).trans (card_union_le _ _)
    have h6 := card_union_le (pairTriples x y) ((pairTriples x z).erase {x, y, z})
    rw [card_erase_of_mem t2] at h6
    rw [card_erase_of_mem t3] at h5
    have p1 := card_pair_le hxy
    have p2 := card_pair_le hxz
    have p3 := card_pair_le hyz
    have c1 := card_pos.2 ⟨_, t2⟩
    have c2 := card_pos.2 ⟨_, t3⟩
    have := x.isLt
    have := y.isLt
    have := z.isLt
    unfold Far at f1 f2 f3
    omega
  · have h5 := (card_le_card hsub).trans (card_union_le _ _)
    have h6 := card_union_le (pairTriples x y) (pairTriples x z)
    have h7 : (pairTriples x y).card = 0 ∨ (pairTriples x z).card = 0 ∨
        (pairTriples y z).card = 0 := by
      by_contra! h8
      exact hf ⟨by_contra fun h => h8.1 (card_pair_eq_zero hxy h),
        by_contra fun h => h8.2.1 (card_pair_eq_zero hxz h),
        by_contra fun h => h8.2.2 (card_pair_eq_zero hyz h)⟩
    omega

/-- A stable triple `Y` and stable triples that contain a fixed point outside `Y` and meet `Y`
(Proposition 2.4 of arXiv:2607.12912 for `s = 3`). -/
theorem card_le_of_mem_or_eq (hn : 15 ≤ n) (hF : F ⊆ stableSets 3 n 3)
    (hint : (F : Set (Finset (Fin n))).Intersecting) {Y : Finset (Fin n)} (hY : Y ∈ F) {x : Fin n}
    (hx : x ∉ Y) (h : ∀ A ∈ F, A = Y ∨ x ∈ A) : F.card ≤ 3 * n - 28 := by
  obtain ⟨a, b, c, rfl, hab, hbc, hca⟩ := exists_of_mem_stableSets_three (hF hY)
  simp only [mem_insert, mem_singleton, not_or] at hx
  obtain ⟨hxa, hxb, hxc⟩ := hx
  have h1 := card_pair_le_sub_eight hn hxa
  have h2 := card_pair_le_sub_eight hn hxb
  have h3 := card_pair_le_sub_eight hn hxc
  have hsub : F ⊆ insert {a, b, c}
      ((pairTriples x a ∪ pairTriples x b) ∪ pairTriples x c) := by
    intro A hA
    rcases h A hA with h4 | h4
    · exact mem_insert.2 (Or.inl h4)
    · obtain ⟨v, h5, h6⟩ := not_disjoint_iff.1 (hint hY hA)
      refine mem_insert_of_mem ?_
      simp only [mem_union, mem_pairTriples, hF hA, h4, true_and]
      rw [mem_insert, mem_insert, mem_singleton] at h5
      rcases h5 with rfl | rfl | rfl <;> simp [h6]
  by_cases hf : Far x a ∧ Far x b ∧ Far x c
  · obtain ⟨f1, f2, f3⟩ := hf
    have hc := c.isLt
    have g1 : Far a b := Or.inl ⟨hab, by omega⟩
    have g2 : Far a c := Or.inl ⟨by omega, hca⟩
    have g3 : Far b c := Or.inl ⟨hbc, by omega⟩
    have t1 : {x, a, b} ∈ pairTriples x b :=
      mem_pairTriples.2 ⟨triple_mem_stableSets f1 f2 g1, by simp, by simp⟩
    have t2 : {x, a, c} ∈ pairTriples x c :=
      mem_pairTriples.2 ⟨triple_mem_stableSets f1 f3 g2, by simp, by simp⟩
    have t3 : {x, b, c} ∈ pairTriples x c :=
      mem_pairTriples.2 ⟨triple_mem_stableSets f2 f3 g3, by simp, by simp⟩
    have hne : ({x, b, c} : Finset (Fin n)) ≠ {x, a, c} := by
      intro h
      have h4 : b ∈ ({x, a, c} : Finset (Fin n)) := h ▸ by simp
      simp only [mem_insert, mem_singleton, Fin.ext_iff] at h4
      have := mt Fin.ext hxb
      omega
    have h4 : F ⊆ insert {a, b, c} ((pairTriples x a ∪ (pairTriples x b).erase {x, a, b}) ∪
        ((pairTriples x c).erase {x, a, c}).erase {x, b, c}) := by
      intro A hA
      have hA' := hF hA
      rcases h A hA with h5 | h5
      · exact mem_insert.2 (Or.inl h5)
      refine mem_insert_of_mem ?_
      by_cases ha : a ∈ A
      · exact mem_union_left _ (mem_union_left _ (mem_pairTriples.2 ⟨hA', h5, ha⟩))
      have ha' : ∀ B : Finset (Fin n), a ∈ B → A ≠ B := fun B hB h => ha (h ▸ hB)
      by_cases hb : b ∈ A
      · exact mem_union_left _ (mem_union_right _
          (mem_erase.2 ⟨ha' _ (by simp), mem_pairTriples.2 ⟨hA', h5, hb⟩⟩))
      have hb' : ∀ B : Finset (Fin n), b ∈ B → A ≠ B := fun B hB h => hb (h ▸ hB)
      have hcA : c ∈ A := by
        obtain ⟨v, h6, h7⟩ := not_disjoint_iff.1 (hint hY hA)
        rw [mem_insert, mem_insert, mem_singleton] at h6
        rcases h6 with rfl | rfl | rfl
        exacts [absurd h7 ha, absurd h7 hb, h7]
      exact mem_union_right _ (mem_erase.2 ⟨hb' _ (by simp),
        mem_erase.2 ⟨ha' _ (by simp), mem_pairTriples.2 ⟨hA', h5, hcA⟩⟩⟩)
    have h5 := (card_le_card h4).trans (card_insert_le _ _)
    have h6 := card_union_le (pairTriples x a ∪ (pairTriples x b).erase {x, a, b})
      (((pairTriples x c).erase {x, a, c}).erase {x, b, c})
    have h7 := card_union_le (pairTriples x a) ((pairTriples x b).erase {x, a, b})
    have t4 := mem_erase.2 ⟨hne, t3⟩
    have c1 := card_pos.2 ⟨_, t1⟩
    have c2 := card_pos.2 ⟨_, t4⟩
    rw [card_erase_of_mem t4] at h6
    rw [card_erase_of_mem t2] at h6 c2
    rw [card_erase_of_mem t1] at h7
    have p1 := card_pair_le hxa
    have p2 := card_pair_le hxb
    have p3 := card_pair_le hxc
    have h8 : F.card ≤ (pairTriples x a).card + (pairTriples x b).card +
        (pairTriples x c).card - 2 := by omega
    refine h8.trans ?_
    clear * - p1 p2 p3 f1 f2 f3 hab hbc hca hn
    have := x.isLt
    have := a.isLt
    have := b.isLt
    unfold Far at f1 f2 f3
    omega
  · have h5 := (card_le_card hsub).trans (card_insert_le _ _)
    have h6 := card_union_le (pairTriples x a ∪ pairTriples x b) (pairTriples x c)
    have h7 := card_union_le (pairTriples x a) (pairTriples x b)
    have h8 : (pairTriples x a).card = 0 ∨ (pairTriples x b).card = 0 ∨
        (pairTriples x c).card = 0 := by
      by_contra! h8
      exact hf ⟨by_contra fun h => h8.1 (card_pair_eq_zero hxa h),
        by_contra fun h => h8.2.1 (card_pair_eq_zero hxb h),
        by_contra fun h => h8.2.2 (card_pair_eq_zero hxc h)⟩
    omega

/-- **Intersecting families of `3`-stable triples without a common point** (the bound of Theorem
1.10 of arXiv:2607.12912 for `s = 3`, by W.-C. Chen, A. Parker and S. Zerbib). For `n ≥ 15` an
intersecting family of `3`-stable `3`-subsets of `[n]` without a common point has at most `3 n - 28`
members. -/
theorem card_le_of_intersecting_triples (hn : 15 ≤ n) (hF : F ⊆ stableSets 3 n 3)
    (hint : (F : Set (Finset (Fin n))).Intersecting) (hstar : ∀ x, ∃ A ∈ F, x ∉ A) :
    F.card ≤ 3 * n - 28 := by
  rcases card_le_or_exists_of_intersecting (M := n - 8) (by omega)
    (fun A hA => (mem_stableSets.1 (hF hA)).1) hint hstar
    (fun x y hxy => (card_le_card (filter_subset_filter _ hF)).trans
      (card_pair_le_sub_eight hn hxy)) with h | ⟨x, y, z, hxy, hxz, hyz, h⟩ | ⟨Y, hY, x, hx, h⟩
  · omega
  · exact card_le_of_two_of_three hn hF hxy hxz hyz h
  · exact card_le_of_mem_or_eq hn hF hint hY hx h

end TopComb.StableKneser
