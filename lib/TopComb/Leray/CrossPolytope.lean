module

public import TopComb.Leray.LewNumber
public import TopComb.Simplicial.OrientedChains

/-!
# Cross-polytopes and Leray numbers

Let `{a₀, b₀}, …, {a_{m-1}, b_{m-1}}` be disjoint pairs of vertices of a complex `S` such that no
pair is a face and every set that contains at most one vertex of each pair is a face. Then `S`
induces on the `2m` vertices the boundary complex of the `m`-dimensional cross-polytope, and the
Leray number of `S` is at least `m`, over every nonzero commutative ring.

* `TopComb.Leray.crossCycle R a b m`: the product `(a₀ - b₀) * ⋯ * (a_{m-1} - b_{m-1})`, a cycle
  with `m` vertices in each face;
* `TopComb.Leray.le_lerayNumber_of_crossPolytope`: the lower bound for the Leray number.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*} [LinearOrder α] (R : Type*) [CommRing R]

/-- The product `(a₀ - b₀) * ⋯ * (a_{k-1} - b_{k-1})`, with the last factor in front: the
fundamental cycle of the boundary of a cross-polytope. -/
def crossCycle (a b : ℕ → α) : ℕ → (Finset α →₀ R)
  | 0 => single ∅ 1
  | k + 1 => cone R (a k) (crossCycle a b k) - cone R (b k) (crossCycle a b k)

theorem bd_crossCycle (a b : ℕ → α) (k : ℕ) : bd R (crossCycle R a b k) = 0 := by
  induction k with
  | zero => simp [crossCycle, bd_single, bdFace]
  | succ k ih => simp [crossCycle, bd_cone_eq, ih]

/-- The set `s` consists of elements `aᵢ` or `bᵢ` with `i < k`, at most one for each `i`. -/
def IsPartialTransversal (a b : ℕ → α) (k : ℕ) (s : Finset α) : Prop :=
  (∀ x ∈ s, ∃ i < k, x = a i ∨ x = b i) ∧ ∀ i < k, ¬ (a i ∈ s ∧ b i ∈ s)

/-- The pairs `{aᵢ, bᵢ}`, `i < m`, are disjoint and have two elements each. -/
structure PairsDisjoint (a b : ℕ → α) (m : ℕ) : Prop where
  /-- The elements of a pair are different. -/
  ne : ∀ i < m, a i ≠ b i
  /-- The first elements are different. -/
  left : ∀ i < m, ∀ j < m, i ≠ j → a i ≠ a j
  /-- The second elements are different. -/
  right : ∀ i < m, ∀ j < m, i ≠ j → b i ≠ b j
  /-- A first element is not a second element. -/
  cross : ∀ i < m, ∀ j < m, i ≠ j → a i ≠ b j

variable {a b : ℕ → α} {m : ℕ} {S : Set (Finset α)}

variable {R} in
theorem IsPartialTransversal.insert_mem (h : PairsDisjoint a b m) {k : ℕ} (hk : k < m)
    {s : Finset α} (hs : IsPartialTransversal a b k s) {x : α} (hx : x = a k ∨ x = b k) :
    x ∉ s ∧ IsPartialTransversal a b (k + 1) (insert x s) := by
  have h1 : a k ∉ s := fun hm => by
    obtain ⟨i, hi, h' | h'⟩ := hs.1 _ hm
    · exact h.left k hk i (hi.trans hk) hi.ne' h'
    · exact h.cross k hk i (hi.trans hk) hi.ne' h'
  have h2 : b k ∉ s := fun hm => by
    obtain ⟨i, hi, h' | h'⟩ := hs.1 _ hm
    · exact h.cross i (hi.trans hk) k hk hi.ne h'.symm
    · exact h.right k hk i (hi.trans hk) hi.ne' h'
  refine ⟨by rcases hx with rfl | rfl <;> assumption, fun y hy => ?_, fun i hi hcon => ?_⟩
  · rcases mem_insert.1 hy with rfl | hy
    · exact ⟨k, k.lt_succ_self, hx⟩
    · obtain ⟨i, hi, h'⟩ := hs.1 y hy
      exact ⟨i, hi.trans k.lt_succ_self, h'⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · refine hs.2 i hi ⟨(mem_insert.1 hcon.1).resolve_left fun he => ?_,
        (mem_insert.1 hcon.2).resolve_left fun he => ?_⟩
      · rcases hx with rfl | rfl
        · exact h.left i (hi.trans hk) k hk hi.ne he
        · exact h.cross i (hi.trans hk) k hk hi.ne he
      · rcases hx with rfl | rfl
        · exact h.cross k hk i (hi.trans hk) hi.ne' he.symm
        · exact h.right i (hi.trans hk) k hk hi.ne he
    · rcases hx with rfl | rfl
      · exact (mem_insert.1 hcon.2).elim (fun he => h.ne i hk he.symm) h2
      · exact (mem_insert.1 hcon.1).elim (fun he => h.ne i hk he) h1

/-- The faces of the cycle contain one vertex of each pair. -/
theorem of_crossCycle_ne_zero (h : PairsDisjoint a b m) {k : ℕ} (hk : k ≤ m) {s : Finset α}
    (hs : crossCycle R a b k s ≠ 0) : #s = k ∧ IsPartialTransversal a b k s := by
  induction k generalizing s with
  | zero =>
    have : s = ∅ := by
      by_contra hne
      exact hs (by simp [crossCycle, Ne.symm hne])
    subst this
    exact ⟨rfl, by simp, by simp⟩
  | succ k ih =>
    have key : ∀ x, x = a k ∨ x = b k → cone R x (crossCycle R a b k) s ≠ 0 →
        #s = k + 1 ∧ IsPartialTransversal a b (k + 1) s := fun x hx hc => by
      obtain ⟨t, ht, hxt, rfl⟩ := exists_of_cone_apply_ne_zero R hc
      obtain ⟨h1, h2⟩ := ih (by omega) ht
      exact ⟨by rw [card_insert_of_notMem hxt, h1], (h2.insert_mem h (by omega) hx).2⟩
    by_cases hc : cone R (a k) (crossCycle R a b k) s = 0
    · refine key (b k) (.inr rfl) fun hc' => hs ?_
      rw [crossCycle, Finsupp.sub_apply, hc, hc', sub_zero]
    · exact key (a k) (.inl rfl) hc

/-- The coefficient of the face `{a₀, …, a_{k-1}}` is `1` or `-1`. -/
theorem crossCycle_apply_image (h : PairsDisjoint a b m) {k : ℕ} (hk : k ≤ m) :
    crossCycle R a b k ((range k).image a) = 1 ∨ crossCycle R a b k ((range k).image a) = -1 := by
  induction k with
  | zero => simp [crossCycle]
  | succ k ih =>
    have h1 : a k ∉ (range k).image a := fun hm => by
      obtain ⟨i, hi, he⟩ := mem_image.1 hm
      have hi' := mem_range.1 hi
      exact h.left i (by omega) k hk hi'.ne he
    have h2 : b k ∉ (range (k + 1)).image a := fun hm => by
      obtain ⟨i, hi, he⟩ := mem_image.1 hm
      have hi' := mem_range.1 hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi' | rfl
      · exact h.cross i (by omega) k hk hi'.ne he
      · exact h.ne i hk he
    have h3 : cone R (b k) (crossCycle R a b k) ((range (k + 1)).image a) = 0 := by
      by_contra hne
      obtain ⟨t, -, -, ht⟩ := exists_of_cone_apply_ne_zero R hne
      exact h2 (ht ▸ mem_insert_self _ _)
    rw [crossCycle, Finsupp.sub_apply, h3, sub_zero, range_add_one, image_insert,
      cone_apply_insert R h1, sgn]
    rcases neg_one_pow_eq_or R (pos (insert (a k) ((range k).image a)) (a k)) with h4 | h4 <;>
      rcases ih (by omega) with h5 | h5 <;> simp [h4, h5]

/-- **Cross-polytopes and Leray numbers.** Let `{aᵢ, bᵢ}`, `i < m`, be disjoint pairs of vertices
such that no pair is a face of `S` and every set with at most one vertex of each pair is a face.
Then the Leray number of `S` is at least `m`, over every nonzero commutative ring. -/
theorem le_lerayNumber_of_crossPolytope [Nontrivial R] (hS : IsLowerSet S)
    (h : PairsDisjoint a b m) (hmem : ∀ s, IsPartialTransversal a b m s → s ∈ S)
    (hnot : ∀ i < m, {a i, b i} ∉ S) : (m : ℕ∞) ≤ lerayNumber R S := by
  by_contra! hlt
  obtain ⟨d, hd, hdL⟩ := exists_lerayNumber_eq hlt.ne_top
  rw [hd] at hlt
  norm_cast at hlt
  set W : Finset α := (range m).image a ∪ (range m).image b with hW
  have hcard : ∀ s ∈ induced S W, #s ≤ m := fun s hs => by
    have h1 : ∀ x ∈ s, ∃ i < m, x = a i ∨ x = b i := fun x hx => by
      rcases mem_union.1 (hs.2 hx) with h' | h' <;> obtain ⟨i, hi, rfl⟩ := mem_image.1 h'
      · exact ⟨i, mem_range.1 hi, .inl rfl⟩
      · exact ⟨i, mem_range.1 hi, .inr rfl⟩
    choose! f hf using h1
    rw [← card_range m]
    refine card_le_card_of_injOn f (fun x hx => by simpa using (hf x hx).1) fun x hx y hy hxy => ?_
    have hno : ¬ (a (f x) ∈ s ∧ b (f x) ∈ s) := fun hc =>
      hnot _ (hf x hx).1 (hS (insert_subset hc.1 (singleton_subset_iff.2 hc.2)) hs.1)
    have hx' := (hf x hx).2
    have hy' := (hf y hy).2
    rw [← hxy] at hy'
    rcases hx' with h1 | h1 <;> rcases hy' with h2 | h2
    · exact h1.trans h2.symm
    · exact absurd ⟨h1 ▸ hx, h2 ▸ hy⟩ hno
    · exact absurd ⟨h2 ▸ hy, h1 ▸ hx⟩ hno
    · exact h1.trans h2.symm
  have hz : supp R (induced S W) (m - 1 + 1) (crossCycle R a b m) := by
    rw [supp_iff]
    intro s hs
    obtain ⟨h1, h2⟩ := of_crossCycle_ne_zero R h le_rfl hs
    refine ⟨⟨hmem s h2, fun x hx => ?_⟩, by omega⟩
    obtain ⟨i, hi, rfl | rfl⟩ := h2.1 x hx
    · exact mem_union_left _ (mem_image_of_mem a (mem_range.2 hi))
    · exact mem_union_right _ (mem_image_of_mem b (mem_range.2 hi))
  obtain ⟨y, hy, hyz⟩ := hdL W (m - 1) (by omega) _ hz (bd_crossCycle R a b m)
  have hy0 : y = 0 := by
    ext s
    by_contra hne
    obtain ⟨h1, h2⟩ := (supp_iff R).1 hy s hne
    have := hcard s h1
    omega
  have h1 := crossCycle_apply_image R h le_rfl
  rw [← hyz, hy0, map_zero] at h1
  simp [eq_comm] at h1

end TopComb.Leray
