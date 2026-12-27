module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Intersecting families of triples without a common point

Let `F` be an intersecting family of sets with three elements such that the members have no common
point. This module describes `F` up to families of small size, as in the proof of the theorem of
Hilton and Milner for sets with three elements. It is used for `3`-stable sets in
`TopComb.Kneser.ThreeStableTriplesBound`, following Section 2 of arXiv:2607.12912.

* `StableKneser.card_le_of_no_pair_cover`: if no two points meet all members, then `F` has at most
  17 members. (P. Erdős and L. Lovász proved the sharp bound 10, which is not needed here.)
* `StableKneser.card_le_or_exists_of_intersecting`: if every pair of points lies in at most `M`
  members, `M ≥ 7`, then `F` has at most `2 M + 3` members, or all members contain two of three
  fixed points, or all members but one, `Y`, contain a fixed point outside `Y`.

For the first statement let `{a, b, c}` be a member. Every pair of points lies in at most three
members, as some member misses both points. Hence at most seven members contain two of the points
`a, b, c`. The members that contain exactly one of them give three graphs on the other points, any
two of which are cross-intersecting. By `StableKneser.card_le_three_of_cross_intersecting` either
each graph has at most three edges, or one of them has at most six edges and the others at most two.
-/

@[expose] public section

open Finset

namespace TopComb.StableKneser

variable {α : Type*} [DecidableEq α]

/-- Triples through two given points that meet a set `B` without these points: there are at most
`|B|`. -/
theorem card_le_of_pair_of_meet {G : Finset (Finset α)} {B : Finset α} {x y : α} (hxy : x ≠ y)
    (hG : ∀ A ∈ G, A.card = 3 ∧ x ∈ A ∧ y ∈ A ∧ ∃ b ∈ B, b ∈ A) (hx : x ∉ B) (hy : y ∉ B) :
    G.card ≤ B.card := by
  refine (card_le_card (t := B.image fun b => {x, y, b}) fun A hA => ?_).trans card_image_le
  obtain ⟨h1, h2, h3, b, hb, hbA⟩ := hG A hA
  refine mem_image.2 ⟨b, hb, eq_of_subset_of_card_le ?_ ?_⟩
  · simp [insert_subset_iff, h2, h3, hbA]
  · rw [h1, card_eq_three.2 ⟨x, y, b, hxy, fun h => hx (h ▸ hb), fun h => hy (h ▸ hb), rfl⟩]

/-! ### Two cross-intersecting graphs -/

/-- Let `X` and `Y` be cross-intersecting graphs, given by their edges. If every point has degree at
most three in `X` and `Y` has at least three edges, then `X` has at most three edges. -/
theorem card_le_three_of_cross_intersecting {X Y : Finset (Finset α)}
    (hX : ∀ e ∈ X, e.card = 2) (hY : ∀ e ∈ Y, e.card = 2)
    (hXY : ∀ e ∈ X, ∀ f ∈ Y, ∃ v ∈ e, v ∈ f)
    (hdeg : ∀ v, (X.filter fun e => v ∈ e).card ≤ 3) (h3 : 3 ≤ Y.card) : X.card ≤ 3 := by
  obtain ⟨e₁, h1, e₂, h2, e₃, h3, h12, h13, h23⟩ := two_lt_card.1 h3
  -- an edge that contains two points is given by them
  have key {e : Finset α} (he : e.card = 2) {a b : α} (hab : a ≠ b) (ha : a ∈ e) (hb : b ∈ e) :
      e = {a, b} :=
    (eq_of_subset_of_card_le (by simp [insert_subset_iff, ha, hb])
      (by rw [he, card_pair hab])).symm
  by_cases hd : ∃ z ∈ e₁, z ∈ e₂
  · obtain ⟨z, hz1, hz2⟩ := hd
    obtain ⟨u, hu, hzu⟩ := exists_mem_ne (by rw [hY _ h1]; decide) z
    obtain ⟨v, hv, hzv⟩ := exists_mem_ne (by rw [hY _ h2]; decide) z
    have he1 := key (hY _ h1) hzu.symm hz1 hu
    have he2 := key (hY _ h2) hzv.symm hz2 hv
    have huv : u ≠ v := fun h => h12 (by rw [he1, he2, h])
    have hX1 : ∀ e ∈ X, z ∉ e → e = {u, v} := by
      intro e he hz
      obtain ⟨a, ha, ha1⟩ := hXY e he _ h1
      obtain ⟨b, hb, hb1⟩ := hXY e he _ h2
      rw [he1, mem_insert, mem_singleton] at ha1
      rw [he2, mem_insert, mem_singleton] at hb1
      obtain rfl := ha1.resolve_left fun h => hz (h ▸ ha)
      obtain rfl := hb1.resolve_left fun h => hz (h ▸ hb)
      exact key (hX e he) huv ha hb
    by_cases hX2 : ∃ e ∈ X, z ∉ e
    · obtain ⟨e, he, hze⟩ := hX2
      have hz3 : z ∉ e₃ := by
        intro hz
        obtain ⟨a, ha, ha3⟩ := hXY e he _ h3
        rw [hX1 e he hze, mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact h13 (he1.trans (key (hY _ h3) hzu.symm hz ha3).symm)
        · exact h23 (he2.trans (key (hY _ h3) hzv.symm hz ha3).symm)
      have h4 : X ⊆ insert {u, v} (e₃.image fun b => {z, b}) := by
        intro f hf
        by_cases hzf : z ∈ f
        · obtain ⟨b, hb, hb3⟩ := hXY f hf _ h3
          exact mem_insert_of_mem (mem_image.2
            ⟨b, hb3, (key (hX f hf) (fun h : z = b => hz3 (h ▸ hb3)) hzf hb).symm⟩)
        · exact mem_insert.2 (Or.inl (hX1 f hf hzf))
      refine (card_le_card h4).trans ((card_insert_le _ _).trans ?_)
      have := card_image_le (s := e₃) (f := fun b => ({z, b} : Finset α))
      rw [hY _ h3] at this
      omega
    · push Not at hX2
      have h4 := hdeg z
      rwa [filter_eq_self.2 hX2] at h4
  · push Not at hd
    have hout {e f : Finset α} (he : e.card = 2) (hf : f.card = 2) (hef : e ≠ f) :
        ∃ p q, p ∉ f ∧ e = {p, q} := by
      obtain ⟨p, hp, hpf⟩ := not_subset.1 fun h => hef (eq_of_subset_of_card_le h (by omega))
      obtain ⟨q, hq, hqp⟩ := exists_mem_ne (by rw [he]; decide) p
      exact ⟨p, q, hpf, key he hqp.symm hp hq⟩
    obtain ⟨p, q, hp3, he1⟩ := hout (hY _ h1) (hY _ h3) h13
    obtain ⟨r, s, hr3, he2⟩ := hout (hY _ h2) (hY _ h3) h23
    have h4 : X ⊆ {{p, s}, {q, r}, {q, s}} := by
      intro e he
      obtain ⟨a, ha, ha1⟩ := hXY e he _ h1
      obtain ⟨b, hb, hb1⟩ := hXY e he _ h2
      have h5 := key (hX e he) (fun h : a = b => hd a ha1 (h ▸ hb1)) ha hb
      rw [he1, mem_insert, mem_singleton] at ha1
      rw [he2, mem_insert, mem_singleton] at hb1
      rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
      · obtain ⟨c, hc, hc3⟩ := hXY e he _ h3
        rw [h5, mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        exacts [absurd hc3 hp3, absurd hc3 hr3]
      all_goals simp [h5]
    exact (card_le_card h4).trans card_le_three

/-! ### Families that no two points meet -/

variable {F : Finset (Finset α)}

/-- The edges of two cross-intersecting graphs that arise from the members of `F` through `x` and
not `y`, and through `y` and not `x`. -/
private theorem card_le_three_of_mem_notMem (hF : ∀ A ∈ F, A.card = 3)
    (hint : (F : Set (Finset α)).Intersecting)
    (hcov : ∀ x y, x ≠ y → (F.filter fun A => x ∈ A ∧ y ∈ A).card ≤ 3) {x y : α}
    {X Y : Finset (Finset α)} (hX : ∀ A ∈ X, A ∈ F ∧ x ∈ A ∧ y ∉ A)
    (hY : ∀ A ∈ Y, A ∈ F ∧ y ∈ A ∧ x ∉ A) (h3 : 3 ≤ Y.card) : X.card ≤ 3 := by
  have hinj (u : α) {G : Finset (Finset α)} (hG : ∀ A ∈ G, u ∈ A) :
      (G.image fun A => A.erase u).card = G.card :=
    card_image_of_injOn fun A hA B hB h => by
      rw [← insert_erase (hG A hA), ← insert_erase (hG B hB)]
      exact congrArg (insert u) h
  rw [← hinj x fun A hA => (hX A hA).2.1]
  rw [← hinj y fun A hA => (hY A hA).2.1] at h3
  refine card_le_three_of_cross_intersecting ?_ ?_ ?_ (fun v => ?_) h3
  · intro e he
    obtain ⟨A, hA, rfl⟩ := mem_image.1 he
    rw [card_erase_of_mem (hX A hA).2.1, hF A (hX A hA).1]
  · intro e he
    obtain ⟨A, hA, rfl⟩ := mem_image.1 he
    rw [card_erase_of_mem (hY A hA).2.1, hF A (hY A hA).1]
  · intro e he f hf
    obtain ⟨A, hA, rfl⟩ := mem_image.1 he
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hf
    obtain ⟨v, h1, h2⟩ := not_disjoint_iff.1 (hint (hX A hA).1 (hY B hB).1)
    exact ⟨v, mem_erase.2 ⟨fun h => (hY B hB).2.2 (h ▸ h2), h1⟩,
      mem_erase.2 ⟨fun h => (hX A hA).2.2 (h ▸ h1), h2⟩⟩
  · by_cases hv : v = x
    · rw [filter_eq_empty_iff.2 fun e he => ?_]
      · simp
      · obtain ⟨A, -, rfl⟩ := mem_image.1 he
        simp [hv]
    · refine le_trans ?_ (hcov x v (Ne.symm hv))
      rw [filter_image]
      refine card_image_le.trans (card_le_card fun A hA => ?_)
      obtain ⟨h1, h2⟩ := mem_filter.1 hA
      exact mem_filter.2 ⟨(hX A h1).1, (hX A h1).2.1, mem_of_mem_erase h2⟩

/-- An intersecting family of triples such that for any two points some member misses both has at
most 17 members. (The theorem of P. Erdős and L. Lovász cited in arXiv:2607.12912 gives 10.) -/
theorem card_le_of_no_pair_cover (hF : ∀ A ∈ F, A.card = 3)
    (hint : (F : Set (Finset α)).Intersecting) (hcov : ∀ x y, ∃ A ∈ F, x ∉ A ∧ y ∉ A) :
    F.card ≤ 17 := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · simp
  have hpair : ∀ x y, x ≠ y → (F.filter fun A => x ∈ A ∧ y ∈ A).card ≤ 3 := by
    intro x y hxy
    obtain ⟨B, hB, hx, hy⟩ := hcov x y
    rw [← hF B hB]
    refine card_le_of_pair_of_meet hxy (fun A hA => ?_) hx hy
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hA
    obtain ⟨b, h4, h5⟩ := not_disjoint_iff.1 (hint h1 hB)
    exact ⟨hF A h1, h2, h3, b, h5, h4⟩
  obtain ⟨a, b, c, hab, hac, hbc, hA⟩ := card_eq_three.1 (hF A₀ hA₀)
  -- two of the points `a, b, c`
  have htwo : ∀ x ∈ A₀, ∀ y ∈ A₀, x ≠ y →
      ((F.filter fun A => x ∈ A ∧ y ∈ A).erase A₀).card ≤ 2 := by
    intro x hx y hy hxy
    rw [card_erase_of_mem (mem_filter.2 ⟨hA₀, hx, hy⟩)]
    have := hpair x y hxy
    omega
  -- each of the three graphs has at most six edges
  have hsix : ∀ x y z, A₀ = {x, y, z} →
      (F.filter fun A => x ∈ A ∧ y ∉ A ∧ z ∉ A).card ≤ 6 := by
    intro x y z hxyz
    obtain ⟨B, hB, hx, hz⟩ := hcov x z
    have hy : y ∈ B := by
      obtain ⟨v, h1, h2⟩ := not_disjoint_iff.1 (hint hA₀ hB)
      rw [hxyz, mem_insert, mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl
      exacts [absurd h2 hx, h2, absurd h2 hz]
    have h1 : (F.filter fun A => x ∈ A ∧ y ∉ A ∧ z ∉ A) ⊆
        (B.erase y).biUnion fun p => F.filter fun A => x ∈ A ∧ p ∈ A := by
      intro A hA
      obtain ⟨h1, h2, h3, -⟩ := mem_filter.1 hA
      obtain ⟨p, h4, h5⟩ := not_disjoint_iff.1 (hint h1 hB)
      exact mem_biUnion.2 ⟨p, mem_erase.2 ⟨fun h => h3 (h ▸ h4), h5⟩, mem_filter.2 ⟨h1, h2, h4⟩⟩
    refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ 3 fun p hp =>
      hpair x p fun h => hx (h ▸ mem_of_mem_erase hp)).trans ?_)
    rw [card_erase_of_mem hy, hF B hB]
  have h1 := htwo a (by simp [hA]) b (by simp [hA]) hab
  have h2 := htwo a (by simp [hA]) c (by simp [hA]) hac
  have h3 := htwo b (by simp [hA]) c (by simp [hA]) hbc
  have h4 := hsix a b c hA
  have h5 := hsix b a c (by rw [hA, insert_comm])
  have h6 := hsix c a b (by rw [hA, pair_comm b c, insert_comm])
  set P₁ := (F.filter fun A => a ∈ A ∧ b ∈ A).erase A₀ with hP₁
  set P₂ := (F.filter fun A => a ∈ A ∧ c ∈ A).erase A₀ with hP₂
  set P₃ := (F.filter fun A => b ∈ A ∧ c ∈ A).erase A₀ with hP₃
  have ha : ∀ A ∈ F.filter (fun A => a ∈ A ∧ b ∉ A ∧ c ∉ A), A ∈ F ∧ a ∈ A ∧ b ∉ A ∧ c ∉ A :=
    fun A hA => mem_filter.1 hA
  have hb : ∀ A ∈ F.filter (fun A => b ∈ A ∧ a ∉ A ∧ c ∉ A), A ∈ F ∧ b ∈ A ∧ a ∉ A ∧ c ∉ A :=
    fun A hA => mem_filter.1 hA
  have hc : ∀ A ∈ F.filter (fun A => c ∈ A ∧ a ∉ A ∧ b ∉ A), A ∈ F ∧ c ∈ A ∧ a ∉ A ∧ b ∉ A :=
    fun A hA => mem_filter.1 hA
  set H₁ := F.filter fun A => a ∈ A ∧ b ∉ A ∧ c ∉ A with hH₁
  set H₂ := F.filter fun A => b ∈ A ∧ a ∉ A ∧ c ∉ A with hH₂
  set H₃ := F.filter fun A => c ∈ A ∧ a ∉ A ∧ b ∉ A with hH₃
  -- if one graph has more than three edges, the others have at most two
  have h12 : 3 ≤ H₂.card → H₁.card ≤ 3 :=
    card_le_three_of_mem_notMem hF hint hpair (x := a) (y := b)
    (fun A h => ⟨(ha A h).1, (ha A h).2.1, (ha A h).2.2.1⟩)
    (fun A h => ⟨(hb A h).1, (hb A h).2.1, (hb A h).2.2.1⟩)
  have h21 : 3 ≤ H₁.card → H₂.card ≤ 3 :=
    card_le_three_of_mem_notMem hF hint hpair (x := b) (y := a)
    (fun A h => ⟨(hb A h).1, (hb A h).2.1, (hb A h).2.2.1⟩)
    (fun A h => ⟨(ha A h).1, (ha A h).2.1, (ha A h).2.2.1⟩)
  have h13 : 3 ≤ H₃.card → H₁.card ≤ 3 :=
    card_le_three_of_mem_notMem hF hint hpair (x := a) (y := c)
    (fun A h => ⟨(ha A h).1, (ha A h).2.1, (ha A h).2.2.2⟩)
    (fun A h => ⟨(hc A h).1, (hc A h).2.1, (hc A h).2.2.1⟩)
  have h31 : 3 ≤ H₁.card → H₃.card ≤ 3 :=
    card_le_three_of_mem_notMem hF hint hpair (x := c) (y := a)
    (fun A h => ⟨(hc A h).1, (hc A h).2.1, (hc A h).2.2.1⟩)
    (fun A h => ⟨(ha A h).1, (ha A h).2.1, (ha A h).2.2.2⟩)
  have h23 : 3 ≤ H₃.card → H₂.card ≤ 3 :=
    card_le_three_of_mem_notMem hF hint hpair (x := b) (y := c)
    (fun A h => ⟨(hb A h).1, (hb A h).2.1, (hb A h).2.2.2⟩)
    (fun A h => ⟨(hc A h).1, (hc A h).2.1, (hc A h).2.2.2⟩)
  have h32 : 3 ≤ H₂.card → H₃.card ≤ 3 :=
    card_le_three_of_mem_notMem hF hint hpair (x := c) (y := b)
    (fun A h => ⟨(hc A h).1, (hc A h).2.1, (hc A h).2.2.2⟩)
    (fun A h => ⟨(hb A h).1, (hb A h).2.1, (hb A h).2.2.2⟩)
  have hsub : F ⊆ insert A₀ ((P₁ ∪ P₂ ∪ P₃) ∪ (H₁ ∪ H₂ ∪ H₃)) := by
    intro A hAF
    obtain ⟨v, hv, hvA⟩ := not_disjoint_iff.1 (hint hA₀ hAF)
    rw [hA, mem_insert, mem_insert, mem_singleton] at hv
    simp only [hP₁, hP₂, hP₃, hH₁, hH₂, hH₃, mem_insert, mem_union, mem_erase, mem_filter, hAF,
      true_and]
    by_cases h0 : A = A₀ <;> by_cases hva : a ∈ A <;> by_cases hvb : b ∈ A <;>
      by_cases hvc : c ∈ A <;> simp only [h0, hva, hvb, hvc, not_true, not_false_iff,
        and_true, false_and, and_false, or_true, true_or, or_false, ne_eq]
    rcases hv with rfl | rfl | rfl
    exacts [hva hvA, hvb hvA, hvc hvA]
  have hcard := (card_le_card hsub).trans (card_insert_le _ _)
  have u1 := card_union_le (P₁ ∪ P₂ ∪ P₃) (H₁ ∪ H₂ ∪ H₃)
  have u2 := card_union_le (P₁ ∪ P₂) P₃
  have u3 := card_union_le P₁ P₂
  have u4 := card_union_le (H₁ ∪ H₂) H₃
  have u5 := card_union_le H₁ H₂
  omega

/-! ### Families that two points meet -/

/-- Two families of triples: the members of `X` contain `x` and not `y`, the members of `Y` contain
`y` and not `x`, and members of `X` meet members of `Y`. If `B ∈ Y` misses the point `z ≠ x`, then
at most two members of `X` contain `z`. -/
private theorem card_filter_mem_le_two {x y : α} {X Y : Finset (Finset α)}
    (hX : ∀ A ∈ X, A.card = 3 ∧ x ∈ A ∧ y ∉ A) (hY : ∀ B ∈ Y, B.card = 3 ∧ y ∈ B ∧ x ∉ B)
    (hXY : ∀ A ∈ X, ∀ B ∈ Y, ∃ v ∈ A, v ∈ B) {z : α} (hzx : z ≠ x) {B : Finset α} (hB : B ∈ Y)
    (hzB : z ∉ B) : (X.filter fun A => z ∈ A).card ≤ 2 := by
  have h1 : (B.erase y).card = 2 := by rw [card_erase_of_mem (hY B hB).2.1, (hY B hB).1]
  rw [← h1]
  refine card_le_of_pair_of_meet hzx.symm (fun A hA => ?_)
    (fun h => (hY B hB).2.2 (mem_of_mem_erase h)) fun h => hzB (mem_of_mem_erase h)
  obtain ⟨h2, h3⟩ := mem_filter.1 hA
  obtain ⟨v, h4, h5⟩ := hXY A h2 B hB
  exact ⟨(hX A h2).1, (hX A h2).2.1, h3, v,
    mem_erase.2 ⟨fun h => (hX A h2).2.2 (h ▸ h4), h5⟩, h4⟩

/-- In the same situation, if the members of `Y` have no common point besides `y`, then `X` has at
most four members. -/
private theorem card_le_four {x y : α} {X Y : Finset (Finset α)}
    (hX : ∀ A ∈ X, A.card = 3 ∧ x ∈ A ∧ y ∉ A) (hY : ∀ B ∈ Y, B.card = 3 ∧ y ∈ B ∧ x ∉ B)
    (hXY : ∀ A ∈ X, ∀ B ∈ Y, ∃ v ∈ A, v ∈ B) (hne : Y.Nonempty)
    (hstar : ∀ z, z ≠ y → ∃ B ∈ Y, z ∉ B) : X.card ≤ 4 := by
  obtain ⟨B, hB⟩ := hne
  have h1 : X ⊆ (B.erase y).biUnion fun z => X.filter fun A => z ∈ A := by
    intro A hA
    obtain ⟨v, h4, h5⟩ := hXY A hA B hB
    exact mem_biUnion.2 ⟨v, mem_erase.2 ⟨fun h => (hX A hA).2.2 (h ▸ h4), h5⟩,
      mem_filter.2 ⟨hA, h4⟩⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ 2 fun z hz => ?_).trans ?_)
  · obtain ⟨h2, h3⟩ := mem_erase.1 hz
    obtain ⟨B', hB', hz'⟩ := hstar z h2
    exact card_filter_mem_le_two hX hY hXY (fun h => (hY B hB).2.2 (h ▸ h3)) hB' hz'
  · rw [card_erase_of_mem (hY B hB).2.1, (hY B hB).1]

/-- In the same situation, if `X` has at least two members, all with the common point `z ≠ x`, then
at most one member of `Y` misses `z`. -/
private theorem card_filter_notMem_le_one {x y : α} {X Y : Finset (Finset α)}
    (hX : ∀ A ∈ X, A.card = 3 ∧ x ∈ A ∧ y ∉ A) (hY : ∀ B ∈ Y, B.card = 3 ∧ y ∈ B ∧ x ∉ B)
    (hXY : ∀ A ∈ X, ∀ B ∈ Y, ∃ v ∈ A, v ∈ B) (h2 : 2 ≤ X.card) {z : α} (hzx : z ≠ x)
    (hz : ∀ A ∈ X, z ∈ A) : (Y.filter fun B => z ∉ B).card ≤ 1 := by
  obtain ⟨A₁, h1, A₂, h2, h12⟩ := one_lt_card.1 h2
  have key {A : Finset α} (hA : A ∈ X) {u : α} (hu : u ∈ A) (hux : u ≠ x) (huz : u ≠ z) :
      A = {x, z, u} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · simp [insert_subset_iff, (hX A hA).2.1, hz A hA, hu]
    · rw [(hX A hA).1, card_eq_three.2 ⟨x, z, u, hzx.symm, hux.symm, huz.symm, rfl⟩]
  have hB : ∀ B ∈ Y.filter fun B => z ∉ B, ∀ A ∈ X, ∃ u ∈ A, u ∈ B ∧ u ≠ y ∧ A = {x, z, u} := by
    intro B hB A hA
    obtain ⟨h3, h4⟩ := mem_filter.1 hB
    obtain ⟨u, h5, h6⟩ := hXY A hA B h3
    exact ⟨u, h5, h6, fun h => (hX A hA).2.2 (h ▸ h5),
      key hA h5 (fun h => (hY B h3).2.2 (h ▸ h6)) fun h => h4 (h ▸ h6)⟩
  refine card_le_one.2 fun B hB1 B' hB2 => ?_
  obtain ⟨u₁, h3, h4, h5, h6⟩ := hB B hB1 A₁ h1
  obtain ⟨u₂, h3', h4', h5', h6'⟩ := hB B hB1 A₂ h2
  have hu : u₁ ≠ u₂ := fun h => h12 (by rw [h6, h6', h])
  have hzu {u : α} (hu : u ∈ B) : u ≠ z ∧ u ≠ x :=
    ⟨fun h => (mem_filter.1 hB1).2 (h ▸ hu), fun h => (hY B (mem_filter.1 hB1).1).2.2 (h ▸ hu)⟩
  have hmem : ∀ D ∈ Y.filter fun B => z ∉ B, D = {y, u₁, u₂} := by
    intro D hD
    obtain ⟨h7, h8⟩ := mem_filter.1 hD
    have hu1 : u₁ ∈ D := by
      obtain ⟨v, h9, h10, -⟩ := hB D hD A₁ h1
      rw [h6, mem_insert, mem_insert, mem_singleton] at h9
      rcases h9 with rfl | rfl | rfl
      exacts [absurd h10 (hY D h7).2.2, absurd h10 h8, h10]
    have hu2 : u₂ ∈ D := by
      obtain ⟨v, h9, h10, -⟩ := hB D hD A₂ h2
      rw [h6', mem_insert, mem_insert, mem_singleton] at h9
      rcases h9 with rfl | rfl | rfl
      exacts [absurd h10 (hY D h7).2.2, absurd h10 h8, h10]
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · simp [insert_subset_iff, (hY D h7).2.1, hu1, hu2]
    · rw [(hY D h7).1, card_eq_three.2 ⟨y, u₁, u₂, h5.symm, h5'.symm, hu, rfl⟩]
  rw [hmem B hB1, hmem B' hB2]

/-- **Intersecting families of triples without a common point** (after Section 2 of
arXiv:2607.12912). Let `F` be an intersecting family of sets with three elements without a common
point, and suppose that any two points lie together in at most `M` members, where `M ≥ 7`. Then
`F` has at most `2 M + 3` members, or every member contains two of three fixed points, or there are
a member `Y` and a point `x` outside `Y` that belongs to all other members. -/
theorem card_le_or_exists_of_intersecting {M : ℕ} (hM : 7 ≤ M) (hF : ∀ A ∈ F, A.card = 3)
    (hint : (F : Set (Finset α)).Intersecting) (hstar : ∀ x, ∃ A ∈ F, x ∉ A)
    (hpair : ∀ x y, x ≠ y → (F.filter fun A => x ∈ A ∧ y ∈ A).card ≤ M) :
    F.card ≤ 2 * M + 3 ∨
      (∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        ∀ A ∈ F, x ∈ A ∧ y ∈ A ∨ x ∈ A ∧ z ∈ A ∨ y ∈ A ∧ z ∈ A) ∨
      ∃ Y ∈ F, ∃ x, x ∉ Y ∧ ∀ A ∈ F, A = Y ∨ x ∈ A := by
  by_cases hcov : ∀ x y, ∃ A ∈ F, x ∉ A ∧ y ∉ A
  · exact Or.inl ((card_le_of_no_pair_cover hF hint hcov).trans (by omega))
  push Not at hcov
  obtain ⟨x, y, hcov⟩ := hcov
  have hxy : x ≠ y := by
    rintro rfl
    obtain ⟨A, h1, h2⟩ := hstar x
    exact h2 (hcov A h1 h2)
  -- the members with only one of the two points
  set X := F.filter fun A => y ∉ A with hXdef
  set Y := F.filter fun A => x ∉ A with hYdef
  have hX : ∀ A ∈ X, A.card = 3 ∧ x ∈ A ∧ y ∉ A := fun A hA => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hA
    exact ⟨hF A h1, by_contra fun h => h2 (hcov A h1 h), h2⟩
  have hY : ∀ A ∈ Y, A.card = 3 ∧ y ∈ A ∧ x ∉ A := fun A hA => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hA
    exact ⟨hF A h1, hcov A h1 h2, h2⟩
  have hXY : ∀ A ∈ X, ∀ B ∈ Y, ∃ v ∈ A, v ∈ B := fun A hA B hB =>
    not_disjoint_iff.1 (hint (mem_filter.1 hA).1 (mem_filter.1 hB).1)
  have hYX : ∀ B ∈ Y, ∀ A ∈ X, ∃ v ∈ B, v ∈ A := fun B hB A hA => by
    obtain ⟨v, h1, h2⟩ := hXY A hA B hB
    exact ⟨v, h2, h1⟩
  have hXne : X.Nonempty := by
    obtain ⟨A, h1, h2⟩ := hstar y
    exact ⟨A, mem_filter.2 ⟨h1, h2⟩⟩
  have hYne : Y.Nonempty := by
    obtain ⟨A, h1, h2⟩ := hstar x
    exact ⟨A, mem_filter.2 ⟨h1, h2⟩⟩
  have hcard : F.card ≤ M + (X.card + Y.card) := by
    have h1 : F ⊆ (F.filter fun A => x ∈ A ∧ y ∈ A) ∪ (X ∪ Y) := by
      intro A hA
      simp only [hXdef, hYdef, mem_union, mem_filter, hA, true_and]
      tauto
    exact (card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add (hpair x y hxy) (card_union_le _ _)))
  -- one of the two families has one member
  have hone {x : α} {X : Finset (Finset α)} (hX : X = F.filter fun A => x ∉ A) (hne : X.Nonempty)
      (h1 : X.card ≤ 1) : ∃ Y ∈ F, ∃ x, x ∉ Y ∧ ∀ A ∈ F, A = Y ∨ x ∈ A := by
    obtain ⟨B, hB⟩ := hne
    have hB' := hB
    rw [hX] at hB'
    obtain ⟨h2, h3⟩ := mem_filter.1 hB'
    refine ⟨B, h2, x, h3, fun A hA => or_iff_not_imp_right.2 fun h => ?_⟩
    exact card_le_one.1 h1 A (hX ▸ mem_filter.2 ⟨hA, h⟩) B hB
  rcases Nat.lt_or_ge 1 X.card with hX2 | hX1
  swap
  · exact Or.inr (Or.inr (hone hXdef hXne hX1))
  rcases Nat.lt_or_ge 1 Y.card with hY2 | hY1
  swap
  · exact Or.inr (Or.inr (hone hYdef hYne hY1))
  by_cases hw : ∃ w, (∀ A ∈ X, w ∈ A) ∧ ∀ B ∈ Y, w ∈ B
  · obtain ⟨w, h1, h2⟩ := hw
    obtain ⟨A, hA⟩ := hXne
    obtain ⟨B, hB⟩ := hYne
    refine Or.inr (Or.inl ⟨x, y, w, hxy, fun h => (hY B hB).2.2 (h ▸ h2 B hB),
      fun h => (hX A hA).2.2 (h ▸ h1 A hA), fun D hD => ?_⟩)
    by_cases hxD : x ∈ D
    · by_cases hyD : y ∈ D
      · exact Or.inl ⟨hxD, hyD⟩
      · exact Or.inr (Or.inl ⟨hxD, h1 D (mem_filter.2 ⟨hD, hyD⟩)⟩)
    · exact Or.inr (Or.inr ⟨hcov D hD hxD, h2 D (mem_filter.2 ⟨hD, hxD⟩)⟩)
  push Not at hw
  left
  by_cases hsX : ∃ z, z ≠ x ∧ ∀ A ∈ X, z ∈ A
  · obtain ⟨z, hzx, hz⟩ := hsX
    obtain ⟨B, hB, hzB⟩ := hw z hz
    have h1 := card_filter_mem_le_two hX hY hXY hzx hB hzB
    rw [filter_eq_self.2 hz] at h1
    have h2 := card_filter_notMem_le_one hX hY hXY hX2 hzx hz
    have h3 : (Y.filter fun B => z ∈ B).card ≤ M := by
      refine le_trans (card_le_card fun D hD => ?_)
        (hpair y z fun h => (by
          obtain ⟨A, hA⟩ := hXne
          exact (hX A hA).2.2 (h ▸ hz A hA)))
      obtain ⟨h3, h4⟩ := mem_filter.1 hD
      exact mem_filter.2 ⟨(mem_filter.1 h3).1, (hY D h3).2.1, h4⟩
    have h4 := card_filter_add_card_filter_not (s := Y) fun B => z ∈ B
    omega
  by_cases hsY : ∃ z, z ≠ y ∧ ∀ B ∈ Y, z ∈ B
  · obtain ⟨z, hzy, hz⟩ := hsY
    obtain ⟨A, hA, hzA⟩ : ∃ A ∈ X, z ∉ A := by
      by_contra! h
      obtain ⟨B, hB, hzB⟩ := hw z h
      exact hzB (hz B hB)
    have h1 := card_filter_mem_le_two hY hX hYX hzy hA hzA
    rw [filter_eq_self.2 hz] at h1
    have h2 := card_filter_notMem_le_one hY hX hYX hY2 hzy hz
    have h3 : (X.filter fun B => z ∈ B).card ≤ M := by
      refine le_trans (card_le_card fun D hD => ?_)
        (hpair x z fun h => (by
          obtain ⟨B, hB⟩ := hYne
          exact (hY B hB).2.2 (h ▸ hz B hB)))
      obtain ⟨h3, h4⟩ := mem_filter.1 hD
      exact mem_filter.2 ⟨(mem_filter.1 h3).1, (hX D h3).2.1, h4⟩
    have h4 := card_filter_add_card_filter_not (s := X) fun B => z ∈ B
    omega
  push Not at hsX hsY
  have h1 := card_le_four hX hY hXY hYne hsY
  have h2 := card_le_four hY hX hYX hXne hsX
  omega

end TopComb.StableKneser
