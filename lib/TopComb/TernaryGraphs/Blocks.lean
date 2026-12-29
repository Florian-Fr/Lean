module

public import TopComb.TernaryGraphs.Diagram

/-! # Degree propagation on a set of vertices (arXiv:2011.10939, Claim 3.3 and Lemma 3.5) -/

@[expose] public section

namespace TopComb.TernaryGraphs.Diagram
open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D : Diagram G}
  {U X Y : Finset V} {a b : ℤ} {t : ℕ}

/-- Mixed entries of rows below `t` vanish. -/
def Below (D : Diagram G) (U : Finset V) (t : ℕ) : Prop :=
  ∀ X ⊆ U, ∀ Y ⊆ U, X.Nonempty → Y.Nonempty → Disjoint X Y →
    #X + #Y < t → D.val X Y = -1

theorem pure_entries (h : Below D U t) (hs : ∀ v ∈ U, D.l v = a ∧ D.b v = b)
    (hX : X ⊆ U) (hne : X.Nonempty) (ht : #X < t) :
    0 ≤ D.val X ∅ ∧ D.val X ∅ = a + 1 - #X ∧ 0 ≤ D.val ∅ X ∧ D.val ∅ X = b := by
  induction X using Finset.induction_on with
  | empty => simp at hne
  | @insert x X hx ih =>
    obtain ⟨hxU, hX⟩ := insert_subset_iff.mp hX
    rw [card_insert_of_notMem hx] at ht ⊢
    rcases X.eq_empty_or_nonempty with rfl | hn
    · obtain ⟨ha, hb⟩ := hs x hxU
      have := D.first x
      unfold l at ha
      unfold Diagram.b at hb
      simp only [card_empty, Nat.cast_add, Nat.cast_zero, Nat.cast_one]
      exact ⟨this.1, by rw [← ha]; simp, this.2, hb⟩
    obtain ⟨hp, he, hp', he'⟩ := ih hX hn (by omega)
    have hl := D.tri X ∅ (.inl hn) x hx (notMem_empty _)
    have hd := D.tri ∅ X (.inr hn) x (notMem_empty _) hx
    have h₁ := h X hX {x} (singleton_subset_iff.mpr hxU) hn (singleton_nonempty _)
      (disjoint_singleton_right.mpr hx) (by simpa using ht)
    have h₂ := h {x} (singleton_subset_iff.mpr hxU) X hX (singleton_nonempty _) hn
      (disjoint_singleton_left.mpr hx) (by simpa [add_comm] using ht)
    change D.val X (insert x ∅) = -1 at h₁
    change D.val (insert x ∅) X = -1 at h₂
    unfold Legal at *
    omega

theorem low_end (h : Below D U t) (hs : ∀ v ∈ U, D.l v = a ∧ D.b v = b)
    (hX : X ⊆ U) (hY : Y ⊆ U) (hx : X.Nonempty) (hy : Y.Nonempty) (hd : Disjoint X Y)
    (ht : #X + #Y = t) (hm : D.val X Y ≠ -1) : D.val X Y = b - 1 := by
  induction X using Finset.induction_on generalizing Y with
  | empty => simp at hx
  | @insert x X hx' ih =>
    obtain ⟨hxU, hX⟩ := insert_subset_iff.mp hX
    obtain ⟨hxY, hd⟩ := disjoint_insert_left.mp hd
    rw [card_insert_of_notMem hx'] at ht
    rcases X.eq_empty_or_nonempty with rfl | hn
    · obtain ⟨-, -, hp, he⟩ := pure_entries h hs hY hy (by omega)
      have hl := D.tri ∅ Y (.inr hy) x (notMem_empty _) hxY
      unfold Legal at hl
      omega
    have hl := D.tri X Y (.inl hn) x hx' hxY
    have hz := h X hX Y hY hn hy hd (by omega)
    have he : D.val (insert x X) Y = D.val X (insert x Y) := by unfold Legal at hl; omega
    rw [he] at hm ⊢
    exact ih hX (insert_subset hxU hY) hn (insert_nonempty _ _)
      (disjoint_insert_right.mpr ⟨hx', hd⟩) (by rw [card_insert_of_notMem hxY]; omega) hm

theorem high_end (h : Below D U t) (hs : ∀ v ∈ U, D.l v = a ∧ D.b v = b)
    (hX : X ⊆ U) (hY : Y ⊆ U) (hx : X.Nonempty) (hy : Y.Nonempty) (hd : Disjoint X Y)
    (ht : #X + #Y = t) (hm : D.val X Y ≠ -1) : D.val X Y = a + 2 - t := by
  induction Y using Finset.induction_on generalizing X with
  | empty => simp at hy
  | @insert y Y hy' ih =>
    obtain ⟨hyU, hY⟩ := insert_subset_iff.mp hY
    obtain ⟨hyX, hd⟩ := disjoint_insert_right.mp hd
    rw [card_insert_of_notMem hy'] at ht
    rcases Y.eq_empty_or_nonempty with rfl | hn
    · obtain ⟨hp, he, -⟩ := pure_entries h hs hX hx (by omega)
      have hl := D.tri X ∅ (.inl hx) y hyX (notMem_empty _)
      rw [card_empty] at ht
      unfold Legal at hl
      omega
    have hl := D.tri X Y (.inl hx) y hyX hy'
    have hz := h X hX Y hY hx hn hd (by omega)
    have he : D.val X (insert y Y) = D.val (insert y X) Y := by unfold Legal at hl; omega
    rw [he] at hm ⊢
    exact ih (insert_subset hyU hX) hY (insert_nonempty _ _) hn
      (disjoint_insert_left.mpr ⟨hy', hd⟩) (by rw [card_insert_of_notMem hyX]; omega) hm

/-- A block whose first deletion degree is at least one above its first link degree.
In the case of equality the pair links must all carry homology. -/
theorem block (hU : U.Nonempty) (hs : ∀ v ∈ U, D.l v = a ∧ D.b v = b)
    (hab : a + 1 ≤ b) (hp : a + 1 = b → ∀ x ∈ U, ∀ y ∈ U, D.pair x y ≠ -1) :
    0 ≤ D.val ∅ U := by
  have hall (t) : Below D U t := by
    induction t with
    | zero => intro X _ Y _ _ _ _; omega
    | succ t ih =>
      intro X hX Y hY hx hy hd ht
      by_contra hm
      have he : #X + #Y = t := by
        have : ¬ #X + #Y < t := fun h => hm (ih X hX Y hY hx hy hd h)
        omega
      have hl := low_end ih hs hX hY hx hy hd he hm
      have hu := high_end ih hs hX hY hx hy hd he hm
      have hx' := card_pos.mpr hx
      have hy' := card_pos.mpr hy
      obtain ⟨x, rfl⟩ := card_eq_one.mp (show #X = 1 by omega)
      obtain ⟨y, rfl⟩ := card_eq_one.mp (show #Y = 1 by omega)
      have hn := hp (by omega) x (singleton_subset_iff.mp hX) y (singleton_subset_iff.mp hY)
      have hxy : x ≠ y := by simpa using hd
      have hl' := D.link_pair hxy
      have hx'' : 0 ≤ D.l x := (D.first x).1
      unfold Legal at hl'
      omega
  exact (pure_entries (hall (#U + 1)) hs (Subset.refl _) hU (by omega)).2.2.1

end TopComb.TernaryGraphs.Diagram
