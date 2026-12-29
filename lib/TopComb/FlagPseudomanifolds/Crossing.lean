module

public import TopComb.FlagPseudomanifolds.Stars

/-! # The cost of a crossing edge

C. A. Athanasiadis, arXiv:0807.4369.
-/

@[expose] public section
noncomputable section
namespace TopComb.FlagPseudomanifolds

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open scoped Classical

variable {ι : Type*} [DecidableEq ι] {m q : ℕ} {F : Finset (Finset ι)}
  {K : PreAbstractSimplicialComplex ι} {s t : Finset ι} {x y : ι}

variable [Fintype ι] {c : Finset ι → Prop}

omit [Fintype ι] in
private theorem count_pairs (F : Finset (Finset ι)) (x : ι) (s : Finset ι) :
    #{z ∈ s | {x,z} ∈ F} ≤ weight F x := by
  refine card_le_card_of_injOn (fun z => {x,z}) (fun z hz =>
    mem_filter.mpr ⟨(mem_filter.mp hz).2,by simp⟩) ?_
  intro u _ v _ h
  change ({x,u} : Finset ι) = {x,v} at h
  have h₁ : u = x ∨ u = v := by simpa using
    (show u ∈ ({x,v} : Finset ι) by rw [← h]; simp)
  have h₂ : v = x ∨ v = u := by simpa using
    (show v ∈ ({x,u} : Finset ι) by rw [h]; simp)
  grind

private theorem crossing_two (h : ClosedFlag K (2+q)) (hxy : {x,y} ∈ K) (hne : x ≠ y)
    (he : Local K 2 F c)
    (hs : ∀ s t, Node K 2 F s → Node K 2 F t → x ∈ s → y ∈ t → ¬(c s ↔ c t)) :
    2*q ≤ weight F x + weight F y := by
  let A := more K {x,y}
  have hb : 2*q ≤ #A := by
    have h0 := more_lower h (Or.inr hxy)
    rwa [card_pair hne,Nat.add_sub_cancel_left] at h0
  have hsub : A ⊆ A.filter (fun z => {x,z} ∈ F) ∪ A.filter (fun z => {y,z} ∈ F) := by
    intro z hz
    by_contra hn
    simp only [mem_union,mem_filter,hz,true_and,not_or] at hn
    obtain ⟨hz,hz'⟩ := mem_more.mp hz
    simp only [mem_insert,mem_singleton,not_or] at hz
    have ha : Node K 2 F {x,z} :=
      ⟨pair_mem hz' (by simp) (by simp),card_pair (Ne.symm hz.1),hn.1⟩
    have hb : Node K 2 F {y,z} :=
      ⟨pair_mem hz' (by simp) (by simp),card_pair (Ne.symm hz.2),hn.2⟩
    have e : ({x,z} ∪ {y,z} : Finset ι) = insert z {x,y} := by ext; simp; tauto
    apply hs _ _ ha hb (by simp) (by simp)
    apply he _ _ ha hb
    · rwa [e]
    · rw [e]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
  exact (hb.trans (card_le_card hsub)).trans ((card_union_le _ _).trans
    (Nat.add_le_add (count_pairs F x A) (count_pairs F y A)))

private theorem both (h : ClosedFlag K (m+q)) (hxy : {x,y} ∈ K) (hne : x ≠ y)
    (hm : 3 ≤ m) (hs : ∀ s ∈ supers K {x,y} m, s ∈ F) :
    (m-1)*q ≤ weight F x := by
  have hsub : supers K {x,y} m ⊆ F.filter (x ∈ ·) := by
    intro t ht
    exact mem_filter.mpr ⟨hs t ht,(mem_supers.mp ht).2.1 (by simp)⟩
  have h' := incidence_lower h (Or.inr hxy)
    (m := m) (by rw [card_pair hne]; omega) (by omega)
  rw [card_pair hne,Nat.add_sub_cancel_left] at h'
  exact (Nat.mul_le_mul (by omega : m-1 ≤ 2*(m-2)) (Nat.le_succ _)).trans
    (h'.trans (card_le_card hsub))

theorem crossing (h : ClosedFlag K (m+q)) (hm : 2 ≤ m) (he : Local K m F c)
    (hx : Label K m F c x) (hy : ¬Label K m F c y) (hxy : {x,y} ∈ K)
    (hs : ∀ s, Node K m F s → x ∈ s → (Label K m F c x ↔ c s)) :
    2*(m-1)*q ≤ weight F x + weight F y := by
  have hne : x ≠ y := by rintro rfl; contradiction
  rcases hm.eq_or_lt with rfl|hm
  · rw [show 2*(2-1) = 2 by decide]
    exact crossing_two h hxy hne he (fun s t ha hb ha' hb' hie =>
      hy ⟨t,hb,hb',hie.mp ((hs s ha ha').mp hx)⟩)
  have hbad : ∀ s ∈ supers K {x,y} m, s ∈ F := by
    intro s hss
    obtain ⟨ht,hle,hc⟩ := (mem_supers_pos (by omega : 0 < m)).mp hss
    by_contra hn
    have hn' : Node K m F s := ⟨ht,hc,hn⟩
    exact hy ⟨s,hn',hle (by simp),(hs s hn' (hle (by simp))).mp hx⟩
  rw [mul_assoc,two_mul]
  exact Nat.add_le_add (both h hxy hne hm hbad)
    (both h (by rwa [pair_comm]) hne.symm hm (by rwa [pair_comm]))

end TopComb.FlagPseudomanifolds
