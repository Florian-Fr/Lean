module

public import TopComb.FlagPseudomanifolds.Cuts

/-! # Heavy vertices of a small family of deleted faces

C. A. Athanasiadis, arXiv:0807.4369.
-/

@[expose] public section
noncomputable section
namespace TopComb.FlagPseudomanifolds

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open scoped Classical

variable {ι : Type*} [DecidableEq ι] {m q : ℕ} {F : Finset (Finset ι)}
  {K : PreAbstractSimplicialComplex ι} {s t : Finset ι} {x y : ι}

/-- Number of removed faces containing `v`. -/
def weight (F : Finset (Finset ι)) (v : ι) := #(F.filter (v ∈ ·))

/-- A vertex at which the link has few enough deleted faces for induction. -/
def Light (F : Finset (Finset ι)) (m q : ℕ) (x : ι) := weight F x < 2*(m-1)*q

/-- Label of a vertex from its incident surviving faces. -/
def Label (K : PreAbstractSimplicialComplex ι) (m : ℕ) (F : Finset (Finset ι))
    (c : Finset ι → Prop) (x : ι) := ∃ s, Node K m F s ∧ x ∈ s ∧ c s

theorem sum_weight (F : Finset (Finset ι)) (s : Finset ι) :
    ∑ x ∈ s, weight F x = ∑ t ∈ F, #(s ∩ t) := by
  unfold weight
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← card_filter,filter_mem_eq_inter]

theorem exists_light (hm : 2 ≤ m) (hF : ∀ t ∈ F, #t = m) (hc : #F < 2*m*q)
    (hs : Node K m F s) : ∃ x ∈ s, Light F m q x := by
  by_contra! hn
  have hle (t) (ht : t ∈ F) : #(s ∩ t) ≤ m-1 := by
    have hne : ¬s ⊆ t := by
      intro h
      exact hs.2.2 ((eq_of_subset_of_card_le h (by rw [hs.2.1,hF t ht])).symm ▸ ht)
    have h := card_lt_card (show s ∩ t ⊂ s from ⟨inter_subset_left,fun h =>
      hne (h.trans inter_subset_right)⟩)
    rw [hs.2.1] at h
    omega
  have h : ∑ x ∈ s, weight F x < ∑ _ ∈ s, (2*(m-1)*q) := calc
    _ ≤ ∑ _ ∈ F, (m-1) := (sum_weight F s).trans_le (sum_le_sum hle)
    _ < _ := by
      simp only [sum_const,smul_eq_mul,hs.2.1]
      exact (Nat.mul_lt_mul_of_pos_right hc (by omega : 0 < m-1)).trans_eq (by ring)
  exact h.not_ge (sum_le_sum fun x hx => le_of_not_gt (hn x hx))

variable [Fintype ι]

private theorem small_cover_count (hm : 2 ≤ m) (_hq : 0 < q) {b : ℕ}
    (h : b * (2*(m-1)*q) < 2*m*q*m) : b ≤ m+1 := by
  by_contra! hn
  apply h.not_ge
  calc
    _ = m*m*(2*q) := by ring
    _ ≤ (m+2)*(m-1)*(2*q) := Nat.mul_le_mul_right _ (by
      have h' : m - 1 + 1 = m := by omega
      nlinarith)
    _ = (m+2)*(2*(m-1)*q) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hn

/-- A small vertex cover of all edges across a cut. Heavy vertices are
included. König's theorem bounds the remainder by disjoint crossing pairs. -/
theorem cover (hm : 2 ≤ m) (hq : 0 < q) (hF : ∀ t ∈ F, #t = m) (hc : #F < 2*m*q)
    (P : ι → Prop)
    (hcros : ∀ x y, Light F m q x → Light F m q y → P x → ¬P y → {x,y} ∈ K →
      2*(m-1)*q ≤ weight F x + weight F y) :
    ∃ H : Finset ι, #H ≤ m+1 ∧ (∀ x ∉ H, Light F m q x) ∧
      ∀ x y, x ∉ H → y ∉ H → x ≠ y → {x,y} ∈ K → (P x ↔ P y) := by
  let B := univ.filter fun x => ¬Light F m q x
  let E := univ.filter fun e : ι × ι =>
    Light F m q e.1 ∧ Light F m q e.2 ∧ P e.1 ∧ ¬P e.2 ∧ {e.1,e.2} ∈ K
  obtain ⟨R,S,u,v,hcover,hu,hv,hem⟩ := exists_lines_and_matching E
  let H := B ∪ (R ∪ S)
  have good (x) (hx : x ∉ H) : Light F m q x := by
    by_contra h
    exact hx (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hxy (x y) (hx : x ∉ H) (hy : y ∉ H) (he : {x,y} ∈ K) (hp : P x) : P y := by
    by_contra hn
    rcases hcover (x,y) (mem_filter.mpr ⟨mem_univ _,good x hx,good y hy,hp,hn,he⟩) with h|h
    · exact hx (mem_union_right _ (mem_union_left _ h))
    · exact hy (mem_union_right _ (mem_union_right _ h))
  refine ⟨H,?_,good,fun x y hx hy _ he =>
    ⟨hxy x y hx hy he,hxy y x hy hx (by rwa [pair_comm])⟩⟩
  have hem' i := (mem_filter.mp (hem i)).2
  let X := univ.image u
  let Y := univ.image v
  have hX (x) (hx : x ∈ X) : Light F m q x ∧ P x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨(hem' i).1,(hem' i).2.2.1⟩
  have hY (x) (hx : x ∈ Y) : Light F m q x ∧ ¬P x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨(hem' i).2.1,(hem' i).2.2.2.1⟩
  have hd : Disjoint X Y := disjoint_left.mpr fun z hx hy => (hY _ hy).2 (hX _ hx).2
  have hd' : Disjoint B (X ∪ Y) := by
    refine disjoint_left.mpr fun z hz hz' => (mem_filter.mp hz).2 ?_
    exact (mem_union.mp hz').elim (fun h => (hX z h).1) (fun h => (hY z h).1)
  let a := 2*(m-1)*q
  have h1 : (#B + (#R+#S))*a ≤ ∑ z ∈ B ∪ (X ∪ Y), weight F z := by
    rw [sum_union hd',sum_union hd,add_mul]
    apply add_le_add
    · rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun z hz => le_of_not_gt (mem_filter.mp hz).2
    · unfold X Y
      rw [sum_image hu.injOn,sum_image hv.injOn,← sum_add_distrib,
        show #R + #S = #(univ : Finset (R ⊕ S)) by simp,← smul_eq_mul,← sum_const]
      refine sum_le_sum fun i _ => ?_
      obtain ⟨h1,h2,h3,h4,h5⟩ := hem' i
      exact hcros _ _ h1 h2 h3 h4 h5
  have h2 : ∑ z ∈ B ∪ (X ∪ Y), weight F z ≤ #F*m := by
    rw [sum_weight,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun s hs => (card_le_card inter_subset_right).trans (hF s hs).le
  exact (card_union_le B _).trans ((Nat.add_le_add_left (card_union_le R S) _).trans
    (small_cover_count hm hq ((h1.trans h2).trans_lt (Nat.mul_lt_mul_of_pos_right hc (by omega)))))

end TopComb.FlagPseudomanifolds
