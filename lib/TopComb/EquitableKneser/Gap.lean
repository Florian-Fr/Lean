module

public import TopComb.EquitableKneser.Comparison
public import TopComb.Kneser.AlternationNumber

/-!
# Unbounded improvement

Complete bipartite graphs with one large side suffice to separate the
equitable bound from both the ordinary defect and alternation bounds.
Four available labels allow alternating labels on each side in every order.
-/

@[expose] public section

namespace TopComb.EquitableKneser

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α] {r : ℕ}

/-- The edges of the complete bipartite graph across a cut. -/
def cutEdges (U : Finset α) : Set (Finset α) :=
  {E | ∃ x ∈ U, ∃ y ∉ U, E = {x,y}}

theorem cut_equitable (U : Finset α) (hsize : r * (#Uᶜ + 1) ≤ #U) :
    Fintype.card α - #U ≤ equitableDefect r (cutEdges U) := by
  have hF : ∅ ∉ cutEdges U := by
    rintro ⟨x,_,y,_,hxy⟩
    exact (insert_ne_empty x {y}) hxy.symm
  obtain ⟨A,hA,he⟩ := maximal r (fun _ => 1) hF
  rw [← defect_one, defect, ← he]
  simp only [sum_const, card_univ, smul_eq_mul, mul_one]
  apply Nat.sub_le_sub_left
  by_cases hall : ∀ i, A i ⊆ U
  · rw [← card_biUnion (fun i _ j _ h => admissible_one.mp hA.1 i j h)]
    exact card_le_card (biUnion_subset.mpr fun i _ => hall i)
  push Not at hall
  obtain ⟨i,hi⟩ := hall
  obtain ⟨y,hy,hyn⟩ := not_subset.mp hi
  have hsub : A i ⊆ Uᶜ := by
    intro x hx
    exact mem_compl.mpr fun h => hA.2.2 i _ ⟨x,h,y,hyn,rfl⟩
      (insert_subset hx (singleton_subset_iff.mpr hy))
  have hle : (∑ j, #(A j)) ≤ ∑ _ : Fin r, (#Uᶜ + 1) :=
    sum_le_sum fun j _ => (hA.2.1 j i).trans (Nat.add_le_add_right (card_le_card hsub) 1)
  simpa using hle.trans (by simpa using hsize : (∑ _ : Fin r, (#Uᶜ + 1)) ≤ #U)

theorem cut_alternation (hr : 4 ≤ r) (U : Finset α) :
    Fintype.card α ≤ alternationNumber r 0 (cutEdges U) := by
  obtain ⟨ord,hle⟩ := exists_linearOrder_orderAlternation_le r 0 (cutEdges U)
  let e : α ≃o Fin (Fintype.card α) := (Fintype.orderIsoFinOfCardEq α rfl).symm
  let c (x : α) : Fin r :=
    ⟨(e x).val % 2 + (if x ∈ U then 0 else 2), by split <;> omega⟩
  let A (i) := univ.filter fun x => c x = i
  have hm (i x) : x ∈ A i ↔ c x = i := by simp [A]
  have hd (i j) (hij : i ≠ j) : Disjoint (A i) (A j) :=
    disjoint_left.mpr fun _ hx hy => hij (((hm _ _).mp hx).symm.trans ((hm _ _).mp hy))
  have hpar (x y) (hh : c x = c y) : (e x).val % 2 = (e y).val % 2 ∧ (x ∈ U ↔ y ∈ U) := by
    have hc := congrArg Fin.val hh
    simp only [c] at hc
    split_ifs at hc <;> simp_all only [iff_self, and_true] <;> omega
  have hsum : (∑ i, #(A i)) = Fintype.card α := by
    rw [← card_biUnion (fun i _ j _ h => hd i j h)]
    have hall : univ.biUnion A = univ :=
      eq_univ_of_forall fun x => mem_biUnion.mpr ⟨c x,mem_univ _,(hm _ _).mpr rfl⟩
    rw [hall,card_univ]
  apply le_trans _ hle
  rw [← hsum]
  refine sum_card_le_orderAlternation ⟨hd,?_⟩
    ((familyColorable_zero_iff_avoids (by omega)).mpr ?_)
  · intro i a ha b hb hab
    have ca := (hm _ _).mp ha
    have cb := (hm _ _).mp hb
    have hpar' := (hpar a b (ca.trans cb.symm)).1
    have hab' : (e a).val < (e b).val := e.lt_iff_lt.mpr hab
    let z := e.symm ⟨(e a).val + 1, by omega⟩
    have hz : (e z).val = (e a).val + 1 := by simp [z]
    refine ⟨c z, fun h => ?_, z, (hm _ _).mpr rfl, e.lt_iff_lt.mp ?_, e.lt_iff_lt.mp ?_⟩
    · have := (hpar a z (ca.trans h.symm)).1
      omega
    · exact Fin.lt_def.mpr (by omega)
    · exact Fin.lt_def.mpr (by omega)
  · rintro i _ ⟨x,hx,y,hy,rfl⟩ hs
    have h₁ := (hm i x).mp (hs (by simp))
    have h₂ := (hm i y).mp (hs (by simp))
    exact hy ((hpar x y (h₁.trans h₂.symm)).2.mp hx)

/-- For every fixed `r ≥ 4`, the equitable lower bound can be arbitrarily
large while both the colorability defect and the alternation bound are zero. -/
theorem unbounded_gap (hr : 4 ≤ r) (t : ℕ) :
    ∃ (n : ℕ) (F : Set (Finset (Fin n))), ∅ ∉ F ∧
      t ≤ equitableDefect r F ⌈/⌉ (r-1) ∧
      colorabilityDefect r F = 0 ∧ n - alternationNumber r 0 F = 0 := by
  let v := (r-1)*t
  let u := r*(v+1)
  let n := u+v
  obtain ⟨U,_,hu⟩ := exists_subset_card_eq
    (show u ≤ #(univ : Finset (Fin n)) by simp [n])
  have hv : #Uᶜ = v := by rw [card_compl,hu,Fintype.card_fin]; unfold n; omega
  let F := cutEdges U
  have he : v ≤ equitableDefect r F := by
    have h := cut_equitable (r := r) U (by rw [hu,hv])
    rw [Fintype.card_fin,hu] at h
    simpa only [n,Nat.add_sub_cancel_left] using h
  have halt : n ≤ alternationNumber r 0 F := by
    simpa using cut_alternation hr U
  refine ⟨n,F,?_,?_,?_, Nat.sub_eq_zero_of_le halt⟩
  · rintro ⟨x,_,y,_,hxy⟩
    exact (insert_ne_empty x {y}) hxy.symm
  · have hm : 0 < r-1 := by omega
    apply Nat.le_of_mul_le_mul_left _ hm
    exact he.trans ((ceilDiv_le_iff_le_mul hm).mp le_rfl)
  · have h := colorabilityDefect_le_card_sub_alternationNumber
      (F := F) (show 0 < r by omega)
    rw [Fintype.card_fin] at h
    omega

end TopComb.EquitableKneser
