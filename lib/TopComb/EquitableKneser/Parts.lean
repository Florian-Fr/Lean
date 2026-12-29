module

public import TopComb.EquitableKneser.Prime

/-! # Colorful parts and the lower bound for prime uniformity -/

@[expose] public section

namespace TopComb.EquitableKneser

open Finset

variable {α β : Type*} [DecidableEq α] [Fintype α] {F : Set (Finset α)}
  {s : α → ℕ} {c : Finset α → β} {p k : ℕ}

/-- **Theorem 2**, with possibly overlapping parts for multiplicities above one.
Every transversal is an edge, and the colors in each part are distinct.
For unit multiplicities the parts are pairwise disjoint. -/
theorem colorful_parts (hp : p.Prime) (hs : ∀ x, s x < p)
    (hF : ∅ ∉ F) (hc : Proper p s F c) :
    ∃ R : Fin p → Finset (Finset α), (∀ i, ∀ E ∈ R i, E ∈ F) ∧
      (∑ i, #(R i)) = defect p s F ∧
      (∀ E : Fin p → Finset α, (∀ i, E i ∈ R i) → Admissible s E) ∧
      Balanced R ∧ (∀ i, Set.InjOn c (R i)) ∧
      (s = (fun _ => 1) → ∀ i j, i ≠ j → Disjoint (R i) (R j)) := by
  obtain ⟨A,R,ha,hr,he,hb,hi⟩ := rainbow_support hp hs hc
  refine ⟨R, fun i E hE => (hr i E hE).1, he, fun E hE =>
    ha.mono fun i => (hr i _ (hE i)).2, hb, hi, ?_⟩
  rintro rfl i j hij
  refine disjoint_left.mpr fun E h₁ h₂ => ?_
  have hem : E = ∅ := disjoint_self.mp ((admissible_one.mp ha i j hij).mono
    (hr _ _ h₁).2 (hr _ _ h₂).2)
  exact hF (hem ▸ (hr _ _ h₁).1)

/-- A color occurs on at most `p-1` parts, since otherwise some transversal
would be monochromatic. -/
theorem prime_bound (hp : p.Prime) (hs : ∀ x, s x < p) (hF : ∅ ∉ F)
    (h : Colorable p k s F) : defect p s F ≤ (p-1)*k := by
  obtain ⟨col,hk,hc⟩ := h
  obtain ⟨R,hR,he,ht,_,hi,_⟩ := colorful_parts hp hs hF hc
  let C (i) := (R i).image col
  have hmem (i) : C i ⊆ range k := by
    intro x hx
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (hk _ (hR _ _ hE))
  have hcount (x) : #{i | x ∈ C i} ≤ p-1 := by
    have hlt : #{i | x ∈ C i} < Fintype.card (Fin p) := by
      rw [card_lt_iff_ne_univ]
      intro hu
      have hx (i) : x ∈ C i := (mem_filter.mp (hu.symm ▸ mem_univ i :
        i ∈ univ.filter fun j => x ∈ C j)).2
      choose E hE hcol using fun i => mem_image.mp (hx i)
      obtain ⟨i,j,hij⟩ := hc E (fun i => hR i _ (hE i)) (ht E hE)
      exact hij ((hcol i).trans (hcol j).symm)
    rw [Fintype.card_fin] at hlt
    omega
  calc
    defect p s F = ∑ i, #(C i) := by
      rw [← he]
      exact sum_congr rfl fun i _ => (card_image_of_injOn (hi i)).symm
    _ = ∑ i, ∑ x ∈ range k, if x ∈ C i then 1 else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hmem i)]
    _ = ∑ x ∈ range k, #{i | x ∈ C i} := by
      rw [sum_comm]
      simp_rw [card_filter]
    _ ≤ ∑ _ ∈ range k, (p-1) := sum_le_sum fun x _ => hcount x
    _ = (p-1)*k := by simp [Nat.mul_comm]

end TopComb.EquitableKneser
