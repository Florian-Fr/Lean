module

public import TopComb.MatroidBorsuk.Distance
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # A size bound for intersecting matroids without coloops -/

@[expose] public section

namespace TopComb.MatroidBorsuk

open Set Matroid
open scoped Classical

variable {α : Type*} [Fintype α] {M : Matroid α}

/-- The first part of a color is a minimum-size subset of the intersection
with a fixed basis. For each such subset `X` fix a basis missing a point of
`X`. The second part of the color is an index within this fixed basis. -/
theorem split_intersecting (hi : Intersecting M) (hn : ∀ e, ¬ M.IsColoop e) :
    Split M (2 ^ rank M * rank M) := by
  obtain ⟨B,hB⟩ := M.exists_isBase
  let b : Bases M := ⟨B,hB⟩
  obtain ⟨⟨P,Q⟩,_,hmin⟩ := Set.exists_min_image univ
    (fun z : Bases M × Bases M => (z.1.val ∩ z.2.val).ncard)
    finite_univ ⟨(b,b),mem_univ _⟩
  let s := (P.val ∩ Q.val).ncard
  have hs : 0 < s := (ncard_pos (toFinite _)).mpr (hi P Q)
  have hm (A D : Bases M) : s ≤ (A.val ∩ D.val).ncard := hmin (A,D) (mem_univ _)
  let W := {X : Set α | X ⊆ B ∧ X.ncard = s}
  have hw : W.ncard ≤ 2 ^ rank M := by
    rw [← card_base b, ← ncard_powerset]
    exact ncard_le_ncard fun _ h => h.1
  have miss (X : W) : ∃ A : Bases M, ¬ X.val ⊆ A.val := by
    obtain ⟨x,hx⟩ := (ncard_pos (toFinite X.val)).mp (by rw [X.property.2]; exact hs)
    by_contra! ha
    exact hn x (isColoop_iff_forall_mem_isBase.mpr fun A hA => ha ⟨A,hA⟩ hx)
  choose D hD using miss
  have pick (A : Bases M) : ∃ X : W, X.val ⊆ A.val := by
    obtain ⟨X,hX,he⟩ := exists_subset_card_eq (hm A b)
    exact ⟨⟨X,hX.trans inter_subset_right,he⟩, hX.trans inter_subset_left⟩
  choose X hX using pick
  have pick_extra (A : Bases M) :
      ∃ x : (D (X A)).val, x.val ∈ A.val ∧ x.val ∉ (X A).val := by
    have hnot : ¬ A.val ∩ (D (X A)).val ⊆ (X A).val := by
      intro h
      have he := eq_of_subset_of_ncard_le h
        ((X A).property.2.le.trans (hm _ _)) (toFinite _)
      exact hD _ (he.symm.subset.trans inter_subset_right)
    obtain ⟨x,⟨ha,hd⟩,hx⟩ := Set.not_subset.mp hnot
    exact ⟨⟨x,hd⟩,ha,hx⟩
  choose f hf hnot using pick_extra
  let e (Y : W) := Finite.equivFinOfCardEq ((Nat.card_coe_set_eq _).trans (card_base (D Y)))
  let c (A : Bases M) : W × Fin (rank M) := (X A,e _ (f A))
  have hn' : Nat.card (W × Fin (rank M)) ≤ 2 ^ rank M * rank M := by
    rw [Nat.card_prod,Nat.card_fin,Nat.card_coe_set_eq]
    exact Nat.mul_le_mul_right _ hw
  refine split_of_map hn' c fun A A' hc => ⟨P,Q,?_⟩
  have he : X A = X A' := congrArg Prod.fst hc
  let decode (z : W × Fin (rank M)) : α := ((e z.1).symm z.2).val
  have hx : (f A).val = (f A').val := by
    simpa only [decode,c,Equiv.symm_apply_apply] using congrArg decode hc
  have hsub : (X A).val ⊆ A.val ∩ A'.val :=
    subset_inter (hX A) (by rw [he]; exact hX A')
  have hgt := ncard_lt_ncard ((ssubset_iff_of_subset hsub).mpr
    ⟨(f A).val,⟨hf A,by rw [hx]; exact hf A'⟩,hnot A⟩) (toFinite _)
  rw [(X A).property.2] at hgt
  have h₁ := distance_add A A'
  have h₂ := distance_add P Q
  unfold s at hgt
  omega

theorem index_bound (r : ℕ) : 2^r * r ≤ 2^(r-2) * (r+2)^2 := by
  by_cases hr : 2 ≤ r
  · rw [← Nat.pow_sub_mul_pow 2 hr, mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  interval_cases r <;> decide

/-- **Theorem 1.3 with the no-coloop condition.** The bound does
not hold without this condition. Every pair of bases meets, and every element is avoided by at
least one basis. -/
theorem intersecting_bound (hi : Intersecting M) (hn : ∀ e, ¬ M.IsColoop e) :
    number M ≤ ((2^(rank M-2) * (rank M+2)^2 : ℕ) : ℕ∞) :=
  number_le.mpr ((split_intersecting hi hn).mono (index_bound _))

end TopComb.MatroidBorsuk
