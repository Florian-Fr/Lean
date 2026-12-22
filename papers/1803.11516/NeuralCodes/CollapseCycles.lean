module

public import NeuralCodes.CellStep
import Mathlib.Data.Finset.Grade

/-!
# Cycles and boundaries under free-pair collapses

At a free pair the coefficient of the lower face in a boundary is the coefficient
of the upper face up to sign. Subtracting one multiple of the upper boundary
thus moves a cycle onto the remaining complex. For a top-dimensional chain whose
boundary is already there, the upper coefficient must vanish.
-/

@[expose] public section

namespace NeuralCodes.Cells

open PreAbstractSimplicialComplex TopComb.SetChain Finsupp

variable {K L : Cx} {s t : Finset ℕ} {n : ℕ} {x : Chains}

theorem aug_down (K : Cx) : ∀ s ∈ aug K, ∀ t ⊆ s, t ∈ aug K := by
  rintro s (rfl | hs) t ht
  · exact Or.inl (Finset.subset_empty.mp ht)
  by_cases he : t = ∅
  · exact Or.inl he
  exact Or.inr ((K.isRelLowerSet_faces hs).2 ht (Finset.nonempty_iff_ne_empty.mpr he))

theorem supp_aug_mono (h : K ≤ L) (hx : supp ℤ (aug K) n x) :
    supp ℤ (aug L) n x := by
  apply (supp_iff ℤ).2
  intro t ht
  obtain ⟨hm, hc⟩ := (supp_iff ℤ).1 hx t ht
  exact ⟨Or.imp_right (fun h' => h h') hm, hc⟩

private theorem incidence_sq (h : s ⋖ t) : bdFace ℤ t s * bdFace ℤ t s = 1 := by
  obtain ⟨v, hv, rfl⟩ := h.exists_finset_erase
  have e : bdFace ℤ t (t.erase v) = sgn ℤ t v := by
    rw [bdFace_apply, Finset.sum_eq_single_of_mem v hv]
    · simp
    intro w hw hne
    exact ite_eq_right (mt (Finset.erase_inj t hw).mp hne)
  rw [e, sgn_sq]

private theorem free_boundary (hp : IsFreePair L s t) (hx : supp ℤ (aug L) n x) :
    bd ℤ x s = x t * bdFace ℤ t s := by
  have e : bd ℤ x = ∑ r ∈ x.support, x r • bdFace ℤ r := by
    conv_lhs => rw [← Finsupp.sum_single x]
    simp [Finsupp.sum, bd_single]
  rw [e, finsetSum_apply, Finset.sum_eq_single t]
  · rw [Finsupp.smul_apply, smul_eq_mul]
  · intro r hr hne
    have hL := ((supp_iff ℤ).1 hx r (mem_support_iff.mp hr)).1
    have h0 : bdFace ℤ r s = 0 := by
      rw [bdFace_apply]
      apply Finset.sum_eq_zero
      intro v hv
      refine ite_eq_right fun he => ?_
      have hl : r ∈ L := hL.resolve_left (Finset.nonempty_iff_ne_empty.mp ⟨v, hv⟩)
      have hs : s ⊂ r := he ▸ Finset.erase_ssubset hv
      exact hne ((hp.eq_lower_or_eq_upper hl hs.subset).resolve_left hs.ne.symm)
    rw [Finsupp.smul_apply, h0, smul_zero]
  · intro ht
    rw [notMem_support_iff.mp ht, zero_smul, Finsupp.zero_apply]

private theorem descend_support (hp : IsFreePair L s t) (hc : s ⋖ t)
    (hm : ∀ r, r ∈ K ↔ r ∈ L ∧ r ≠ s ∧ r ≠ t)
    (hx : supp ℤ (aug L) n x) (hs : x s = 0) (hb : bd ℤ x s = 0) :
    supp ℤ (aug K) n x := by
  have ht : x t = 0 := by
    rw [free_boundary hp hx] at hb
    rw [← mul_one (x t), ← incidence_sq hc, ← mul_assoc, hb, zero_mul]
  refine (supp_iff ℤ).2 fun r hr => ?_
  obtain ⟨hrL, he⟩ := (supp_iff ℤ).1 hx r hr
  refine ⟨Or.imp_right (fun h => (hm r).2 ⟨h, ?_, ?_⟩) hrL, he⟩
  · rintro rfl
    exact hr hs
  · rintro rfl
    exact hr ht

/-- A two-cycle differs from one on the collapsed complex by a boundary in the source. -/
theorem descend_cycle (h : L.CollapsesTo K) (hd : ∀ t ∈ L, t.card ≤ 4)
    (z : Chains) (hz : supp ℤ (aug L) 3 z) (hb : bd ℤ z = 0) :
    ∃ a u : Chains, supp ℤ (aug K) 3 a ∧ bd ℤ a = 0 ∧
      supp ℤ (aug L) 4 u ∧ z = a + bd ℤ u := by
  induction h using CollapsesTo.trans_induction_on generalizing z with
  | refl => exact ⟨z, 0, hz, hb, Submodule.zero_mem _, by simp⟩
  | @single L K h =>
    obtain ⟨s, t, hp, hc, hm⟩ := h.exists_pair
    let u : Chains := single t (z s * bdFace ℤ t s)
    have hu : supp ℤ (aug L) 4 u := by
      by_cases hs : z s = 0
      · rw [show u = 0 by simp [u, hs]]
        exact Submodule.zero_mem _
      have hcard : t.card = 4 := by
        obtain ⟨v, hv, rfl⟩ := hc.exists_finset_insert
        rw [Finset.card_insert_of_notMem hv, ((supp_iff ℤ).1 hz s hs).2]
      exact single_mem_supported ℤ _ ⟨Or.inr hp.upper_mem, hcard⟩
    have ha : supp ℤ (aug L) 3 (z - bd ℤ u) :=
      (supported ℤ ℤ (faces (aug L) 3)).sub_mem hz (supp_bd ℤ (aug_down L) hu)
    have hcycle : bd ℤ (z - bd ℤ u) = 0 := by rw [map_sub, hb, bd_bd, sub_zero]
    refine ⟨z - bd ℤ u, u, descend_support hp hc hm ha ?_ ?_, hcycle, hu,
      (sub_add_cancel _ _).symm⟩
    · rw [Finsupp.sub_apply, free_boundary hp hu, show u t = _ from single_eq_same,
        mul_assoc, incidence_sq hc, mul_one, sub_self]
    · rw [hcycle, Finsupp.zero_apply]
  | @trans L P K h₁ _ ih₁ ih₂ =>
    obtain ⟨y, u, hy, hby, hu, he⟩ := ih₁ hd z hz hb
    obtain ⟨a, v, ha, hba, hv, he'⟩ := ih₂ (fun t ht => hd t (h₁.le ht)) y hy hby
    refine ⟨a, v + u, ha, hba,
      (supported ℤ ℤ (faces (aug L) 4)).add_mem (supp_aug_mono h₁.le hv) hu, ?_⟩
    rw [he, he', map_add, add_assoc]

/-- A three-chain whose boundary lies in the collapsed complex is itself supported there. -/
theorem descend_boundary (h : L.CollapsesTo K) (hd : ∀ t ∈ L, t.card ≤ 4)
    (u : Chains) (hu : supp ℤ (aug L) 4 u) (hb : supp ℤ (aug K) 3 (bd ℤ u)) :
    supp ℤ (aug K) 4 u := by
  induction h using CollapsesTo.trans_induction_on with
  | refl => exact hu
  | @single L K h =>
    obtain ⟨s, t, hp, hc, hm⟩ := h.exists_pair
    apply descend_support hp hc hm hu
    · by_contra hne
      have := ((supp_iff ℤ).1 hu s hne).2
      have := Finset.card_lt_card hp.lower_ssubset_upper
      have := hd _ hp.upper_mem
      omega
    · by_contra hne
      have hs := ((supp_iff ℤ).1 hb s hne).1
      have hne' := (L.isRelLowerSet_faces hp.lower_mem).1.ne_empty
      exact ((hm s).1 (hs.resolve_left hne')).2.1 rfl
  | trans h₁ h₂ ih₁ ih₂ =>
    exact ih₂ (fun t ht => hd t (h₁.le ht)) (ih₁ hd hu (supp_aug_mono h₂.le hb)) hb

end NeuralCodes.Cells
