module

public import TopComb.LogPath.Minimal

/-! # Bounds on cancellations under homogeneous changes of basis -/

@[expose] public section

noncomputable section

open TopComb.PathResolution
open TopComb.BigradedReduction (Grade)

namespace TopComb.LogPath

variable {J : Type} {d : J → ℤ} {b : J → Grade} {e : Vec J ≃ₗ[K] Vec J}

/-- Columns respect homological degree and are supported at their birth. -/
def Graded (d : J → ℤ) (b : J → Grade) (e : Vec J ≃ₗ[K] Vec J) : Prop :=
  ∀ i j, j ∈ (e (unit i)).support → d j = d i ∧ b j ≤ b i

theorem diagonal (he : Graded d b e) (hf : Graded d b e.symm)
    (hb : Function.Injective b) (i : J) : i ∈ (e (unit i)).support := by
  by_contra hn
  have h : e.symm (e (unit i)) i = 1 := by simp [unit]
  rw [expand (e (unit i)),map_sum,Finsupp.finsetSum_apply] at h
  refine zero_ne_one (Eq.trans (Finset.sum_eq_zero ?_).symm h)
  intro j hj
  by_contra hne
  have hji := (hf j i (Finsupp.mem_support_iff.mpr hne)).2
  exact hn (hb (le_antisymm (he i j hj).2 hji) ▸ hj)

theorem support_subset (he : Graded d b e) (hf : Graded d b e.symm)
    (hb : Function.Injective b) (v : Vec J)
    (ha : ∀ i ∈ v.support, ∀ j ∈ v.support, b i ≤ b j → i = j) :
    v.support ⊆ (e.symm v).support := by
  intro i hi
  rw [Finsupp.mem_support_iff,expand v,map_sum,Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem i hi]
  · exact Finsupp.mem_support_iff.mp (diagonal hf he hb i)
  · intro j hj hji
    by_contra hn
    exact hji (ha i hi j hj (hf j i (Finsupp.mem_support_iff.mpr hn)).2).symm

theorem entries_change [Finite J] {D : Vec J →ₗ[K] Vec J}
    (he : Graded d b e) (hf : Graded d b e.symm)
    (hb : Function.Injective b)
    (hd : ∀ a c, d a = d c → 0 < d a → b a ≤ b c → a = c)
    (hz : ∀ a, d a ≤ 0 → D (unit a) = 0)
    (ha : ∀ a, ∀ i ∈ (D (unit a)).support, ∀ j ∈ (D (unit a)).support,
      b i ≤ b j → i = j) :
    entries D ≤ entries (e.symm.toLinearMap.comp (D.comp e.toLinearMap)) := by
  unfold entries totalOf
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases h : d a ≤ 0
  · simp [hz a h,size]
  have hu : e (unit a) = unit a := by
    rw [expand (e (unit a)),Finset.sum_eq_single_of_mem a (diagonal he hf hb a)]
    intro j hj hne
    have hja := he a j hj
    exact (hne (hd j a hja.1 (hja.1.symm ▸ not_le.mp h) hja.2)).elim
  change size _ ≤ size (e.symm (D (e (unit a))))
  rw [hu]
  exact Finset.card_le_card (support_subset he hf hb _ (ha a))

end TopComb.LogPath
