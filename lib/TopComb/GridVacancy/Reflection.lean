module

public import TopComb.GridVacancy.Profile

/-!
# Reflection within the carrier edge

On a two-vertex support, replacing the two masses by their complements
reverses the edge parameter and preserves off-diagonal products.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Finset
open scoped Classical

namespace TopComb.GridVacancy

variable {V : Type} {K : AbstractSimplicialComplex V} {α : Type} {n m : ℕ}

/-- The dimension bound for a simplicial graph. -/
def Thin (K : AbstractSimplicialComplex V) := ∀ s ∈ K, s.card ≤ 2

/-- Zero outside the support, complementary mass on the support. -/
def rest (x : K.Realization) (v : V) : ℝ :=
  if x.val v = 0 then 0 else 1-x.val v

variable [Fintype V]

theorem sum_rest (x : K.Realization) :
    ∑ v, rest x v = (x.val.support.card : ℝ) - 1 := by
  have h : ∑ v ∈ x.val.support, rest x v = ∑ v, rest x v :=
    Fintype.sum_subset fun v hv => Finsupp.mem_support_iff.mpr
      (fun he => hv (by simp [rest,he]))
  rw [← h]
  calc
    _ = ∑ v ∈ x.val.support, (1 - x.val v) := sum_congr rfl fun v hv => by
      rw [rest,ite_eq_right (Finsupp.mem_support_iff.mp hv)]
    _ = _ := by
      rw [sum_sub_distrib,show ∑ v ∈ x.val.support, x.val v = 1 from Realization.sum_eq_one K x]
      simp

theorem vertex_rest (h : Thin K) (x : K.Realization)
    (hx : x.val.support.card ≠ 2) (v : V) : rest x v = 0 := by
  have hc := h _ (K.support_mem x)
  obtain ⟨u,hu⟩ := active x
  have hp := card_pos.mpr ⟨u,Finsupp.mem_support_iff.mpr hu⟩
  have hs := sum_rest x
  rw [show x.val.support.card = 1 by omega,Nat.cast_one,sub_self] at hs
  refine (sum_eq_zero_iff_of_nonneg ?_).mp hs v (mem_univ _)
  intro w _
  unfold rest
  split
  · exact le_rfl
  exact sub_nonneg.mpr (Realization.le_one K x w)

theorem reflects (x : K.Realization) (h : x.val.support.card = 2) :
    ∃ y : K.Realization, ∀ v, y.val v = rest x v := by
  apply realize x
  · intro v
    unfold rest
    split
    · exact le_rfl
    exact sub_nonneg.mpr (Realization.le_one K x v)
  · rw [sum_rest,h]
    norm_num
  · intro v hv
    simp [rest,hv]

omit [Fintype V] in
theorem rest_pair (h : Thin K) (x : K.Realization) {v w : V} (hne : v ≠ w) :
    rest x v * rest x w = x.val v * x.val w := by
  by_cases hv : x.val v = 0
  · simp [rest,hv]
  by_cases hw : x.val w = 0
  · simp [rest,hw]
  have he : ({v,w} : Finset V) = x.val.support := eq_of_subset_of_card_le
    (insert_subset (Finsupp.mem_support_iff.mpr hv)
      (singleton_subset_iff.mpr (Finsupp.mem_support_iff.mpr hw)))
    ((h _ (K.support_mem x)).trans_eq (card_pair hne).symm)
  have hu : ∑ u ∈ x.val.support, x.val u = 1 := Realization.sum_eq_one K x
  rw [← he,sum_pair hne] at hu
  simp only [rest,ite_eq_right hv,ite_eq_right hw]
  rw [show 1-x.val v = x.val w by linarith,show 1-x.val w = x.val v by linarith,mul_comm]

end TopComb.GridVacancy
