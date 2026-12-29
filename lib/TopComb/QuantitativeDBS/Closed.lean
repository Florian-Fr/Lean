module

public import TopComb.QuantitativeDBS.System
import Mathlib.Analysis.LocallyConvex.Separation

/-! # The extension to infinite families, arXiv:1405.2480 -/

@[expose] public section
noncomputable section
namespace TopComb.QuantitativeDBS
open Finset
open scoped Classical

open AlgebraicHelly
variable {n k h : ℕ} {I : Type}

/-- A coordinate as an affine row. -/
def coord (i : Fin n) : Row n :=
  (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).toContinuousAffineMap

/-- Constant affine row. -/
def fixed (c : ℝ) : Row n := ContinuousAffineMap.const ℝ _ c

theorem box (U : Set (Fin n → ℝ)) (hu : Bornology.IsBounded U) :
    ∃ A : Finset (Row n), U ⊆ cut half A ∧ IsCompact (cut half A) := by
  obtain ⟨r,hr⟩ := hu.subset_closedBall 0
  let b := max r 0
  have hb : 0 ≤ b := le_max_right ..
  let g := fun i : Fin n => coord i - fixed b
  let f := fun i : Fin n => fixed (-b) - coord i
  let A := univ.image g ∪ univ.image f
  have he : cut half A = Metric.closedBall 0 b := by
    ext x
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hb]
    constructor
    · intro h i
      rw [Real.norm_eq_abs,abs_le]
      have h₁ : -b - x i ≤ 0 := h _ (mem_union_right _ (mem_image_of_mem f (mem_univ i)))
      have h₂ : x i - b ≤ 0 := h _ (mem_union_left _ (mem_image_of_mem g (mem_univ i)))
      exact ⟨sub_nonpos.mp h₁,sub_nonpos.mp h₂⟩
    · intro h a ha
      rcases mem_union.mp ha with h'|h'
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h'
        exact sub_nonpos.mpr (le_trans (le_abs_self _) (by simpa using h i) : x i ≤ b)
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h'
        exact sub_nonpos.mpr (abs_le.mp (by simpa using h i : |x i| ≤ b)).1
  exact ⟨A,he.symm ▸ hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)),
    he.symm ▸ isCompact_closedBall _ _⟩

/-- Theorem 3. The same least constant as for rows works, even when the full
intersection is lattice-free. -/
theorem closed_family (U : I → Set (Fin n → ℝ)) (hc : ∀ i, Convex ℝ (U i))
    (hcl : ∀ i, IsClosed (U i)) (hb : ∃ i, Bornology.IsBounded (U i))
    (T : Finset (Fin n → ℝ)) (ht : #T = k) (he : points (⋂ i, U i) = T) :
    ∃ t : Finset I, #t ≤ number n k ∧ points (cut U t) = T := by
  obtain ⟨i,hi⟩ := hb
  obtain ⟨A,hA,hb⟩ := box (U i) hi
  have hf := discrete_grid (Set.Subset.refl (lattice n)) _ hb
  let W := hf.toFinset.filter fun x => x ∉ ⋂ j, U j
  have sep (x : W) : ∃ j, ∃ g : Row n, U j ⊆ half g ∧ x.val ∉ half g := by
    have hx := (mem_filter.mp x.property).2
    rw [Set.mem_iInter] at hx
    obtain ⟨j,hj⟩ := not_forall.mp hx
    obtain ⟨a,b,h₁,h₂⟩ := geometric_hahn_banach_closed_point (hc j) (hcl j) hj
    refine ⟨j,a.toContinuousAffineMap - fixed b,?_,?_⟩
    · intro y hy
      simpa [half,fixed] using sub_nonpos.mpr (h₁ _ hy).le
    · simpa [half,fixed] using h₂
  choose j g hg using sep
  let s := A.image (fun a => (i,a)) ∪ univ.image (fun x => (j x,g x))
  have hs (q : I × Row n) (hq : q ∈ s) : U q.1 ⊆ half q.2 := by
    rcases mem_union.mp hq with h|h
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact fun _ hx => hA hx a ha
    · obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact (hg x).1
  have hm : points (cut (half ∘ Prod.snd) s) = T := by
    rw [← he]
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      refine ⟨hx,?_⟩
      by_contra h
      have ha : x ∈ cut half A := fun a ha =>
        hx' (i,a) (mem_union_left _ (mem_image_of_mem (fun a => (i,a)) ha))
      let y : W := ⟨x,mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hx,ha⟩,h⟩⟩
      exact (hg y).2 (hx' (j y,g y)
        (mem_union_right _ (mem_image_of_mem (fun z => (j z,g z)) (mem_univ y))))
    · exact fun h => ⟨h.1,fun q hq => hs q hq (Set.mem_iInter.mp h.2 q.1)⟩
  obtain ⟨t,hts,hcard,hT⟩ := rows_number n k Prod.snd s T ht hm
  refine ⟨t.image Prod.fst,card_image_le.trans hcard,Set.Subset.antisymm ?_ ?_⟩
  · rw [← hT]
    exact fun _ hx => ⟨hx.1,fun q hq => hs q (hts hq)
      (hx.2 _ (mem_image_of_mem Prod.fst hq))⟩
  · rw [← he]
    exact fun _ hx => ⟨hx.1,fun q _ => Set.mem_iInter.mp hx.2 q⟩

end TopComb.QuantitativeDBS
