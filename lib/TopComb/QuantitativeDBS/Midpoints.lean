module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic.Linarith

/-! # Counting distinct midpoints by a linear order -/

@[expose] public section
noncomputable section
namespace TopComb.QuantitativeDBS
open Finset
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem separating (s : Finset E) : ∃ f : E →ₗ[ℝ] ℝ, Set.InjOn f ↑s := by
  let J := {u : ↥s × ↥s // u.1.val ≠ u.2.val}
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun u : J => u.val.1.val - u.val.2.val) (fun u => sub_ne_zero.mpr u.property)
  refine ⟨f,?_⟩
  intro x hx y hy he
  by_contra h
  exact hf ⟨(⟨x,hx⟩,⟨y,hy⟩),h⟩ (by simpa [sub_eq_zero] using he)

theorem mid_sum (f : E →ₗ[ℝ] ℝ) (x y : E) :
    f (midpoint ℝ x y) + f (midpoint ℝ x y) = f x + f y := by
  rw [← map_add,midpoint_add_self,map_add]

private theorem mid_inj (x : E) : Function.Injective (midpoint ℝ x) := by
  intro y z he
  have h := midpoint_add_self ℝ x y
  rw [he,midpoint_add_self] at h
  exact add_left_cancel h.symm

/-- Pairing with the smallest and the largest element gives two lists of
midpoints with just one overlap when the endpoints are distinct. -/
theorem mid_bound {s t : Finset E} (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → midpoint ℝ x y ∈ t) :
    2 * #s ≤ #t + 3 := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨f,hf⟩ := separating s
  obtain ⟨a,ha,hmin⟩ := exists_min_image s f hne
  obtain ⟨b,hb,hmax⟩ := exists_max_image s f hne
  let u := (s.erase a).erase b
  let v := s.erase b
  let A := u.image (midpoint ℝ a)
  let B := v.image (midpoint ℝ b)
  have hd : Disjoint A B := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,he⟩ := mem_image.mp hz'
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    have hxs := (mem_erase.mp hx).2
    have hxb : f x < f b := lt_of_le_of_ne (hmax _ hxs) fun h => hne (hf hxs hb h)
    have he' := mid_sum f b y
    rw [he] at he'
    linarith only [he',mid_sum f a x,hmin y (mem_erase.mp hy).2,hxb]
  have hs : A ∪ B ⊆ t := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hxs⟩ := mem_erase.mp (mem_erase.mp hx).2
      exact h a ha x hxs hx.symm
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hxs⟩ := mem_erase.mp hx
      exact h b hb x hxs hx.symm
  have hcard := card_le_card hs
  rw [card_union_of_disjoint hd,card_image_of_injective _ (mid_inj a),
    card_image_of_injective _ (mid_inj b)] at hcard
  have hu : #s ≤ #u + 2 := by
    unfold u
    rw [card_erase_eq_ite,card_erase_of_mem ha]
    split <;> omega
  have hv : #s = #v + 1 := (card_erase_add_one hb).symm
  omega

end TopComb.QuantitativeDBS
