module

public import TopComb.AlgebraicHelly.Color
public import TopComb.AlgebraicHelly.Discrete
import Mathlib.Algebra.Module.Submodule.Union

/-! # Orderability for finite point traces -/

@[expose] public section
noncomputable section
namespace TopComb.AlgebraicHelly
open Finset
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} {S : Set E}
  {k h : ℕ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem threshold (T : Finset E) (f : E → ℝ) (hf : Set.InjOn f ↑T)
    (hk : 0 < k) (K : Set E) (hp : Many ↑T k K) :
    ∃ b, Many ↑T k (K ∩ {x | f x ≤ b}) ∧
      (∀ a, Many ↑T k (K ∩ {x | f x ≤ a}) → b ≤ a) ∧
      #(T.filter fun x => x ∈ K ∧ f x ≤ b) = k := by
  let A := T.filter fun x => Many ↑T k (K ∩ {y | f y ≤ f x})
  have hx (B : Set E) (hm : Many ↑T k B) :
      ∃ x ∈ T, x ∈ B ∧ Many ↑T k (B ∩ {y | f y ≤ f x}) := by
    obtain ⟨w,hw,h⟩ := hm
    obtain ⟨x,hx,hmax⟩ := exists_max_image w f (card_pos.mp (hw.symm ▸ hk))
    exact ⟨x,(h x hx).1,(h x hx).2,w,hw,fun y hy =>
      ⟨(h y hy).1,(h y hy).2,hmax y hy⟩⟩
  obtain ⟨x,hx',_,hm⟩ := hx K hp
  obtain ⟨z,hz,hmin⟩ := exists_min_image A f ⟨x,mem_filter.mpr ⟨hx',hm⟩⟩
  obtain ⟨hz,hkz⟩ := mem_filter.mp hz
  have hle (a) (ha : Many ↑T k (K ∩ {x | f x ≤ a})) : f z ≤ a := by
    obtain ⟨y,hy,hy',h⟩ := hx _ ha
    exact (hmin y (mem_filter.mpr ⟨hy,many_mono (A := (K ∩ {x | f x ≤ a}) ∩ {x | f x ≤ f y})
      (fun _ h => ⟨h.1.1,h.2⟩) h⟩)).trans hy'.2
  refine ⟨_,hkz,hle,?_⟩
  let U := T.filter fun x => x ∈ K ∧ f x ≤ f z
  change #U = k
  obtain ⟨t,ht,hm⟩ := hkz
  have hsub : t ⊆ U := fun y hy => mem_filter.mpr (hm y hy)
  refine le_antisymm (le_of_not_gt fun h => ?_) (ht ▸ card_le_card hsub)
  obtain ⟨w,hw,hw'⟩ := exists_subset_card_eq
    (show k ≤ #(U.erase z) by
      by_cases hu : z ∈ U
      · rw [card_erase_of_mem hu]; omega
      rw [erase_eq_of_notMem hu]; omega)
  obtain ⟨y,hy,hmax⟩ := exists_max_image w f (card_pos.mp (hw'.symm ▸ hk))
  obtain ⟨hne,hy'⟩ := mem_erase.mp (hw hy)
  obtain ⟨hy',_,hyz⟩ := mem_filter.mp hy'
  have hzy : f z ≤ f y := by
    refine hle _ ⟨w,hw',fun u hu => ?_⟩
    obtain ⟨hu',hu'',_⟩ := mem_filter.mp (mem_erase.mp (hw hu)).2
    exact ⟨hu',hu'',hmax u hu⟩
  exact hne (hf hy' hz (le_antisymm hyz hzy))

theorem order_finite (T : Finset E) (hk : 0 < k) : Orderable (Many (T : Set E) k) := by
  let J := {u : ↥T × ↥T // u.1.val ≠ u.2.val}
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun u : J => u.val.1.val - u.val.2.val) (fun u => sub_ne_zero.mpr u.property)
  have hinj : Set.InjOn f ↑T := by
    intro x hx y hy he
    by_contra h
    exact hf ⟨(⟨x,hx⟩,⟨y,hy⟩),h⟩ (by simpa [sub_eq_zero] using he)
  let H := fun a => {x | f x ≤ a}
  have hc (a) : Convex ℝ (H a) := convex_halfSpace_le f.isLinear a
  intro A ha
  have h (K) (hK : K ∈ A) := threshold T f hinj hk K (ha K hK).2
  choose! τ hτ using h
  refine ⟨H,τ,fun _ _ h _ hx => le_trans hx h,hc,?_⟩
  intro K hK
  obtain ⟨hm,hl,he⟩ := hτ K hK
  refine ⟨hm,fun a hp _ hx => le_trans hx (hl a hp),?_⟩
  let W := T.filter fun x => x ∈ K ∧ f x ≤ τ K
  let D := convexHull ℝ (W : Set E)
  have hd : Convex ℝ D := convex_convexHull ..
  have hsub : D ⊆ K ∩ H (τ K) := convexHull_min
    (fun _ hx => (mem_filter.mp hx).2) ((ha K hK).1.inter (hc _))
  have hp : Many ↑T k D := ⟨W,he,fun x hx => ⟨(mem_filter.mp hx).1,subset_convexHull ℝ _ hx⟩⟩
  have hleast (B : Set E) (hb : B ⊆ K ∩ H (τ K)) (hc : Convex ℝ B) (ht : Many ↑T k B) :
      D ⊆ B := by
    obtain ⟨t,ht,h⟩ := ht
    have hs : t ⊆ W := fun x hx => mem_filter.mpr ⟨(h x hx).1,hb (h x hx).2⟩
    have he' := eq_of_subset_of_card_le hs (le_of_eq (he.trans ht.symm))
    refine convexHull_min (fun x hx => ?_) hc
    exact (h x (he'.symm ▸ (show x ∈ W from hx))).2
  refine ⟨D,⟨hsub,hd,hp,fun B hb hc ht =>
    Set.Subset.antisymm hb (hleast B (hb.trans hsub) hc ht)⟩,?_⟩
  exact fun B hb => (hb.2.2.2 D (hleast B hb.1 hb.2.1 hb.2.2.1) hd hp).symm

end TopComb.AlgebraicHelly
