module

public import TopComb.AlgebraicHelly.Trace
import Mathlib.Analysis.LocallyConvex.Separation

/-! # From supporting inequalities to finite convex families -/

@[expose] public section
noncomputable section
namespace TopComb.AlgebraicHelly
open Finset
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} {S : Set E}
  {k h : ℕ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem many_mono {A B : Set E} (hab : A ⊆ B) (ha : Many S k A) : Many S k B := by
  obtain ⟨t,ht,hs⟩ := ha
  exact ⟨t,ht,fun x hx => ⟨(hs x hx).1,hab (hs x hx).2⟩⟩

/-- Each excluded point of a finite trace can be separated by one strict inequality. -/
theorem Packing.compact (hp : Packing S k h) (hs : DiscreteSet S)
    (K : Set E) (hc : Convex ℝ K) (hk : IsCompact K) (U : I → Set E) (s : Finset I)
    (hu : ∀ i ∈ s, Convex ℝ (U i)) (ht : ∀ t ⊆ s, #t ≤ h → Many S k (K ∩ cut U t)) :
    Many S k (K ∩ cut U s) := by
  let T := (hs K hk).toFinset
  let W := T.filter fun x => x ∉ cut U s
  have sep (y : W) : ∃ (i : I) (a : E →L[ℝ] ℝ) (u : ℝ), i ∈ s ∧
      (∀ x ∈ (S ∩ K) ∩ U i, a x < u) ∧ u < a y.val := by
    have h := (mem_filter.mp y.property).2
    change ¬ ∀ i ∈ s, y.val ∈ U i at h
    push Not at h
    obtain ⟨i,hi,hy⟩ := h
    have hn : y.val ∉ convexHull ℝ ((S ∩ K) ∩ U i) :=
      fun hm => hy (convexHull_min Set.inter_subset_right (hu i hi) hm)
    obtain ⟨a,u,ha,hu'⟩ := geometric_hahn_banach_closed_point (convex_convexHull ..)
      (((hs K hk).inter_of_left _).isCompact_convexHull ℝ).isClosed hn
    exact ⟨i,a,u,hi,fun x hx => ha x (subset_convexHull ℝ _ hx),hu'⟩
  choose i a u hi using sep
  have hb : Many S k (K ∩ {x | ∀ j ∈ univ, a j x < u j}) := by
    by_contra hn
    obtain ⟨m,_,hm,hm'⟩ := local_bound hs hp K hc hk a u univ hn
    have hm₁ : m.image i ⊆ s := by
      intro j hj
      obtain ⟨l,_,rfl⟩ := mem_image.mp hj
      exact (hi l).1
    obtain ⟨t,hte,hw⟩ := ht _ hm₁ (card_image_le.trans hm)
    refine hm' ⟨t,hte,fun x hx => ?_⟩
    obtain ⟨hx₁,hx₂,hx₃⟩ := hw x hx
    exact ⟨hx₁,hx₂,fun j hj => (hi j).2.1 x
      ⟨⟨hx₁,hx₂⟩,hx₃ _ (mem_image_of_mem i hj)⟩⟩
  obtain ⟨t,hte,hw⟩ := hb
  refine ⟨t,hte,fun x hx => ?_⟩
  obtain ⟨hx₁,hx₂,hx₃⟩ := hw x hx
  refine ⟨hx₁,hx₂,?_⟩
  by_contra hn
  let j : W := ⟨x,mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hx₁,hx₂⟩,hn⟩⟩
  exact (hi j).2.2.not_ge (hx₃ j (mem_univ _)).le

/-- Finitely many small subfamilies need only a common compact convex core. -/
theorem Packing.bound (hp : Packing S k h) (hs : DiscreteSet S) : Bound (Many S k) h := by
  intro I U s hc ht
  let V := s.powerset.filter fun t => #t ≤ h
  have hv (v : V) := ht v.val (mem_powerset.mp (mem_filter.mp v.property).1)
    (mem_filter.mp v.property).2
  unfold Many at hv
  choose w hw using hv
  let T := univ.biUnion w
  refine many_mono Set.inter_subset_right (hp.compact hs (convexHull ℝ (T : Set E))
    (convex_convexHull ..) (T.finite_toSet.isCompact_convexHull ℝ) U s hc ?_)
  intro t hts hle
  let v : V := ⟨t,mem_filter.mpr ⟨mem_powerset.mpr hts,hle⟩⟩
  refine ⟨w v,(hw v).1,fun x hx => ?_⟩
  have hx' := (hw v).2 x hx
  exact ⟨hx'.1,subset_convexHull ℝ (T : Set E)
    (mem_biUnion.mpr ⟨v,mem_univ v,hx⟩),hx'.2⟩

end TopComb.AlgebraicHelly
