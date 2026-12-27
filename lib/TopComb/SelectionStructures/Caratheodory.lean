module

public import TopComb.SelectionStructures.Helly
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Carathéodory's theorem for selection structures

* `IsSelectionStructure.exists_zero_mem_convexHull`: let `(K, L)` be a `d`-admissible selection
  structure on the finite set `W`, and let `X w`, `w ∈ W`, be finite sets in a real normed space of
  dimension `d` such that `0 ∈ conv ⋃ X w`, `w ∈ W'`, for every `W'` whose complement is not in `L`.
  Then there are a face `I` of `K` and points `x w ∈ X w`, `w ∈ I`, with `0 ∈ conv {x w | w ∈ I}`.

This is Theorem 5 of P. Soberón, *KKM theorems and discrete geometry beyond matroids*,
arXiv:2606.16832. In this module it is the theorem of Helly type
`IsSelectionStructure.exists_image_mem_notMem` for the expansion of `K` by the sets `X w` and the
nerve of the open half-spaces `{f | f x > 0}` in the dual space, for `w ∈ W` and `x ∈ X w`: some of
these half-spaces have a common point if and only if `0` is not in the convex hull of their points
`x`.
-/

@[expose] public section

open Module Set TopComb.Leray

namespace TopComb.SelectionStructures

/-- **Carathéodory's theorem for selection structures** (Theorem 5 of P. Soberón, *KKM theorems and
discrete geometry beyond matroids*, arXiv:2606.16832). Let `(K, L)` be a `d`-admissible selection
structure on the finite set `W` and let `X w`, `w ∈ W`, be finite sets in a real normed space of
dimension `d`. If `0` is in the convex hull of the union of the sets `X w`, `w ∈ W'`, for every `W'`
whose complement is not in `L`, then there are a face `I` of `K` and points `x w ∈ X w` such that
`0` is in the convex hull of the points `x w`, `w ∈ I`. The sets `X w` may be empty. -/
theorem IsSelectionStructure.exists_zero_mem_convexHull {W : Type*} [Fintype W] [DecidableEq W]
    {K : PreAbstractSimplicialComplex W} {L : Set (Finset W)} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (h : IsSelectionStructure (finrank ℝ E) K L)
    {X : W → Set E} (hX : ∀ w, (X w).Finite)
    (hL : ∀ W' : Finset W, W'ᶜ ∉ L → (0 : E) ∈ convexHull ℝ (⋃ w ∈ W', X w)) :
    ∃ I ∈ K, ∃ x : W → E, (∀ w ∈ I, x w ∈ X w) ∧ (0 : E) ∈ convexHull ℝ (x '' (I : Set W)) := by
  classical
  let V := Σ w, X w
  have : ∀ w, Finite (X w) := fun w => (hX w).to_subtype
  have := Fintype.ofFinite V
  obtain ⟨o⟩ := exists_linearOrder V
  let H : V → Set (E →L[ℝ] ℝ) := fun v => {f | 0 < f v.2}
  have hH : ∀ v, Convex ℝ (H v) := fun v =>
    (convex_Ioi (0 : ℝ)).linear_preimage (ContinuousLinearMap.apply ℝ ℝ (v.2 : E)).toLinearMap
  have hdim : finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq
  have hLer := isLeray_nerveFaces_of_convex ℚ hH
  rw [hdim] at hLer
  obtain ⟨τ, hτK, hτi, hτ⟩ := h.exists_image_mem_notMem (V := V) Sigma.fst (isLowerSet_nerveFaces H)
    ⟨∅, 0, by simp⟩ hLer fun σ hσ => by
      by_contra hσL
      obtain ⟨f, hf⟩ := hσ
      rw [mem_iInter₂] at hf
      have h0 := hL (σᶜ.image Sigma.fst)ᶜ (by
        rw [compl_compl]
        convert hσL)
      have hsub : convexHull ℝ (⋃ w ∈ (σᶜ.image Sigma.fst)ᶜ, X w) ⊆ {x | 0 < f x} := by
        refine convexHull_min (fun x hx => ?_)
          ((convex_Ioi (0 : ℝ)).linear_preimage f.toLinearMap)
        obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
        refine hf ⟨w, x, hxw⟩ ?_
        by_contra hxσ
        exact Finset.mem_compl.1 hw
          (Finset.mem_image.2 ⟨⟨w, x, hxw⟩, Finset.mem_compl.2 hxσ, rfl⟩)
      have := hsub h0
      simp at this
  -- the points of `τ` as a function on its sources
  have hx : ∀ w, ∃ x : E, ∀ v ∈ τ, v.1 = w → (v.2 : E) = x := by
    intro w
    by_cases hw : ∃ v ∈ τ, v.1 = w
    · obtain ⟨v, hv, rfl⟩ := hw
      exact ⟨v.2, fun v' hv' hvv => by rw [hτi hv' hv hvv]⟩
    · exact ⟨0, fun v hv hvw => absurd ⟨v, hv, hvw⟩ hw⟩
  choose x hx using hx
  refine ⟨_, hτK, x, fun w hw => ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    rw [← hx _ v hv rfl]
    exact v.2.2
  · by_contra h0
    have hfin : (x '' ((τ.image Sigma.fst : Finset W) : Set W)).Finite := toFinite _
    obtain ⟨f, u, hu, hfu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed h0
    rw [map_zero] at hu
    refine hτ ⟨f, mem_iInter₂.2 fun v hv => ?_⟩
    refine hu.trans (hfu _ (subset_convexHull ℝ _ ⟨v.1, ?_, (hx _ v hv rfl).symm⟩))
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv)

end TopComb.SelectionStructures
