module

public import TopComb.AlgebraicHelly.Basic
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! # Projecting a critical family onto a quotient -/

@[expose] public section
noncomputable section
namespace TopComb.AlgebraicHelly
open Finset
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} {S : Set E}
  {k h : ℕ}
open Filter Topology Module

theorem span_interior [FiniteDimensional ℝ E] (hc : Convex ℝ S)
    (p : E) (hp : p ∈ S) (ht : Submodule.span ℝ {x | x + p ∈ S} = ⊤) :
    (interior S).Nonempty := by
  rw [hc.interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E ⟨p,hp⟩,
    vectorSpan_eq_span_vsub_set_right ℝ hp]
  have h : (fun x => x -ᵥ p) '' S = {x | x + p ∈ S} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · exact fun hx => ⟨x+p,hx,add_sub_cancel_right ..⟩
  rwa [h]

theorem span_subtype {W : Submodule ℝ E} (hs : W = Submodule.span ℝ S) :
    Submodule.span ℝ (W.subtype ⁻¹' S) = ⊤ := by
  apply Submodule.map_injective_of_injective W.subtype_injective
  rw [Submodule.map_subtype_top,Submodule.map_span]
  have he : W.subtype '' (W.subtype ⁻¹' S) = S := by
    refine Set.image_preimage_eq_of_subset ?_
    exact fun x hx => ⟨⟨x,hs.symm ▸ Submodule.subset_span hx⟩,rfl⟩
  rw [he,← hs]

private theorem mix (t : ℝ) (u v x : E) :
    (t / (1+t)) • x + (1 / (1+t)) • (u + t • (v - x)) =
      (t / (1+t)) • v + (1 / (1+t)) • u := by
  module

/-- If the projected interiors intersect, a small common step from a relative
interior point in the direction of a lifted intersection meets all interiors. -/
theorem lift_intersection (U : I → Set E) (s : Finset I) (hc : ∀ i ∈ s, Convex ℝ (U i))
    (W : Submodule ℝ E) (p : E)
    (h : (interior {w : W | (w : E) + p ∈ cut U s}).Nonempty)
    (hi : (⋂ i ∈ s, W.mkQ '' interior (U i)).Nonempty) :
    (cut (interior ∘ U) s).Nonempty := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨q,hq⟩ := hi
  obtain ⟨v,rfl⟩ := W.mkQ_surjective q
  have hpre (i : s) : ∃ x ∈ interior (U i), v - x ∈ W := by
    obtain ⟨x,hx,he⟩ := Set.mem_iInter₂.mp hq i i.property
    exact ⟨x,hx,(Submodule.Quotient.eq W).mp he.symm⟩
  choose x hx hd using hpre
  let d (i) : W := ⟨v - x i,hd i⟩
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, ((w + t • d i : W) : E) + p ∈ cut U s := by
    apply eventually_all.mpr
    intro i
    have ht : Tendsto (fun t : ℝ => w + t • d i) (𝓝[>] 0) (𝓝 w) := by
      have hcont : Continuous (fun t : ℝ => w + t • d i) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using (hcont.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    exact ht (mem_interior_iff_mem_nhds.mp hw)
  obtain ⟨t,h₁,h₂⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht : 0 < t := h₂
  refine ⟨(t / (1+t)) • v + (1 / (1+t)) • ((w : E) + p),fun i hi => ?_⟩
  let j : s := ⟨i,hi⟩
  have ha : (w : E) + p + t • (v - x j) ∈ U i := by
    simpa [d,add_right_comm] using h₁ j i hi
  apply (hc i hi).openSegment_interior_self_subset_interior (hx j) ha
  exact ⟨_,_,div_pos ht (by positivity),div_pos one_pos (by positivity),
    by rw [← add_div,add_comm t,div_self (by positivity)],mix t _ _ _⟩


theorem quotient_bound [FiniteDimensional ℝ E] {U : I → Set E} {s : Finset I}
    (hc : ∀ i ∈ s, Convex ℝ (U i))
    (h : Critical Set.Nonempty (interior ∘ U) s) (W : Submodule ℝ E) (p : E)
    (hi : (interior {w : W | (w : E) + p ∈ cut U s}).Nonempty) :
    #s + finrank ℝ W ≤ finrank ℝ E + 1 := by
  have ht := W.finrank_quotient_add_finrank
  by_contra! hn
  apply h.1
  apply lift_intersection U s hc W p hi
  refine Convex.helly_theorem' (fun i hi => ((hc i hi).interior).linear_image W.mkQ) ?_
  intro t hts hle
  obtain ⟨x,hx⟩ := h.2 t (Finset.ssubset_iff_subset_ne.mpr ⟨hts,
    ne_of_apply_ne card (by omega)⟩)
  exact ⟨W.mkQ x,Set.mem_iInter₂.mpr (fun i hi => ⟨x,hx i hi,rfl⟩)⟩

end TopComb.AlgebraicHelly
