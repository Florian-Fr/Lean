module

public import TopComb.AlgebraicHelly.Rich
public import TopComb.AlgebraicHelly.Lines

/-! # Helly bounds from dimension reduction, arXiv:1508.02380 -/

@[expose] public section
noncomputable section
namespace TopComb.AlgebraicHelly
open Finset
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} {S : Set E}
  {k h : ℕ}
open Module
variable [FiniteDimensional ℝ E]
variable {U : I → Set E} {s t : Finset I}

theorem slice_rank (hc : ∀ i ∈ t, Convex ℝ (U i))
    (ht : Critical Set.Nonempty (interior ∘ U) t)
    {p : E} (hp : p ∈ cut U t) {W : Submodule ℝ E}
    (hs : W = Submodule.span ℝ {x | x + p ∈ S ∩ cut U t}) :
    finrank ℝ W < finrank ℝ E ∧ #t + finrank ℝ W ≤ finrank ℝ E + 1 := by
  have hcv := convex_cut hc
  constructor
  · by_contra! hh
    have he := Submodule.eq_top_of_finrank_eq (le_antisymm W.finrank_le hh)
    have htop : Submodule.span ℝ {x | x + p ∈ cut U t} = ⊤ := by
      refine top_unique ?_
      rw [← he,hs]
      exact Submodule.span_mono fun x hx => hx.2
    obtain ⟨x,hx⟩ := span_interior hcv p hp htop
    exact ht.1 ⟨x,fun i hi => interior_mono (show cut U t ⊆ U i from
      fun _ h => h i hi) hx⟩
  · apply quotient_bound hc ht W p
    have hz : (0 : W) ∈ {w : W | (w : E) + p ∈ cut U t} := by simpa
    refine span_interior ((hcv.translate_preimage_left p).linear_preimage W.subtype) 0 hz ?_
    apply top_unique
    rw [← span_subtype hs]
    refine Submodule.span_mono fun w hw => ?_
    simpa using (show (w : E) + p ∈ cut U t from hw.2)

omit [FiniteDimensional ℝ E] in
theorem slice_size (hc : ∀ i ∈ s, Convex ℝ (U i))
    (hn : Critical (Hit S) U s) (ht : t ⊆ s)
    (p : E) (W : Submodule ℝ E) (hs : W = Submodule.span ℝ {x | x + p ∈ S ∩ cut U t})
    (hb : Bound (Hit {w : W | (w : E) + p ∈ S}) h) : #s ≤ #t + h := by
  by_contra! he
  let V := fun i => {w : W | (w : E) + p ∈ U i ∩ cut U t}
  have hv (i) (hi : i ∈ s \ t) : Convex ℝ (V i) :=
    (((hc i (mem_sdiff.mp hi).1).inter
      (convex_cut (s := t) (fun j hj => hc j (ht hj)))).translate_preimage_left p).linear_preimage
        W.subtype
  have hm (u : Finset I) (hu : u ⊆ s \ t) (hhu : #u ≤ h) :
      Hit {w : W | (w : E) + p ∈ S} (cut V u) := by
    have h₁ : t ∪ u ⊂ s := Finset.ssubset_iff_subset_ne.mpr
      ⟨union_subset ht (hu.trans sdiff_subset),ne_of_apply_ne card
        ((card_union_le ..).trans_lt (by omega)).ne⟩
    obtain ⟨x,hx,ha⟩ := hn.2 _ h₁
    have hxt : x ∈ cut U t := cut_anti subset_union_left ha
    have hw : x - p ∈ W := by
      rw [hs]
      exact Submodule.subset_span (by simpa using And.intro hx hxt)
    refine ⟨⟨x-p,hw⟩,by simpa,fun i hi => ?_⟩
    change x - p + p ∈ U i ∩ cut U t
    rw [sub_add_cancel]
    exact ⟨ha _ (mem_union_right _ hi),hxt⟩
  obtain ⟨w,hw,ha⟩ := hb V (s \ t) hv hm
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #(s \ t) by rw [card_sdiff_of_subset ht]; omega)
  refine hn.1 ⟨_,hw,fun i hi => ?_⟩
  by_cases hit : i ∈ t
  · exact (ha j hj).2 i hit
  exact (ha i (mem_sdiff.mpr ⟨hi,hit⟩)).1

/-- First force the intersection into a proper affine subspace. Apply the
induction hypothesis there to the remaining constraints. -/
theorem by_dimension (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {R : Set F}, finrank ℝ F ≤ n → Rich R →
      Bound (Hit R) (max 1 (2 * finrank ℝ F)) := by
  induction n with
  | zero =>
    intro F _ _ _ R hd _ J V
    exact low_dim (S := R) (by omega : finrank ℝ F ≤ 1) V
  | succ n ih =>
    intro F _ _ _ R hd hs
    rw [bound_iff]
    intro J V v hc hn
    by_cases hl : finrank ℝ F ≤ 1
    · exact (bound_iff (P := Hit R) (h := max 1 (2 * finrank ℝ F))).mp
        (by intro J V; exact low_dim (S := R) hl V) V v hc hn
    by_contra! he
    obtain ⟨t,ht,h₁,h₂⟩ := first_cut (hs.dense (by omega)) hc hn.1
    obtain ⟨p,hp,hp'⟩ := hn.2 t
      (Finset.ssubset_iff_subset_ne.mpr ⟨ht,ne_of_apply_ne card (by omega)⟩)
    let W := Submodule.span ℝ {x | x + p ∈ R ∩ cut V t}
    obtain ⟨hlt,hsize⟩ := slice_rank (S := R) (W := W)
      (fun i hi => hc i (ht hi)) h₂ hp' rfl
    have hsp : Submodule.span ℝ {w : W | (w : F) + p ∈ R} = ⊤ := by
      apply top_unique
      rw [← span_subtype (W := W) (S := {x | x + p ∈ R ∩ cut V t}) rfl]
      exact Submodule.span_mono fun w hw => hw.1
    have hr := hs.slice hp hlt hsp
    have hle := slice_size hc hn ht p W rfl
      (h := max 1 (2 * finrank ℝ W)) (by
        intro J U
        exact ih (by omega : finrank ℝ W ≤ n) hr U)
    omega

/-- Theorem 1.1 of arXiv:1508.02380, dense planar sets. -/
theorem dense_plane {S : Set (Fin 2 → ℝ)} (h : Dense S) : Bound (Hit S) 4 := by
  have hr : Rich S := Or.inr (Or.inl ⟨by simp,h⟩)
  intro I U
  simpa using by_dimension _ le_rfl hr U

/-- Theorem 1.3 of arXiv:1508.02380, for a spanning additive subgroup closed
under the scalars of a dense additive subgroup of the reals. -/
theorem dense_module (G : AddSubgroup ℝ) (H : AddSubgroup E)
    (hg : Dense (G : Set ℝ)) (ht : Submodule.span ℝ (H : Set E) = ⊤)
    (ha : ∀ a ∈ G, ∀ x ∈ H, a • x ∈ H) (hd : 0 < finrank ℝ E) :
    Bound (Hit (H : Set E)) (2 * finrank ℝ E) := by
  have hr : Rich (H : Set E) := Or.inr (Or.inr ⟨G,H,rfl,hg,ht,ha⟩)
  intro I U
  simpa only [max_eq_right (show 1 ≤ 2 * finrank ℝ E by omega)] using by_dimension _ le_rfl hr U

end TopComb.AlgebraicHelly
