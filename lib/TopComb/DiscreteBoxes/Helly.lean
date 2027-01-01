module

public import TopComb.DiscreteBoxes.Directional
public import TopComb.DiscreteBoxes.Colorful
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Discrete Helly for boxes and H-convex sets

Choose a strongest condition in each direction. The selected subfamily has the
same intersection as the whole family. This proves the quantitative results of
Sections 2 and 5 of arXiv:2404.14308 for any point set or measure.
-/

@[expose] public section

open Finset MeasureTheory

namespace TopComb.DiscreteBoxes

variable {V X D : Type*} {d k : ℕ} {H : Fin k → Fin d → ℝ}

section Monochromatic

variable [Fintype V] {B : V → Set (Fin d → ℝ)}

/-- Choose at most one constraint per direction, and extend to any admissible size. -/
theorem ChainPresentation.exists_biInter_eq [Fintype D] {F : V → Set X}
    (A : ChainPresentation F D) (hk : Fintype.card D ≤ k) (hn : k ≤ Fintype.card V) :
    ∃ s : Finset V, #s = k ∧ (⋂ i ∈ s, F i) = ⋂ i, F i := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨∅, ?_, ?_⟩
    · simp at hn
      simp [hn]
    · simp
  choose f _ hf using fun i => A.exists_least i univ_nonempty
  obtain ⟨s, hs, -, hc⟩ := exists_subsuperset_card_eq
    (subset_univ (univ.image f)) (card_image_le.trans (by simpa)) (by simpa)
  refine ⟨s, hc, Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
  · refine Set.mem_iInter.2 fun v => (A.mem_iff v x).2 fun j => ?_
    have hfj := Set.mem_iInter₂.1 hx (f j) (hs (mem_image_of_mem f (mem_univ j)))
    exact hf j v (mem_univ v) ((A.mem_iff _ _).1 hfj j)
  exact Set.mem_iInter₂.2 fun i _ => Set.mem_iInter.1 hx i

/-- **Quantitative Halman theorem**, Corollary 2.1 of arXiv:2404.14308. -/
theorem quantitativeHalman (hB : ∀ v, Piercing.IsIntervalProduct (B v))
    (hn : 2 * d ≤ Fintype.card V) (S : Set (Fin d → ℝ)) (n : ℕ)
    (h : ∀ s : Finset V, #s = 2 * d → n ≤ (S ∩ ⋂ v ∈ s, B v).encard) :
    n ≤ (S ∩ ⋂ v, B v).encard := by
  obtain ⟨A⟩ := nonempty_chainPresentation_of_isIntervalProduct hB
  obtain ⟨s, hs, he⟩ := A.exists_biInter_eq (by simp) hn
  rw [← he]
  exact h s hs

/-- **Halman theorem**, Theorem 1.1 of arXiv:2404.14308. -/
theorem halman (hB : ∀ v, Piercing.IsIntervalProduct (B v))
    (hn : 2 * d ≤ Fintype.card V) (S : Set (Fin d → ℝ))
    (h : ∀ s : Finset V, #s = 2 * d → ∃ x ∈ S, ∀ v ∈ s, x ∈ B v) :
    ∃ x ∈ S, ∀ v, x ∈ B v := by
  obtain ⟨A⟩ := nonempty_chainPresentation_of_isIntervalProduct hB
  obtain ⟨s, hs, he⟩ := A.exists_biInter_eq (by simp) hn
  obtain ⟨x, hx, hxB⟩ := h s hs
  exact ⟨x, hx, Set.mem_iInter.1 (he ▸ Set.mem_iInter₂.2 hxB)⟩

/-- **Halman theorem for arbitrary point sets**, Theorem 2.6 of arXiv:2404.14308.
The hypothesis uses subfamilies of size at most `2d`. -/
theorem halman_of_le (hB : ∀ v, Piercing.IsIntervalProduct (B v)) (S : Set (Fin d → ℝ))
    (h : ∀ s : Finset V, #s ≤ 2 * d → ∃ x ∈ S, ∀ v ∈ s, x ∈ B v) :
    ∃ x ∈ S, ∀ v, x ∈ B v := by
  rcases le_total (2 * d) (Fintype.card V) with hn | hn
  · exact halman hB hn S fun s hs => h s hs.le
  obtain ⟨x, hx, hxB⟩ := h univ (by simpa)
  exact ⟨x, hx, fun v => hxB v (mem_univ _)⟩

/-- **Measure version**, Corollary 2.2 of arXiv:2404.14308. No absolute continuity
or finiteness assumption is required. -/
theorem measureHalman [MeasurableSpace (Fin d → ℝ)]
    (hB : ∀ v, Piercing.IsIntervalProduct (B v)) (hn : 2 * d ≤ Fintype.card V)
    (μ : Measure (Fin d → ℝ)) (h : ∀ s : Finset V, #s = 2 * d → 1 ≤ μ (⋂ v ∈ s, B v)) :
    1 ≤ μ (⋂ v, B v) := by
  obtain ⟨A⟩ := nonempty_chainPresentation_of_isIntervalProduct hB
  obtain ⟨s, hs, he⟩ := A.exists_biInter_eq (by simp) hn
  rw [← he]
  exact h s hs

/-- **Discrete Helly for H-convex sets**, Theorem 5.2 of arXiv:2404.14308. -/
theorem halman_hConvex (hB : ∀ v, IsHConvex H (B v))
    (hn : k ≤ Fintype.card V) (S : Set (Fin d → ℝ))
    (h : ∀ s : Finset V, #s = k → ∃ x ∈ S, ∀ v ∈ s, x ∈ B v) :
    ∃ x ∈ S, ∀ v, x ∈ B v := by
  obtain ⟨A⟩ := nonempty_chainPresentation_of_isHConvex hB
  obtain ⟨s, hs, he⟩ := A.exists_biInter_eq (by simp) hn
  obtain ⟨x, hx, hxB⟩ := h s hs
  exact ⟨x, hx, Set.mem_iInter.1 (he ▸ Set.mem_iInter₂.2 hxB)⟩

/-- The measure consequence of Theorem 5.3 of arXiv:2404.14308. -/
theorem measureHalman_hConvex [MeasurableSpace (Fin d → ℝ)]
    (hB : ∀ v, IsHConvex H (B v)) (hn : k ≤ Fintype.card V)
    (μ : Measure (Fin d → ℝ)) (h : ∀ s : Finset V, #s = k → 1 ≤ μ (⋂ v ∈ s, B v)) :
    1 ≤ μ (⋂ v, B v) := by
  obtain ⟨A⟩ := nonempty_chainPresentation_of_isHConvex hB
  obtain ⟨s, hs, he⟩ := A.exists_biInter_eq (by simp) hn
  rw [← he]
  exact h s hs

end Monochromatic

/-- **Quantitative colorful Helly for H-convex sets**, Theorem 5.3 of arXiv:2404.14308.
The color in the conclusion ranges over the `k` families. -/
theorem colorfulHalman_hConvex (hk : 0 < k) {W : Fin k → Type*}
    [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] {F : ∀ i, W i → Set (Fin d → ℝ)}
    (hF : ∀ i w, IsHConvex H (F i w)) (S : Set (Fin d → ℝ)) (n : ℕ)
    (h : ∀ f : ∀ i, W i, n ≤ (S ∩ ⋂ i, F i (f i)).encard) :
    ∃ c, n ≤ (S ∩ ⋂ w, F c w).encard := by
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨A⟩ := nonempty_chainPresentation_of_isHConvex
    (B := fun p : Σ i, W i => F p.1 p.2) (fun p => hF _ _)
  obtain ⟨c, f, hf⟩ := A.exists_transversal_subset le_rfl
  exact ⟨c, (h f).trans (Set.encard_mono (Set.inter_subset_inter_right S hf))⟩

end TopComb.DiscreteBoxes
