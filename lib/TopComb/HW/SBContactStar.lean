module

public import TopComb.HW.SBContact
public import TopComb.PLTop.StarCollapse

@[expose] public section

/-!
# The single-ball proof of Step B: Lemma 2, the collapsible contact set (all cases)

* `exists_contact_of_lt`: if `k < dim ρ`, the star `{a} ∪ coneSet a L₀` from an apex `a` in the
  open face off the affine spans of the simplices of a triangulation of `L₀` (these have dimension
  `≤ k - 1 < dim ρ`, `MW.DimLE.card_le`) collapses onto `a` (`starCollapse`). It lies in the face,
  contains `L₀` and has dimension `≤ k`. The cone need not be injective; this case is needed when
  `k < dim ρ < 2k`.
* `collapsibleContact : CollapsibleContactStmt`: Lemma 2, with `exists_contact_of_card_le` for
  `dim ρ ≤ k`.
-/

noncomputable section

open Set Finset Module

namespace TopComb.HW

variable {N : ℕ}

/-- **Lemma 2, `k < dim ρ`**: the star of `L₀` from a generic apex in the open face. -/
theorem exists_contact_of_lt {ρ : Finset (Fin (N + 1))} (hρ : ρ.Nonempty)
    {L₀ : Set (Fin (N + 1) → ℝ)} (hL₀p : IsCompactPolyhedron L₀) (hL₀ : L₀ ⊆ face ρ) {k : ℤ}
    (hk : 0 ≤ k) (hL₀k : DimLE L₀ (k - 1)) (hρk : k < (#ρ : ℤ) - 1) :
    ∃ A : Set (Fin (N + 1) → ℝ), IsCompactPolyhedron A ∧ L₀ ⊆ A ∧ A ⊆ face ρ ∧ DimLE A k ∧
      ∃ a ∈ A, Collapses A {a} := by
  classical
  obtain ⟨T, hTf, hTL⟩ := hL₀p
  let Qs : Finset (AffineSubspace ℝ (Fin (N + 1) → ℝ)) :=
    hTf.toFinset.image fun s : Finset (Fin (N + 1) → ℝ) =>
      affineSpan ℝ (s : Set (Fin (N + 1) → ℝ))
  obtain ⟨a, haO, ha⟩ := MW.exists_mem_openFace_forall_notMem hρ Qs (by
    intro Q hQ
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hQ
    rw [Set.Finite.mem_toFinset] at hs
    have hsne := T.nonempty_of_mem_faces hs
    have hsub : convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) ⊆ L₀ :=
      hTL ▸ T.convexHull_subset_space hs
    have hcard := MW.DimLE.card_le hL₀k (T.indep hs) hsne hsub
    obtain ⟨m, hm⟩ : ∃ m, #s = m + 1 := ⟨#s - 1, by have := hsne.card_pos; omega⟩
    have hfr := finrank_vectorSpan_image_finset_le ℝ id s hm
    rw [Finset.image_id] at hfr
    rw [direction_affineSpan]
    have : (#s : ℤ) = m + 1 := by exact_mod_cast hm
    omega)
  have haT : ∀ s ∈ T.faces, a ∉ affineSpan ℝ (s : Set (Fin (N + 1) → ℝ)) := fun s hs =>
    ha _ (Finset.mem_image.2 ⟨s, hTf.mem_toFinset.2 hs, rfl⟩)
  have hcol := starCollapse _ a T hTf haT
  rw [hTL] at hcol
  have haf : a ∈ face ρ := openFace_subset_face ρ haO
  refine ⟨insert a (coneSet a L₀), isCompactPolyhedron_of_collapses_point hcol,
    fun x hx => mem_insert_of_mem _ ⟨x, hx, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩,
    insert_subset haf (coneSet_subset_face haf hL₀), ?_, a, mem_insert _ _, hcol⟩
  rw [Set.insert_eq]
  refine (dimLE_singleton_of_nonneg a hk).union ?_
  simpa using DimLE.coneSet hL₀k a

/-- **Lemma 2 of the single-ball proof** (the collapsible contact set). -/
theorem collapsibleContact : CollapsibleContactStmt := by
  intro N ρ L₀ k hρ hk hL₀p hL₀ hL₀k
  rcases le_or_gt ((#ρ : ℤ) - 1) k with h | h
  · exact exists_contact_of_card_le hρ hL₀ h
  · exact exists_contact_of_lt hρ hL₀p hL₀ hk hL₀k h

end TopComb.HW
