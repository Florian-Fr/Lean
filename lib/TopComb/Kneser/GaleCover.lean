module

public import TopComb.Kneser.GaleHemisphere
public import TopComb.BorsukUlamLyusternikShnirelman

/-!
# Kneser's conjecture from Gale's lemma and open covers of the sphere

This is the proof of I. Bárány. By Gale's lemma there are `2k + d` points on the sphere `S^d` such
that every open hemisphere contains at least `k` of them. Let the `k`-element subsets of these
points be divided into `d + 1` classes. The centers of the open hemispheres that contain a member of
the class `i` form an open set `U i`, and these `d + 1` sets cover the sphere. By the theorem of
Lyusternik and Shnirelman one of them contains two antipodal points. The two opposite hemispheres
are disjoint, so this class has two disjoint members.

* `TopComb.exists_disjoint_eq_of_gale`: if the `k`-element subsets of a set with `2k + d` elements
  are divided into `d + 1` classes, one of the classes has two disjoint members.
* `TopComb.le_chromaticNumber_kneserGraph_of_gale`: the chromatic number of the Kneser graph of the
  `k`-element subsets of a set with `2k + d` elements is at least `d + 2`.

## Reference

* I. Bárány, *A short proof of Kneser's conjecture*, J. Combin. Theory Ser. A 25 (1978), 325–326.
-/

@[expose] public section

open Finset TopComb.Examples
open scoped RealInnerProductSpace

namespace TopComb

/-- **Kneser's conjecture** (L. Lovász), with the proof of I. Bárány, *A short proof of Kneser's
conjecture* (1978): if the `k`-element subsets of a set with `2k + d` elements are divided into
`d + 1` classes, where `k ≥ 1`, then one of the classes has two disjoint members. -/
theorem exists_disjoint_eq_of_gale {d k : ℕ} (hk : 1 ≤ k)
    (c : {A : Finset (Fin (2 * k + d)) // #A = k} → Fin (d + 1)) :
    ∃ A B, Disjoint A.1 B.1 ∧ c A = c B := by
  obtain ⟨x, -, hx⟩ := exists_gale_configuration d hk
  let H (A : Finset (Fin (2 * k + d))) : Set (Sphere d) := ⋂ j ∈ A, {u | 0 < ⟪u.1, (x j).1⟫}
  have hH (A) : IsOpen (H A) := isOpen_biInter_finset fun j _ ↦
    isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
  obtain ⟨i, u, hu, hu'⟩ := BorsukUlam.exists_antipodal_mem_of_open_cover
    (fun i ↦ ⋃ A, ⋃ _ : c A = i, H A.1) (fun i ↦ isOpen_iUnion fun A ↦ isOpen_iUnion fun _ ↦ hH A)
    (Set.eq_univ_of_forall fun u ↦ by
      have hu : (u : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := fun h ↦ by
        simpa [h] using mem_sphere_zero_iff_norm.1 u.2
      obtain ⟨A, hA, hAk⟩ := exists_subset_card_eq (hx u hu)
      exact Set.mem_iUnion.2 ⟨c ⟨A, hAk⟩, Set.mem_iUnion₂.2 ⟨⟨A, hAk⟩, rfl,
        Set.mem_iInter₂.2 fun j hj ↦ (mem_filter.1 (hA hj)).2⟩⟩)
  obtain ⟨A, hA, huA⟩ := Set.mem_iUnion₂.1 hu
  obtain ⟨B, hB, huB⟩ := Set.mem_iUnion₂.1 hu'
  refine ⟨A, B, disjoint_left.2 fun j hj hj' ↦ ?_, hA.trans hB.symm⟩
  have h1 : 0 < ⟪u.1, (x j).1⟫ :=
    Set.mem_iInter₂.1 huA j hj
  have h2 : 0 < ⟪(-u).1, (x j).1⟫ :=
    Set.mem_iInter₂.1 huB j hj'
  rw [coe_neg_sphere, inner_neg_left] at h2
  linarith

/-- **Kneser's conjecture for the chromatic number**, with the proof of I. Bárány: the Kneser graph
of the `k`-element subsets of a set with `2k + d` elements, `k ≥ 1`, has chromatic number at least
`d + 2`. -/
theorem le_chromaticNumber_kneserGraph_of_gale {d k : ℕ} (hk : 1 ≤ k) :
    ((d + 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.kneserGraph (Fin (2 * k + d)) k).chromaticNumber := by
  by_contra h
  have h1 : (SimpleGraph.kneserGraph (Fin (2 * k + d)) k).Colorable (d + 1) :=
    SimpleGraph.chromaticNumber_le_iff_colorable.1
      (Order.le_of_lt_add_one (by exact_mod_cast not_le.1 h))
  obtain ⟨C⟩ := h1
  obtain ⟨A, B, hAB, h⟩ := exists_disjoint_eq_of_gale hk C
  exact C.valid ((SimpleGraph.kneserGraph_adj_iff_disjoint hk A B).2 hAB) h

end TopComb
