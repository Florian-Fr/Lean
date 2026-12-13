module

public import TopComb.Polytope.Skeleton
public import TopComb.PLMfd.Polyhedron
public import TauCeti.Analysis.Convex.Polyhedron.Pi.Basic

/-!
# Fine triangulations of polytopes

Every polytope `P` in a finite-dimensional real normed space has, for every `ε > 0`, a finite
geometric triangulation (`Triangulates T P`) such that

* every face of `P` is a subcomplex: a simplex of `T` whose open simplex meets a face of `P` lies
  in that face; and
* every simplex of `T` has diameter at most `ε`

(`exists_fine_triangulation_of_isPolytope`). The triangulation is `exists_triangulation_cells`
applied to the cell `P` and to the convex polyhedra formed by the nonempty faces of `P` and by a
finite grid of boxes covering `P` in linear coordinates: a simplex lies in every box its open
simplex meets, and every open simplex meets one of the boxes.
-/

@[expose] public section

noncomputable section

open Set Geometry

namespace TopComb.Polytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A polytope is a cell in the sense of `PLMfd/Polyhedron.lean` (a compact convex polyhedron;
the empty set included). -/
theorem isConvexCell_of_isPolytope {P : Set E} (hP : Convex.IsPolytope P) : IsConvexCell P := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · refine ⟨?_, isCompact_empty⟩
    convert TauCeti.isConvexPolyhedron_setOf_le (ContinuousAffineMap.const ℝ E (1 : ℝ)) using 1
    ext x
    simp
  · exact (isConvexCell_and_nonempty_iff.2
      (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.2 ⟨hne, hP⟩)).1

/-- A nonempty face of a polytope is a convex polyhedron. -/
theorem isConvexPolyhedron_of_isFace {P F : Set E} (hP : Convex.IsPolytope P)
    (hF : Convex.IsFace P F) (hFne : F.Nonempty) : TauCeti.IsConvexPolyhedron F :=
  (Convex.IsCompactPolyhedron.of_isFace
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.2
      ⟨hFne.mono hF.subset, hP⟩) hF hFne).isConvexPolyhedron

/-- **Fine triangulations of a polytope with its faces as subcomplexes.** -/
theorem exists_fine_triangulation_of_isPolytope {P : Set E} (hP : Convex.IsPolytope P) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ T : SimplicialComplex ℝ E, Triangulates T P ∧
      (∀ s ∈ T.faces, ∀ F, Convex.IsFace P F →
        (intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∩ F).Nonempty →
          convexHull ℝ (s : Set E) ⊆ F) ∧
      ∀ s ∈ T.faces, ∀ u ∈ convexHull ℝ (s : Set E), ∀ v ∈ convexHull ℝ (s : Set E),
        dist u v ≤ ε := by
  classical
  -- linear coordinates
  set n := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  set c : ℝ := ‖(e.symm : (Fin n → ℝ) →L[ℝ] E)‖
  have hc : 0 ≤ c := norm_nonneg _
  set δ : ℝ := ε / (c + 1) with hδ
  have hδpos : 0 < δ := div_pos hε (by linarith)
  -- a bound for the coordinates on `P`
  have hPb : Bornology.IsBounded P := (isConvexCell_of_isPolytope hP).isBounded
  obtain ⟨R0, hR0⟩ := isBounded_iff_forall_norm_le.1 hPb
  set R := ‖(e : E →L[ℝ] (Fin n → ℝ))‖ * R0
  obtain ⟨N, hN⟩ := exists_nat_ge (R / δ)
  -- the grid of boxes
  let J := Fin n → Finset.Icc (-(N : ℤ)) N
  let box : J → Set E := fun k =>
    e ⁻¹' Set.pi univ fun i => Icc ((k i : ℤ) * δ) (((k i : ℤ) + 1) * δ)
  have hbox : ∀ k, TauCeti.IsConvexPolyhedron (box k) := fun k =>
    (TauCeti.isConvexPolyhedron_pi_Icc _ _).preimage
      (e : E →L[ℝ] (Fin n → ℝ)).toContinuousAffineMap
  have hcover : ∀ x ∈ P, ∃ k, x ∈ box k := by
    intro x hx
    have hxR : ‖e x‖ ≤ R := ((e : E →L[ℝ] (Fin n → ℝ)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_left (hR0 x hx) (norm_nonneg _))
    have hi : ∀ i, |e x i| ≤ N * δ := fun i =>
      ((norm_le_pi_norm (e x) i).trans hxR).trans (by
        rw [div_le_iff₀ hδpos] at hN; exact hN)
    refine ⟨fun i => ⟨⌊e x i / δ⌋, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩, fun i _ => ⟨?_, ?_⟩⟩
    · rw [Int.le_floor, Int.cast_neg, Int.cast_natCast, le_div_iff₀ hδpos]
      linarith [neg_abs_le (e x i), hi i]
    · rw [← Int.cast_le (R := ℝ), Int.cast_natCast]
      refine (Int.floor_le _).trans ?_
      rw [div_le_iff₀ hδpos]
      linarith [le_abs_self (e x i), hi i]
    · exact (le_div_iff₀ hδpos).1 (Int.floor_le _)
    · exact ((div_lt_iff₀ hδpos).1 (Int.lt_floor_add_one _)).le
  -- the faces of `P`
  let Fc := {F : Set E // Convex.IsFace P F ∧ F.Nonempty}
  have : Finite Fc :=
    (hP.finite_faces.subset (t := {F | Convex.IsFace P F ∧ F.Nonempty}) fun _ h => h.1).to_subtype
  have hD : ∀ j : Fc ⊕ J, TauCeti.IsConvexPolyhedron (Sum.elim (fun F : Fc => F.1) box j) := by
    rintro (F | k)
    · exact isConvexPolyhedron_of_isFace hP F.2.1 F.2.2
    · exact hbox k
  obtain ⟨T, hT, -, hsub, -⟩ := exists_triangulation_cells (C := fun _ : Unit => P)
    (fun _ => isConvexCell_of_isPolytope hP) hD (F := ℝ) (f := fun m : Empty => m.elim)
    (fun m => m.elim)
  rw [iUnion_const] at hT
  refine ⟨T, hT, fun s hs F hF hne => ?_, fun s hs u hu v hv => ?_⟩
  · obtain ⟨x, -, hxF⟩ := id hne
    exact hsub s hs (Sum.inl ⟨F, hF, x, hxF⟩) hne
  · -- the simplex lies in a box
    obtain ⟨x, hx⟩ := nonempty_intrinsicInterior_of_mem_faces hs
    have hxP : x ∈ P := hT.2 ▸ T.convexHull_subset_space hs (intrinsicInterior_subset hx)
    obtain ⟨k, hk⟩ := hcover x hxP
    have hsk := hsub s hs (Sum.inr k) ⟨x, hx, hk⟩
    have hu' := hsk hu
    have hv' := hsk hv
    simp only [Sum.elim_inr, box, mem_preimage, mem_pi, mem_univ, forall_const, mem_Icc] at hu' hv'
    have huv : ‖e u - e v‖ ≤ δ := by
      refine (pi_norm_le_iff_of_nonneg hδpos.le).2 fun i => ?_
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [hu' i, hv' i]
    have : u - v = e.symm (e u - e v) := by simp
    rw [dist_eq_norm, this]
    calc ‖e.symm (e u - e v)‖ ≤ c * ‖e u - e v‖ :=
          (e.symm : (Fin n → ℝ) →L[ℝ] E).le_opNorm _
      _ ≤ c * δ := mul_le_mul_of_nonneg_left huv hc
      _ ≤ ε := by
        rw [hδ, mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith

end TopComb.Polytope
