module

public import TopComb.Polytopes.AsymptoticUpperBound

/-!
# The number of faces of an unbounded polyhedron

Let `P` be a polyhedron with interior points in a space of dimension `D`, given by `n` inequalities.
If `P` is cut with a large simplex, then a polytope with at most `n + D + 1` facets arises, and
different nonempty faces of `P` have different intersections with the simplex. So the asymptotic
upper bound theorem for polytopes gives a bound for the number of the faces of `P`.

## Main results

* `affineDim_eq_finrank_iff`: a convex set has full dimension if and only if it has interior points.
* `ncard_facets_setOf_forall_le`: a polyhedron given by `n` inequalities has at most `n` facets.
* `exists_simplex_strict`: finitely many points lie in the interior of a simplex, which is given by
  `D + 1` inequalities.
* `ncard_nonempty_faces_le_of_inter`: if a set `Δ` contains a relative interior point of every
  nonempty face of `P`, then `P ∩ Δ` has at least as many nonempty faces as `P`.
* `ncard_nonempty_faces_le_choose`: **a polyhedron with interior points that is given by `n`
  inequalities in a space of dimension `D ≥ 1` has at most `2^(D+1) C(n + D + 1, ⌊D/2⌋)` nonempty
  faces.**

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Corollary 5.7.4.
-/

public section

open Set Convex Module

namespace TopComb.Polytopes

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P Δ F : Set V}

/-- The intersection of a face with a set is a face of the intersection. -/
theorem isFace_inter_right (hF : IsFace P F) (Δ : Set V) : IsFace (P ∩ Δ) (F ∩ Δ) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simpa using isFace_empty _
  obtain ⟨l, c, hl, h⟩ := exists_functional_of_isFace hF hne
  have h1 : F ∩ Δ = {x ∈ P ∩ Δ | functionalSub l c x = 0} := by
    ext x
    rw [h]
    simp only [mem_inter_iff, mem_ofPred_eq, functionalSub_apply, sub_eq_zero]
    tauto
  rw [h1]
  exact isFace_setOf_eq_zero _ fun x hx => by simpa using hl x hx.1

/-- If `Δ` contains a relative interior point of every nonempty face of `P`, then
different nonempty faces of `P` have different nonempty intersections with `Δ`. So `P ∩ Δ` has at
least as many nonempty faces as `P`. -/
theorem ncard_nonempty_faces_le_of_inter
    (hPΔ : {F | IsFace (P ∩ Δ) F}.Finite)
    (h : ∀ F, IsFace P F → F.Nonempty → (intrinsicInterior ℝ F ∩ Δ).Nonempty) :
    {F | IsFace P F ∧ F.Nonempty}.ncard ≤ {F | IsFace (P ∩ Δ) F ∧ F.Nonempty}.ncard := by
  refine ncard_le_ncard_of_injOn (fun F => F ∩ Δ) (fun F hF => ?_) ?_
    (hPΔ.subset fun F hF => hF.1)
  · obtain ⟨x, hx, hxΔ⟩ := h F hF.1 hF.2
    exact ⟨isFace_inter_right hF.1 Δ, x, intrinsicInterior_subset hx, hxΔ⟩
  · have key : ∀ F G : Set V, IsFace P F → F.Nonempty → IsFace P G → F ∩ Δ = G ∩ Δ → F ⊆ G := by
      intro F G hF hne hG hFG
      obtain ⟨x, hx, hxΔ⟩ := h F hF hne
      have hxF := intrinsicInterior_subset hx
      have hxG : x ∈ G := (hFG ▸ (⟨hxF, hxΔ⟩ : x ∈ F ∩ Δ) : x ∈ G ∩ Δ).1
      have h1 : IsFace F (F ∩ G) := isFace_of_subset (hF.inter hG) hF inter_subset_left
      exact inter_eq_left.1 (h1.eq_of_mem_intrinsicInterior ⟨hxF, hxG⟩ hx)
    intro F hF G hG hFG
    exact (key F G hF.1 hF.2 hG.1 hFG).antisymm (key G F hG.1 hG.2 hF.1 hFG.symm)

variable [FiniteDimensional ℝ V]

/-- A convex set has the dimension of the space if and only if it has an interior point. -/
theorem affineDim_eq_finrank_iff {C : Set V} (hC : Convex ℝ C) (hne : C.Nonempty) :
    affineDim C = finrank ℝ V ↔ (interior C).Nonempty := by
  refine ⟨fun h => ?_, affineDim_eq_finrank⟩
  rw [hC.interior_nonempty_iff_affineSpan_eq_top]
  rw [affineDim_eq_finrank_direction_affineSpan] at h
  exact (AffineSubspace.direction_eq_top_iff_of_nonempty ((affineSpan_nonempty ℝ).2 hne)).1
    (Submodule.eq_top_of_finrank_eq h)

/-- **A polyhedron given by `n` inequalities has at most `n` facets.** -/
theorem ncard_facets_setOf_forall_le {κ : Type*} [Finite κ] (g : κ → V →ᴬ[ℝ] ℝ) :
    {H | IsFacet {x | ∀ k, g k x ≤ 0} H}.ncard ≤ Nat.card κ := by
  have h : {H | IsFacet {x | ∀ k, g k x ≤ 0} H} ⊆
      range fun k => {x ∈ {x | ∀ k, g k x ≤ 0} | g k x = 0} := by
    intro H hH
    obtain ⟨k, hk⟩ := exists_inequality_of_isFacet (A := ⊤) (g := g) (by simp) hH
    exact ⟨k, hk.symm⟩
  refine (ncard_le_ncard h (finite_range _)).trans ?_
  rw [← image_univ, ← ncard_univ κ]
  exact ncard_image_le (toFinite _)

/-- **A large simplex**: finitely many points of a space of dimension `D` satisfy strictly each of
`D + 1` inequalities that define a bounded set. -/
theorem exists_simplex_strict (S : Set V) (hS : S.Finite) :
    ∃ g : Fin (finrank ℝ V + 1) → V →ᴬ[ℝ] ℝ, Bornology.IsBounded {x | ∀ i, g i x ≤ 0} ∧
      ∀ x ∈ S, ∀ i, g i x < 0 := by
  obtain ⟨B⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (ι := Fin (finrank ℝ V + 1)) (k := ℝ) (P := V) (by simp)
  have hc : ∀ i, Continuous (B.coord i) := fun i => (B.coord i).continuous_of_finiteDimensional
  obtain ⟨M, hM⟩ := ((finite_univ (α := Fin (finrank ℝ V + 1))).prod hS).image
    (fun q => -B.coord q.1 q.2) |>.bddAbove
  let g : Fin (finrank ℝ V + 1) → V →ᴬ[ℝ] ℝ := fun i =>
    -(⟨B.coord i, hc i⟩ : V →ᴬ[ℝ] ℝ) - ContinuousAffineMap.const ℝ V (M + 1)
  have hg : ∀ i x, g i x = -B.coord i x - (M + 1) := fun _ _ => rfl
  refine ⟨g, ?_, fun x hx i => ?_⟩
  · refine isBounded_iff_forall_norm_le.2
      ⟨∑ i, (1 + (finrank ℝ V + 2) * |M + 1|) * ‖B i‖, fun x hx => ?_⟩
    have h1 : ∀ i, -|M + 1| ≤ B.coord i x := fun i => by
      have := hx i
      rw [hg] at this
      have := le_abs_self (M + 1)
      linarith
    have h2 : ∀ i, |B.coord i x| ≤ 1 + (finrank ℝ V + 2) * |M + 1| := fun i => by
      have h3 := B.sum_coord_apply_eq_one x
      have h4 : ∑ j, (B.coord j x + |M + 1|) = 1 + (finrank ℝ V + 1) * |M + 1| := by
        rw [Finset.sum_add_distrib, h3]
        simp
      have h5 : B.coord i x + |M + 1| ≤ ∑ j, (B.coord j x + |M + 1|) :=
        Finset.single_le_sum (f := fun j => B.coord j x + |M + 1|)
          (fun j _ => by linarith [h1 j]) (Finset.mem_univ i)
      have h6 := abs_nonneg (M + 1)
      have h7 : (0 : ℝ) ≤ finrank ℝ V * |M + 1| := by positivity
      rw [abs_le]
      constructor <;> nlinarith [h1 i]
    calc ‖x‖ = ‖∑ i, B.coord i x • B i‖ := by rw [B.linear_combination_coord_eq_self x]
      _ ≤ ∑ i, ‖B.coord i x • B i‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (h2 i) (norm_nonneg _)
  · have h1 : -B.coord i x ≤ M := hM ⟨(i, x), ⟨mem_univ i, hx⟩, rfl⟩
    rw [hg]
    linarith

/-- **The number of the faces of a polyhedron**, bounded or not: if a polyhedron with interior
points in a space of dimension `D ≥ 1` is given by `n` inequalities, then it has at most
`2^(D+1) C(n + D + 1, ⌊D/2⌋)` nonempty faces (J. Matoušek, *Lectures on Discrete Geometry*, proof of
Corollary 5.7.4). -/
theorem ncard_nonempty_faces_le_choose {κ : Type*} [Finite κ] (g : κ → V →ᴬ[ℝ] ℝ)
    (hint : (interior {x | ∀ k, g k x ≤ 0}).Nonempty) (hd : 1 ≤ finrank ℝ V) :
    {F | IsFace {x | ∀ k, g k x ≤ 0} F ∧ F.Nonempty}.ncard ≤
      2 ^ (finrank ℝ V + 1) * (Nat.card κ + finrank ℝ V + 1).choose (finrank ℝ V / 2) := by
  classical
  set P : Set V := {x | ∀ k, g k x ≤ 0} with hPdef
  have hP : TauCeti.IsConvexPolyhedron P := TauCeti.isConvexPolyhedron_setOf_forall g
  have hfin : {F | IsFace P F ∧ F.Nonempty}.Finite :=
    hP.finite_setOf_isExposed.subset fun F hF => hF.1
  have hex : ∀ F : {F | IsFace P F ∧ F.Nonempty}, ∃ x, x ∈ intrinsicInterior ℝ F.1 := fun F =>
    F.2.2.intrinsicInterior (F.2.1.convex hP.convex)
  choose x hx using hex
  obtain ⟨y, hy⟩ := hint
  have := hfin.to_subtype
  obtain ⟨s, hs, hsx⟩ := exists_simplex_strict (insert y (range x)) ((finite_range x).insert y)
  have h1 : P ∩ {x | ∀ i, s i x ≤ 0} = {x | ∀ k, Sum.elim g s k x ≤ 0} := by
    ext z
    simp [hPdef, Sum.forall]
  have hQ : IsPolytope (P ∩ {x | ∀ i, s i x ≤ 0}) := by
    rw [isPolytope_iff_isConvexPolyhedron_and_isBounded]
    exact ⟨hP.inter (TauCeti.isConvexPolyhedron_setOf_forall s), hs.subset inter_subset_right⟩
  have hdim : affineDim (P ∩ {x | ∀ i, s i x ≤ 0}) = finrank ℝ V := by
    refine affineDim_eq_finrank ⟨y, ?_⟩
    rw [interior_inter]
    refine ⟨hy, ?_⟩
    have hopen : IsOpen {x | ∀ i, s i x < 0} := by
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (s i).continuous continuous_const
    have hsub : {x | ∀ i, s i x < 0} ⊆ {x | ∀ i, s i x ≤ 0} := fun z hz i => (hz i).le
    exact interior_maximal hsub hopen (hsx y (mem_insert y _))
  have h2 := ncard_nonempty_faces_le_of_inter hQ.finite_faces fun F hF hne =>
    ⟨x ⟨F, hF, hne⟩, hx ⟨F, hF, hne⟩, fun i =>
      (hsx _ (mem_insert_of_mem _ (mem_range_self _)) i).le⟩
  have h3 := (ncard_isFace_le_choose_facets hQ (by omega)).2
  rw [hdim] at h3
  have h4 : {H | IsFacet (P ∩ {x | ∀ i, s i x ≤ 0}) H}.ncard ≤
      Nat.card κ + finrank ℝ V + 1 := by
    rw [h1]
    refine (ncard_facets_setOf_forall_le _).trans ?_
    simp [Nat.card_sum, add_assoc]
  calc _ ≤ _ := h2
    _ ≤ {F | IsFace (P ∩ {x | ∀ i, s i x ≤ 0}) F}.ncard :=
      ncard_le_ncard (fun F hF => hF.1) hQ.finite_faces
    _ ≤ _ := h3
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_choose _ h4)

end TopComb.Polytopes
