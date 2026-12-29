module

public import TopComb.Polytope.Simplex
public import TopComb.Polytope.SimplexCoordinates
public import TopComb.Polytopes.ComplexConstructions

/-!
# Polytopes as refinements of simplices

A polyhedral complex `Γ` is a refinement of a polyhedral complex `Δ` if there is a homeomorphism of
the underlying sets such that the preimage of every cell of `Δ` is the underlying set of a
subcomplex of `Γ` (`TopComb.GeometricPolyhedralComplex.IsRefinement`).

* `TopComb.Polytopes.isRefinement_faceComplex`: **the complex of the faces of a polytope of
  dimension `d` is a refinement of the complex of the faces of the simplex `Δ_d`**.
* `TopComb.Polytopes.isRefinement_properFaceComplex`: the same for the boundary complexes.
* `TopComb.Polytopes.exists_isRefinement_skeleton`: the `k`-skeleton of a polytope of dimension `d`
  contains a refinement of the `k`-skeleton of `Δ_d`.
* `TopComb.PolytopeTverberg.IsSimplexCoordinates.exists_isRefinement`: the common generalization:
  for coordinates `h` of `Δ_d` on a polytope `P` and a subcomplex `Δ` of `Δ_d`, the faces of `P`
  that `h` maps into the underlying set of `Δ` form a refinement of `Δ`.

## References

* B. Grünbaum, *On the facial structure of convex polytopes*, Bull. Amer. Math. Soc. 71 (1965),
  559–560.
-/

@[expose] public section

open Set Convex TopComb.Polytope TopComb.PolytopeTverberg TopComb.Polytopes

namespace TopComb

namespace GeometricPolyhedralComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Refinements**: `Γ` is a refinement of `Δ` if there is a homeomorphism `φ` from the underlying
set of `Γ` to the underlying set of `Δ` such that for every cell `K` of `Δ` the set `φ⁻¹(K)` is the
underlying set of a subcomplex of `Γ`. -/
def IsRefinement (Γ : GeometricPolyhedralComplex E) (Δ : GeometricPolyhedralComplex F) : Prop :=
  ∃ φ : ↥(⋃₀ Γ.cells) ≃ₜ ↥(⋃₀ Δ.cells), ∀ K ∈ Δ.cells,
    ∃ Γ' : GeometricPolyhedralComplex E, Γ'.cells ⊆ Γ.cells ∧
      ∀ x : ↥(⋃₀ Γ.cells), (φ x : F) ∈ K ↔ (x : E) ∈ ⋃₀ Γ'.cells

/-- A complex is a refinement of itself. -/
theorem IsRefinement.refl [FiniteDimensional ℝ E] (Γ : GeometricPolyhedralComplex E) :
    Γ.IsRefinement Γ := by
  refine ⟨.refl _, fun K hK => ⟨Γ.restrict {F | IsFace K F ∧ F.Nonempty}
    (fun F hF => Γ.mem_of_isFace hK hF.1 hF.2) fun P hP G hG hne =>
      ⟨hP.1.trans (Γ.isPolytope hK) hG, hne⟩, fun F hF => Γ.mem_of_isFace hK hF.1 hF.2,
    fun x => ⟨fun hx => ⟨K, ⟨isFace_self K, _, hx⟩, hx⟩, ?_⟩⟩⟩
  rintro ⟨F, hF, hx⟩
  exact hF.1.subset hx

/-- **The `k`-skeleton** of a polyhedral complex: the subcomplex of the cells of dimension at most
`k`. -/
def skeleton [FiniteDimensional ℝ E] (Γ : GeometricPolyhedralComplex E) (k : ℕ) :
    GeometricPolyhedralComplex E :=
  Γ.restrict {F | F ∈ Γ.cells ∧ affineDim F ≤ k} (fun _ h => h.1) fun _ hP _ hG hne =>
    ⟨Γ.mem_of_isFace hP.1 hG hne, (affineDim_mono hG.subset).trans hP.2⟩

theorem mem_cells_skeleton [FiniteDimensional ℝ E] {Γ : GeometricPolyhedralComplex E} {k : ℕ}
    {F : Set E} : F ∈ (Γ.skeleton k).cells ↔ F ∈ Γ.cells ∧ affineDim F ≤ k := Iff.rfl

end GeometricPolyhedralComplex

/-! ### Faces of the simplex and coordinates -/

namespace Polytope

/-- A point of the simplex lies in the minimal face of another point if its support is contained in
the support of the other point. -/
theorem mem_minimalFace_simplex_of_supp_subset {N : ℕ} {x y : Fin (N + 1) → ℝ}
    (hx : x ∈ Simplex N) (hy : y ∈ Simplex N) (h : supp x ⊆ supp y) :
    x ∈ minimalFace (Simplex N) y := by
  refine convexHull_min ?_ ((isFace_minimalFace (isPolytope_simplex N) hy).convex
    (convex_simplex N)) (mem_convexHull_image_single hx h)
  simp only [Finset.coe_image]
  rintro _ ⟨j, hj, rfl⟩
  exact single_mem_minimalFace hy hj

end Polytope

namespace PolytopeTverberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {d : ℕ} {h : E → Fin (d + 1) → ℝ}

omit [FiniteDimensional ℝ E] in
/-- Coordinates of the simplex map the minimal face of `p` into the minimal face of the image. -/
theorem IsSimplexCoordinates.mapsTo_minimalFace (hh : IsSimplexCoordinates P d h) {p : E}
    (hp : p ∈ P) : MapsTo h (minimalFace P p) (minimalFace (Simplex d) (h p)) := fun r hr =>
  mem_minimalFace_simplex_of_supp_subset (hh.bijOn.mapsTo (minimalFace_subset_self hp hr))
    (hh.bijOn.mapsTo hp) (hh.supp_subset p hp r hr)

/-- **Subcomplexes of the simplex and of the polytope.** Let `h` be coordinates of the simplex `Δ_d`
on a polytope `P`, and let `Δ` be a subcomplex of the complex of the faces of `Δ_d`. The faces of
`P` that `h` maps into the underlying set of `Δ` form a refinement of `Δ`. -/
theorem IsSimplexCoordinates.exists_isRefinement (hh : IsSimplexCoordinates P d h)
    (hP : IsPolytope P) {Δ : GeometricPolyhedralComplex (Fin (d + 1) → ℝ)}
    (hΔ : Δ.cells ⊆ (faceComplex (isPolytope_simplex d)).cells) :
    ∃ Γ : GeometricPolyhedralComplex E,
      Γ.cells = {F | IsFace P F ∧ F.Nonempty ∧ MapsTo h F (⋃₀ Δ.cells)} ∧ Γ.IsRefinement Δ := by
  let Γ' (A : Set (Fin (d + 1) → ℝ)) : GeometricPolyhedralComplex E :=
    (faceComplex hP).restrict {F | IsFace P F ∧ F.Nonempty ∧ MapsTo h F A}
      (fun F hF => ⟨hF.1, hF.2.1⟩) fun F hF G hG hne =>
        ⟨hF.1.trans hP hG, hne, hF.2.2.mono_left hG.subset⟩
  -- the preimage of a union of faces
  have key : ∀ A : Set (Fin (d + 1) → ℝ), (∀ x ∈ A, ∃ K ⊆ A, x ∈ K ∧ IsFace (Simplex d) K) →
      ∀ p ∈ P, h p ∈ A → p ∈ ⋃₀ (Γ' A).cells := by
    intro A hA p hp hpA
    obtain ⟨K, hKA, hpK, hK⟩ := hA _ hpA
    exact ⟨minimalFace P p, ⟨isFace_minimalFace hP hp, minimalFace_nonempty P p, fun r hr =>
      hKA (minimalFace_subset hK hpK (hh.mapsTo_minimalFace hp hr))⟩, mem_minimalFace P p⟩
  have hΔA : ∀ x ∈ ⋃₀ Δ.cells, ∃ K ⊆ ⋃₀ Δ.cells, x ∈ K ∧ IsFace (Simplex d) K :=
    fun x ⟨K, hK, hx⟩ => ⟨K, subset_sUnion_of_mem hK, hx, (hΔ hK).1⟩
  refine ⟨Γ' (⋃₀ Δ.cells), rfl, ?_⟩
  have hsub : ⋃₀ (Γ' (⋃₀ Δ.cells)).cells ⊆ P :=
    sUnion_subset fun F (hF : IsFace P F ∧ _) => hF.1.subset
  have hcomp : IsCompact (⋃₀ (Γ' (⋃₀ Δ.cells)).cells) := by
    rw [sUnion_eq_biUnion]
    have hfin : (Γ' (⋃₀ Δ.cells)).cells.Finite := hP.finite_faces.subset fun F hF => hF.1
    exact hfin.isCompact_biUnion fun F hF => hF.1.isCompact hP.isCompact
  have : CompactSpace ↥(⋃₀ (Γ' (⋃₀ Δ.cells)).cells) := isCompact_iff_compactSpace.1 hcomp
  have hmaps : MapsTo h (⋃₀ (Γ' (⋃₀ Δ.cells)).cells) (⋃₀ Δ.cells) :=
    fun x ⟨F, hF, hx⟩ => hF.2.2 hx
  have hbij : BijOn h (⋃₀ (Γ' (⋃₀ Δ.cells)).cells) (⋃₀ Δ.cells) := by
    refine ⟨hmaps, hh.bijOn.injOn.mono hsub, fun x hx => ?_⟩
    obtain ⟨K, hK, hxK⟩ := hx
    obtain ⟨p, hp, rfl⟩ := hh.bijOn.surjOn ((hΔ hK).1.subset hxK)
    exact ⟨p, key _ hΔA p hp ⟨K, hK, hxK⟩, rfl⟩
  have hhom : IsHomeomorph (MapsTo.restrict h _ _ hmaps) :=
    isHomeomorph_iff_continuous_bijective.2
      ⟨(hh.continuousOn.mono hsub).mapsToRestrict hmaps, hbij.bijective⟩
  refine ⟨hhom.homeomorph, fun K hK => ⟨Γ' K, fun F (hF : IsFace P F ∧ F.Nonempty ∧ _) =>
    ⟨hF.1, hF.2.1, hF.2.2.mono_right (subset_sUnion_of_mem hK)⟩, fun x => ⟨fun hx => ?_, ?_⟩⟩⟩
  · exact key K (fun y hy => ⟨K, subset_rfl, hy, (hΔ hK).1⟩) x (hsub x.2) hx
  · rintro ⟨F, hF, hx⟩
    exact hF.2.2 hx

end PolytopeTverberg

namespace Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {d : ℕ}

/-- **Every polytope is a refinement of the simplex of the same dimension** (B. Grünbaum, *On the
facial structure of convex polytopes*, Bull. Amer. Math. Soc. 71 (1965), 559–560, Theorem 1): the
complex of the faces of a polytope of dimension `d` is a refinement of the complex of the faces of
the simplex `Δ_d`. -/
theorem isRefinement_faceComplex (hP : IsPolytope P) (hne : P.Nonempty) (hd : affineDim P = d) :
    (faceComplex hP).IsRefinement (faceComplex (isPolytope_simplex d)) := by
  obtain ⟨h, hh⟩ := exists_isSimplexCoordinates hP hne hd
  obtain ⟨Γ, hΓ, hr⟩ := hh.exists_isRefinement hP subset_rfl
  convert hr
  refine GeometricPolyhedralComplex.ext_cells fun F => ?_
  rw [hΓ, sUnion_cells_faceComplex]
  exact ⟨fun hF => ⟨hF.1, hF.2, hh.bijOn.mapsTo.mono_left hF.1.subset⟩, fun hF => ⟨hF.1, hF.2.1⟩⟩

/-- **The boundary of a polytope is a refinement of the boundary of the simplex of the same
dimension** (B. Grünbaum, *On the facial structure of convex polytopes*, Bull. Amer. Math. Soc. 71
(1965), 559–560, Theorem 1*): the complex of the proper faces of a polytope of dimension `d` is a
refinement of the complex of the proper faces of the simplex `Δ_d`. -/
theorem isRefinement_properFaceComplex (hP : IsPolytope P) (hne : P.Nonempty)
    (hd : affineDim P = d) :
    (properFaceComplex hP).IsRefinement (properFaceComplex (isPolytope_simplex d)) := by
  obtain ⟨h, hh⟩ := exists_isSimplexCoordinates hP hne hd
  obtain ⟨Γ, hΓ, hr⟩ := hh.exists_isRefinement hP
    (cells_properFaceComplex_subset (isPolytope_simplex d))
  convert hr
  refine GeometricPolyhedralComplex.ext_cells fun F => ?_
  rw [hΓ, sUnion_cells_properFaceComplex, mem_cells_properFaceComplex]
  refine ⟨fun hF => ⟨hF.1, hF.2.1, fun p hp => ?_⟩, fun hF => ⟨hF.1, hF.2.1, fun hFP => ?_⟩⟩
  · have hpP := hF.1.subset hp
    have hpS := hh.bijOn.mapsTo hpP
    refine ⟨hpS, fun hi => hF.2.2 (hF.1.subset.antisymm ?_)⟩
    rw [← hh.minimalFace_eq p hpP]
    · exact minimalFace_subset hF.1 hp
    rw [← Finset.card_eq_iff_eq_univ, ← affineDim_minimalFace_simplex hpS, Fintype.card_fin,
      ← (eq_minimalFace_iff_mem_intrinsicInterior (isPolytope_simplex d) (isFace_self _) hpS).2 hi,
      affineDim_simplex]
  · subst hFP
    obtain ⟨x, hx⟩ := (hne.image h).mono hh.bijOn.mapsTo.image_subset |>.intrinsicInterior
      (Polytope.convex_simplex d)
    obtain ⟨p, hp, rfl⟩ := hh.bijOn.surjOn (intrinsicInterior_subset hx)
    exact (hF.2.2 hp).2 hx

/-- **The skeleta of a polytope contain refinements of the skeleta of the simplex of the same
dimension** (B. Grünbaum, *On the facial structure of convex polytopes*, Bull. Amer. Math. Soc. 71
(1965), 559–560, Corollary 2): the `k`-skeleton of a polytope of dimension `d` has a subcomplex that
is a refinement of the `k`-skeleton of the simplex `Δ_d`. -/
theorem exists_isRefinement_skeleton (hP : IsPolytope P) (hne : P.Nonempty) (hd : affineDim P = d)
    (k : ℕ) : ∃ Γ : GeometricPolyhedralComplex E,
      Γ.cells ⊆ ((faceComplex hP).skeleton k).cells ∧
        Γ.IsRefinement ((faceComplex (isPolytope_simplex d)).skeleton k) := by
  obtain ⟨h, hh⟩ := exists_isSimplexCoordinates hP hne hd
  obtain ⟨Γ, hΓ, hr⟩ := hh.exists_isRefinement hP
    (Δ := (faceComplex (isPolytope_simplex d)).skeleton k) fun _ hF => hF.1
  refine ⟨Γ, fun F hF => ?_, hr⟩
  rw [hΓ] at hF
  obtain ⟨hF, hFne, hmap⟩ := hF
  refine ⟨⟨hF, hFne⟩, ?_⟩
  obtain ⟨p, hp⟩ := hFne.intrinsicInterior (hF.convex hP.convex)
  have hpF := intrinsicInterior_subset hp
  have hpP := hF.subset hpF
  obtain ⟨K, ⟨⟨hK, -⟩, hKk⟩, hpK⟩ := hmap hpF
  have h1 := hh.affineDim_lt p hpP
  rw [← (eq_minimalFace_iff_mem_intrinsicInterior hP hF hpP).2 hp,
    ← affineDim_minimalFace_simplex (hh.bijOn.mapsTo hpP)] at h1
  exact (Nat.lt_succ_iff.1 h1).trans ((affineDim_mono (minimalFace_subset hK hpK)).trans hKk)

end Polytopes

end TopComb
