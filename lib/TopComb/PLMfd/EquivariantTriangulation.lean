/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under the Apache License 2.0. See LICENSE and NOTICE in
lib/Vendor/TopCombDG.

Sources: DifferentialGeometry/Topology/PiecewiseLinear/PLSimplicialApproximationTopology.lean
and DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ProjectedDoubleTriangulation.lean,
revision 260d78bde1734eea2c25ed8b015c254d680f481f.
Adapted with narrower imports, renamed helper lemmas, and TopComb triangulation bridges.
-/
module

public import TopCombDG.FinitePL
public import TopComb.PLMfd.Polyhedron

@[expose] public section

/-!
# Equivariant triangulations of compact polyhedra

A prescribed finite family of compact subpolyhedra becomes a family of subcomplexes of an
invariant triangulation. Its closed simplices have arbitrarily small diameter. If the affine
involution is free, each closed simplex is disjoint from its image. The prescribed subpolyhedra
need not be invariant.

The arrangement proof is from `PLSimplicialApproximationTopology.lean` and
`LoopTheorem/ProjectedDoubleTriangulation.lean` in the source directory
`DifferentialGeometry/Topology/PiecewiseLinear/` at revision
`260d78bde1734eea2c25ed8b015c254d680f481f`. The mesh estimate is from `Mesh.lean`. The
subdivision, restriction and compact-polyhedron lemmas identify the two libraries' definitions;
the vendored definitions are in `TopCombDG.FinitePL`.
-/

open Set Geometry
open TopCombDG.Topology.PiecewiseLinear

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace DGBridge

/-- The subdivision predicate of DifferentialGeometry's `Subdivision.lean` (revision above)
agrees with TauCeti's predicate. -/
theorem subdivision_iff (L K : SimplicialComplex ℝ E) :
    TopCombDG.Topology.PiecewiseLinear.IsSubdivision L K ↔ L.IsSubdivision K :=
  ⟨fun h => ⟨h.1, fun {s} hs => h.2 s hs⟩,
    fun h => ⟨h.space_eq, fun _ hs => h.exists_convexHull_subset hs⟩⟩

/-- The restriction of DifferentialGeometry's `Subcomplex.lean` (revision above) is
`subcomplexIn`. -/
theorem restrict_eq (K : SimplicialComplex ℝ E) (S : Set E) :
    TopCombDG.Topology.PiecewiseLinear.restrict K S = subcomplexIn K S := by
  ext s
  rfl

variable [FiniteDimensional ℝ E]

/-- Finite unions of compact convex polytopes are exactly the finitely triangulable sets:
DifferentialGeometry's `IsPolyhedron` (`Polyhedra.lean` and `Triangulation.lean`, revision
above) is `IsCompactPolyhedron`. -/
theorem polyhedron_iff (P : Set E) :
    TopCombDG.Topology.PiecewiseLinear.IsPolyhedron P ↔ IsCompactPolyhedron P := by
  constructor
  · intro h
    obtain ⟨K, hf, hK⟩ := h.exists_simplicialComplex
    exact ⟨K, hf, hK⟩
  · rintro ⟨K, hf, rfl⟩
    let _ : Finite K.faces := hf.to_subtype
    exact isPolyhedron_space K

section Arrangements

variable {ι κ : Type*} {l : ι → E →ᵃ[ℝ] ℝ} {m : κ → E →ᵃ[ℝ] ℝ}

omit [FiniteDimensional ℝ E] in
private theorem cellUnion {J : Type*} {C : J → Set E}
    (hC : ∀ j, IsCellClosed l (C j)) : IsCellClosed l (⋃ j, C j) := by
  intro x hx y hy
  obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨j, hC j x hxj hy⟩

omit [FiniteDimensional ℝ E] in
private theorem refineCells {P : Set E} (hP : IsCellClosed l P)
    (r : ι → κ) (hr : ∀ i, m (r i) = l i) : IsCellClosed m P := by
  intro x hx y hy
  apply hP x hx
  intro i
  simpa only [signVec, hr] using hy (r i)

omit [FiniteDimensional ℝ E] in
private theorem isCellClosed_setOf_nonpos (l : ι → E →ᵃ[ℝ] ℝ) (i : ι) :
    IsCellClosed l {x | l i x ≤ 0} := by
  intro x hx y hy
  have hyi := (mem_closedCell_iff_forall l).mp hy i
  change l i x ≤ 0 at hx
  rcases hx.lt_or_eq with hx | hx
  · exact hyi.2.2 (sign_eq_neg_one_iff.mpr hx)
  · exact (hyi.1 (sign_eq_zero_iff.mpr hx)).le

omit [FiniteDimensional ℝ E] in
private theorem cellInter {J : Type*} {C : J → Set E}
    (hC : ∀ j, IsCellClosed l (C j)) : IsCellClosed l (⋂ j, C j) := by
  intro x hx y hy
  exact mem_iInter.mpr fun j => hC j x (mem_iInter.mp hx j) hy

omit [FiniteDimensional ℝ E] in
private theorem exists_isCellClosed_of_forall_isPolyhedron {J : Type*} [Finite J]
    (C : J → Set E) (hC : ∀ j, IsPolyhedron (C j)) :
    ∃ (ι : Type) (_ : Finite ι) (l : ι → E →ᵃ[ℝ] ℝ), ∀ j, IsCellClosed l (C j) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  choose κ hκ D hD hCD using fun j : Fin n => hC (e.symm j)
  let _ : ∀ j, Finite (κ j) := hκ
  choose η hη L c hD' using fun p : (Σ j, κ j) => (hD p.1 p.2).2
  let _ : ∀ p, Finite (η p) := hη
  let l : (Σ p, η p) → E →ᵃ[ℝ] ℝ := fun q =>
    (L q.1 q.2).toAffineMap - AffineMap.const ℝ E (c q.1 q.2)
  have hcell : ∀ p : (Σ j, κ j), IsCellClosed l (D p.1 p.2) := by
    intro p
    have heq : D p.1 p.2 = ⋂ k, {x | l ⟨p, k⟩ x ≤ 0} := by
      ext x
      rw [hD' p]
      simp only [mem_ofPred_eq, mem_iInter]
      change (∀ k, L p k x ≤ c p k) ↔ ∀ k, L p k x - c p k ≤ 0
      simp only [sub_nonpos]
    rw [heq]
    exact cellInter fun k => isCellClosed_setOf_nonpos l ⟨p, k⟩
  refine ⟨Σ p, η p, inferInstance, l, fun j => ?_⟩
  have heq := hCD (e j)
  rw [e.symm_apply_apply] at heq
  rw [heq]
  exact cellUnion fun i => hcell ⟨e j, i⟩

end Arrangements

/-- A convex set on which an affine involution has no fixed point is disjoint from its image.
This is the midpoint argument in DifferentialGeometry's
`LoopTheorem/ProjectedDoubleTriangulation.lean`, at the revision above. -/
theorem disjoint_image_affineInvolution
    {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} (hC : Convex ℝ C)
    (A : E →ᵃ[ℝ] E) (hA : Function.Involutive A)
    (hfree : ∀ x ∈ C, A x ≠ x) : Disjoint C (A '' C) := by
  rw [Set.disjoint_left]
  rintro z hz ⟨y, hy, rfl⟩
  have hmid : (1 / 2 : ℝ) • A y + (1 / 2 : ℝ) • y ∈ C :=
    hC hz hy (by norm_num) (by norm_num) (by norm_num)
  apply hfree _ hmid
  rw [Convex.combo_affine_apply (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1), hA, add_comm]

/-- An affine involution admits a finite invariant triangulation respecting any finite family
of compact subpolyhedra, stated with the vendored predicates. This is DifferentialGeometry's
`IsPolyhedron.exists_simplicialComplex_affineInvolution_relative` in
`LoopTheorem/ProjectedDoubleTriangulation.lean`, at the revision above; it is the internal step
of `IsCompactPolyhedron.exists_fine_affineInvolution`. -/
private theorem triangulate [DecidableEq E]
    {P : Set E} (hP : IsPolyhedron P) (A : E →ᵃ[ℝ] E)
    (hA : Function.Involutive A) (hAP : MapsTo A P P)
    {J : Type*} [Finite J] (C : J → Set E) (hC : ∀ j, IsPolyhedron (C j))
    (hCP : ∀ j, C j ⊆ P) :
    ∃ K : Geometry.SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = P ∧
      (∀ s ∈ K.faces, s.image A ∈ K.faces) ∧
      ∀ j, (restrict K (C j)).space = C j := by
  classical
  let Q : Option J → Set E := fun j => j.elim P C
  have hQ : ∀ j, IsPolyhedron (Q j) := by
    rintro (_ | j)
    · exact hP
    · exact hC j
  obtain ⟨ι, _hι, l, hl⟩ := exists_isCellClosed_of_forall_isPolyhedron Q hQ
  let m : ι ⊕ ι → E →ᵃ[ℝ] ℝ := Sum.elim l (fun i => (l i).comp A)
  let r : (ι ⊕ ι → SignType) → (ι ⊕ ι → SignType) := fun σ => σ ∘ Sum.swap
  have hrr (σ : ι ⊕ ι → SignType) : r (r σ) = σ := by
    funext i
    cases i <;> rfl
  have hm (i : ι ⊕ ι) (x : E) : m i (A x) = m (Sum.swap i) x := by
    cases i with
    | inl i => rfl
    | inr i => exact congrArg (l i) (hA x)
  have hsign (x : E) : signVec m (A x) = r (signVec m x) := by
    funext i
    exact congrArg SignType.sign (hm i x)
  have hopen {x : E} {σ : ι ⊕ ι → SignType} (hx : x ∈ openCell m σ) :
      A x ∈ openCell m (r σ) := by
    change signVec m (A x) = r σ
    rw [hsign, hx]
  have hcell {σ : ι ⊕ ι → SignType} (hσ : σ ∈ cellsOf m P) :
      r σ ∈ cellsOf m P := by
    obtain ⟨x, hx, rfl⟩ := hσ
    exact ⟨A x, hAP hx, hsign x⟩
  have hPm : IsCellClosed m P := refineCells (hl none) Sum.inl fun _ => rfl
  have hCm (j : J) : IsCellClosed m (C j) :=
    refineCells (hl (some j)) Sum.inl fun _ => rfl
  let p (σ : ι ⊕ ι → SignType) : E :=
    (1 / 2 : ℝ) • cellPt m P σ + (1 / 2 : ℝ) • A (cellPt m P (r σ))
  have hp (σ : ι ⊕ ι → SignType) (hσ : σ ∈ cellsOf m P) :
      p σ ∈ P ∧ p σ ∈ openCell m σ := by
    have hsecond : A (cellPt m P (r σ)) ∈ openCell m σ := by
      simpa only [hrr] using hopen (cellPt_spec m P (hcell hσ)).2
    have hpoint : p σ ∈ openCell m σ :=
      combo_mem_openCell m (cellPt_spec m P hσ).2 (openCell_subset_closedCell m σ hsecond)
        (by norm_num) (by norm_num) (by norm_num)
    exact ⟨closedCell_subset_of_isCellClosed m P hPm hσ
      (openCell_subset_closedCell m σ hpoint), hpoint⟩
  have hAp (σ : ι ⊕ ι → SignType) : A (p σ) = p (r σ) := by
    dsimp only [p]
    rw [Convex.combo_affine_apply (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1), hA, hrr, add_comm]
  let c : CellCenters m P := ⟨p, hp⟩
  let K := c.derived m P
  have hfaces {s : Finset E} (hs : s ∈ K.faces) : s.image A ∈ K.faces := by
    obtain ⟨d, hd, hne, rfl⟩ := (CellCenters.mem_derived_faces_iff m P c).mp hs
    have hflag : IsCellFlag m P (d.image r) := by
      refine ⟨fun τ hτ => ?_, fun τ hτ τ' hτ' => ?_⟩
      · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
        exact hcell (hd.mem_cells hσ)
      · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
        obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.mp hτ'
        rcases hd.le_or_le hσ hσ' with h | h
        · exact Or.inl fun i => h (Sum.swap i)
        · exact Or.inr fun i => h (Sum.swap i)
    rw [CellCenters.mem_derived_faces_iff]
    refine ⟨d.image r, hflag, hne.image r, ?_⟩
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun σ _ => hAp σ
  refine ⟨K, c.finite_derived_faces m P, c.space_derived m P hPm hP.isCompact,
    fun _ hs => hfaces hs, fun j => ?_⟩
  exact restrict_space_of_eq_biUnion K (C j)
    (c.eq_biUnion_derived_faces m P hPm hP.isCompact (hCm j) (hCP j))

end DGBridge

variable [FiniteDimensional ℝ E]

/-- A compact polyhedron has arbitrarily fine invariant triangulations respecting a finite
family of compact subpolyhedra. Freeness is needed only for the disjointness conclusion.
This combines DifferentialGeometry's `LoopTheorem/ProjectedDoubleTriangulation.lean` and
`Mesh.lean`, at the revision above. -/
theorem IsCompactPolyhedron.exists_fine_affineInvolution [DecidableEq E]
    {P : Set E} (hP : IsCompactPolyhedron P) (A : E →ᵃ[ℝ] E)
    (hA : Function.Involutive A) (hAP : MapsTo A P P)
    {J : Type*} [Finite J] (C : J → Set E) (hC : ∀ j, IsCompactPolyhedron (C j))
    (hCP : ∀ j, C j ⊆ P) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : SimplicialComplex ℝ E, Triangulates K P ∧
      (∀ j, (subcomplexIn K (C j)).space = C j) ∧
      (∀ s ∈ K.faces, s.image A ∈ K.faces) ∧
      (∀ s ∈ K.faces, Metric.diam (convexHull ℝ (s : Set E)) < ε) ∧
      ((∀ x ∈ P, A x ≠ x) → ∀ s ∈ K.faces,
        Disjoint (convexHull ℝ (s : Set E)) (convexHull ℝ (↑(s.image A) : Set E))) := by
  classical
  have hP' := (DGBridge.polyhedron_iff P).mpr hP
  obtain ⟨L, hf, hL⟩ := hP'.exists_simplicialComplex
  let _ : Finite L.faces := hf.to_subtype
  obtain ⟨N, hN⟩ := (hf.image Finset.card).bddAbove
  obtain ⟨R, hRL, hRf, -, hdiam⟩ := exists_isSubdivision_diam_lt L (N := N)
    (fun s hs => (hN (mem_image_of_mem Finset.card hs)).trans (Nat.le_succ N)) hε
  let _ : Finite R.faces := hRf.to_subtype
  have hR : R.space = P := hRL.space_eq.trans hL
  -- Prescribing the simplices of a fine triangulation forces the result to refine it.
  let D : J ⊕ R.faces → Set E :=
    Sum.elim C (fun t => convexHull ℝ ((t.1 : Finset E) : Set E))
  have hD : ∀ i, IsPolyhedron (D i) := by
    rintro (j | t)
    · exact (DGBridge.polyhedron_iff _).mpr (hC j)
    · exact isPolyhedron_convexHull_of_affineIndependent _ (R.indep t.2)
  have hDP : ∀ i, D i ⊆ P := by
    rintro (j | t)
    · exact hCP j
    · exact (R.convexHull_subset_space t.2).trans hR.subset
  obtain ⟨K, hKf, hK, him, hres⟩ := DGBridge.triangulate hP' A hA hAP D hD hDP
  have hKR := isSubdivision_of_forall_convexHull_eq_biUnion K R (hK.trans hR.symm)
    (fun t ht => (hres (.inr ⟨t, ht⟩)).symm)
  refine ⟨K, ⟨hKf, hK⟩, fun j => ?_, him, ?_, ?_⟩
  · rw [← DGBridge.restrict_eq]
    exact hres (.inl j)
  · intro s hs
    obtain ⟨t, ht, hst⟩ := hKR.exists_face_subset hs
    exact (Metric.diam_mono hst (t.finite_toSet.isCompact_convexHull ℝ).isBounded).trans_lt
      (hdiam t ht)
  · intro hfree s hs
    rw [Finset.coe_image, ← A.image_convexHull]
    exact DGBridge.disjoint_image_affineInvolution (convex_convexHull ℝ _) A hA
      (fun x hx => hfree x (hK ▸ K.convexHull_subset_space hs hx))

/-- A compact polyhedron has arbitrarily fine triangulations in which each member of a finite
family of compact subpolyhedra is a subcomplex. This is the case `A = id` of
`IsCompactPolyhedron.exists_fine_affineInvolution`. -/
theorem IsCompactPolyhedron.exists_fine_triangulation
    {P : Set E} (hP : IsCompactPolyhedron P)
    {J : Type*} [Finite J] (C : J → Set E) (hC : ∀ j, IsCompactPolyhedron (C j))
    (hCP : ∀ j, C j ⊆ P) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : SimplicialComplex ℝ E, Triangulates K P ∧
      (∀ j, (subcomplexIn K (C j)).space = C j) ∧
      ∀ s ∈ K.faces, Metric.diam (convexHull ℝ (s : Set E)) < ε := by
  classical
  obtain ⟨K, hK, hsub, -, hmesh, -⟩ := hP.exists_fine_affineInvolution (AffineMap.id ℝ E)
    (fun _ => rfl) (fun _ hx => hx) C hC hCP hε
  exact ⟨K, hK, hsub, hmesh⟩

end TopComb
