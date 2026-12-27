module

public import TopComb.Polytopes.FaceLattice
public import TopComb.Polytopes.BlindMani
public import Mathlib.Order.Atoms

/-!
# Vertices and facets in the face lattice of a polytope

The atoms of the face lattice of a polytope are the vertices, its coatoms are the facets, and every
face is determined by the vertices in it and by the facets that contain it.

* `TopComb.Polytopes.inter_affineSpan_eq`: a face `F` of any set `P` satisfies `P ∩ aff F = F`.
* `TopComb.Polytopes.isAtom_iff`: the atoms of `FaceLattice P` are the sets `{v}`, `v` a vertex.
* `TopComb.Polytopes.isCoatom_iff_isFacet`: for a polytope of dimension at least one the coatoms are
  the facets in the sense of `Convex.IsFacet`, that is, the faces of dimension `dim P - 1`. For a
  point the coatom is the empty face, which is not a facet; see `isCoatom_iff` for the general form.
* `TopComb.Polytopes.FaceLattice.instIsAtomistic`, `FaceLattice.instIsCoatomistic`: the face lattice
  is atomic and coatomic.
* `TopComb.Polytopes.eq_inter_facets`: **every face is the intersection of the facets that contain
  it**, and `isFace_iff_exists_facets`: the faces are the intersections of facets.
* `TopComb.Polytopes.subset_iff_facets`, `exists_isFacet_notMem`: comparison of faces by facets.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Sections 2.1 and 2.2: Proposition 2.3(iv),
  Theorem 2.7(v), and the remarks on vertices, facets and faces.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

/-! ### The affine hull of a face -/

section AffineSpan

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {P F G : Set E}

omit [TopologicalSpace E] in
/-- A linear functional that is constant on a set is constant on its affine hull. -/
theorem eq_of_mem_affineSpan {l : E →ₗ[ℝ] ℝ} {c : ℝ} (h : ∀ x ∈ F, l x = c) {x : E}
    (hx : x ∈ affineSpan ℝ F) : l x = c := by
  refine affineSpan_induction (p := fun y => l y = c) hx h fun a u v w hu hv hw => ?_
  rw [vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub, hu, hv, hw, sub_self, smul_zero,
    zero_add]

/-- **A face is cut out by its affine hull**: `P ∩ aff F = F` for every face `F` of a set `P`
(G. M. Ziegler, *Lectures on Polytopes*, Proposition 2.3(iv)). -/
theorem inter_affineSpan_eq (hF : IsFace P F) : P ∩ (affineSpan ℝ F : Set E) = F := by
  refine Subset.antisymm ?_ (subset_inter hF.subset (subset_affineSpan ℝ F))
  rintro x ⟨hxP, hx⟩
  obtain ⟨x₀, hx₀⟩ : F.Nonempty := (affineSpan_nonempty ℝ).1 ⟨x, hx⟩
  obtain ⟨l, rfl⟩ := hF ⟨x₀, hx₀⟩
  have hc : ∀ y ∈ {y | y ∈ P ∧ ∀ z ∈ P, l z ≤ l y}, l.toLinearMap y = l x₀ :=
    fun y hy => (hx₀.2 y hy.1).antisymm (hy.2 x₀ hx₀.1)
  have h : l x = l x₀ := eq_of_mem_affineSpan hc hx
  exact ⟨hxP, fun y hy => (hx₀.2 y hy).trans_eq h.symm⟩

/-- Inclusion of faces is inclusion of the affine hulls. -/
theorem affineSpan_le_affineSpan_iff (hF : IsFace P F) (hG : IsFace P G) :
    affineSpan ℝ F ≤ affineSpan ℝ G ↔ F ⊆ G := by
  refine ⟨fun h => ?_, affineSpan_mono ℝ⟩
  rw [← inter_affineSpan_eq hF, ← inter_affineSpan_eq hG]
  exact inter_subset_inter_right P h

/-- A face is determined by its affine hull. -/
theorem eq_of_affineSpan_eq (hF : IsFace P F) (hG : IsFace P G)
    (h : affineSpan ℝ F = affineSpan ℝ G) : F = G := by
  rw [← inter_affineSpan_eq hF, ← inter_affineSpan_eq hG, h]

end AffineSpan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F G : Set E}

/-- Equal sets have the same face lattice. -/
def FaceLattice.congr {Q : Set E} (h : P = Q) : FaceLattice P ≃o FaceLattice Q where
  toFun F := ⟨F.1, h ▸ F.2⟩
  invFun F := ⟨F.1, h ▸ F.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem FaceLattice.coe_congr {Q : Set E} (h : P = Q) (F : FaceLattice P) :
    (FaceLattice.congr h F).1 = F.1 := rfl

@[simp] theorem FaceLattice.coe_congr_symm {Q : Set E} (h : P = Q) (F : FaceLattice Q) :
    ((FaceLattice.congr h).symm F).1 = F.1 := rfl

/-! ### Atoms -/

/-- A nonempty face of a polytope contains a vertex of the polytope. -/
theorem exists_extremePoint_mem (hP : IsPolytope P) (hF : IsFace P F) (hne : F.Nonempty) :
    ∃ v ∈ P.extremePoints ℝ, v ∈ F := by
  obtain ⟨v, hv, -⟩ := exists_vertex_max (hP.of_isFace hF) hne 0
  rw [hF.extremePoints_eq] at hv
  exact ⟨v, hv.1, hv.2⟩

/-- A vertex, as an element of the face lattice. -/
theorem isFace_vertex [FiniteDimensional ℝ E] (hP : IsPolytope P) (v : P.extremePoints ℝ) :
    IsFace P {(v : E)} := (isFace_singleton_iff hP).2 v.2

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- **The atoms of the face lattice are the vertices**; in other words, the vertices are the minimal
nonempty faces (G. M. Ziegler, *Lectures on Polytopes*, Section 2.1). -/
theorem isAtom_iff (hP : IsPolytope P) {F : FaceLattice P} :
    IsAtom F ↔ ∃ v ∈ P.extremePoints ℝ, F.1 = {v} := by
  constructor
  · intro h
    obtain ⟨v, hv, hvF⟩ := exists_extremePoint_mem hP F.2 (FaceLattice.ne_bot_iff.1 h.1)
    refine ⟨v, hv, ?_⟩
    have hle : (⟨{v}, (isFace_singleton_iff hP).2 hv⟩ : FaceLattice P) ≤ F :=
      singleton_subset_iff.2 hvF
    exact (congrArg Subtype.val
      ((h.le_iff.1 hle).resolve_left (FaceLattice.ne_bot_iff.2 (singleton_nonempty v)))).symm
  · rintro ⟨v, -, h⟩
    refine ⟨FaceLattice.ne_bot_iff.2 (h ▸ singleton_nonempty v), fun G hG => ?_⟩
    have h1 : G.1 ⊂ {v} := by
      rw [← h]
      exact hG
    exact Subtype.ext (ssubset_singleton_iff.1 h1)

theorem isAtom_iff_faceRank (hP : IsPolytope P) {F : FaceLattice P} :
    IsAtom F ↔ faceRank F.1 = 1 := by
  constructor
  · intro h
    obtain ⟨v, -, hv⟩ := (isAtom_iff hP).1 h
    rw [hv, faceRank_of_nonempty (singleton_nonempty v), affineDim_singleton]
  · intro h
    have hne : F ≠ ⊥ := by
      rintro rfl
      simp at h
    refine ⟨hne, fun G hG => ?_⟩
    have := faceRank_lt hP hG
    exact Subtype.ext (faceRank_eq_zero_iff.1 (by omega))

/-- Two faces `F ≤ G` of a polytope form a covering pair if and only if their ranks differ by one.
-/
theorem covBy_iff_faceRank (hP : IsPolytope P) {F G : FaceLattice P} :
    F ⋖ G ↔ F ≤ G ∧ faceRank G.1 = faceRank F.1 + 1 := by
  refine ⟨fun h => ⟨h.le, faceRank_covBy hP h⟩, fun ⟨hle, h⟩ => ⟨lt_of_le_of_ne hle ?_, ?_⟩⟩
  · rintro rfl
    omega
  · intro H hFH hHG
    have h1 := faceRank_lt hP hFH
    have h2 := faceRank_lt hP hHG
    omega

/-! ### Coatoms -/

theorem isCoatom_iff_faceRank (hP : IsPolytope P) {F : FaceLattice P} :
    IsCoatom F ↔ faceRank P = faceRank F.1 + 1 := by
  rw [← covBy_top_iff, covBy_iff_faceRank hP]
  exact and_iff_right le_top

/-- The coatoms of the face lattice of a nonempty polytope: the facets, and for a point also the
empty face. -/
theorem isCoatom_iff (hP : IsPolytope P) (hne : P.Nonempty) {F : FaceLattice P} :
    IsCoatom F ↔ IsFacet P F.1 ∨ affineDim P = 0 ∧ F.1 = ∅ := by
  rw [isCoatom_iff_faceRank hP, faceRank_of_nonempty hne]
  rcases F.1.eq_empty_or_nonempty with h | h
  · rw [h, faceRank_empty, isFacet_iff]
    simp
  · rw [faceRank_of_nonempty h, isFacet_iff]
    constructor
    · refine fun h' => Or.inl ⟨F.2, h, fun h'' => ?_, by omega⟩
      rw [h''] at h'
      omega
    · rintro (⟨-, -, -, h'⟩ | ⟨-, h'⟩)
      · omega
      · exact absurd h' h.ne_empty

/-- **The coatoms of the face lattice are the facets**, for a polytope of dimension at least one; in
other words, the faces of dimension `dim P - 1` are the maximal proper faces
(G. M. Ziegler, *Lectures on Polytopes*, Section 2.1). -/
theorem isCoatom_iff_isFacet (hP : IsPolytope P) (hd : 1 ≤ affineDim P) {F : FaceLattice P} :
    IsCoatom F ↔ IsFacet P F.1 := by
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  rw [isCoatom_iff hP hne, or_iff_left]
  omega

/-- A facet is a coatom of the face lattice. -/
theorem _root_.Convex.IsFacet.isCoatom (hP : IsPolytope P) (h : IsFacet P F) :
    IsCoatom (⟨F, h.1⟩ : FaceLattice P) :=
  (isCoatom_iff_isFacet hP (by have := h.2.2.2; omega)).2 h

omit [FiniteDimensional ℝ E] in
/-- A polytope has finitely many facets. -/
theorem finite_facets (hP : IsPolytope P) : {H | IsFacet P H}.Finite :=
  hP.finite_faces.subset fun _ h => h.1

omit [FiniteDimensional ℝ E] in
theorem _root_.Convex.IsFacet.affineDim_pos (h : IsFacet P F) : 1 ≤ affineDim P := by
  have := h.2.2.2
  omega

/-- The facets of a polytope form an antichain. -/
theorem _root_.Convex.IsFacet.eq_of_subset (hP : IsPolytope P) (hF : IsFacet P F)
    (hG : IsFace P G) (hGP : G ≠ P) (h : F ⊆ G) : F = G := by
  have h1 : (⟨F, hF.1⟩ : FaceLattice P) ≤ ⟨G, hG⟩ := h
  have := ((hF.isCoatom hP).le_iff.1 h1).resolve_left fun h' => hGP (congrArg Subtype.val h')
  exact (congrArg Subtype.val this).symm

/-- A facet is a maximal proper face, and conversely if the dimension is at least one. -/
theorem isFacet_iff_maximal (hP : IsPolytope P) (hd : 1 ≤ affineDim P) :
    IsFacet P F ↔ Maximal (fun G => IsFace P G ∧ G ≠ P) F := by
  constructor
  · exact fun h => ⟨⟨h.1, h.2.2.1⟩, fun G hG hFG => (h.eq_of_subset hP hG.1 hG.2 hFG).ge⟩
  · rintro ⟨⟨hF, hFP⟩, hmax⟩
    have hF' := isCoatom_iff_isFacet hP hd (F := ⟨F, hF⟩)
    refine hF'.1 ⟨fun h => hFP (congrArg Subtype.val h), fun G hG => ?_⟩
    by_contra hGP
    exact hG.not_ge (hmax ⟨G.2, fun h => hGP (Subtype.ext h)⟩ hG.le)

/-- A vertex is a minimal nonempty face, and conversely. -/
theorem exists_eq_singleton_iff_minimal (hP : IsPolytope P) :
    (∃ v ∈ P.extremePoints ℝ, F = {v}) ↔ Minimal (fun G => IsFace P G ∧ G.Nonempty) F := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨⟨(isFace_singleton_iff hP).2 hv, singleton_nonempty v⟩, fun G hG h => ?_⟩
    rw [hG.2.subset_singleton_iff.1 h]
  · rintro ⟨⟨hF, hne⟩, hmin⟩
    obtain ⟨v, hv, hvF⟩ := exists_extremePoint_mem hP hF hne
    exact ⟨v, hv, (hmin ⟨(isFace_singleton_iff hP).2 hv, singleton_nonempty v⟩
      (singleton_subset_iff.2 hvF)).antisymm (singleton_subset_iff.2 hvF)⟩

/-! ### The face lattice is atomic and coatomic -/

/-- **The face lattice of a polytope is atomic**: every face is the join of its vertices
(G. M. Ziegler, *Lectures on Polytopes*, Theorem 2.7(v)). -/
instance FaceLattice.instIsAtomistic [h : Fact (IsPolytope P)] : IsAtomistic (FaceLattice P) where
  isLUB_atoms F := by
    refine ⟨{G | IsAtom G ∧ G ≤ F}, ⟨fun G hG => hG.2, fun G hG => ?_⟩, fun G hG => hG.1⟩
    refine (face_subset_iff h.out F.2 G.2).2 fun v hv hvF => ?_
    have hv' : (⟨{v}, (isFace_singleton_iff h.out).2 hv⟩ : FaceLattice P) ≤ G :=
      hG ⟨(isAtom_iff h.out).2 ⟨v, hv, rfl⟩, singleton_subset_iff.2 hvF⟩
    exact singleton_subset_iff.1 hv'

/-- A partial order isomorphic to a coatomistic one is coatomistic. -/
theorem isCoatomistic_of_orderIso {X Y : Type*} [PartialOrder X] [PartialOrder Y] [OrderTop X]
    [OrderTop Y] [IsCoatomistic Y] (e : X ≃o Y) : IsCoatomistic X where
  isGLB_coatoms b := by
    obtain ⟨s, hs, hs'⟩ := IsCoatomistic.isGLB_coatoms (e b)
    refine ⟨e.symm '' s, ?_, ?_⟩
    · rw [← e.symm_apply_apply b]
      exact e.symm.isGLB_image'.2 hs
    · rintro _ ⟨y, hy, rfl⟩
      exact (e.symm.isCoatom_iff y).2 (hs' y hy)

/-- **The face lattice of a polytope is coatomic**: every face is the meet of the facets that
contain it (G. M. Ziegler, *Lectures on Polytopes*, Theorem 2.7(v)). -/
instance FaceLattice.instIsCoatomistic [h : Fact (IsPolytope P)] :
    IsCoatomistic (FaceLattice P) := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · have hsub : Subsingleton (FaceLattice (∅ : Set E)) := ⟨fun F G => Subtype.ext
      ((subset_empty_iff.1 F.2.subset).trans (subset_empty_iff.1 G.2.subset).symm)⟩
    exact ⟨fun b => ⟨∅, by simpa using Subsingleton.elim b ⊤, by simp⟩⟩
  · obtain ⟨Q, hQ, -, -, ⟨e⟩⟩ := exists_dual h.out hne
    have := Fact.mk hQ
    exact isCoatomistic_of_orderIso e

/-! ### Faces from facets -/

/-- A point of a polytope outside of a nonempty face is outside of a facet that contains the face.
For the empty face see `exists_isFacet_notMem_of_affineDim_pos`. -/
theorem exists_isFacet_notMem (hP : IsPolytope P) (hF : IsFace P F) (hne : F.Nonempty) {x : E}
    (hx : x ∈ P) (hxF : x ∉ F) : ∃ H, IsFacet P H ∧ F ⊆ H ∧ x ∉ H := by
  have := Fact.mk hP
  by_contra hcon
  push Not at hcon
  have hx' := isFace_minimalFace hP hx
  have h : (⟨minimalFace P x, hx'⟩ : FaceLattice P) ≤ ⟨F, hF⟩ := by
    obtain ⟨s, hs, hs'⟩ := IsCoatomistic.isGLB_coatoms (⟨F, hF⟩ : FaceLattice P)
    refine (le_isGLB_iff hs).2 fun H hH => ?_
    have hHne : H.1.Nonempty := hne.mono (hs.1 hH)
    rcases (isCoatom_iff hP ⟨x, hx⟩).1 (hs' H hH) with h | ⟨-, h⟩
    · exact minimalFace_subset H.2 (hcon H.1 h (hs.1 hH))
    · exact absurd h hHne.ne_empty
  exact hxF (h (mem_minimalFace P x))

/-- In a polytope of dimension at least one every point is outside of some facet. -/
theorem exists_isFacet_notMem_of_affineDim_pos (hP : IsPolytope P) (hd : 1 ≤ affineDim P) (x : E) :
    ∃ H, IsFacet P H ∧ x ∉ H := by
  by_cases hx : x ∈ P
  · obtain ⟨v, hv, hvx⟩ : ∃ v ∈ P.extremePoints ℝ, v ≠ x := by
      by_contra hcon
      push Not at hcon
      have h1 : P ⊆ {x} := by
        rw [hP.convexHull_extremePoints]
        exact convexHull_min hcon (convex_singleton x)
      have h2 : affineDim P ≤ affineDim ({x} : Set E) := affineDim_mono h1
      rw [affineDim_singleton] at h2
      omega
    obtain ⟨H, hH, -, h⟩ := exists_isFacet_notMem hP ((isFace_singleton_iff hP).2 hv)
      (singleton_nonempty v) hx fun h => hvx (mem_singleton_iff.1 h).symm
    exact ⟨H, hH, h⟩
  · have hne : P.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      simp at hd
    obtain ⟨v, hv, -⟩ := exists_vertex_max hP hne 0
    obtain ⟨H, hH, -⟩ := exists_isFacet_superset hP ((isFace_singleton_iff hP).2 hv)
      (singleton_nonempty v) fun h => by
        rw [← h, affineDim_singleton] at hd
        omega
    exact ⟨H, hH, fun h => hx (hH.1.subset h)⟩

/-- **Every nonempty face is the intersection of the facets that contain it** (G. M. Ziegler,
*Lectures on Polytopes*, p. 58). For `F = P` the family of facets is empty. -/
theorem eq_inter_facets_of_nonempty (hP : IsPolytope P) (hF : IsFace P F) (hne : F.Nonempty) :
    F = P ∩ ⋂₀ {H | IsFacet P H ∧ F ⊆ H} := by
  refine Subset.antisymm (subset_inter hF.subset (subset_sInter fun H hH => hH.2)) ?_
  rintro x ⟨hx, hxH⟩
  by_contra hxF
  obtain ⟨H, hH, hFH, h⟩ := exists_isFacet_notMem hP hF hne hx hxF
  exact h (hxH H ⟨hH, hFH⟩)

/-- **Every face of a polytope of dimension at least one is the intersection of the facets that
contain it** (G. M. Ziegler, *Lectures on Polytopes*, p. 58). For `F = P` the family of facets is
empty; a polytope of dimension zero has no facets, and the empty face is not of this form. -/
theorem eq_inter_facets (hP : IsPolytope P) (hd : 1 ≤ affineDim P) (hF : IsFace P F) :
    F = P ∩ ⋂₀ {H | IsFacet P H ∧ F ⊆ H} := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · refine (eq_empty_of_forall_notMem ?_).symm
    rintro x ⟨-, hx⟩
    obtain ⟨H, hH, h⟩ := exists_isFacet_notMem_of_affineDim_pos hP hd x
    exact h (hx H ⟨hH, empty_subset H⟩)
  · exact eq_inter_facets_of_nonempty hP hF hne

/-- A proper nonempty face is the intersection of the facets that contain it. -/
theorem eq_sInter_facets (hP : IsPolytope P) (hF : IsFace P F) (hne : F.Nonempty) (hFP : F ≠ P) :
    F = ⋂₀ {H | IsFacet P H ∧ F ⊆ H} := by
  obtain ⟨H, hH, hFH⟩ := exists_isFacet_superset hP hF hne hFP
  conv_lhs => rw [eq_inter_facets_of_nonempty hP hF hne]
  exact inter_eq_right.2 fun x hx => hH.1.subset (hx H ⟨hH, hFH⟩)

/-- **The faces are the intersections of facets**: for a polytope `P` of dimension at least one the
faces are the sets `P ∩ ⋂ H ∈ S, H` for sets `S` of facets. -/
theorem isFace_iff_exists_facets (hP : IsPolytope P) (hd : 1 ≤ affineDim P) :
    IsFace P F ↔ ∃ S : Set (Set E), (∀ H ∈ S, IsFacet P H) ∧ F = P ∩ ⋂₀ S := by
  constructor
  · exact fun hF => ⟨{H | IsFacet P H ∧ F ⊆ H}, fun H hH => hH.1, eq_inter_facets hP hd hF⟩
  · rintro ⟨S, hS, rfl⟩
    exact isFace_sInter hP fun H hH => (hS H hH).1

/-- Comparison of faces by the facets that contain them. -/
theorem subset_iff_facets (hP : IsPolytope P) (hF : IsFace P F) (hG : IsFace P G)
    (hne : G.Nonempty) : F ⊆ G ↔ ∀ H, IsFacet P H → G ⊆ H → F ⊆ H := by
  refine ⟨fun h H _ hGH => h.trans hGH, fun h x hx => ?_⟩
  by_contra hxG
  obtain ⟨H, hH, hGH, hxH⟩ := exists_isFacet_notMem hP hG hne (hF.subset hx) hxG
  exact hxH (h H hH hGH hx)

/-- A nonempty face is determined by the facets that contain it. -/
theorem eq_of_facets_iff (hP : IsPolytope P) (hF : IsFace P F) (hG : IsFace P G)
    (hFne : F.Nonempty) (hGne : G.Nonempty) (h : ∀ H, IsFacet P H → (F ⊆ H ↔ G ⊆ H)) : F = G :=
  ((subset_iff_facets hP hF hG hGne).2 fun H hH => (h H hH).2).antisymm
    ((subset_iff_facets hP hG hF hFne).2 fun H hH => (h H hH).1)

/-- A vertex is the only point of `P` that lies in all facets through it. -/
theorem singleton_eq_inter_facets (hP : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) :
    {v} = P ∩ ⋂₀ {H | IsFacet P H ∧ v ∈ H} := by
  have := eq_inter_facets_of_nonempty hP ((isFace_singleton_iff hP).2 hv) (singleton_nonempty v)
  simpa only [singleton_subset_iff] using this

/-- The proper faces of a polytope of dimension at least one are the faces of the facets. -/
theorem isFace_and_ne_iff_exists_facet (hP : IsPolytope P) (hd : 1 ≤ affineDim P) :
    IsFace P F ∧ F ≠ P ↔ ∃ H, IsFacet P H ∧ IsFace H F := by
  constructor
  · rintro ⟨hF, hFP⟩
    rcases F.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨H, hH, -⟩ := exists_isFacet_notMem_of_affineDim_pos hP hd 0
      exact ⟨H, hH, isFace_empty H⟩
    · obtain ⟨H, hH, hFH⟩ := exists_isFacet_superset hP hF hne hFP
      exact ⟨H, hH, isFace_of_subset hF hH.1 hFH⟩
  · rintro ⟨H, hH, hF⟩
    refine ⟨hH.1.trans hP hF, ?_⟩
    rintro rfl
    exact hH.2.2.1 (hH.1.subset.antisymm hF.subset)

end FiniteDimensional

end TopComb.Polytopes
