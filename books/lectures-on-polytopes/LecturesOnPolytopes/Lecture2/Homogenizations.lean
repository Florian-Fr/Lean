module

public import TopComb.Polytopes.HomogenizationFaces

/-!
# Lecture 2: polytopes and their homogenizations

G. M. Ziegler, *Lectures on Polytopes*, Section 2.6, pp. 67–68.

The homogenization `Set.homogenization P` of `P ⊆ E` is a cone in `E × ℝ`; as on p. 68, the
additional coordinate, called the height, is the last one, and `P` is identified with the set of the
points `(x, 1)`. The faces of a cone, `PointedCone.Face C`, are its nonempty faces: the face `{0}`
of the homogenization corresponds to the empty face of the polytope.

An affine hyperplane `K` of `E × ℝ` that does not contain `0` is a set `{w | κ w = 1}` for a linear
function `κ`, and `hyperplaneSection C κ` is the section of `C` with `K`.

The end of the file contains the corresponding statements for polyhedra. If a polyhedron is
unbounded, its homogenization has additional faces, the faces at infinity, and it is the face
lattice of the homogenization that has the properties of Theorem 2.7.
-/

public section

open Set Convex Module TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **The homogenization of a polytope** (p. 67) is a pointed cone, that is, it contains no line,
and its face lattice is isomorphic to that of the polytope. The face `F` of `P` corresponds to the
homogenization of `F`, a cone of dimension `dim F + 1`, and the empty face to `{0}`. -/
theorem page_67_homogenization (hP : IsPolytope P) :
    (homogenization P : ConvexCone ℝ (E × ℝ)).Salient ∧
      ∃ e : FaceLattice P ≃o PointedCone.Face (homogenization P), ∀ F,
        (e F).toPointedCone = homogenization F.1 ∧
          finrank ℝ (Submodule.span ℝ ((e F).toPointedCone : Set (E × ℝ))) = faceRank F.1 :=
  ⟨salient_homogenization hP, homogenizationOrderIso hP, fun F =>
    ⟨rfl, finrank_span_homogenization F.1⟩⟩

/-- **Admissible hyperplanes** (pp. 67–68). The hyperplane `K = {w | κ w = 1}` meets every ray of
the homogenization of a polytope that starts at `0` if and only if `κ (v, 1) > 0` for all vertices
`v` of the polytope. -/
theorem page_68_admissible (hP : IsPolytope P) (κ : Dual ℝ (E × ℝ)) :
    (∀ w ∈ homogenization P, w ≠ 0 → ∃ t : ℝ, 0 ≤ t ∧ κ (t • w) = 1) ↔
      ∀ v ∈ P.extremePoints ℝ, 0 < κ (v, 1) :=
  forall_exists_smul_mem_hyperplaneSection_iff.trans (forall_pos_iff_forall_extremePoints hP)

/-- **Sections with admissible hyperplanes** (p. 67). If the hyperplane `K = {w | κ w = 1}` is
admissible, the section of the homogenization of `P` with `K` is a polytope, and its face lattice is
isomorphic to the face lattices of the homogenization and of `P`. The isomorphisms send a face `F`
of `P` to its homogenization and to the section of the latter with `K`. -/
theorem page_67_section (hP : IsPolytope P) (κ : Dual ℝ (E × ℝ))
    (hκ : ∀ w ∈ homogenization P, w ≠ 0 → ∃ t : ℝ, 0 ≤ t ∧ κ (t • w) = 1) :
    IsPolytope (hyperplaneSection (homogenization P) κ) ∧
      ∃ (e : FaceLattice P ≃o PointedCone.Face (homogenization P))
        (e' : PointedCone.Face (homogenization P) ≃o
          FaceLattice (hyperplaneSection (homogenization P) κ)),
        (∀ F, (e F).toPointedCone = homogenization F.1) ∧
          ∀ G, (e' G).1 = hyperplaneSection G.toPointedCone κ := by
  have hκ' := forall_exists_smul_mem_hyperplaneSection_iff.1 hκ
  have hfg := (isConvexPolyhedron_of_isPolytope hP).fg_homogenization
  exact ⟨isPolytope_hyperplaneSection hfg hκ', homogenizationOrderIso hP,
    coneFaceOrderIso hfg hκ', fun _ => rfl, fun _ => rfl⟩

/-! ### Polyhedra -/

/-- **The faces of a polyhedron and of its homogenization** (Section 2.6, for polyhedra). Let `P` be
a nonempty polyhedron, bounded or not. The nonempty faces of `P` correspond to the faces of the
homogenization with a point of height one, a face `F` to its homogenization. The other faces of the
homogenization are contained in the face of all vectors of height zero, and they correspond to the
faces of the recession cone. This face is `{0}` if and only if `P` is bounded. -/
theorem page_67_polyhedra (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty) :
    (∃ e : {F : FaceLattice P // F.1.Nonempty} ≃o
        {G : PointedCone.Face (homogenization P) // ∃ x, (x, (1 : ℝ)) ∈ G},
      ∀ F, (e F).1.toPointedCone = homogenization F.1.1) ∧
      ∃ G₀ : PointedCone.Face (homogenization P),
        (∀ w, w ∈ G₀ ↔ w ∈ homogenization P ∧ w.2 = 0) ∧
        (∀ G, G ≤ G₀ ↔ ¬ ∃ x, (x, (1 : ℝ)) ∈ G) ∧
        (∃ e : PointedCone.Face (recessionCone ℝ P) ≃o Iic G₀,
          ∀ F x t, (x, t) ∈ (e F).1 ↔ x ∈ F ∧ t = 0) ∧
        (G₀.toPointedCone = ⊥ ↔ Bornology.IsBounded P) :=
  ⟨⟨polyhedronFaceOrderIso hP, fun _ => rfl⟩, faceAtInfinity P, fun _ => mem_faceAtInfinity,
    fun _ => le_faceAtInfinity_iff,
    ⟨recessionFaceOrderIso hP.convex hP.isClosed hne, fun F _ _ =>
      mem_recessionFaceOrderIso hP.convex hP.isClosed hne F⟩, faceAtInfinity_eq_bot_iff hP hne⟩

/-- **The face lattice of the homogenization of a polyhedron** (Section 2.6 with Theorem 2.7, for
polyhedra). It is isomorphic to the face lattice of a polytope, and it has the diamond property: an
interval `[G, H]` with `dim H = dim G + 2` has four elements. -/
theorem page_67_diamond (hP : TauCeti.IsConvexPolyhedron P) :
    (∃ Q : Set (E × ℝ), IsPolytope Q ∧
      Nonempty (PointedCone.Face (homogenization P) ≃o FaceLattice Q)) ∧
      ∀ G H : PointedCone.Face (homogenization P), G ≤ H →
        finrank ℝ (Submodule.span ℝ (H.toPointedCone : Set (E × ℝ))) =
          finrank ℝ (Submodule.span ℝ (G.toPointedCone : Set (E × ℝ))) + 2 →
        (Icc G H).ncard = 4 := by
  obtain ⟨Q, hQ, e, -⟩ := exists_isPolytope_faceOrderIso hP.fg_homogenization
  exact ⟨⟨Q, hQ, ⟨e⟩⟩, fun _ _ => ncard_Icc_homogenization_eq_four hP⟩

/-- **The diamond property and unbounded polyhedra.** The statement of Theorem 2.7(iii) is one on
polytopes: the ray `[0, ∞)` has the rank two, but there are three faces, `∅`, `{0}` and the ray, in
the interval from the empty face to the ray. -/
theorem page_67_ray :
    faceRank (Ici (0 : ℝ)) = faceRank (∅ : Set ℝ) + 2 ∧
      (Icc (⊥ : FaceLattice (Ici (0 : ℝ))) ⊤).ncard = 3 :=
  ncard_faceLattice_Ici

end LecturesOnPolytopes
