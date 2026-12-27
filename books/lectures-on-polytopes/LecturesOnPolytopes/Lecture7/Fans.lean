module

public import TauCeti.Geometry.Convex.Cone.Face.Exposed
public import TopComb.Convex.ArrangementFans
public import TopComb.Convex.SimplicialFans
public import TopComb.Polytopes.NonpolytopalFan

/-!
# Lecture 7: fans

G. M. Ziegler, *Lectures on Polytopes*, Section 7.1, pp. 191–195: fans, face fans and normal fans of
polytopes, the fans of hyperplane arrangements, a fan that is not a face fan, and three operations
on fans.

A polyhedral cone is a finitely generated `PointedCone ℝ E`; its faces are the relation
`PointedCone.IsFaceOf`. A fan is a term of type `TopComb.PolyhedralFan E`. `definition_7_1` compares
this structure with families of sets in which "face" has the meaning of `Convex.IsFace`, the
meaning for polytopes. Fans are not assumed to be complete. The normal fan is a fan in the space
`StrongDual ℝ E` of the linear functionals.
-/

@[expose] public section

open Module Set Convex TopComb TopComb.Polytopes TopComb.AffineArrangement
open scoped TopComb.SignVector

namespace LecturesOnPolytopes

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A family of sets is a fan: finitely many polyhedral cones, closed under nonempty faces, such
that any two cones meet in a common face. -/
structure IsFanOfSets (𝓕 : Set (Set E)) : Prop where
  /-- The family is finite. -/
  finite : 𝓕.Finite
  /-- The members are polyhedral cones. -/
  cone : ∀ S ∈ 𝓕, ∃ C : PointedCone ℝ E, C.FG ∧ (C : Set E) = S
  /-- Nonempty faces of members are members. -/
  face : ∀ S ∈ 𝓕, ∀ G : Set E, G.Nonempty → IsFace S G → G ∈ 𝓕
  /-- Two members meet in a face of both. -/
  inter : ∀ S ∈ 𝓕, ∀ T ∈ 𝓕, IsFace S (S ∩ T) ∧ IsFace T (S ∩ T)

omit [FiniteDimensional ℝ E] in
/-- **Definition 7.1** (p. 191), fans. The families of nonempty polyhedral cones with the two
properties of the definition are the sets of the cones of the terms of `PolyhedralFan E`, and the
fan is complete if the union of the cones is the whole space. -/
theorem definition_7_1 :
    (∀ 𝓕 : Set (Set E), IsFanOfSets 𝓕 ↔
      ∃ Φ : PolyhedralFan E, 𝓕 = (fun C : PointedCone ℝ E => (C : Set E)) '' Φ.cones) ∧
    ∀ Φ : PolyhedralFan E, Φ.IsComplete ↔ ⋃ C ∈ Φ.cones, (C : Set E) = univ := by
  have hface : ∀ {C D : PointedCone ℝ E}, D.FG → (IsFace (D : Set E) (C : Set E) ↔
      C.IsFaceOf D) := fun {C D} hD => by
    constructor
    · intro h
      obtain ⟨G, hG, h1⟩ := IsExposed.exists_isFaceOf_coe_eq h ⟨0, C.zero_mem⟩
      rwa [← SetLike.coe_injective h1]
    · exact fun h => h.isExposed_of_fg hD
  refine ⟨fun 𝓕 => ⟨fun h => ?_, ?_⟩, fun Φ => ?_⟩
  · refine ⟨⟨{C | C.FG ∧ (C : Set E) ∈ 𝓕}, ?_, fun C hC => hC.1, fun C hC D hD => ?_,
      fun C hC D hD => ?_⟩, ?_⟩
    · exact Finite.of_finite_image (f := fun C : PointedCone ℝ E => (C : Set E))
        (h.finite.subset (by rintro _ ⟨C, hC, rfl⟩; exact hC.2)) SetLike.coe_injective.injOn
    · exact ⟨fg_of_isFaceOf hD hC.1, h.face _ hC.2 _ ⟨0, D.zero_mem⟩ ((hface hC.1).2 hD)⟩
    · exact (hface hC.1).1 (h.inter _ hC.2 _ hD.2).1
    · ext S
      constructor
      · intro hS
        obtain ⟨C, hC, rfl⟩ := h.cone S hS
        exact ⟨C, ⟨hC, hS⟩, rfl⟩
      · rintro ⟨C, hC, rfl⟩
        exact hC.2
  · rintro ⟨Φ, rfl⟩
    refine ⟨Φ.finite_cones.image _, ?_, ?_, ?_⟩
    · rintro _ ⟨C, hC, rfl⟩
      exact ⟨C, Φ.fg C hC, rfl⟩
    · rintro _ ⟨C, hC, rfl⟩ G hne hG
      obtain ⟨D, hD, rfl⟩ := IsExposed.exists_isFaceOf_coe_eq hG hne
      exact ⟨D, Φ.mem_of_isFaceOf C hC D hD, rfl⟩
    · rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩
      refine ⟨(hface (C := C ⊓ D) (Φ.fg C hC)).2 (Φ.inf_isFaceOf C hC D hD), ?_⟩
      have h := (hface (C := D ⊓ C) (Φ.fg D hD)).2 (Φ.inf_isFaceOf D hD C hC)
      rwa [inf_comm] at h
  · rfl

omit [FiniteDimensional ℝ E] in
/-- **Pointed fans** (p. 192): if `{0}` is a cone of the fan, then it is a face of every cone, and
no cone contains a line. -/
theorem page_192_pointed {Φ : PolyhedralFan E} (h : Φ.IsPointed) {C : PointedCone ℝ E}
    (hC : C ∈ Φ.cones) : (⊥ : PointedCone ℝ E).IsFaceOf C ∧ C.lineal = ⊥ :=
  ⟨h.bot_isFaceOf hC, (PolyhedralFan.isPointed_iff_lineal_eq_bot hC).1 h⟩

/-- **Simplicial fans** (p. 192): simplicial cones contain no line, and a simplicial fan with a cone
is pointed. In the plane every pointed fan is simplicial. -/
theorem page_192_simplicial :
    (∀ C : PointedCone ℝ E, C.IsSimplicial → (C : ConvexCone ℝ E).Salient) ∧
    (∀ Φ : PolyhedralFan E, Φ.IsSimplicial → Φ.cones.Nonempty → Φ.IsPointed) ∧
    (finrank ℝ E = 2 → ∀ Φ : PolyhedralFan E, Φ.IsPointed → Φ.IsSimplicial) :=
  ⟨fun _ hC => PolyhedralFan.salient_of_isSimplicial hC, fun _ h hne => h.isPointed hne,
    fun h2 _ h => h.isSimplicial_of_finrank_le_two h2.le⟩

/-- **The relative interiors of the cones of a complete fan form a partition of the space**
(p. 192). -/
theorem page_192_partition {Φ : PolyhedralFan E} (h : Φ.IsComplete) :
    (∀ C ∈ Φ.cones, (intrinsicInterior ℝ (C : Set E)).Nonempty) ∧
      ∀ x : E, ∃! C, C ∈ Φ.cones ∧ x ∈ intrinsicInterior ℝ (C : Set E) :=
  ⟨fun C _ => Set.Nonempty.intrinsicInterior C.convex ⟨0, C.zero_mem⟩,
    h.existsUnique_mem_intrinsicInterior⟩

/-- **Example 7.2** (p. 192), the face fan. Let `P` be a polytope with `0` in its relative interior.
The cones over the proper faces of `P` form a pointed fan, its union is the linear hull of `P`, and
it is complete if and only if `0` is an interior point of `P`. The cones are ordered like the
faces. -/
theorem example_7_2 {P : Set E} (hP : IsPolytope P) (h0 : 0 ∈ intrinsicInterior ℝ P) :
    (faceFan hP h0).cones = {C | ∃ F, IsFace P F ∧ F ≠ P ∧ PointedCone.hull ℝ F = C} ∧
    (faceFan hP h0).IsPointed ∧ (faceFan hP h0).support = Submodule.span ℝ P ∧
    ((faceFan hP h0).IsComplete ↔ 0 ∈ interior P) ∧
    Nonempty ({F : FaceLattice P // F ≠ ⊤} ≃o (faceFan hP h0).cones) :=
  ⟨rfl, isPointed_faceFan, support_faceFan, isComplete_faceFan_iff, ⟨faceFanOrderIso hP h0⟩⟩

/-- **Example 7.3** (p. 193), the normal fan. The normal cone of a face `F` of a nonempty polytope
`P` consists of the functionals that take their maximum over `P` at all points of `F`. The normal
cones of the nonempty faces form a complete fan in the dual space. Larger faces have smaller cones.
The fan is pointed if and only if `P` has the dimension of the space. -/
theorem example_7_3 {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) :
    (∀ F ⊆ P, ∀ c : StrongDual ℝ E,
      c ∈ normalCone P F ↔ F ⊆ {x ∈ P | ∀ y ∈ P, c y ≤ c x}) ∧
    (normalFan hP).cones = {C | ∃ F, IsFace P F ∧ F.Nonempty ∧ normalCone P F = C} ∧
    (normalFan hP).IsComplete ∧
    (∀ F G, IsFace P F → IsFace P G → G.Nonempty →
      (normalCone P G ≤ normalCone P F ↔ F ⊆ G)) ∧
    ((normalFan hP).IsPointed ↔ vectorSpan ℝ P = ⊤) ∧
    (vectorSpan ℝ P = ⊤ → normalCone P P = ⊥) := by
  refine ⟨fun F hF c => mem_normalCone_iff_subset hF, rfl, isComplete_normalFan hP hne,
    fun F G hF hG hGne => normalCone_le_normalCone_iff hF.subset hG hGne,
    isPointed_normalFan_iff hP hne, fun h => ?_⟩
  have h1 : (normalFan hP).IsPointed := (isPointed_normalFan_iff hP hne).2 h
  obtain ⟨F, hF, hFne, h2⟩ := h1
  exact le_bot_iff.1 (h2 ▸ normalCone_antitone hF.subset)

/-- **The normal fan and linear programming** (p. 193): a functional `c` is an inner point of the
cone of the face `F` if and only if `F` is the set of the optimal solutions of the problem to
maximize `c x` over `P`. -/
theorem page_193_linear_programming {P : Set E} (hP : IsPolytope P) {F : Set E} (hF : IsFace P F)
    (hne : F.Nonempty) (c : StrongDual ℝ E) :
    c ∈ intrinsicInterior ℝ (normalCone P F : Set (StrongDual ℝ E)) ↔
      {x ∈ P | ∀ y ∈ P, c y ≤ c x} = F := by
  rw [mem_intrinsicInterior_iff_isInnerPoint]
  exact isInnerPoint_normalCone_iff hP hF hne

/-- **The face fan and separation** (p. 193): for each cone of the face fan there is one linear
functional `φ` with `φ x ≤ 1` on `P` that decides, for every point `v` of the cone and every
`α ≥ 0`, whether `α • v` lies in `P`. -/
theorem page_193_separation {P : Set E} (hP : IsPolytope P) (h0 : 0 ∈ intrinsicInterior ℝ P)
    {C : PointedCone ℝ E} (hC : C ∈ (faceFan hP h0).cones) :
    ∃ φ : StrongDual ℝ E, (∀ x ∈ P, φ x ≤ 1) ∧
      ∀ v ∈ C, ∀ α : ℝ, 0 ≤ α → (α • v ∈ P ↔ φ (α • v) ≤ 1) := by
  obtain ⟨φ, hφ, rfl⟩ := mem_cones_faceFan_iff_functional.1 hC
  refine ⟨φ, hφ, fun v hv α hα => ?_⟩
  rw [smul_mem_iff_of_mem_hull hP.convex (intrinsicInterior_subset h0) hφ hv hα, map_smul,
    smul_eq_mul]

/-- **Example 7.4** (pp. 193–194), the fan of a hyperplane arrangement. For finitely many linear
forms `c i` the closed faces of the arrangement of the hyperplanes `c i x = 0` form a complete fan.
The cones correspond to the sign vectors `(sign (c i x))ᵢ` of the points, that is, to the covectors
of the configuration `c`, with the componentwise order. -/
theorem example_7_4 {ι : Type*} [Finite ι] (c : ι → Dual ℝ E) :
    (fan c).IsComplete ∧
    (∀ C, C ∈ (fan c).cones ↔ ∃ σ ∈ (OrientedMatroid.ofVectors ℝ c).covectors, signCone c σ = C) ∧
    (∀ σ x, x ∈ signCone c σ ↔ ∀ i, 0 ≤ (σ i : ℝ) * c i x ∧ (σ i = 0 → c i x = 0)) ∧
    (∀ σ ∈ (OrientedMatroid.ofVectors ℝ c).covectors, ∀ τ,
      (signCone c σ ≤ signCone c τ ↔ σ ≤ₛ τ)) ∧
    Nonempty ((OrientedMatroid.ofVectors ℝ c).Covector ≃o (fan c).cones) := by
  refine ⟨isComplete_fan c, fun C => ?_, fun σ x => mem_signCone_iff, fun σ hσ τ =>
    signCone_le_signCone_iff (mem_faces_centralForms_iff.2 hσ),
    ⟨(faceOrderIsoCovector c).symm.trans (fanOrderIso c)⟩⟩
  simp only [mem_cones_fan, mem_faces_centralForms_iff]

/-- **Example 7.5** (p. 194): there is a complete simplicial fan in `ℝ³` that is not the face fan of
a polytope. The fan `TopComb.Polytopes.twistedFan` has seven rays. -/
theorem example_7_5 : ∃ Φ : PolyhedralFan (Fin 3 → ℝ), Φ.IsComplete ∧ Φ.IsSimplicial ∧
    ∀ (P : Set (Fin 3 → ℝ)) (hP : IsPolytope P) (h0 : 0 ∈ intrinsicInterior ℝ P),
      Φ ≠ faceFan hP h0 :=
  ⟨twistedFan, isComplete_twistedFan, isSimplicial_twistedFan, fun P hP h0 h =>
    not_isPolytopal_twistedFan ⟨P, hP, h0, h⟩⟩

omit [FiniteDimensional ℝ F] in
/-- **Definition 7.6** (pp. 194–195). The products of the cones of two fans form a fan, the direct
sum; the intersections of the cones of two fans in the same space form a fan, the common refinement;
and the intersections of the cones of a fan with a linear subspace `V` form a fan, the restriction,
which is the common refinement with the fan whose only cone is `V`. Direct sums and common
refinements of complete fans are complete. -/
theorem definition_7_6 (Φ Ψ : PolyhedralFan E) (Θ : PolyhedralFan F) (V : Submodule ℝ E) :
    (Φ.prod Θ).cones = {K | ∃ C ∈ Φ.cones, ∃ D ∈ Θ.cones, C.prod D = K} ∧
    (Φ ⊓ Ψ).cones = {K | ∃ C ∈ Φ.cones, ∃ D ∈ Ψ.cones, C ⊓ D = K} ∧
    (PolyhedralFan.ofSubmodule V).cones = {PointedCone.ofSubmodule V} ∧
    (Φ ⊓ .ofSubmodule V).cones = {K | ∃ C ∈ Φ.cones, C ⊓ PointedCone.ofSubmodule V = K} ∧
    (Φ.IsComplete → Θ.IsComplete → (Φ.prod Θ).IsComplete) ∧
    (Φ.IsComplete → Ψ.IsComplete → (Φ ⊓ Ψ).IsComplete) :=
  ⟨Set.ext fun _ => PolyhedralFan.mem_cones_prod, Set.ext fun _ => PolyhedralFan.mem_cones_inf,
    Set.ext fun _ => PolyhedralFan.mem_cones_ofSubmodule,
    Set.ext fun _ => PolyhedralFan.mem_cones_inf_ofSubmodule, fun h h' => h.prod h',
    fun h h' => h.inf h'⟩

/-- **The common refinement** (p. 195) of two fans is their greatest common refinement, where a fan
refines another one if each of its cones lies in a cone of the other one. -/
theorem page_195_refinement (Φ Ψ Θ : PolyhedralFan E) :
    Θ ≤ Φ ⊓ Ψ ↔ (∀ C ∈ Θ.cones, ∃ D ∈ Φ.cones, C ≤ D) ∧ ∀ C ∈ Θ.cones, ∃ D ∈ Ψ.cones, C ≤ D :=
  le_inf_iff

end LecturesOnPolytopes
