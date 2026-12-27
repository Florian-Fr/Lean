module

public import TopComb.Polytopes.CubeFaceLattice
public import TopComb.Polytopes.Graph
public import TopComb.Polytopes.SimpleForms

/-!
# Chapter 5: Faces, face lattices, simple and simplicial polytopes

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.3, pp. 86–90.

`Convex.IsFace P F` says that `F` is a face of `P`, where the empty set and `P` are faces;
`Convex.IsKFace P k F` that it is a face of dimension `k`. The vertices are the extreme points
`P.extremePoints ℝ`.
-/

public section

open Set Convex TopComb.Polytope TopComb.Polytopes

namespace LecturesOnDiscreteGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **Definition 5.3.1** (pp. 86–87). A face of a polytope `P` is `P` itself, the empty set, or a
set `P ∩ h` for a hyperplane `h` such that `P` lies in one of the closed half-spaces of `h`.
Vertices, edges and facets are the faces of dimension `0`, `1` and `dim P - 1`. -/
theorem definition_5_3_1 (hP : IsPolytope P) :
    (∀ F, IsFace P F ↔ F = P ∨ F = ∅ ∨ ∃ (l : StrongDual ℝ E) (c : ℝ), l ≠ 0 ∧
      P ⊆ {x | l x ≤ c} ∧ F = P ∩ {x | l x = c}) ∧
      (∀ v, v ∈ P.extremePoints ℝ ↔ IsFace P {v}) ∧
      (∀ F, IsEdge P F ↔ IsFace P F ∧ F.Nonempty ∧ affineDim F = 1) ∧
      ∀ F, IsFacet P F ↔ IsFace P F ∧ F.Nonempty ∧ F ≠ P ∧ affineDim F + 1 = affineDim P := by
  refine ⟨fun F => ⟨fun hF => ?_, ?_⟩, fun v => (isFace_singleton_iff hP).symm, fun F => Iff.rfl,
    fun F => Iff.rfl⟩
  · rcases F.eq_empty_or_nonempty with hne | hne
    · exact .inr (.inl hne)
    by_cases hFP : F = P
    · exact .inl hFP
    refine .inr (.inr ?_)
    obtain ⟨l, hl⟩ := hF hne
    obtain ⟨x, hx⟩ := hne
    have hx' := hx
    rw [hl] at hx'
    refine ⟨l, l x, fun h => hFP ?_, fun y hy => hx'.2 y hy, ?_⟩
    · rw [hl, h]
      ext
      simp
    · rw [hl]
      ext y
      exact and_congr_right fun hy => ⟨fun h => (hx'.2 y hy).antisymm (h x hx'.1),
        fun h z hz => (hx'.2 z hz).trans h.ge⟩
  · rintro (rfl | rfl | ⟨l, c, -, hl, rfl⟩)
    · exact isFace_self F
    · exact isFace_empty P
    · rintro ⟨x, hx⟩
      refine ⟨l, ?_⟩
      ext y
      exact and_congr_right fun hy => ⟨fun h z hz => (hl hz).trans h.ge,
        fun h => (hl hy).antisymm (hx.2.ge.trans (h x hx.1))⟩

/-- **Proposition 5.3.2(i)** (p. 87). The vertices of a polytope are its extremal points, that is,
the points `v` of `P` that do not lie in the convex hull of `P \ {v}`, and the polytope is the
convex hull of its vertices. -/
theorem proposition_5_3_2_i (hP : IsPolytope P) :
    (∀ v, IsFace P {v} ↔ v ∈ P ∧ v ∉ convexHull ℝ (P \ {v})) ∧
      P = convexHull ℝ {v | IsFace P {v}} := by
  have hconv : Convex ℝ P := by
    obtain ⟨S, rfl⟩ := hP
    exact convex_convexHull ℝ _
  refine ⟨fun v => (isFace_singleton_iff hP).trans
    (hconv.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff), ?_⟩
  simp only [isFace_singleton_iff hP]
  exact hP.convexHull_extremePoints

/-- **Proposition 5.3.2(ii)** (p. 87). The faces of a face `F` of a polytope `P` are the faces of
`P` that are contained in `F`, and the same holds for the vertices. -/
theorem proposition_5_3_2_ii (hP : IsPolytope P) {F : Set E} (hF : IsFace P F) :
    (∀ G, IsFace F G ↔ IsFace P G ∧ G ⊆ F) ∧ F.extremePoints ℝ = P.extremePoints ℝ ∩ F :=
  ⟨fun _ => ⟨fun h => ⟨hF.trans hP h, h.subset⟩, fun h => isFace_of_subset h.1 hF h.2⟩,
    hF.extremePoints_eq⟩

/-- **The faces of a simplex** (p. 88). The vertex sets of the faces of a simplex are all subsets of
its vertex set. A simplex of dimension `d` has `C(d + 1, k + 1)` faces of dimension `k` and
`2 ^ (d + 1)` faces in all. -/
theorem page_88_simplex_faces {d : ℕ} (hP : IsSimplex P) (hne : P.Nonempty)
    (hd : affineDim P = d) :
    (∀ S ⊆ P.extremePoints ℝ, IsFace P (convexHull ℝ S)) ∧
      (∀ k, {F | IsKFace P k F}.ncard = (d + 1).choose (k + 1)) ∧
      {F | IsFace P F}.ncard = 2 ^ (d + 1) := by
  have hfin : Finite (P.extremePoints ℝ) := hP.isPolytope.extremePoints_finite
  have hcard : Nat.card (P.extremePoints ℝ) = d + 1 := by
    rw [Nat.card_coe_set_eq, (isSimplex_iff_ncard_extremePoints hP.isPolytope).1 hP,
      faceRank_of_nonempty hne, hd]
  refine ⟨fun S hS => hP.isFace_convexHull hS, fun k => ?_, ?_⟩
  · have h := ncard_faces_of_orderIso_Ici hP.isPolytope (F := ⊥)
      ((iciBotOrderIso P).trans (simplexFaceOrderIso hP)) (k + 1)
    rw [hcard] at h
    rw [← h]
    congr 1
    ext F
    have h0 : faceRank (⊥ : FaceLattice P).1 = 0 := faceRank_empty
    rw [mem_ofPred_eq, mem_ofPred_eq, h0]
    refine and_congr_right fun _ => ⟨fun h => ⟨empty_subset _, ?_⟩, fun h => ?_⟩
    · rw [faceRank_of_nonempty h.1, h.2, zero_add]
    · rcases F.eq_empty_or_nonempty with rfl | hF
      · have := h.2
        rw [faceRank_empty] at this
        omega
      · have := h.2
        rw [faceRank_of_nonempty hF] at this
        exact ⟨hF, by omega⟩
  · rw [← Nat.card_coe_set_eq]
    refine (Nat.card_congr (simplexFaceOrderIso hP).toEquiv).trans ?_
    have := Fintype.ofFinite (P.extremePoints ℝ)
    rw [Nat.card_eq_fintype_card, Fintype.card_set, ← Nat.card_eq_fintype_card, hcard]

/-- **The faces of the cube** (p. 88). The nonempty faces of the `d`-dimensional cube correspond to
the sign vectors in `{-1, 0, 1}^d`: the face of `σ` consists of the points of the cube with `x_i =
σ_i` for all `i` with `σ_i ≠ 0`, and its dimension is the number of the zeros of `σ`. So the cube
has `3 ^ d + 1` faces. -/
theorem page_88_cube_faces (d : ℕ) :
    BijOn (fun σ : Fin d → SignType => {x | x ∈ cube d ∧ ∀ i, σ i ≠ 0 → x i = σ i}) univ
        {F | IsFace (cube d) F ∧ F.Nonempty} ∧
      (∀ σ : Fin d → SignType, affineDim {x | x ∈ cube d ∧ ∀ i, σ i ≠ 0 → x i = σ i} =
        (Finset.univ.filter fun i => σ i = 0).card) ∧
      {F | IsFace (cube d) F}.ncard = 3 ^ d + 1 := by
  have hs : ∀ σ : CubeFace d, {x | x ∈ cube d ∧ ∀ i, σ i ≠ 0 → x i = σ i} = σ.toSet := fun σ => by
    ext x
    exact CubeFace.mem_toSet.symm
  refine ⟨⟨fun σ _ => ?_, fun σ _ τ _ h => ?_, fun F hF => ?_⟩, fun σ => ?_, ?_⟩
  · dsimp only
    rw [hs σ]
    exact ⟨CubeFace.isFace_toSet σ, CubeFace.toSet_nonempty σ⟩
  · dsimp only at h
    rw [hs σ, hs τ] at h
    exact le_antisymm (α := CubeFace d) (toSet_subset_toSet_iff.1 h.subset)
      (toSet_subset_toSet_iff.1 h.superset)
  · obtain ⟨σ, hσ⟩ := (cubeFaceOrderIso d).surjective ⟨F, hF.1⟩
    induction σ using WithBot.recBotCoe with
    | bot =>
      rw [map_bot] at hσ
      exact absurd (congrArg Subtype.val hσ).symm hF.2.ne_empty
    | coe σ =>
      refine ⟨σ, mem_univ _, (hs σ).trans ?_⟩
      rw [← cubeFaceOrderIso_coe, hσ]
  · exact (congrArg affineDim (hs σ)).trans (CubeFace.affineDim_toSet σ)
  · rw [← Nat.card_coe_set_eq]
    refine (Nat.card_congr (cubeFaceOrderIso d).symm.toEquiv).trans ?_
    change Nat.card (Option (Fin d → SignType)) = _
    rw [Finite.card_option]
    simp [Nat.card_eq_fintype_card, show Fintype.card SignType = 3 from rfl]

omit [FiniteDimensional ℝ E] in
/-- **Definition 5.3.4** (p. 89). Two polytopes are combinatorially equivalent if there is a
bijection between their faces that preserves the inclusion in both directions. -/
theorem definition_5_3_4 (P Q : Set E) :
    CombinatoriallyEquivalent P Q ↔
      ∃ φ : {F : Set E // IsFace P F} → {F : Set E // IsFace Q F}, Function.Bijective φ ∧
        ∀ F G, F.1 ⊆ G.1 ↔ (φ F).1 ⊆ (φ G).1 :=
  ⟨fun ⟨e⟩ => ⟨e, e.bijective, fun _ _ => e.le_iff_le.symm⟩, fun ⟨φ, hφ, h⟩ =>
    ⟨⟨Equiv.ofBijective φ hφ, fun {_ _} => (h _ _).symm⟩⟩⟩

/-- **The face lattice** (p. 89). The faces of a polytope form a finite lattice, in which the meet
of two faces is their intersection. It is graded by the rank `dim F + 1`, where the empty face has
rank `0`: the rank increases by one from a face to a face that covers it. -/
theorem page_89_face_lattice (hP : IsPolytope P) :
    Finite (FaceLattice P) ∧
      (∀ F G : FaceLattice P, ∃ H : FaceLattice P, H.1 = F.1 ∩ G.1 ∧ IsGLB {F, G} H) ∧
      (∀ F G : FaceLattice P, ∃ H, IsLUB {F, G} H) ∧
      (∀ F G : FaceLattice P, F < G → faceRank F.1 < faceRank G.1) ∧
      (∀ F G : FaceLattice P, F ⋖ G → faceRank G.1 = faceRank F.1 + 1) ∧
      faceRank (∅ : Set E) = 0 ∧ ∀ F : Set E, F.Nonempty → faceRank F = affineDim F + 1 := by
  have : Fact (IsPolytope P) := ⟨hP⟩
  exact ⟨inferInstance, fun F G => ⟨F ⊓ G, rfl, isGLB_pair⟩, fun F G => ⟨F ⊔ G, isLUB_pair⟩,
    fun _ _ h => faceRank_lt hP h, fun _ _ h => faceRank_covBy hP h, faceRank_empty,
    fun _ h => faceRank_of_nonempty h⟩

/-- **Definition 5.3.6** (p. 90). A polytope is simplicial if every facet is a simplex. A polytope
of dimension `d` is simple if every vertex lies in exactly `d` facets. -/
theorem definition_5_3_6 (hP : IsPolytope P) :
    (IsSimplicial P ↔ ∀ F, IsFacet P F → IsSimplex F) ∧
      (IsSimple P ↔ ∀ v ∈ P.extremePoints ℝ, {F | IsFacet P F ∧ v ∈ F}.ncard = affineDim P) :=
  ⟨(isSimplicial_tfae hP).out 1 2, (isSimple_tfae hP).out 1 5⟩

/-- **Faces of simplicial polytopes** (p. 90). The faces of a simplex are simplices, and so every
proper face of a simplicial polytope is a simplex. -/
theorem page_90_proper_faces :
    (∀ F, IsSimplex P → IsFace P F → IsSimplex F) ∧
      (IsPolytope P → IsSimplicial P → ∀ F, IsFace P F → F ≠ P → IsSimplex F) :=
  ⟨fun _ h hF => h.of_isFace hF, fun hP h => ((isSimplicial_tfae hP).out 1 3).1 h⟩

end LecturesOnDiscreteGeometry
