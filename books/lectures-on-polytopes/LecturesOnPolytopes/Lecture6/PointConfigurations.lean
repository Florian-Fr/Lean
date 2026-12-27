module

public import LecturesOnPolytopes.Lecture6.SignVectors
public import TopComb.Polytopes.Facets
public import TopComb.Polytopes.GaleRadon
public import TopComb.Polytopes.GaleVertexFigures

/-!
# Lecture 6: circuits, cocircuits and faces of point configurations

G. M. Ziegler, *Lectures on Polytopes*, Sections 6.1–6.3 and 6.6, pp. 150–157, 165 and 179.

A configuration is a finite family `x : ι → E` of points; points can be repeated. Its oriented
matroid `TopComb.Polytopes.pointMatroid x` is that of the vectors `(1, x i)`. Two families with the
same index set are *combinatorially equivalent* (`TopComb.Polytopes.LabelledEquivalent`) if there is
an isomorphism of the face lattices of the convex hulls that preserves the sets of indices of the
points on the faces.
-/

public section

open Module Set Convex TopComb TopComb.SignVector TopComb.OrientedMatroid TopComb.Polytopes
  TopComb.VectorConfiguration

namespace LecturesOnPolytopes

variable {ι : Type*} [Fintype ι]

/-! ### Section 6.1: dependences -/

section Dependences

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The two names of the oriented matroid of a family of points. -/
theorem pointOrientedMatroid_eq (x : ι → E) : pointOrientedMatroid x = pointMatroid x := rfl

/-- **Affine dependences and Radon partitions** (pp. 150–151). For an affine dependence `z ≠ 0` of
points `x i` the convex hull of the points with positive coefficients and the convex hull of the
points with negative coefficients have a common point. -/
theorem page_150_dependence (x : ι → E) {z : ι → ℝ} (h0 : ∑ i, z i = 0)
    (hx : ∑ i, z i • x i = 0) (hz : z ≠ 0) :
    (convexHull ℝ (x '' {i | 0 < z i}) ∩ convexHull ℝ (x '' {i | z i < 0})).Nonempty := by
  have hdis : Disjoint {i | 0 < z i} {i | z i < 0} :=
    disjoint_left.2 fun i (hi : 0 < z i) (hi' : z i < 0) => lt_asymm hi hi'
  refine ((isRadonPartition_iff_exists_vector hdis).2 ⟨fun i => SignType.sign (z i),
    mem_vectors_pointMatroid.2 ⟨z, ⟨h0, hx⟩, fun _ => rfl⟩, fun h => hz ?_, fun i hi => ?_,
    fun i hi => ?_⟩).2
  · exact funext fun i => sign_eq_zero_iff.1 (congrFun h i)
  · exact sign_eq_one_iff.1 hi
  · exact sign_eq_neg_one_iff.1 hi

/-- **Definition 6.1** (p. 152). The signed vectors of a family of points are the sign vectors of
its affine dependences, and the signed circuits are the nonzero signed vectors of minimal
support. -/
theorem definition_6_1 (x : ι → E) :
    (pointMatroid x).vectors = {Y | ∃ z : ι → ℝ, (∑ i, z i = 0 ∧ ∑ i, z i • x i = 0) ∧
        ∀ i, SignType.sign (z i) = Y i} ∧
      ∀ Y, Y ∈ (pointMatroid x).circuits ↔ Y ∈ (pointMatroid x).vectors ∧ Y ≠ 0 ∧
        ∀ Z ∈ (pointMatroid x).vectors, Z ≠ 0 → {i | Z i ≠ 0} ⊆ {i | Y i ≠ 0} →
          {i | Z i ≠ 0} = {i | Y i ≠ 0} := by
  refine ⟨Set.ext fun Y => mem_vectors_pointMatroid, fun Y => ?_⟩
  rw [← cocircuits_dual, ← covectors_dual]
  exact definition_6_2_cocircuits _ Y

/-- **Circuits are minimal Radon partitions** (p. 151). A sign vector is a signed circuit of the
points `x i` if and only if its positive and its negative elements are the two parts of a minimal
Radon partition. -/
theorem page_151_circuits (x : ι → E) (C : ι → SignType) :
    C ∈ (pointMatroid x).circuits ↔ IsRadonPartition x {i | C i = 1} {i | C i = -1} ∧
      ∀ P ⊆ {i | C i = 1}, ∀ N ⊆ {i | C i = -1}, IsRadonPartition x P N →
        P = {i | C i = 1} ∧ N = {i | C i = -1} :=
  mem_circuits_pointMatroid_iff

/-- **The common point of a minimal Radon partition** (p. 151). For a signed circuit the relative
interiors of the convex hulls of the positive and of the negative points have exactly one common
point. The convex hulls have no other common point. -/
theorem page_151_common_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x : ι → E) {C : ι → SignType} (hC : C ∈ (pointMatroid x).circuits) :
    ∃ y, convexHull ℝ (x '' {i | C i = 1}) ∩ convexHull ℝ (x '' {i | C i = -1}) = {y} ∧
      intrinsicInterior ℝ (convexHull ℝ (x '' {i | C i = 1})) ∩
        intrinsicInterior ℝ (convexHull ℝ (x '' {i | C i = -1})) = {y} :=
  exists_inter_eq_singleton_of_mem_circuits hC

/-- **Affine value vectors** (p. 153). The vectors `(f (x i))` of the values of affine functions `f`
on points `x i` form a linear subspace; its dimension is `d + 1` if the convex hull of the points
has the dimension `d`. The space of the affine dependences has the dimension `n - d - 1`. -/
theorem page_153_dimension [Nonempty ι] (x : ι → E) :
    ∃ U D : Submodule ℝ (ι → ℝ), (U : Set (ι → ℝ)) = {c | ∃ f : E →ᵃ[ℝ] ℝ, ∀ i, f (x i) = c i} ∧
      (D : Set (ι → ℝ)) = {z | ∑ i, z i = 0 ∧ ∑ i, z i • x i = 0} ∧
      finrank ℝ U = affineDim (convexHull ℝ (range x)) + 1 ∧
      finrank ℝ D + affineDim (convexHull ℝ (range x)) + 1 = Fintype.card ι :=
  ⟨values ℝ fun i => ((1 : ℝ), x i), dependences ℝ fun i => ((1 : ℝ), x i),
    Set.ext fun _ => mem_values_one_prod, Set.ext fun _ => mem_dependences_one_prod,
    finrank_values_one_prod x, finrank_dependences_one_prod_add x⟩

/-- **Proposition 6.4** (p. 157). For a finite family `v` of vectors the space of the value vectors
of linear functionals and the space of the linear dependences are the orthogonal complements of each
other. Their dimensions are the rank `r` of the family and `n - r`. -/
theorem proposition_6_4 (v : ι → E) :
    let Val := {c : ι → ℝ | ∃ f : E →ₗ[ℝ] ℝ, ∀ i, f (v i) = c i}
    let Dep := {z : ι → ℝ | ∑ i, z i • v i = 0}
    Val = {c | ∀ z ∈ Dep, ∑ i, c i * z i = 0} ∧ Dep = {z | ∀ c ∈ Val, ∑ i, c i * z i = 0} ∧
      finrank ℝ (values ℝ v) = finrank ℝ (Submodule.span ℝ (range v)) ∧
      finrank ℝ (dependences ℝ v) + finrank ℝ (Submodule.span ℝ (range v)) = Fintype.card ι ∧
      Val = values ℝ v ∧ Dep = dependences ℝ v := by
  intro Val Dep
  have h1 : Val = values ℝ v := Set.ext fun _ => mem_values.symm
  have h2 : Dep = dependences ℝ v := Set.ext fun _ => mem_dependences.symm
  refine ⟨?_, ?_, finrank_values v, finrank_dependences_add v, h1, h2⟩
  · rw [h1, h2, ← perp_dependences]
    rfl
  · rw [h1, h2, ← perp_values]
    ext z
    rw [SetLike.mem_coe, mem_perp]
    exact forall₂_congr fun c _ => by rw [dotProduct_comm]; rfl

end Dependences

/-! ### Section 6.1: faces -/

section Faces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [Fintype ι] in
private theorem zeros_eq_compl_iff {X : ι → SignType} {S : Set ι} :
    zeros X = Sᶜ ↔ {i | X i ≠ 0} = S :=
  ⟨fun h => by rw [← compl_compl S, ← h]; rfl, fun h => by rw [← h]; exact (compl_compl _).symm⟩

private theorem preimage_eq_compl_iff {ι E : Type*} {x : ι → E} {F : Set E} {S : Set ι} :
    x ⁻¹' F = Sᶜ ↔ {i | x i ∉ F} = S :=
  ⟨fun h => by rw [← compl_compl S, ← h]; rfl, fun h => by rw [← h]; exact (compl_compl _).symm⟩

omit [FiniteDimensional ℝ E] in
private theorem exists_covector_iff (x : ι → E) (S : Set ι) :
    (∃ X ∈ (pointMatroid x).covectors, (∀ i, 0 ≤ X i) ∧ {i | X i ≠ 0} = S) ↔
      (pointMatroid x).IsFaceSet Sᶜ :=
  exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => zeros_eq_compl_iff.symm

/-- **Cofaces** (p. 154). Let `P` be the convex hull of the points `x i`. The supports of the
nonnegative signed covectors are the complements of the sets of the points on the faces of `P`. -/
theorem page_154_cofaces (x : ι → E) (S : Set ι) :
    (∃ X ∈ (pointMatroid x).covectors, (∀ i, 0 ≤ X i) ∧ {i | X i ≠ 0} = S) ↔
      ∃ F, IsFace (convexHull ℝ (range x)) F ∧ {i | x i ∉ F} = S := by
  rw [exists_covector_iff, isFaceSet_pointMatroid_iff]
  exact exists_congr fun F => and_congr_right fun _ => preimage_eq_compl_iff

/-- **Cofacets** (p. 154). If the convex hull `P` of the points `x i` has at least the dimension
one, then the supports of the nonnegative signed cocircuits are the complements of the sets of the
points on the facets of `P`. -/
theorem page_154_cofacets (x : ι → E) (hd : 1 ≤ affineDim (convexHull ℝ (range x))) (S : Set ι) :
    (∃ X ∈ (pointMatroid x).cocircuits, (∀ i, 0 ≤ X i) ∧ {i | X i ≠ 0} = S) ↔
      ∃ F, IsFacet (convexHull ℝ (range x)) F ∧ {i | x i ∉ F} = S := by
  have hP := isPolytope_convexHull_range x
  have h1 : (∃ X ∈ (pointMatroid x).cocircuits, (∀ i, 0 ≤ X i) ∧ {i | X i ≠ 0} = S) ↔
      Maximal (fun J => (pointMatroid x).IsFaceSet J ∧ J ≠ univ) Sᶜ := by
    rw [OrientedMatroid.maximal_isFaceSet_iff]
    exact exists_congr fun X => and_congr_right fun _ => and_congr_right fun _ =>
      zeros_eq_compl_iff.symm
  rw [h1]
  -- the order isomorphism between the faces and the face sets
  have hhull : ∀ {F}, IsFace (convexHull ℝ (range x)) F → convexHull ℝ (x '' (x ⁻¹' F)) = F :=
    convexHull_image_preimage_of_isFace
  have huniv : ∀ {F}, IsFace (convexHull ℝ (range x)) F →
      (x ⁻¹' F = univ ↔ F = convexHull ℝ (range x)) := fun {F} hF => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← hhull hF, h, image_univ]
    · rw [h]
      exact eq_univ_of_forall fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
  constructor
  · rintro ⟨⟨hS, hne⟩, hmax⟩
    obtain ⟨F, hF, hFS⟩ := isFaceSet_pointMatroid_iff.1 hS
    refine ⟨F, (isFacet_iff_maximal hP hd).2 ⟨⟨hF, fun h => hne (hFS ▸ (huniv hF).2 h)⟩,
      fun G hG hFG => ?_⟩, ?_⟩
    · have h2 := hmax
        ⟨isFaceSet_pointMatroid_iff.2 ⟨G, hG.1, rfl⟩, fun h => hG.2 ((huniv hG.1).1 h)⟩
        (hFS ▸ preimage_mono hFG : Sᶜ ⊆ x ⁻¹' G)
      rw [← hhull hG.1, ← hhull hF, hFS]
      exact convexHull_mono (image_mono h2)
    · rw [← compl_compl S, ← hFS]
      rfl
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨⟨hF1, hF2⟩, hmax⟩ := (isFacet_iff_maximal hP hd).1 hF
    have h2 : {i | x i ∉ F}ᶜ = x ⁻¹' F := (preimage_eq_compl_iff.2 rfl).symm
    rw [h2]
    refine ⟨⟨isFaceSet_pointMatroid_iff.2 ⟨F, hF1, rfl⟩, fun h => hF2 ((huniv hF1).1 h)⟩, ?_⟩
    rintro J ⟨hJ, hJne⟩ hFJ
    obtain ⟨G, hG, rfl⟩ := isFaceSet_pointMatroid_iff.1 hJ
    have h3 : F ⊆ G := by
      rw [← hhull hF1, ← hhull hG]
      exact convexHull_mono (image_mono hFJ)
    exact preimage_mono (hmax ⟨hG, fun h => hJne ((huniv hG).2 h)⟩ h3)

omit [FiniteDimensional ℝ E] in
/-- **Cofaces are unions of cofacets** (p. 154). A set of indices is the support of a nonnegative
signed covector if and only if it is a union of supports of nonnegative signed cocircuits. -/
theorem page_154_unions (x : ι → E) (S : Set ι) :
    (∃ X ∈ (pointMatroid x).covectors, (∀ i, 0 ≤ X i) ∧ {i | X i ≠ 0} = S) ↔
      ∃ 𝒞 ⊆ {C | C ∈ (pointMatroid x).cocircuits ∧ ∀ i, 0 ≤ C i},
        ⋃ C ∈ 𝒞, {i | C i ≠ 0} = S := by
  rw [exists_covector_iff, isFaceSet_iff_forall_cocircuits]
  constructor
  · intro h
    refine ⟨{C | (C ∈ (pointMatroid x).cocircuits ∧ ∀ i, 0 ≤ C i) ∧ {i | C i ≠ 0} ⊆ S},
      fun C hC => hC.1, Subset.antisymm (iUnion₂_subset fun C hC => hC.2) fun i hi => ?_⟩
    obtain ⟨C, hC, h2, h3, h4⟩ := h i (not_not.2 hi)
    refine mem_iUnion₂.2 ⟨C, ⟨⟨hC, h2⟩, fun j hj => by_contra fun hjS => hj (h4 j hjS)⟩, ?_⟩
    rw [mem_ofPred_eq, h3]
    decide
  · rintro ⟨𝒞, h𝒞, rfl⟩ i hi
    obtain ⟨C, hC, hCi⟩ := mem_iUnion₂.1 (not_not.1 hi)
    have h2 : ∀ s : SignType, 0 ≤ s → s ≠ 0 → s = 1 := by decide
    refine ⟨C, (h𝒞 hC).1, (h𝒞 hC).2, h2 _ ((h𝒞 hC).2 i) hCi, fun j hj => ?_⟩
    by_contra h3
    exact hj (mem_iUnion₂.2 ⟨C, hC, h3⟩)

/-- **The face lattice from the covectors** (p. 154). The face lattice of the convex hull of the
points `x i` is isomorphic to the set of the supports of the nonnegative signed covectors with the
reversed inclusion; a face corresponds to the set of the points that are not on it. -/
theorem page_154_face_lattice (x : ι → E) :
    ∃ e : FaceLattice (convexHull ℝ (range x)) ≃o
        {S : Set ι // ∃ X ∈ (pointMatroid x).covectors, (∀ i, 0 ≤ X i) ∧ {i | X i ≠ 0} = S}ᵒᵈ,
      ∀ F, ((OrderDual.ofDual (e F)).1 : Set ι) = {i | x i ∉ F.1} := by
  let e' : {J : Set ι // (pointMatroid x).IsFaceSet J} ≃o
      {S : Set ι // ∃ X ∈ (pointMatroid x).covectors, (∀ i, 0 ≤ X i) ∧ {i | X i ≠ 0} = S}ᵒᵈ :=
    { toFun := fun J => OrderDual.toDual ⟨J.1ᶜ, (exists_covector_iff x _).2
        (by rw [compl_compl]; exact J.2)⟩
      invFun := fun S => ⟨(OrderDual.ofDual S).1ᶜ,
        (exists_covector_iff x _).1 (OrderDual.ofDual S).2⟩
      left_inv := fun J => Subtype.ext (compl_compl _)
      right_inv := fun S => congrArg OrderDual.toDual (Subtype.ext (compl_compl _))
      map_rel_iff' := fun {J J'} => compl_subset_compl }
  exact ⟨(faceSetOrderIso x).trans e', fun F => rfl⟩

/-! ### Section 6.3: faces and vertex figures -/

omit [FiniteDimensional ℝ E] in
/-- **Examples 6.13, faces** (p. 165). The points on a face `F` of the convex hull of the points
`x i` have the convex hull `F`, and their oriented matroid is the deletion of all other points. -/
theorem example_6_13_face (x : ι → E) {F : Set E} (hF : IsFace (convexHull ℝ (range x)) F) :
    convexHull ℝ (range fun i : ↥({i | x i ∉ F}ᶜ : Set ι) => x i) = F ∧
      pointMatroid (fun i : ↥({i | x i ∉ F}ᶜ : Set ι) => x i) =
        (pointMatroid x).delete {i | x i ∉ F} :=
  pointMatroid_restrict_face hF

omit [FiniteDimensional ℝ E] in
/-- **Examples 6.13, vertex figures** (p. 165). Let the points `x i` be the different vertices of a
polytope `P`. For each vertex `x i₀` there is a hyperplane `l = c` that separates it from the other
vertices. For each hyperplane of this kind the vertex figure `P ∩ {l = c}` is the convex hull of the
intersection points of the hyperplane with the segments from `x i₀` to the other vertices, and the
oriented matroid of this family of points is the contraction of `i₀`. -/
theorem example_6_13_vertex_figure (x : ι → E) (hx : ConvexIndependent ℝ x) (i₀ : ι) :
    (∃ (l : E →ᵃ[ℝ] ℝ) (c : ℝ), c < l (x i₀) ∧ ∀ j, j ≠ i₀ → l (x j) < c) ∧
      ∀ (l : E →ᵃ[ℝ] ℝ) (c : ℝ), c < l (x i₀) → (∀ j, j ≠ i₀ → l (x j) < c) →
        ∃ p : ↥({i₀}ᶜ : Set ι) → E,
          (∀ j : ↥({i₀}ᶜ : Set ι), p j ∈ segment ℝ (x i₀) (x j) ∧ l (p j) = c) ∧
          convexHull ℝ (range p) = convexHull ℝ (range x) ∩ {y | l y = c} ∧
          pointMatroid p = (pointMatroid x).contract {i₀} :=
  ⟨exists_affineMap_separating_vertex (convexIndependent_iff_isFaceSet_singleton.1 hx i₀),
    fun l c h0 hj => ⟨vertexFigurePoint x i₀ l c, fun j =>
      ⟨vertexFigurePoint_mem_segment h0 hj j, apply_vertexFigurePoint h0 hj j⟩,
      convexHull_range_vertexFigurePoint h0 hj, pointMatroid_vertexFigurePoint h0 hj⟩⟩

/-! ### Section 6.6: equal oriented matroids -/

/-- **Equal oriented matroids** (Section 6.6, p. 179). Two families of points with the same oriented
matroid are combinatorially equivalent. The octahedra of `example_6_3` show that the converse does
not hold. -/
theorem page_179_equivalent {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] (x : ι → E) (y : ι → E') (h : pointMatroid x = pointMatroid y) :
    LabelledEquivalent x y :=
  labelledEquivalent_of_pointMatroid_eq h

/-- **Labels** (Section 6.6). Two polytopes with the vertices `x i` and `y j` have isomorphic face
lattices if and only if there is a bijection of the index sets for which the families of the
vertices are combinatorially equivalent. -/
theorem page_179_labels {κ : Type*} [Fintype κ] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {x : ι → E} {y : κ → E'}
    (hx : ConvexIndependent ℝ x) (hy : ConvexIndependent ℝ y) :
    Nonempty (FaceLattice (convexHull ℝ (range x)) ≃o FaceLattice (convexHull ℝ (range y))) ↔
      ∃ π : ι ≃ κ, LabelledEquivalent x (y ∘ π) :=
  nonempty_orderIso_iff_exists_labelledEquivalent hx hy

end Faces

end LecturesOnPolytopes
