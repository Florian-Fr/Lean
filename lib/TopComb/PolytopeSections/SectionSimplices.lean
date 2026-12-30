module

public import TopComb.PolytopeSections.SectionTypes
public import TopComb.Polytopes.BottomVertexTriangulations

/-!
# The simplices of a bottom-vertex triangulation of a hyperplane section

Let `P` be a polytope and `S` its section by the hyperplane `{x | l x = c}`. A vertex of `S` is
given by a pair `(a, b)` of vertices of `P`: `a = b` for a vertex of `P` in the hyperplane, and
otherwise `a` and `b` are the ends of an edge of `P` with `a` above and `b` below the hyperplane.
The simplices of the bottom-vertex triangulation of `S`, for an order of the pairs, are described by
these pairs in terms of the faces of `P` and the signs of the vertices.

## Main definitions

* `sectionPoint l c a b`: the point of the line through `a` and `b` in the hyperplane.
* `IsSectionVertex s G q`: the pair `q` gives a vertex of the section of the face `G`; here `s` is
  the vector of the signs of the vertices.
* `IsCutFace s G`: the hyperplane meets the relative interior of the face `G`.
* `IsSectionSimplex s r n G τ`: the pairs `τ 0, …, τ n` give a simplex of the bottom-vertex
  triangulation of the section of `G`; the pairs are ordered by the values of `r`.
* `sectionSimplices s r n`: these simplices for the section of `P`.

The definitions use only the faces of `P` and the vector `s` and not the hyperplane.

## Main results

* `mem_extremePoints_inter_iff`: the vertices of a section and their pairs.
* `isFacet_inter_iff`: the facets of a section.
* `mem_sectionSimplices_iff`: `sectionSimplices` consists of the simplices of the bottom-vertex
  triangulation of the section of `P`, for each hyperplane that gives the signs `s`.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.HyperplaneSections

namespace TopComb.PolytopeSections

/-! ### The points on the edges -/

section Points

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : E →ₗ[ℝ] ℝ} {c : ℝ} {a b : E}

/-- The point of the line through `a` and `b` in the hyperplane `{x | l x = c}`, see
`sectionPoint_eq`; for `a = b` this is the point `a`. -/
noncomputable def sectionPoint (l : E →ₗ[ℝ] ℝ) (c : ℝ) (a b : E) : E := crossingPoint l c b a

@[simp]
theorem sectionPoint_self (l : E →ₗ[ℝ] ℝ) (c : ℝ) (a : E) : sectionPoint l c a a = a := by
  simp [sectionPoint, crossingPoint]

theorem sectionPoint_eq (h : l a ≠ l b) :
    sectionPoint l c a b = (l a - l b)⁻¹ • ((l a - c) • b + (c - l b) • a) := by
  have h1 : l a - l b ≠ 0 := sub_ne_zero.2 h
  rw [sectionPoint, crossingPoint, AffineMap.lineMap_apply_module', eq_inv_smul_iff₀ h1, smul_add,
    smul_smul, mul_div_cancel₀ _ h1]
  module

theorem sectionPoint_neg (l : E →ₗ[ℝ] ℝ) (c : ℝ) (a b : E) :
    sectionPoint (-l) (-c) a b = sectionPoint l c a b := by
  simp only [sectionPoint, crossingPoint, LinearMap.neg_apply]
  congr 1
  rw [← neg_div_neg_eq]
  congr 1 <;> ring

theorem sectionPoint_comm (h : l a ≠ l b) : sectionPoint l c a b = sectionPoint l c b a := by
  rw [sectionPoint_eq h, sectionPoint_eq h.symm, ← neg_sub (l a) (l b), inv_neg, neg_smul,
    ← smul_neg]
  module

theorem apply_sectionPoint (h : l a ≠ l b) : l (sectionPoint l c a b) = c :=
  apply_crossingPoint h.symm

theorem sectionPoint_mem_openSegment (ha : c < l a) (hb : l b < c) :
    sectionPoint l c a b ∈ openSegment ℝ a b := by
  rw [openSegment_symm]
  exact crossingPoint_mem_openSegment hb ha

end Points

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F G K : Set E}

/-! ### Vertices of sections as pairs of vertices -/

/-- The pair `q` of vertices of `P` gives a vertex of the section of the face `G` for a hyperplane
with the vertex signs `s`: either `q = (v, v)` for a vertex `v` of `G` with sign zero, or `q` is an
edge of `G` with a positive sign at the first end and a negative sign at the second end. -/
def IsSectionVertex (s : P.extremePoints ℝ → SignType) (G : Set E)
    (q : P.extremePoints ℝ × P.extremePoints ℝ) : Prop :=
  ((q.1 : E) ∈ G ∧ (q.2 : E) ∈ G) ∧
    (q.1 = q.2 ∧ s q.1 = 0 ∨ (graph P).Adj q.1 q.2 ∧ s q.1 = 1 ∧ s q.2 = -1)

/-- `G` is a nonempty face of `P` whose vertices all have sign zero or which has vertices with both
signs. By `isCutFace_iff` a hyperplane with the vertex signs `s` meets the relative interior of
`G`. -/
def IsCutFace (s : P.extremePoints ℝ → SignType) (G : Set E) : Prop :=
  IsFace P G ∧ G.Nonempty ∧
    ((∀ v : P.extremePoints ℝ, (v : E) ∈ G → s v = 0) ∨
      (∃ v : P.extremePoints ℝ, (v : E) ∈ G ∧ s v = 1) ∧
        ∃ v : P.extremePoints ℝ, (v : E) ∈ G ∧ s v = -1)

/-- `F` is maximal among the faces in the sense of `IsCutFace` that are proper subsets of `G`. By
`isFacet_inter_iff` the section of `F` is a facet of the section of `G`. -/
def IsCutFacet (s : P.extremePoints ℝ → SignType) (G F : Set E) : Prop :=
  IsCutFace s F ∧ F ⊂ G ∧ ∀ F', IsCutFace s F' → F ⊆ F' → F' ⊂ G → F' = F

/-- The simplices of the bottom-vertex triangulation of the section of the face `G`, given by pairs
of vertices of `P`. The pairs are ordered by the values of `r`. The definition depends on the
hyperplane only through the signs `s` of the vertices of `P`. -/
def IsSectionSimplex (s : P.extremePoints ℝ → SignType)
    (r : P.extremePoints ℝ × P.extremePoints ℝ → ℕ) : (n : ℕ) → Set E →
      (Fin (n + 1) → P.extremePoints ℝ × P.extremePoints ℝ) → Prop
  | 0, G, τ => ∀ q, IsSectionVertex s G q ↔ q = τ 0
  | n + 1, G, τ => (IsSectionVertex s G (τ (Fin.last (n + 1))) ∧
      ∀ q, IsSectionVertex s G q → r (τ (Fin.last (n + 1))) ≤ r q) ∧
      ∃ F, IsCutFacet s G F ∧ ¬IsSectionVertex s F (τ (Fin.last (n + 1))) ∧
        IsSectionSimplex s r n F
          (Fin.init (α := fun _ => P.extremePoints ℝ × P.extremePoints ℝ) τ)

/-- The simplices of the bottom-vertex triangulation of the section of `P`, given by pairs of
vertices of `P`. The section of `P` is the section of a face `G` that the hyperplane meets in its
relative interior. The set depends on the hyperplane only through the signs `s` of the vertices of
`P`. -/
def sectionSimplices (s : P.extremePoints ℝ → SignType)
    (r : P.extremePoints ℝ × P.extremePoints ℝ → ℕ) (n : ℕ) :
    Set (Fin (n + 1) → P.extremePoints ℝ × P.extremePoints ℝ) :=
  {τ | ∃ G, IsCutFace s G ∧ (∀ q, IsSectionVertex s P q → IsSectionVertex s G q) ∧
    IsSectionSimplex s r n G τ}

/-- The points given by a family of pairs of vertices of `P`. -/
noncomputable def sectionPoints {ι : Type*} (l : E →ₗ[ℝ] ℝ) (c : ℝ)
    (τ : ι → P.extremePoints ℝ × P.extremePoints ℝ) : ι → E :=
  fun i => sectionPoint l c (τ i).1 (τ i).2

theorem sectionPoints_neg {ι : Type*} (l : E →ₗ[ℝ] ℝ) (c : ℝ)
    (τ : ι → P.extremePoints ℝ × P.extremePoints ℝ) :
    sectionPoints (-l) (-c) τ = sectionPoints l c τ :=
  funext fun _ => sectionPoint_neg l c _ _

variable {l : E →ₗ[ℝ] ℝ} {c : ℝ} {q q' : P.extremePoints ℝ × P.extremePoints ℝ}

theorem IsSectionVertex.mono (hq : IsSectionVertex (vertexSigns P l c) F q) (h : F ⊆ G) :
    IsSectionVertex (vertexSigns P l c) G q :=
  ⟨⟨h hq.1.1, h hq.1.2⟩, hq.2⟩

theorem IsSectionVertex.mem_openSegment_or (hq : IsSectionVertex (vertexSigns P l c) G q) :
    q.1 = q.2 ∨ (graph P).Adj q.1 q.2 ∧ c < l q.1 ∧ l q.2 < c ∧
      sectionPoint l c q.1 q.2 ∈ openSegment ℝ (q.1 : E) q.2 := by
  refine hq.2.imp And.left fun ⟨h1, h2, h3⟩ => ?_
  rw [vertexSigns_eq_one_iff] at h2
  rw [vertexSigns_eq_neg_one_iff] at h3
  exact ⟨h1, h2, h3, sectionPoint_mem_openSegment h2 h3⟩

theorem IsSectionVertex.sectionPoint_mem (hG : Convex ℝ G)
    (hq : IsSectionVertex (vertexSigns P l c) G q) :
    sectionPoint l c q.1 q.2 ∈ G ∩ {x | l x = c} := by
  rcases hq.2 with ⟨h1, h2⟩ | ⟨-, h2, h3⟩
  · rw [← h1, sectionPoint_self]
    exact ⟨hq.1.1, vertexSigns_eq_zero_iff.1 h2⟩
  · rw [vertexSigns_eq_one_iff] at h2
    rw [vertexSigns_eq_neg_one_iff] at h3
    exact ⟨hG.openSegment_subset hq.1.1 hq.1.2 (sectionPoint_mem_openSegment h2 h3),
      apply_sectionPoint (h3.trans h2).ne'⟩

/-- The ends of an edge belong to each face that contains the vertex of the section. -/
theorem IsSectionVertex.of_mem (hq : IsSectionVertex (vertexSigns P l c) P q) (hG : IsFace P G)
    (h : sectionPoint l c q.1 q.2 ∈ G) : IsSectionVertex (vertexSigns P l c) G q := by
  refine ⟨?_, hq.2⟩
  rcases hq.mem_openSegment_or with h1 | ⟨-, -, -, h1⟩
  · rw [← h1, sectionPoint_self] at h
    exact ⟨h, h1 ▸ h⟩
  · exact ⟨hG.isExtreme.left_mem_of_mem_openSegment q.1.2.1 q.2.2.1 h h1,
      hG.isExtreme.right_mem_of_mem_openSegment q.1.2.1 q.2.2.1 h h1⟩

variable [FiniteDimensional ℝ E]

/-- The pair of a vertex of a section is unique. -/
theorem IsSectionVertex.eq_of_sectionPoint_eq (hq : IsSectionVertex (vertexSigns P l c) P q)
    (hq' : IsSectionVertex (vertexSigns P l c) P q')
    (h : sectionPoint l c q.1 q.2 = sectionPoint l c q'.1 q'.2) : q = q' := by
  have key {q q' : P.extremePoints ℝ × P.extremePoints ℝ} (h1 : q.1 = q.2) (h2 : c < l q'.1)
      (h3 : l q'.2 < c) (h4 : sectionPoint l c q'.1 q'.2 ∈ openSegment ℝ (q'.1 : E) q'.2)
      (h : sectionPoint l c q.1 q.2 = sectionPoint l c q'.1 q'.2) : False := by
    rw [← h1, sectionPoint_self] at h
    rw [← h] at h4
    have h5 := (mem_extremePoints_iff_left.1 q.1.2).2 _ q'.1.2.1 _ q'.2.2.1 h4
    have h6 := apply_sectionPoint (c := c) (h3.trans h2).ne'
    rw [← h, ← h5] at h6
    exact h2.ne' h6
  rcases hq.mem_openSegment_or with h1 | ⟨h1, h2, h3, h4⟩ <;>
    rcases hq'.mem_openSegment_or with h1' | ⟨h1', h2', h3', h4'⟩
  · rw [← h1, ← h1', sectionPoint_self, sectionPoint_self] at h
    have h2 := Subtype.ext h
    exact Prod.ext h2 (h1.symm.trans (h2.trans h1'))
  · exact (key h1 h2' h3' h4' h).elim
  · exact (key h1' h2 h3 h4 h.symm).elim
  · have h5 : s((q.1 : E), (q.2 : E)) = s((q'.1 : E), (q'.2 : E)) := by
      by_contra hne
      exact disjoint_left.1 (disjoint_openSegment_of_isFace h1.2 h1'.2 hne) h4 (h ▸ h4')
    rcases Sym2.eq_iff.1 h5 with h6 | h6
    · exact Prod.ext (Subtype.ext h6.1) (Subtype.ext h6.2)
    · rw [h6.1] at h2
      exact absurd h2 h3'.not_gt

/-! ### Faces of sections -/

theorem isCutFace_iff (hP : IsPolytope P) : IsCutFace (vertexSigns P l c) G ↔
    IsFace P G ∧ (intrinsicInterior ℝ G ∩ {x | l x = c}).Nonempty := by
  refine and_congr_right fun hG => ⟨fun h => ?_, fun h => ?_⟩
  · exact (nonempty_intrinsicInterior_inter_iff hP hG h.1).2 h.2
  · have h1 : G.Nonempty := (h.mono inter_subset_left).mono intrinsicInterior_subset
    exact ⟨h1, (nonempty_intrinsicInterior_inter_iff hP hG h1).1 h⟩

omit [FiniteDimensional ℝ E] in
theorem isFace_inter_hyperplane (hF : IsFace P F) (hG : IsFace P G) (h : F ⊆ G) :
    IsFace (G ∩ {x | l x = c}) (F ∩ {x | l x = c}) := by
  obtain ⟨A, hA⟩ := exists_affineSubspace_coe_eq l c
  rw [← hA]
  exact isFace_inter_affineSubspace (isFace_of_subset hF hG h) A

theorem IsCutFace.inter_subset_iff (hP : IsPolytope P) (hF : IsCutFace (vertexSigns P l c) F)
    (hG : IsFace P G) : F ∩ {x | l x = c} ⊆ G ∩ {x | l x = c} ↔ F ⊆ G := by
  refine ⟨fun h => ?_, fun h => inter_subset_inter_left _ h⟩
  obtain ⟨A, hA⟩ := exists_affineSubspace_coe_eq l c
  have h1 := ((isCutFace_iff hP).1 hF).2
  rw [← hA] at h h1
  exact subset_of_inter_affineSubspace_subset hF.1.subset h1 hG (h.trans inter_subset_left)

/-- Each nonempty face of the section of `G` is the section of a face of `G` in the sense of
`IsCutFace`. -/
theorem exists_isCutFace (hP : IsPolytope P) (hG : IsFace P G)
    (hK : IsFace (G ∩ {x | l x = c}) K) (hne : K.Nonempty) :
    ∃ F, IsCutFace (vertexSigns P l c) F ∧ F ⊆ G ∧ K = F ∩ {x | l x = c} := by
  obtain ⟨A, hA⟩ := exists_affineSubspace_coe_eq l c
  rw [← hA] at hK ⊢
  obtain ⟨F, hF, hFA, rfl⟩ := exists_isFace_inter_affineSubspace (hP.of_isFace hG) hK hne
  exact ⟨F, (isCutFace_iff hP).2 ⟨hG.trans hP hF, by rwa [← hA]⟩, hF.subset, rfl⟩

theorem isPolytope_inter_hyperplane (hP : IsPolytope P) (hG : IsFace P G) (l : E →ₗ[ℝ] ℝ) (c : ℝ) :
    IsPolytope (G ∩ {x | l x = c}) :=
  isPolytope_sep_eq (hP.of_isFace hG) l c

/-- **The facets of a section** are the sections of the faces in the sense of `IsCutFacet`. -/
theorem isFacet_inter_iff (hP : IsPolytope P) (hG : IsCutFace (vertexSigns P l c) G) :
    IsFacet (G ∩ {x | l x = c}) K ↔
      ∃ F, IsCutFacet (vertexSigns P l c) G F ∧ K = F ∩ {x | l x = c} := by
  have hS := isPolytope_inter_hyperplane hP hG.1 l c
  have hne {F : Set E} (hF : IsCutFace (vertexSigns P l c) F) :
      (F ∩ {x | l x = c}).Nonempty :=
    ((isCutFace_iff hP).1 hF).2.mono (inter_subset_inter_left _ intrinsicInterior_subset)
  have hss {F F' : Set E} (hF : IsCutFace (vertexSigns P l c) F)
      (hF' : IsCutFace (vertexSigns P l c) F') (h : F ⊂ F') :
      F ∩ {x | l x = c} ≠ F' ∩ {x | l x = c} := fun h' =>
    h.not_subset ((hF'.inter_subset_iff hP hF.1).1 h'.ge)
  constructor
  · intro hK
    obtain ⟨F, hF, hFG, rfl⟩ := exists_isCutFace hP hG.1 hK.1 hK.2.1
    refine ⟨F, ⟨hF, hFG.ssubset_of_ne fun h => hK.2.2.1 (by rw [h]), fun F' hF' h1 h2 => ?_⟩, rfl⟩
    by_contra h3
    have h4 := affineDim_lt_of_isFace_ne (isPolytope_inter_hyperplane hP hF'.1 l c).convex
      (isFace_inter_hyperplane hF.1 hF'.1 h1) (hne hF) (hss hF hF' (h1.ssubset_of_ne (Ne.symm h3)))
    have h5 := affineDim_lt_of_isFace_ne hS.convex
      (isFace_inter_hyperplane hF'.1 hG.1 h2.subset) (hne hF') (hss hF' hG h2)
    have h6 := hK.2.2.2
    omega
  · rintro ⟨F, ⟨hF, hFG, hmax⟩, rfl⟩
    obtain ⟨K, hK, hFK⟩ := exists_isFacet_superset hS
      (isFace_inter_hyperplane hF.1 hG.1 hFG.subset) (hne hF) (hss hF hG hFG)
    obtain ⟨F', hF', hFG', rfl⟩ := exists_isCutFace hP hG.1 hK.1 hK.2.1
    rwa [← hmax F' hF' ((hF.inter_subset_iff hP hF'.1).1 hFK)
      (hFG'.ssubset_of_ne fun h => hK.2.2.1 (by rw [h]))]

/-- **The vertices of a section** of a face `G` are given by the pairs in the sense of
`IsSectionVertex`. -/
theorem mem_extremePoints_inter_iff (hP : IsPolytope P) (hG : IsFace P G) {x : E} :
    x ∈ (G ∩ {x | l x = c}).extremePoints ℝ ↔
      ∃ q, IsSectionVertex (vertexSigns P l c) G q ∧ sectionPoint l c q.1 q.2 = x := by
  have h0 : IsFace (P ∩ {x | l x = c}) (G ∩ {x | l x = c}) :=
    isFace_inter_hyperplane hG (isFace_self P) hG.subset
  have h1 : x ∈ (P ∩ {x | l x = c}).extremePoints ℝ ↔
      ∃ q, IsSectionVertex (vertexSigns P l c) P q ∧ sectionPoint l c q.1 q.2 = x := by
    refine (mem_extremePoints_section_iff hP).trans ⟨?_, ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨u, hu, v, hv, h, h1, h2, rfl⟩)
      · exact ⟨(⟨x, h1⟩, ⟨x, h1⟩), ⟨⟨h1.1, h1.1⟩, Or.inl ⟨rfl, vertexSigns_eq_zero_iff.2 h2⟩⟩,
          sectionPoint_self _ _ _⟩
      · refine ⟨(⟨v, hv⟩, ⟨u, hu⟩), ⟨⟨hv.1, hu.1⟩, Or.inr ⟨⟨fun h' => ?_, ?_⟩,
          vertexSigns_eq_one_iff.2 h2, vertexSigns_eq_neg_one_iff.2 h1⟩⟩, rfl⟩
        · rw [Subtype.mk.injEq] at h'
          exact absurd (h1.trans h2) (by rw [h']; exact lt_irrefl _)
        · rwa [segment_symm]
    · rintro ⟨q, hq, rfl⟩
      rcases hq.2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · rw [← h1, sectionPoint_self]
        exact Or.inl ⟨q.1.2, vertexSigns_eq_zero_iff.1 h2⟩
      · exact Or.inr ⟨q.2, q.2.2, q.1, q.1.2, by rw [segment_symm]; exact h1.2,
          vertexSigns_eq_neg_one_iff.1 h3, vertexSigns_eq_one_iff.1 h2, rfl⟩
  rw [mem_extremePoints_face h0, h1]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hx⟩
    exact ⟨q, hq.of_mem hG hx.1, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q, hq.mono hG.subset, rfl⟩, hq.sectionPoint_mem (hP.of_isFace hG).convex⟩

/-! ### The simplices of the bottom-vertex triangulation -/

omit [FiniteDimensional ℝ E] in
/-- The function on the vertices of a section with the values `r q` for the pairs `q`. -/
noncomputable def sectionOrder (P : Set E) (l : E →ₗ[ℝ] ℝ) (c : ℝ)
    (r : P.extremePoints ℝ × P.extremePoints ℝ → ℕ) : E → ℕ :=
  Function.extend (fun q : {q // IsSectionVertex (vertexSigns P l c) P q} =>
    sectionPoint l c q.1.1 q.1.2) (fun q => r q.1) 0

variable {r : P.extremePoints ℝ × P.extremePoints ℝ → ℕ} {n : ℕ}

theorem sectionOrder_apply (hq : IsSectionVertex (vertexSigns P l c) P q) :
    sectionOrder P l c r (sectionPoint l c q.1 q.2) = r q := by
  have h : Function.Injective fun q : {q // IsSectionVertex (vertexSigns P l c) P q} =>
      sectionPoint l c q.1.1 q.1.2 := fun q q' h =>
    Subtype.ext (q.2.eq_of_sectionPoint_eq q'.2 h)
  exact h.extend_apply _ _ ⟨q, hq⟩

/-- Every face of the section has a unique lowest vertex if the function `r` is injective. -/
theorem hasUniqueBottoms_sectionOrder (hP : IsPolytope P) (hr : Function.Injective r) :
    HasUniqueBottoms (sectionOrder P l c r) {x ∈ P | l x = c} := by
  refine hasUniqueBottoms_of_injOn fun x hx y hy hxy => ?_
  obtain ⟨q, hq, rfl⟩ := (mem_extremePoints_inter_iff hP (isFace_self P)).1 hx
  obtain ⟨q', hq', rfl⟩ := (mem_extremePoints_inter_iff hP (isFace_self P)).1 hy
  rw [sectionOrder_apply hq, sectionOrder_apply hq'] at hxy
  rw [hr hxy]

/-- The simplices of the bottom-vertex triangulation of the section of a face `G`, in terms of
faces and signs. -/
theorem isBottomVertexSimplex_inter_iff (hP : IsPolytope P)
    (hG : IsCutFace (vertexSigns P l c) G)
    {τ : Fin (n + 1) → P.extremePoints ℝ × P.extremePoints ℝ} :
    ((∀ i, IsSectionVertex (vertexSigns P l c) P (τ i)) ∧
      IsBottomVertexSimplex (sectionOrder P l c r) n (G ∩ {x | l x = c}) (sectionPoints l c τ)) ↔
      IsSectionSimplex (vertexSigns P l c) r n G τ := by
  induction n generalizing G with
  | zero =>
    have hGc := (hP.of_isFace hG.1).convex
    constructor
    · rintro ⟨hτ, h⟩ q
      have h : G ∩ {x | l x = c} = {sectionPoint l c (τ 0).1 (τ 0).2} := h
      constructor
      · intro hq
        have h1 := hq.sectionPoint_mem hGc
        rw [h] at h1
        exact (hq.mono hG.1.subset).eq_of_sectionPoint_eq (hτ 0) h1
      · rintro rfl
        exact (hτ 0).of_mem hG.1 (h.ge rfl).1
    · intro h
      have h0 : IsSectionVertex (vertexSigns P l c) G (τ 0) := (h _).2 rfl
      refine ⟨fun i => ?_, ?_⟩
      · rw [show i = 0 from Fin.ext (Nat.lt_one_iff.1 i.2)]
        exact h0.mono hG.1.subset
      · change G ∩ {x | l x = c} = {sectionPoint l c (τ 0).1 (τ 0).2}
        refine Subset.antisymm ?_ (singleton_subset_iff.2 (h0.sectionPoint_mem hGc))
        rw [(isPolytope_inter_hyperplane hP hG.1 l c).convexHull_extremePoints]
        refine convexHull_min (fun x hx => ?_) (convex_singleton _)
        obtain ⟨q, hq, rfl⟩ := (mem_extremePoints_inter_iff hP hG.1).1 hx
        rw [(h q).1 hq]
        rfl
  | succ n ih =>
    have hbot (hv : IsSectionVertex (vertexSigns P l c) G (τ (Fin.last (n + 1)))) :
        IsBottomVertex (sectionOrder P l c r) (G ∩ {x | l x = c})
          (sectionPoints l c τ (Fin.last (n + 1))) ↔
          ∀ q, IsSectionVertex (vertexSigns P l c) G q → r (τ (Fin.last (n + 1))) ≤ r q := by
      have h1 := sectionOrder_apply (r := r) (hv.mono hG.1.subset)
      constructor
      · intro h q hq
        have h2 := h.2 _ ((mem_extremePoints_inter_iff hP hG.1).2 ⟨q, hq, rfl⟩)
        rw [sectionOrder_apply (hq.mono hG.1.subset)] at h2
        exact h1.symm.trans_le h2
      · refine fun h => ⟨(mem_extremePoints_inter_iff hP hG.1).2 ⟨_, hv, rfl⟩, fun x hx => ?_⟩
        obtain ⟨q, hq, rfl⟩ := (mem_extremePoints_inter_iff hP hG.1).1 hx
        rw [sectionOrder_apply (hq.mono hG.1.subset)]
        exact h1.trans_le (h q hq)
    constructor
    · rintro ⟨hτ, hb, K, hK, hvK, h⟩
      obtain ⟨F, hF, rfl⟩ := (isFacet_inter_iff hP hG).1 hK
      have hv : IsSectionVertex (vertexSigns P l c) G (τ (Fin.last (n + 1))) :=
        (hτ _).of_mem hG.1 hb.1.1.1
      refine ⟨⟨hv, (hbot hv).1 hb⟩, F, hF, fun h' => hvK ?_, ?_⟩
      · exact h'.sectionPoint_mem (hP.of_isFace hF.1.1).convex
      · exact (ih hF.1).1 ⟨fun i => hτ _, h⟩
    · rintro ⟨⟨hv, hb⟩, F, hF, hvF, h⟩
      obtain ⟨hτ, h'⟩ := (ih hF.1).2 h
      refine ⟨fun i => ?_, (hbot hv).2 hb, _, (isFacet_inter_iff hP hG).2 ⟨F, hF, rfl⟩, ?_, h'⟩
      · refine Fin.lastCases (hv.mono hG.1.subset) (fun i => ?_) i
        exact hτ i
      · exact fun h' => hvF ((hv.mono hG.1.subset).of_mem hF.1.1 h'.1)

/-- **The simplices of the bottom-vertex triangulation of a section**: for each hyperplane with the
vertex signs `s`, the set `sectionSimplices s r n` consists of the families of pairs whose points
are the simplices of the bottom-vertex triangulation of the section. The set does not depend on the
hyperplane. -/
theorem mem_sectionSimplices_iff (hP : IsPolytope P)
    {τ : Fin (n + 1) → P.extremePoints ℝ × P.extremePoints ℝ} :
    τ ∈ sectionSimplices (vertexSigns P l c) r n ↔
      (∀ i, IsSectionVertex (vertexSigns P l c) P (τ i)) ∧
        IsBottomVertexSimplex (sectionOrder P l c r) n {x ∈ P | l x = c}
          (sectionPoints l c τ) := by
  have hS := isPolytope_sep_eq hP l c
  constructor
  · rintro ⟨G, hG, h, hτ⟩
    have h1 : {x ∈ P | l x = c} = G ∩ {x | l x = c} := by
      refine Subset.antisymm ?_ (inter_subset_inter_left _ hG.1.subset)
      rw [hS.convexHull_extremePoints]
      refine convexHull_min (fun x hx => ?_) (isPolytope_inter_hyperplane hP hG.1 l c).convex
      obtain ⟨q, hq, rfl⟩ := (mem_extremePoints_inter_iff hP (isFace_self P)).1 hx
      exact (h q hq).sectionPoint_mem (hP.of_isFace hG.1).convex
    rw [h1]
    exact (isBottomVertexSimplex_inter_iff hP hG).2 hτ
  · rintro ⟨hτ, h⟩
    obtain ⟨G, hG, -, h1⟩ := exists_isCutFace hP (isFace_self P)
      (isFace_self (P ∩ {x | l x = c})) ⟨_, h.mem_self 0⟩
    have h1 : {x ∈ P | l x = c} = G ∩ {x | l x = c} := h1
    refine ⟨G, hG, fun q hq => hq.of_mem hG.1 ?_, ?_⟩
    · exact (h1.le (hq.sectionPoint_mem hP.convex)).1
    · rw [h1] at h
      exact (isBottomVertexSimplex_inter_iff hP hG).1 ⟨hτ, h⟩

end TopComb.PolytopeSections
