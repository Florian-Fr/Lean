module

public import TopComb.PolytopeSections.SectionDimension
public import TopComb.PolytopeSections.SectionSimplices

/-!
# One triangulation for all hyperplane sections with the same vertex signs

Let `P` be a polytope. The vertices of the section of `P` by a hyperplane are given by pairs
`(a, b)` of vertices of `P`: `a = b` for a vertex of `P` in the hyperplane, and otherwise `a` and
`b` are the ends of an edge of `P` on different sides of the hyperplane. The point of the pair is
`sectionPoint l c a b = ((l a - c) b + (c - l b) a) / (l a - l b)`.

* `TopComb.PolytopeSections.IsSectionTriangulation`: a finite set of families of `n + 1` pairs is a
  triangulation of the section of `P` by a hyperplane.
* `TopComb.PolytopeSections.exists_isSectionTriangulation`: **there is one finite set of families of
  pairs that is a triangulation of the section for all hyperplanes that give the vertices of `P` the
  same signs, up to a common change of sign**. In particular these sections have the same
  dimension.
* `TopComb.PolytopeSections.IsSectionTriangulation.exists_inter_subset`,
  `TopComb.PolytopeSections.IsSectionTriangulation.affineDim_inter_lt`: two different simplices
  intersect in a proper face of each of them, and the intersection has dimension less than `n`.

The triangulation is the bottom-vertex triangulation of the section for an order of the pairs that
does not depend on the hyperplane, see `TopComb.PolytopeSections.mem_sectionSimplices_iff`.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Theorem 1.1 (i).
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.HyperplaneSections

namespace TopComb.PolytopeSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Set E} {l l' : E →ₗ[ℝ] ℝ} {c c' : ℝ} {n : ℕ}
  {𝒯 : Finset (Fin (n + 1) → P.extremePoints ℝ × P.extremePoints ℝ)}
  {τ τ' : Fin (n + 1) → P.extremePoints ℝ × P.extremePoints ℝ}

/-- A finite set `𝒯` of families of `n + 1` pairs of vertices of `P` is a triangulation of the
section `S = {x ∈ P | l x = c}`: the points of each family are affinely independent vertices of `S`,
the simplices with these vertices cover `S`, any two of them intersect in the convex hull of their
common vertices, and different families have different sets of points. The dimension of `S` is
`n`. The empty set is a triangulation of the empty section, with `n = 0`. -/
structure IsSectionTriangulation (P : Set E) (l : E →ₗ[ℝ] ℝ) (c : ℝ) (n : ℕ)
    (𝒯 : Finset (Fin (n + 1) → P.extremePoints ℝ × P.extremePoints ℝ)) : Prop where
  affineDim_eq : affineDim {x ∈ P | l x = c} = n
  mem_extremePoints : ∀ τ ∈ 𝒯, ∀ i, sectionPoints l c τ i ∈ {x ∈ P | l x = c}.extremePoints ℝ
  affineIndependent : ∀ τ ∈ 𝒯, AffineIndependent ℝ (sectionPoints l c τ)
  iUnion_eq : ⋃ τ ∈ 𝒯, convexHull ℝ (range (sectionPoints l c τ)) = {x ∈ P | l x = c}
  inter_eq : ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯,
    convexHull ℝ (range (sectionPoints l c τ)) ∩ convexHull ℝ (range (sectionPoints l c τ')) =
      convexHull ℝ (range (sectionPoints l c τ) ∩ range (sectionPoints l c τ'))
  eq_of_range_eq : ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯,
    range (sectionPoints l c τ) = range (sectionPoints l c τ') → τ = τ'

namespace IsSectionTriangulation

theorem mem_section (h : IsSectionTriangulation P l c n 𝒯) (hτ : τ ∈ 𝒯) (i : Fin (n + 1)) :
    sectionPoints l c τ i ∈ P ∧ l (sectionPoints l c τ i) = c :=
  (h.mem_extremePoints τ hτ i).1

theorem convexHull_subset (h : IsSectionTriangulation P l c n 𝒯) (hτ : τ ∈ 𝒯) :
    convexHull ℝ (range (sectionPoints l c τ)) ⊆ {x ∈ P | l x = c} := by
  rw [← h.iUnion_eq]
  exact subset_biUnion_of_mem (u := fun τ => convexHull ℝ (range (sectionPoints l c τ))) hτ

/-- Each simplex has a vertex that is not a vertex of a given different simplex. -/
theorem exists_notMem_range (h : IsSectionTriangulation P l c n 𝒯) (hτ : τ ∈ 𝒯) (hτ' : τ' ∈ 𝒯)
    (hne : τ ≠ τ') : ∃ i, sectionPoints l c τ i ∉ range (sectionPoints l c τ') := by
  by_contra! hcon
  refine hne (h.eq_of_range_eq τ hτ τ' hτ' (eq_of_subset_of_ncard_le (range_subset_iff.2 hcon) ?_
    (finite_range _)))
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective (h.affineIndependent τ hτ).injective,
    Nat.card_range_of_injective (h.affineIndependent τ' hτ').injective]

/-- **The intersection of two different simplices** lies in a proper face of the first one: in the
convex hull of all vertices except one. -/
theorem exists_inter_subset (h : IsSectionTriangulation P l c n 𝒯) (hτ : τ ∈ 𝒯) (hτ' : τ' ∈ 𝒯)
    (hne : τ ≠ τ') : ∃ i, convexHull ℝ (range (sectionPoints l c τ)) ∩
      convexHull ℝ (range (sectionPoints l c τ')) ⊆
        convexHull ℝ (sectionPoints l c τ '' {j | j ≠ i}) := by
  obtain ⟨i, hi⟩ := h.exists_notMem_range hτ hτ' hne
  refine ⟨i, ?_⟩
  rw [h.inter_eq τ hτ τ' hτ']
  refine convexHull_mono ?_
  rintro _ ⟨⟨j, rfl⟩, hj⟩
  exact ⟨j, fun h => hi (h ▸ hj), rfl⟩

variable [FiniteDimensional ℝ E]

/-- **The intersection of two different simplices has a smaller dimension** than the section. -/
theorem affineDim_inter_lt (h : IsSectionTriangulation P l c n 𝒯) (hτ : τ ∈ 𝒯) (hτ' : τ' ∈ 𝒯)
    (hne : τ ≠ τ') : affineDim (convexHull ℝ (range (sectionPoints l c τ)) ∩
      convexHull ℝ (range (sectionPoints l c τ'))) < n := by
  classical
  cases n with
  | zero =>
    obtain ⟨i, hi⟩ := h.exists_notMem_range hτ hτ' hne
    exact absurd ⟨i, affineDim_eq_zero_iff_subsingleton.1 h.affineDim_eq (h.mem_section hτ' i)
      (h.mem_section hτ i)⟩ hi
  | succ n =>
    obtain ⟨i, hi⟩ := h.exists_inter_subset hτ hτ' hne
    refine Nat.lt_succ_of_le ((affineDim_mono hi).trans ?_)
    rw [TopComb.Polytope.affineDim_convexHull, affineDim_def]
    have h1 := finrank_vectorSpan_image_finset_le ℝ (sectionPoints l c τ) (Finset.univ.erase i)
      (n := n) (by simp)
    have h2 : (sectionPoints l c τ '' {j | j ≠ i}) =
        ((Finset.univ.erase i).image (sectionPoints l c τ) : Set E) := by
      ext x
      simp
    rwa [h2]

omit [FiniteDimensional ℝ E] in
/-- The pairs `(l, c)` and `(-l, -c)` give the same section and the same points. -/
theorem neg (h : IsSectionTriangulation P l c n 𝒯) : IsSectionTriangulation P (-l) (-c) n 𝒯 := by
  have h1 : {x ∈ P | (-l) x = -c} = {x ∈ P | l x = c} := by simp
  constructor <;> simp only [sectionPoints_neg, h1]
  · exact h.affineDim_eq
  · exact h.mem_extremePoints
  · exact h.affineIndependent
  · exact h.iUnion_eq
  · exact h.inter_eq
  · exact h.eq_of_range_eq

end IsSectionTriangulation

variable [FiniteDimensional ℝ E]

/-- The set `sectionSimplices s r n` is a triangulation of the section of `P` by each hyperplane
with the vertex signs `s` if one of these sections has dimension `n`. The function `r` gives the
order of the pairs of vertices. -/
theorem isSectionTriangulation_sectionSimplices (hP : IsPolytope P)
    {r : P.extremePoints ℝ × P.extremePoints ℝ → ℕ} (hr : Function.Injective r)
    (hn : affineDim {x ∈ P | l x = c} = n) (h𝒯 : ↑𝒯 = sectionSimplices (vertexSigns P l c) r n)
    (h : vertexSigns P l' c' = vertexSigns P l c) : IsSectionTriangulation P l' c' n 𝒯 := by
  have hu := hasUniqueBottoms_sectionOrder (l := l') (c := c') hP hr
  have hS := isPolytope_sep_eq hP l' c'
  have hself := isFace_self {x ∈ P | l' x = c'}
  have hmem (τ) (hτ : τ ∈ 𝒯) : (∀ i, IsSectionVertex (vertexSigns P l' c') P (τ i)) ∧
      IsBottomVertexSimplex (sectionOrder P l' c' r) n {x ∈ P | l' x = c'}
        (sectionPoints l' c' τ) := by
    rw [← mem_sectionSimplices_iff hP, h, ← h𝒯]
    exact hτ
  -- the simplices cover each section of dimension `n` with these signs
  have hcover {l₁ : E →ₗ[ℝ] ℝ} {c₁ : ℝ} (h₁ : vertexSigns P l₁ c₁ = vertexSigns P l c)
      (hn₁ : affineDim {x ∈ P | l₁ x = c₁} = n) {x : E} (hx : x ∈ {x ∈ P | l₁ x = c₁}) :
      ∃ τ ∈ 𝒯, x ∈ convexHull ℝ (range (sectionPoints l₁ c₁ τ)) := by
    obtain ⟨v, hv, hxv⟩ := exists_isBottomVertexSimplex (sectionOrder P l₁ c₁ r)
      (isPolytope_sep_eq hP l₁ c₁) hn₁ hx
    choose τ hτ hτv using fun i =>
      (mem_extremePoints_inter_iff hP (isFace_self P)).1 (hv.mem i)
    have hτv : sectionPoints l₁ c₁ τ = v := funext hτv
    refine ⟨τ, ?_, by rwa [hτv]⟩
    rw [← Finset.mem_coe, h𝒯, ← h₁, mem_sectionSimplices_iff hP, hτv]
    exact ⟨hτ, hv⟩
  have hn' : affineDim {x ∈ P | l' x = c'} = n := by
    rcases {x ∈ P | l x = c}.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · have h1 : {x ∈ P | l' x = c'} = ∅ := by
        rw [← not_nonempty_iff_eq_empty] at h0 ⊢
        exact fun h2 => h0 ((SameVertexSigns.nonempty_inter_iff hP (Or.inl h) (isFace_self P)).2 h2)
      rw [h1, affineDim_empty, ← hn, h0, affineDim_empty]
    · obtain ⟨τ, hτ, -⟩ := hcover rfl hn hx
      exact (hmem τ hτ).2.affineDim_eq
  refine ⟨hn', fun τ hτ i => (hmem τ hτ).2.mem i, fun τ hτ => (hmem τ hτ).2.affineIndependent,
    Subset.antisymm (iUnion₂_subset fun τ hτ => convexHull_min ?_ hS.convex) fun x hx =>
      mem_iUnion₂.2 (by simpa using hcover h hn' hx), fun τ hτ τ' hτ' => ?_,
    fun τ hτ τ' hτ' hττ' => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (hmem τ hτ).2.mem_self i
  · exact (hmem τ hτ).2.convexHull_inter hu hS hself hself (hmem τ' hτ').2
  · have h1 := (hmem τ hτ).2.eq_of_range_eq hu hS hself hself (hmem τ' hτ').2 hττ'
    exact funext fun i =>
      ((hmem τ hτ).1 i).eq_of_sectionPoint_eq ((hmem τ' hτ').1 i) (congrFun h1 i)

/-- **One triangulation for all hyperplanes with the same vertex signs** (compare Theorem 1.1 (i) of
arXiv:2304.14239): let `n` be the dimension of the section of `P` by the hyperplane
`{x | l x = c}`. There is a finite set `𝒯` of families of `n + 1` pairs of vertices of `P` such
that, for all hyperplanes `{x | l' x = c'}` that give the vertices of `P` the same signs as
`{x | l x = c}`, up to a common change of sign, the simplices with the vertices
`sectionPoint l' c' a b` for the pairs `(a, b)` of a family in `𝒯` form a triangulation of the
section `{x ∈ P | l' x = c'}`. In particular all these sections have dimension `n`. Each pair
`(a, b)` in a family in `𝒯` consists of two equal vertices in the hyperplane `{x | l x = c}` or of
the ends of an edge of `P`, with `a` above and `b` below this hyperplane. -/
theorem exists_isSectionTriangulation (hP : IsPolytope P) (l : E →ₗ[ℝ] ℝ) (c : ℝ) :
    ∃ 𝒯 : Finset (Fin (affineDim {x ∈ P | l x = c} + 1) →
        P.extremePoints ℝ × P.extremePoints ℝ),
      (∀ τ ∈ 𝒯, ∀ i, (τ i).1 = (τ i).2 ∧ vertexSigns P l c (τ i).1 = 0 ∨
        (graph P).Adj (τ i).1 (τ i).2 ∧ vertexSigns P l c (τ i).1 = 1 ∧
          vertexSigns P l c (τ i).2 = -1) ∧
      ∀ (l' : E →ₗ[ℝ] ℝ) (c' : ℝ), SameVertexSigns P l c l' c' →
        IsSectionTriangulation P l' c' (affineDim {x ∈ P | l x = c}) 𝒯 := by
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat (P.extremePoints ℝ × P.extremePoints ℝ)
  let 𝒯 := (toFinite (sectionSimplices (vertexSigns P l c) r
    (affineDim {x ∈ P | l x = c}))).toFinset
  have h𝒯 : ↑𝒯 = sectionSimplices (vertexSigns P l c) r (affineDim {x ∈ P | l x = c}) :=
    Finite.coe_toFinset _
  refine ⟨𝒯, fun τ hτ i => ?_, fun l' c' h => ?_⟩
  · rw [← Finset.mem_coe, h𝒯, mem_sectionSimplices_iff hP] at hτ
    exact (hτ.1 i).2
  · rcases h with h | h
    · exact isSectionTriangulation_sectionSimplices hP hr rfl h𝒯 h
    · have h1 := (isSectionTriangulation_sectionSimplices (l' := -l') (c' := -c') hP hr rfl h𝒯
        (by rw [vertexSigns_neg, h, neg_neg])).neg
      rwa [neg_neg, neg_neg] at h1

/-- Hyperplanes that give the vertices of `P` the same signs, up to a common change of sign, have
sections of the same dimension. -/
theorem SameVertexSigns.affineDim_section_eq (hP : IsPolytope P)
    (h : SameVertexSigns P l c l' c') :
    affineDim {x ∈ P | l' x = c'} = affineDim {x ∈ P | l x = c} := by
  obtain ⟨𝒯, -, h𝒯⟩ := exists_isSectionTriangulation hP l c
  exact (h𝒯 l' c' h).affineDim_eq

/-- **Sections by hyperplanes without vertices of `P`**: let `P` have vertices on both sides of the
hyperplane `{x | l x = c}` and none in it, and let `d = n + 1` be the dimension of `P`. There is a
finite set `𝒯` of families of `n + 1` edges of `P` that cross the hyperplane such that, for all
hyperplanes with the same vertex signs, up to a common change of sign, the points of these edges in
the hyperplane are the vertices of the simplices of a triangulation of the section. At most
`f₁(P) - n` edges of `P` cross the hyperplane, see `ncard_crossing_add_le`. -/
theorem exists_isSectionTriangulation_of_ne (hP : IsPolytope P) (hn : affineDim P = n + 1)
    (h0 : ∀ v : P.extremePoints ℝ, vertexSigns P l c v ≠ 0)
    (h1 : ∃ v : P.extremePoints ℝ, vertexSigns P l c v = 1)
    (h2 : ∃ v : P.extremePoints ℝ, vertexSigns P l c v = -1) :
    ∃ 𝒯 : Finset (Fin (n + 1) → P.extremePoints ℝ × P.extremePoints ℝ),
      (∀ τ ∈ 𝒯, ∀ i, (graph P).Adj (τ i).1 (τ i).2 ∧ vertexSigns P l c (τ i).1 = 1 ∧
        vertexSigns P l c (τ i).2 = -1) ∧
      ∀ (l' : E →ₗ[ℝ] ℝ) (c' : ℝ), SameVertexSigns P l c l' c' →
        IsSectionTriangulation P l' c' n 𝒯 := by
  have h3 : affineDim {x ∈ P | l x = c} = n := by
    have := affineDim_section_add_one hP h1 h2
    omega
  subst h3
  obtain ⟨𝒯, h4, h5⟩ := exists_isSectionTriangulation hP l c
  exact ⟨𝒯, fun τ hτ i => (h4 τ hτ i).resolve_left fun h => h0 _ h.2, h5⟩

end TopComb.PolytopeSections
