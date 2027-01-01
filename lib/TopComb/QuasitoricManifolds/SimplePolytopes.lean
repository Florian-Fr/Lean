module

public import TopComb.FaceNumbers.SimplicialSphere
public import TopComb.Polytope.CyclicBoundary
public import TopComb.Polytopes.FacetComplex
public import TopComb.Polytopes.SimpleForms
public import TopComb.QuasitoricManifolds.Charts
public import TopComb.QuasitoricManifolds.Lifting.FacetDeterminants

/-!
# Quasitoric manifolds and small covers over simple polytopes

Let `Q` be a simple polytope of dimension `d`. A characteristic function on `Q` assigns to each
facet a vector in `R^d`, such that for every vertex the vectors of the facets through this vertex
form a basis. By M. W. Davis and T. Januszkiewicz (this is cited, not proved here), the quasitoric
manifolds over `Q` are up to equivariant homeomorphism the spaces `M(Q, Λ)` for the characteristic
functions over `ℤ`, and the small covers over `Q` are those for the characteristic functions over
`𝔽₂`. Here these spaces are
`quasitoricSpace (facetComplex Q) Λ` and `smallCover (facetComplex Q) Λ`.

## Main results

* `TopComb.QuasitoricManifolds.isCharacteristic_facetComplex_iff`: characteristic functions are
  given by bases at the vertices.
* `TopComb.QuasitoricManifolds.nonempty_poly_facetComplex_homeomorph_sphere`: the polyhedron of
  the complex of the facets is a sphere.
* `TopComb.QuasitoricManifolds.nonempty_chartedSpace_smallCover_facetComplex`,
  `TopComb.QuasitoricManifolds.nonempty_chartedSpace_quasitoricSpace_facetComplex`: the spaces are
  manifolds.
* `TopComb.QuasitoricManifolds.exists_equiv_mem_iff_map_mem_facetComplex`: every polytopal complex
  is the complex of the facets of a simple polytope.

## References

* M. W. Davis, T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, Duke
  Math. J. 62 (1991), 417–451.
-/

@[expose] public section

open Set Convex Metric TopComb.FaceRing TopComb.Polytopes PreAbstractSimplicialComplex

namespace TopComb.QuasitoricManifolds

section Reindex

variable {ι κ R : Type*} [CommRing R] {d : ℕ}

/-- A bijection of the vertices transports the condition on the columns. -/
theorem spansFace_map_iff (g : ι ≃ κ) {Λ : Matrix (Fin d) κ R} {σ : Finset ι} :
    SpansFace Λ (σ.map g.toEmbedding) ↔ SpansFace (Λ.submatrix id g) σ := by
  classical
  let e : σ ≃ (σ.map g.toEmbedding : Finset κ) := g.subtypeEquiv fun x => by simp
  rw [spansFace_iff, spansFace_iff]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N.submatrix e id, ?_⟩
    have := congrArg (fun M => Matrix.submatrix M e e) hN
    rw [Matrix.submatrix_one_equiv] at this
    exact this
  · rintro ⟨N, hN⟩
    refine ⟨N.submatrix e.symm id, ?_⟩
    have := congrArg (fun M => Matrix.submatrix M e.symm e.symm) hN
    rw [Matrix.submatrix_one_equiv] at this
    rw [← this]
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    exact (congrArg Subtype.val (e.apply_symm_apply j)).symm

/-- A bijection of the vertices that is an isomorphism of complexes transports characteristic
functions. -/
theorem exists_isCharacteristic_iff_of_equiv {K : PreAbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex κ} (g : ι ≃ κ)
    (hg : ∀ σ, σ ∈ K ↔ σ.map g.toEmbedding ∈ L) :
    (∃ Λ : Matrix (Fin d) ι R, IsCharacteristic K Λ) ↔
      ∃ Λ : Matrix (Fin d) κ R, IsCharacteristic L Λ := by
  constructor
  · rintro ⟨Λ, hΛ⟩
    refine ⟨Λ.submatrix id g.symm, fun τ hτ => ?_⟩
    have h₁ : (τ.map g.symm.toEmbedding).map g.toEmbedding = τ := by
      ext x
      simp
    rw [← h₁, spansFace_map_iff]
    have h₂ : (Λ.submatrix id g.symm).submatrix id g = Λ := by
      ext i j
      simp
    rw [h₂]
    exact hΛ _ ((hg _).mpr (h₁.symm ▸ hτ))
  · rintro ⟨Λ, hΛ⟩
    exact ⟨Λ.submatrix id g, fun σ hσ => (spansFace_map_iff g).mp (hΛ _ ((hg σ).mp hσ))⟩

end Reindex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Set E} {d : ℕ}

/-- **Characteristic functions on a simple polytope.** A function on the facets of a simple polytope
of dimension `d` with values in `R^d` is characteristic if and only if for every vertex the vectors
of the facets through this vertex form a basis. -/
theorem isCharacteristic_facetComplex_iff {R : Type*} [CommRing R] (hQ : IsPolytope Q)
    (hs : IsSimple Q) (hd : affineDim Q = d) (h₁ : 1 ≤ d)
    {Λ : Matrix (Fin d) {F // IsFacet Q F} R} :
    IsCharacteristic (facetComplex Q) Λ ↔ ∀ v ∈ Q.extremePoints ℝ,
      LinearIndependent R (fun F : {F : {F // IsFacet Q F} // v ∈ F.1} => Λ.col F) ∧
        Submodule.span R (range fun F : {F : {F // IsFacet Q F} // v ∈ F.1} => Λ.col F) = ⊤ := by
  classical
  have : Finite {F // IsFacet Q F} := finite_facets hQ
  have := Fintype.ofFinite {F // IsFacet Q F}
  let σ : E → Finset {F // IsFacet Q F} := fun v => {F | v ∈ F.1}
  have hσ : ∀ v F, F ∈ σ v ↔ v ∈ F.1 := fun v F => by simp [σ]
  have hcard : ∀ v ∈ Q.extremePoints ℝ, (σ v).card = d := by
    intro v hv
    rw [← hd, ← (isSimpleVertex_iff_ncard_facets hQ hv).mp (hs.isSimpleVertex hv),
      ← Finset.card_map (Function.Embedding.subtype _), ← ncard_coe_finset]
    congr 1
    ext H
    simp only [Finset.mem_coe, Finset.mem_map, hσ, mem_ofPred_eq]
    exact ⟨fun ⟨F, hF, hFH⟩ => hFH ▸ ⟨F.2, hF⟩, fun ⟨hH, hv⟩ => ⟨⟨H, hH⟩, hv, rfl⟩⟩
  have key : ∀ v ∈ Q.extremePoints ℝ, (SpansFace Λ (σ v) ↔
      LinearIndependent R (fun F : {F : {F // IsFacet Q F} // v ∈ F.1} => Λ.col F) ∧
        Submodule.span R (range fun F : {F : {F // IsFacet Q F} // v ∈ F.1} => Λ.col F) = ⊤) := by
    intro v hv
    rw [spansFace_iff_isBasis (hcard v hv)]
    let e : σ v ≃ {F : {F // IsFacet Q F} // v ∈ F.1} := Equiv.subtypeEquivRight (hσ v)
    refine and_congr (linearIndependent_equiv e
      (f := fun F : {F : {F // IsFacet Q F} // v ∈ F.1} => Λ.col F)) ?_
    rw [← e.surjective.range_comp fun F : {F : {F // IsFacet Q F} // v ∈ F.1} => Λ.col F]
    rfl
  constructor
  · intro h v hv
    refine (key v hv).mp (h _ ⟨?_, v, fun F hF => (hσ v F).mp hF⟩)
    rw [← Finset.card_pos, hcard v hv]
    exact h₁
  · intro h τ hτ
    obtain ⟨-, v, hv, hτ⟩ := (mem_facetComplex_iff_exists_vertex hQ).mp hτ
    exact ((key v hv).mpr (h v hv)).mono fun F hF => (hσ v F).mpr (hτ F hF)

/-- **The polyhedron of the complex of the facets of a simple polytope is a sphere.** -/
theorem nonempty_poly_facetComplex_homeomorph_sphere (hQ : IsPolytope Q) (hs : IsSimple Q)
    (hd : affineDim Q = d + 1) :
    Nonempty (Nerve.Poly (facetComplex Q) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  classical
  have hne : Q.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  obtain ⟨P, hP, -, hdP, hQP⟩ := exists_isCombinatoriallyPolar hQ hne
  obtain ⟨g, hg⟩ := exists_equiv_map_mem_facetComplex_iff hP hQ (by omega) hQP.symm
  let L := Nerve.comap g.toEmbedding (facetComplex Q)
  have h₁ : L.map g.toEmbedding = facetComplex Q := by
    ext τ
    refine mem_map_iff.trans ?_
    constructor
    · rintro ⟨T, hT, rfl⟩
      rw [← Finset.map_eq_image]
      exact hT
    · intro hτ
      have h : (τ.map g.symm.toEmbedding).map g.toEmbedding = τ := by
        ext x
        simp
      exact ⟨τ.map g.symm.toEmbedding, by
        change (τ.map g.symm.toEmbedding).map g.toEmbedding ∈ facetComplex Q
        rwa [h], by rw [← Finset.map_eq_image, h]⟩
  have h₂ : L.map (Function.Embedding.subtype (· ∈ P.extremePoints ℝ)) =
      Polytope.boundaryComplex P := by
    ext τ
    refine mem_map_iff.trans ?_
    constructor
    · rintro ⟨T, hT, rfl⟩
      rw [← Finset.map_eq_image]
      exact (hg T).mp hT
    · intro hτ
      have h : (τ.subtype (· ∈ P.extremePoints ℝ)).map (Function.Embedding.subtype _) = τ :=
        Finset.subtype_map_of_mem fun x hx => hτ.2.1 hx
      exact ⟨τ.subtype (· ∈ P.extremePoints ℝ), (hg _).mpr (h.symm ▸ hτ), by
        rw [← Finset.map_eq_image, h]⟩
  obtain ⟨e⟩ := FaceNumbers.nonempty_homeomorph_sphere_of_isCombinatorialSphere
    (Polytope.isCombinatorialSphere_boundaryComplex hP ((hQP.isSimple_iff hQ hP).mp hs)
      (Nat.succ_pos d) (hdP.trans hd))
  exact ⟨(Nerve.congrHomeomorph h₁.symm).trans ((Nerve.relabelHomeomorph L _).symm.trans
    ((Nerve.relabelHomeomorph L _).trans ((Nerve.congrHomeomorph h₂).trans e)))⟩

/-- **The small covers over a simple polytope** of dimension `d + 1` are manifolds of dimension
`d + 1`. -/
theorem nonempty_chartedSpace_smallCover_facetComplex [Fintype {F // IsFacet Q F}]
    (hQ : IsPolytope Q) (hs : IsSimple Q) (hd : affineDim Q = d + 1)
    {Λ : Matrix (Fin (d + 1)) {F // IsFacet Q F} (ZMod 2)}
    (hΛ : IsCharacteristic (facetComplex Q) Λ) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) (smallCover (facetComplex Q) Λ)) :=
  let ⟨e⟩ := nonempty_poly_facetComplex_homeomorph_sphere hQ hs hd
  nonempty_chartedSpace_smallCover hΛ e

/-- **The quasitoric manifolds over a simple polytope** of dimension `d + 1` are manifolds of
dimension `2 * (d + 1)`. -/
theorem nonempty_chartedSpace_quasitoricSpace_facetComplex [Fintype {F // IsFacet Q F}]
    (hQ : IsPolytope Q) (hs : IsSimple Q) (hd : affineDim Q = d + 1)
    {Λ : Matrix (Fin (d + 1)) {F // IsFacet Q F} ℤ} (hΛ : IsCharacteristic (facetComplex Q) Λ) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (2 * (d + 1))))
      (quasitoricSpace (facetComplex Q) Λ)) :=
  let ⟨e⟩ := nonempty_poly_facetComplex_homeomorph_sphere hQ hs hd
  nonempty_chartedSpace_quasitoricSpace hΛ e

/-- **Every polytopal complex is the complex of the facets of a simple polytope.** The complex is
assumed to be pure of dimension `n`, and to have all elements of the vertex type as vertices. -/
theorem exists_equiv_mem_iff_map_mem_facetComplex {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} (h : IsPolytopal K) {n : ℕ} (hK : K.IsPure n)
    (hne : ∃ σ, σ ∈ K) (hv : ∀ v, {v} ∈ K) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin (n + 1))), IsPolytope Q ∧ affineDim Q = n + 1 ∧ IsSimple Q ∧
      ∃ g : V ≃ {F // IsFacet Q F}, ∀ σ, σ ∈ K ↔ σ.map g.toEmbedding ∈ facetComplex Q := by
  classical
  obtain ⟨N, P, f, hP, hs, hd, hf, hKP⟩ :=
    exists_map_eq_boundaryComplex_of_isPolytopal h hK hne hv
  replace hd : affineDim P = n + 1 := hd
  have hPne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  have hQ := exists_isCombinatoriallyPolar hP hPne
  rw [hd] at hQ
  obtain ⟨Q, hQ, -, hdQ, hPQ⟩ := hQ
  obtain ⟨g, hg⟩ := exists_equiv_map_mem_facetComplex_iff hP hQ (by omega) hPQ
  have hmem : ∀ σ : Finset V, σ ∈ K ↔ σ.image f ∈ Polytope.boundaryComplex P := fun σ => by
    rw [← hKP, mem_map_iff]
    exact ⟨fun hσ => ⟨σ, hσ, rfl⟩, fun ⟨τ, hτ, h⟩ => Finset.image_injective hf h ▸ hτ⟩
  have hext : ∀ v, f v ∈ P.extremePoints ℝ := fun v =>
    ((hmem {v}).mp (hv v)).2.1 (by simp)
  let f₀ : V → P.extremePoints ℝ := fun v => ⟨f v, hext v⟩
  have hf₀ : Function.Bijective f₀ := by
    refine ⟨fun v w hvw => hf (congrArg Subtype.val hvw), fun ⟨x, hx⟩ => ?_⟩
    have h₁ : {x} ∈ Polytope.boundaryComplex P := by
      refine ⟨Finset.singleton_nonempty x, by simpa using hx, {x},
        (isFace_singleton_iff hP).mpr hx, fun h₂ => ?_, by simp⟩
      rw [← h₂, affineDim_singleton] at hd
      omega
    rw [← hKP, mem_map_iff] at h₁
    obtain ⟨σ, hσ, h₂⟩ := h₁
    obtain ⟨v, -, hvx⟩ := Finset.mem_image.mp (h₂.symm ▸ Finset.mem_singleton_self x)
    exact ⟨v, Subtype.ext hvx⟩
  refine ⟨Q, hQ, hdQ, (hPQ.isSimplicial_iff hP hQ).mp hs,
    (Equiv.ofBijective f₀ hf₀).trans g, fun σ => ?_⟩
  have h₁ : σ.map ((Equiv.ofBijective f₀ hf₀).trans g).toEmbedding =
      (σ.map (Equiv.ofBijective f₀ hf₀).toEmbedding).map g.toEmbedding := by
    rw [Finset.map_map]
    rfl
  have h₂ : (σ.map (Equiv.ofBijective f₀ hf₀).toEmbedding).map
      (Function.Embedding.subtype (· ∈ P.extremePoints ℝ)) = σ.image f := by
    rw [Finset.map_map, Finset.map_eq_image]
    rfl
  rw [h₁, hg, h₂, hmem]

end TopComb.QuasitoricManifolds
