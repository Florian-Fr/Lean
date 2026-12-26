module

public import TopComb.TriangulatedSurfaces.Basic
public import TopComb.PolyhedralProducts.EulerCharacteristic
public import TopComb.Manifold.TopologicalSurface.Double
public import TopComb.LocalHomology.Vanishing
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Chart
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Map

/-!
# Triangulated surfaces are surfaces

* `TopComb.TriangulatedSurfaces.IsCycleComplex.isCombinatorialSphere`: a cycle is a combinatorial
  circle.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.nonempty_chartedSpace`: **the polyhedron of a
  triangulated closed surface is a topological manifold of dimension two**: it has an atlas of
  charts with values in the plane, and it is a compact Hausdorff space
  (`TopComb.TriangulatedSurfaces.compactSpace_poly`).
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.isManifoldWithBoundaryOfDim`: the same
  statement in the language of manifolds with boundary; the boundary is empty.
* `TopComb.TriangulatedSurfaces.connectedSpace_poly`: the polyhedron of a connected finite complex
  is connected.
* `TopComb.TriangulatedSurfaces.finiteCWType_poly`, `TopComb.TriangulatedSurfaces.eulerChar_poly`:
  the Euler characteristic of the polyhedron is the alternating sum of the numbers of faces.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.Pseudomanifold Set Topology

namespace TopComb.TriangulatedSurfaces

variable {ι : Type*} [DecidableEq ι] {K L : PreAbstractSimplicialComplex ι}

/-! ### Links -/

/-- A cycle is a combinatorial circle. -/
theorem IsCycleComplex.isCombinatorialSphere (h : IsCycleComplex L) :
    IsCombinatorialSphere L 1 := by
  obtain ⟨m, c, hc, hL⟩ := h
  have h1 : L = (PolyhedralProducts.polygon m).map c := by
    refine SetLike.ext fun σ => ?_
    rw [hL, mem_map_iff]
    constructor
    · rintro ⟨hσ, j, hj⟩
      have h2 : ({c j, c (j + 1)} : Finset ι) = ({j, j + 1} : Finset (Fin (m + 3))).image c := by
        simp [Finset.image_insert]
      rw [h2] at hj
      obtain ⟨τ, hτ, rfl⟩ := Finset.subset_image_iff.1 hj
      exact ⟨τ, mem_ofFacets_iff.2 ⟨Finset.image_nonempty.1 hσ, j, by exact_mod_cast hτ⟩, rfl⟩
    · rintro ⟨τ, hτ, rfl⟩
      obtain ⟨h3, j, hj⟩ := mem_ofFacets_iff.1 hτ
      refine ⟨h3.image c, j, (Finset.image_subset_image hj).trans ?_⟩
      simp [PolyhedralProducts.polygonEdge, Finset.image_insert]
  rw [h1]
  exact (PolyhedralProducts.isCombinatorialSphere_polygon m).map c hc

/-- The complex on the vertices of `K` inherits the property that vertex links are cycles. -/
theorem isCycleComplex_link_toCx (h : IsTriangulatedSurface K)
    (v : {a : ι // ({a} : Finset ι) ∈ K}) :
    IsCycleComplex (link (PreCx.toCx K).toPreAbstractSimplicialComplex {v}) := by
  obtain ⟨m, c, hc, hL⟩ := h.2 v.1 v.2
  have h1 : ∀ j, ({c j} : Finset ι) ∈ K := fun j =>
    (mem_link.1 ((singleton_mem_of_cycle hL).2 ⟨j, rfl⟩)).1
  refine ⟨m, fun j => ⟨c j, h1 j⟩, fun i j hij => hc (congrArg Subtype.val hij), fun σ => ?_⟩
  by_cases hσ : σ.Nonempty
  swap
  · refine iff_of_false (fun h' => hσ ?_) fun h' => hσ h'.1
    exact (mem_link_nonempty.1 h').1
  have h2 := hL (σ.map (Function.Embedding.subtype _))
  rw [mem_link_singleton (hσ.map)] at h2
  rw [mem_link_singleton hσ]
  have h3 : (v ∉ σ ∧ insert v σ ∈ (PreCx.toCx K).toPreAbstractSimplicialComplex) ↔
      v.1 ∉ σ.map (Function.Embedding.subtype _) ∧
        insert v.1 (σ.map (Function.Embedding.subtype _)) ∈ K := by
    refine and_congr (not_congr ?_) ?_
    · exact (Finset.mem_map' (Function.Embedding.subtype _)).symm
    · change (insert v σ).map _ ∈ K ↔ _
      rw [Finset.map_insert]
      rfl
  rw [h3, h2]
  refine and_congr (by simp) (exists_congr fun j => ?_)
  have h4 : ({c j, c (j + 1)} : Finset ι) = ({⟨c j, h1 j⟩, ⟨c (j + 1), h1 (j + 1)⟩} :
      Finset {a : ι // ({a} : Finset ι) ∈ K}).map (Function.Embedding.subtype _) := by
    simp [Finset.map_insert]
  rw [h4, Finset.map_subset_map]

/-! ### The polyhedron -/

omit [DecidableEq ι] in
theorem compactSpace_poly (hK : K.faces.Finite) : CompactSpace (Nerve.Poly K) := by
  have : (PreCx.toCx K).faces.Finite :=
    hK.preimage (Finset.map_injective _).injOn
  have := AbstractSimplicialComplex.compactSpace_realization_of_finite_faces _ this
  exact (PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top K)).compactSpace

theorem connectedSpace_poly (hK : K.faces.Finite) (h : IsConnectedComplex K) :
    ConnectedSpace (Nerve.Poly K) := by
  obtain ⟨⟨x, hx⟩, hc⟩ := h
  have : Finite {a : ι // ({a} : Finset ι) ∈ K} :=
    have : Finite K.faces := hK
    Finite.of_injective (fun a : {a : ι // ({a} : Finset ι) ∈ K} => (⟨{a.1}, a.2⟩ : K.faces))
      fun a b hab => Subtype.ext (Finset.singleton_injective (congrArg Subtype.val hab))
  have : Nonempty {a : ι // ({a} : Finset ι) ∈ K} := ⟨⟨x, hx⟩⟩
  have h1 : ∀ (a b : ι) (ha : ({a} : Finset ι) ∈ K) (hb : ({b} : Finset ι) ∈ K),
      Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) a b →
      Relation.ReflTransGen (fun a b => ∃ s ∈ PreCx.toCx K, a ∈ s ∧ b ∈ s)
        (⟨a, ha⟩ : {a : ι // ({a} : Finset ι) ∈ K}) ⟨b, hb⟩ := by
    intro a b ha hb hab
    induction hab with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      have hb' : ({b} : Finset ι) ∈ K :=
        (K.isRelLowerSet_faces hbc).2 (by simp) (Finset.singleton_nonempty _)
      refine (ih hb').tail ⟨{⟨b, hb'⟩, ⟨c, hb⟩}, ?_, by simp, by simp⟩
      change Finset.map _ _ ∈ K
      simpa [Finset.map_insert] using hbc
  have := LocalHomology.pathConnectedSpace_realization (PreCx.toCx K) fun a b =>
    h1 a.1 b.1 a.2 b.2 (hc _ _ a.2 b.2)
  let e := PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top K)
  exact e.surjective.connectedSpace e.continuous

omit [DecidableEq ι] in
theorem finiteCWType_poly (hK : K.faces.Finite) : TauCeti.FiniteCWType (Nerve.Poly K) := by
  have h : (PreCx.toCx K).faces.Finite :=
    hK.preimage (Finset.map_injective _).injOn
  have := AbstractSimplicialComplex.finiteCWType_realization_of_finite_faces h
  exact (PreCx.polyHomeomorph ⊤
    (PreAbstractSimplicialComplex.le_top K)).symm.finiteCWType

omit [DecidableEq ι] in
/-- The Euler characteristic of the polyhedron of a finite complex. -/
theorem eulerChar_poly (hK : K.faces.Finite) [TauCeti.FiniteCWType (Nerve.Poly K)] :
    TauCeti.eulerChar (Nerve.Poly K) = K.eulerChar := by
  classical
  have h : (PreCx.toCx K).faces.Finite :=
    hK.preimage (Finset.map_injective _).injOn
  have := AbstractSimplicialComplex.finiteCWType_realization_of_finite_faces h
  rw [(PreCx.polyHomeomorph ⊤
    (PreAbstractSimplicialComplex.le_top K)).symm.eulerChar_eq,
    AbstractSimplicialComplex.eulerChar_realization_eq_eulerChar_of_finite h,
    AbstractSimplicialComplex.eulerChar_def]
  let e : TauCeti.SetLike.Face (PreCx.toCx K).toPreAbstractSimplicialComplex ≃
      TauCeti.SetLike.Face K :=
    Equiv.ofBijective (fun σ => ⟨σ.1.map (Function.Embedding.subtype _), σ.2⟩)
      ⟨fun σ τ hστ => Subtype.ext (Finset.map_injective _ (congrArg Subtype.val hστ)), fun τ => by
        have h1 : ∀ x ∈ τ.1, ({x} : Finset ι) ∈ K := fun x hx =>
          (K.isRelLowerSet_faces τ.2).2 (Finset.singleton_subset_iff.2 hx)
            (Finset.singleton_nonempty _)
        have h2 : (τ.1.subtype fun x => ({x} : Finset ι) ∈ K).map (Function.Embedding.subtype _) =
            τ.1 := Finset.subtype_map_of_mem h1
        refine ⟨⟨τ.1.subtype fun x => ({x} : Finset ι) ∈ K, ?_⟩, Subtype.ext h2⟩
        change Finset.map _ _ ∈ K
        rw [h2]
        exact τ.2⟩
  rw [PreAbstractSimplicialComplex.eulerChar_def, PreAbstractSimplicialComplex.eulerChar_def,
    ← finsum_comp_equiv e]
  refine finsum_congr fun σ => ?_
  change _ = (-1 : ℤ) ^ ((σ.1.map (Function.Embedding.subtype _)).card + 1)
  rw [Finset.card_map]

/-- Points of a space with an atlas in the plane are centres of open embeddings of the plane. -/
theorem exists_isOpenEmbedding_complex {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] (x : X) :
    ∃ ψ : ℂ → X, IsOpenEmbedding ψ ∧ x ∈ range ψ := by
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) x
  obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.1 c.open_target (c x)
    (c.map_source (mem_chart_source _ x))
  let b := OpenPartialHomeomorph.univBall (E := EuclideanSpace ℝ (Fin 2)) (c x) r
  have hb : ∀ v, b v ∈ c.target := fun v => hr (by
    rw [← OpenPartialHomeomorph.univBall_target (c x) hr0]
    exact b.map_source (by simp [b]))
  have hbo : IsOpenEmbedding b := b.isOpenEmbedding (by simp [b])
  have hbD : IsOpenEmbedding fun v => (⟨b v, hb v⟩ : c.target) :=
    .of_comp _ c.open_target.isOpenEmbedding_subtypeVal hbo
  let e : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hc : IsOpenEmbedding fun y : c.target => c.symm y :=
    c.symm.isOpenEmbedding_restrict
  refine ⟨fun z => c.symm (b (e z)), hc.comp (hbD.comp e.isOpenEmbedding), 0, ?_⟩
  have h1 : e 0 = 0 := Complex.orthonormalBasisOneI.repr.map_zero
  have h2 : b 0 = c x := OpenPartialHomeomorph.univBall_apply_zero (c x) r
  simp only [h1, h2]
  exact c.left_inv (mem_chart_source _ x)

namespace IsTriangulatedSurface

variable (h : IsTriangulatedSurface K)

include h

/-- **The polyhedron of a triangulated closed surface is a surface**: it has an atlas of charts with
values in the plane. -/
theorem nonempty_chartedSpace :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Nerve.Poly K)) := by
  let _ := AbstractSimplicialComplex.sphereLinkChartedSpace (PreCx.toCx K) (n := 1)
    fun v => (isCycleComplex_link_toCx h v).isCombinatorialSphere
  exact ⟨(PreCx.polyHomeomorph ⊤
    (PreAbstractSimplicialComplex.le_top K)).symm.isLocalHomeomorph.chartedSpaceComap⟩

/-- The polyhedron of a triangulated closed surface is a surface with empty boundary. -/
theorem isManifoldWithBoundaryOfDim :
    IsManifoldWithBoundaryOfDim (Nerve.Poly K) 1 ∧ manifoldBoundary (Nerve.Poly K) 1 = ∅ := by
  obtain ⟨_⟩ := h.nonempty_chartedSpace
  exact Surface.isManifoldWithBoundaryOfDim_of_planeCharts exists_isOpenEmbedding_complex

end IsTriangulatedSurface

end TopComb.TriangulatedSurfaces
