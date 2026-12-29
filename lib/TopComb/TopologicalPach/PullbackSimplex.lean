module

public import TopComb.TopologicalPach.PullbackCochain
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization

/-! # The canonical ordered singular simplices of a realization

A face with n+1 vertices gives an affine map of the standard simplex of dimension n into
the realization, with increasing vertex order. Its image and face restrictions are exactly
the original closed simplex and its ordered facets, even when the map under consideration
is continuous rather than simplicial. -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open CategoryTheory TauCeti AbstractSimplicialComplex Convexity
open scoped Simplicial

variable {ι : Type} [LinearOrder ι] {K : AbstractSimplicialComplex ι}


/-- The barycentric coordinates of the canonical simplex map in its closed face. -/
def cellSimplexPoint {n : ℕ} (c : RealizationCell K n)
    (x : StdSimplex ℝ (Fin (n+1))) : StandardSimplex c.1.1 :=
  ⟨(StdSimplex.map c.vertexEmbedding x).weights, by
    simp only [Finset.coe_image, mem_standardSimplex_iff]
    refine ⟨(StdSimplex.map c.vertexEmbedding x).nonneg,
      (StdSimplex.map c.vertexEmbedding x).total, ?_⟩
    rw [StdSimplex.weights_map, ← RealizationCell.image_vertexEmbedding c]
    exact Finsupp.mapDomain_support.trans (Finset.image_subset_image (Finset.subset_univ _))⟩

/-- The canonical affine map from a standard simplex onto an ordered cell. -/
def cellSimplexMap {n : ℕ} (c : RealizationCell K n) :
    C(StdSimplex ℝ (Fin (n+1)), K.Realization) :=
  ⟨fun x => faceInclusion K c.1 (cellSimplexPoint c x),
    (continuous_faceInclusion K c.1).comp (by
      apply continuous_induced_rng.mpr
      exact continuous_pi fun v => (StdSimplex.continuous_weights_apply ℝ v).comp
        (StdSimplex.continuous_map ℝ c.vertexEmbedding))⟩

/-- The affine simplex map just transports barycentric weights along the increasing enumeration. -/
theorem cellSimplexMap_val {n : ℕ} (c : RealizationCell K n)
    (x : StdSimplex ℝ (Fin (n+1))) :
    (cellSimplexMap c x).val = x.weights.mapDomain c.vertexEmbedding := by
  change (faceInclusion K c.1 (cellSimplexPoint c x)).val = _
  rw [faceInclusion_val]
  rfl

/-- Restriction along an ordered facet gives its own affine simplex map. -/
theorem cellSimplexMap_face {n : ℕ} (c : RealizationCell K (n+1))
    (i : Fin (n+2)) (x : StdSimplex ℝ (Fin (n+1))) :
    cellSimplexMap c (StdSimplex.map i.succAbove x) = cellSimplexMap (c.face i) x := by
  apply Subtype.ext
  rw [cellSimplexMap_val, cellSimplexMap_val, StdSimplex.weights_map,
    ← Finsupp.mapDomain_comp, RealizationCell.vertexEmbedding_face]

/-- The image of the affine simplex map consists of precisely the points supported on its
vertex set. -/
theorem range_cellSimplexMap {n : ℕ} (c : RealizationCell K n) :
    Set.range (cellSimplexMap c) = {x | x.val.support ⊆ c.1.1} := by
  ext x
  constructor
  · intro hx
    obtain ⟨w, rfl⟩ := hx
    show (cellSimplexMap c w).val.support ⊆ c.1.1
    rw [cellSimplexMap_val, ← RealizationCell.image_vertexEmbedding c]
    exact (Finsupp.mapDomain_support).trans (Finset.image_subset_image (Finset.subset_univ _))
  · intro hx
    let y : StandardSimplex c.1.1 := ⟨x.val, by
      simp only [Finset.coe_image, mem_standardSimplex_iff]
      exact ⟨Realization.nonneg K x, Realization.sum_eq_one K x, hx⟩⟩
    let e : Fin (n+1) ≃ c.1.1 := Equiv.ofBijective
      (fun i => ⟨c.vertexEmbedding i, c.vertexEmbedding_mem i⟩) ⟨
        fun i j h => c.vertexEmbedding.injective (congrArg Subtype.val h), fun u => by
          have hu : u.val ∈ Finset.univ.image c.vertexEmbedding := by
            rw [RealizationCell.image_vertexEmbedding]
            exact u.2
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu
          exact ⟨i, Subtype.ext hi⟩⟩
    let w := StdSimplex.map e.symm (Finset.standardSimplexHomeomorph c.1.1 y)
    refine ⟨w, ?_⟩
    apply Subtype.ext
    rw [cellSimplexMap_val]
    have he : (⇑c.vertexEmbedding : Fin (n+1) → ι) = Subtype.val ∘ e := rfl
    rw [he, Finsupp.mapDomain_comp]
    have hm : StdSimplex.map e w = Finset.standardSimplexHomeomorph c.1.1 y := by
      unfold w
      rw [← StdSimplex.map_comp, Equiv.self_comp_symm, StdSimplex.map_id]
    rw [← StdSimplex.weights_map, hm]
    ext v
    by_cases hv : v ∈ c.1.1
    · exact (Finsupp.mapDomain_apply_of_injective (f := (Subtype.val : c.1.1 → ι))
        Subtype.val_injective _ ⟨v,hv⟩).trans (Finset.standardSimplexHomeomorph_weights _ y ⟨v,hv⟩)
    · exact (Finsupp.mapDomain_of_notMem_range (f := (Subtype.val : c.1.1 → ι))
        _ v (by simpa using hv)).trans ((Finsupp.notMem_support_iff.mp (fun h => hv (hx h))).symm)

/-- The actual singular simplex in an arbitrary target corresponding to an original face. -/
def cellSingular {Y : Type} [TopologicalSpace Y] (f : C(K.Realization, Y)) {n : ℕ}
    (c : RealizationCell K n) : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌ :=
  ((TopCat.of Y).toSSetObjEquiv _).symm (f.comp (cellSimplexMap c))

/-- Compatibility with ordered face maps, without a simpliciality assumption on f. -/
theorem cellSingular_face {Y : Type} [TopologicalSpace Y] (f : C(K.Realization, Y)) {n : ℕ}
    (c : RealizationCell K (n+1)) (i : Fin (n+2)) :
    (TopCat.toSSet.obj (TopCat.of Y)).δ i (cellSingular f c) = cellSingular f (c.face i) := by
  apply ((TopCat.of Y).toSSetObjEquiv _).injective
  ext x
  rw [TopCat.toSSetObjEquiv_δ_apply]
  simp only [cellSingular, Equiv.apply_symm_apply, ContinuousMap.comp_apply]
  rw [cellSimplexMap_face]

end TopComb.TopologicalPach
