module

public import TopComb.PLMfd.Ball
public import TopComb.RegNbhd.SimplexCoord
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Relabel

@[expose] public section

/-!
# Geometric complexes and their abstract complexes

A finite geometric complex `K` in `E` has an abstract complex on its vertex set,
`TopComb.vertexComplex K`, and `K.toPreAbstractSimplicialComplex` is its image under the inclusion
of the vertices (`TopComb.map_vertexComplex`). The linear map `z ↦ ∑ᵥ zᵥ • v` carries the coordinate
image of `vertexComplex K` bijectively onto `|K|`. Injectivity is the uniqueness of barycentric
coordinates in a simplex, together with the intersection property of a simplicial complex. So
`|K|` is PL homeomorphic to that coordinate image (`TopComb.Triangulates.nonempty_plEquiv`).

As a consequence, if the abstract complex of a triangulation of `X` is a combinatorial `n`-ball,
then `X` is a PL `n`-ball (`TopComb.Triangulates.isPLBall_of_isCombinatorialBall`).
-/

noncomputable section

open Set Geometry TauCeti PreAbstractSimplicialComplex

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vertex set of a finite complex is finite. -/
theorem finite_vertices {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) : K.vertices.Finite :=
  (hK.biUnion fun s _ => s.finite_toSet).subset fun v hv =>
    mem_biUnion hv (Finset.mem_coe.2 (Finset.mem_singleton_self v))

/-- The abstract complex of a geometric complex, on its vertex set. -/
def vertexComplex (K : SimplicialComplex ℝ E) : PreAbstractSimplicialComplex K.vertices where
  faces := {σ | σ.map (Function.Embedding.subtype _) ∈ K.faces}
  isRelLowerSet_faces := fun _ hσ =>
    ⟨Finset.map_nonempty.1 (K.nonempty_of_mem_faces hσ), fun _ hτσ hτ =>
      K.down_closed hσ (Finset.map_subset_map.2 hτσ) (Finset.map_nonempty.2 hτ)⟩

theorem mem_vertexComplex {K : SimplicialComplex ℝ E} {σ : Finset K.vertices} :
    σ ∈ vertexComplex K ↔ σ.map (Function.Embedding.subtype _) ∈ K.faces :=
  Iff.rfl

theorem mem_vertices_of_mem_faces {K : SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ K.faces)
    {y : E} (hy : y ∈ s) : y ∈ K.vertices :=
  K.down_closed hs (Finset.singleton_subset_iff.2 hy) (Finset.singleton_nonempty y)

/-- The geometric complex's abstract complex is the image of `vertexComplex` under the inclusion
of the vertices. -/
theorem map_vertexComplex [DecidableEq E] (K : SimplicialComplex ℝ E) :
    (vertexComplex K).map Subtype.val = K.toPreAbstractSimplicialComplex := by
  ext s
  change s ∈ (vertexComplex K).map Subtype.val ↔ s ∈ K.faces
  rw [mem_map_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    have h := hσ
    rw [mem_vertexComplex, Finset.map_eq_image] at h
    exact h
  · intro hs
    classical
    refine ⟨s.subtype (· ∈ K.vertices), ?_, ?_⟩
    · rw [mem_vertexComplex, Finset.subtype_map_of_mem fun y hy => mem_vertices_of_mem_faces hs hy]
      exact hs
    · have := Finset.subtype_map_of_mem (p := (· ∈ K.vertices)) fun y hy =>
        mem_vertices_of_mem_faces hs hy
      rw [Finset.map_eq_image] at this
      simpa using this

section Bary

variable (K : SimplicialComplex ℝ E) [Fintype K.vertices]

/-- The barycentric map `z ↦ ∑ᵥ zᵥ • v`. -/
def baryMap : (K.vertices → ℝ) →L[ℝ] E :=
  ∑ v : K.vertices, (ContinuousLinearMap.proj v).smulRight (v : E)

variable {K}

theorem baryMap_apply (z : K.vertices → ℝ) : baryMap K z = ∑ v, z v • (v : E) := by
  simp [baryMap]

open Classical in
/-- The weights of `z` read on `E`. -/
def extWeights (z : K.vertices → ℝ) (y : E) : ℝ :=
  if h : y ∈ K.vertices then z ⟨y, h⟩ else 0

omit [Fintype K.vertices] in
theorem extWeights_coe (z : K.vertices → ℝ) (v : K.vertices) : extWeights z (v : E) = z v := by
  simp [extWeights]

/-- The support of a point of the coordinate image, as a face of `K`. -/
def suppFace (z : K.vertices → ℝ) : Finset E :=
  (Finset.univ.filter fun v => z v ≠ 0).map (Function.Embedding.subtype _)

theorem sum_eq_sum_suppFace {M : Type*} [AddCommMonoid M] (z : K.vertices → ℝ)
    (f : E → M) (hf : ∀ v : K.vertices, z v = 0 → f v = 0) :
    ∑ v : K.vertices, f v = ∑ y ∈ suppFace z, f y := by
  rw [suppFace, Finset.sum_map]
  refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hf v ?_).symm
  simpa using hv

variable [DecidableEq K.vertices]

theorem suppFace_mem {z : K.vertices → ℝ} (hz : z ∈ realizedCoords (vertexComplex K)) :
    suppFace z ∈ K.faces :=
  (mem_realizedCoords_iff.1 hz).2.2

omit [DecidableEq K.vertices] in
theorem baryMap_eq_sum_suppFace (z : K.vertices → ℝ) :
    baryMap K z = ∑ y ∈ suppFace z, extWeights z y • y := by
  rw [baryMap_apply, ← sum_eq_sum_suppFace z (fun y => extWeights z y • y)]
  · simp [extWeights_coe]
  · intro v hv
    simp [extWeights_coe, hv]

theorem sum_extWeights_suppFace {z : K.vertices → ℝ}
    (hz : z ∈ realizedCoords (vertexComplex K)) : ∑ y ∈ suppFace z, extWeights z y = 1 := by
  rw [← sum_eq_sum_suppFace z (extWeights z) fun v hv => by simp [extWeights_coe, hv]]
  simpa [extWeights_coe] using (mem_realizedCoords_iff.1 hz).2.1

theorem baryMap_mem_convexHull {z : K.vertices → ℝ}
    (hz : z ∈ realizedCoords (vertexComplex K)) :
    baryMap K z ∈ convexHull ℝ ((suppFace z : Finset E) : Set E) := by
  rw [baryMap_eq_sum_suppFace]
  refine (convex_convexHull ℝ _).sum_mem (fun y hy => ?_) (sum_extWeights_suppFace hz)
    fun y hy => subset_convexHull ℝ _ hy
  obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hy
  rw [Function.Embedding.subtype_apply, extWeights_coe]
  exact (mem_realizedCoords_iff.1 hz).1 v

/-- The barycentric coordinates of `baryMap z` in its support simplex are the weights of `z`. -/
theorem simplexCoord_baryMap {z : K.vertices → ℝ} (hz : z ∈ realizedCoords (vertexComplex K))
    (j : suppFace z) :
    TopComb.RegNbhd.simplexCoord (K.indep (suppFace_mem hz)) j (baryMap K z) =
      extWeights z j := by
  have hsum : ∑ j : suppFace z, extWeights z j = 1 := by
    rw [Finset.sum_coe_sort (suppFace z) (extWeights z)]
    exact sum_extWeights_suppFace hz
  have h := TopComb.RegNbhd.simplexCoord_affineCombination
    (K.indep (suppFace_mem hz)) (fun j => extWeights z j) hsum j
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    Finset.sum_coe_sort (suppFace z) (fun y => extWeights z y • y), ← baryMap_eq_sum_suppFace] at h
  exact h

/-- Barycentric coordinates of `baryMap z` in any face containing the support of `z`. -/
theorem simplexCoord_baryMap_of_subset {z : K.vertices → ℝ}
    (hz : z ∈ realizedCoords (vertexComplex K)) {t : Finset E} (ht : t ∈ K.faces)
    (hsub : suppFace z ⊆ t) (j : t) :
    TopComb.RegNbhd.simplexCoord (K.indep ht) j (baryMap K z) =
      extWeights z j := by
  have hzero : ∀ y ∈ t, y ∉ suppFace z → extWeights z y = 0 := by
    intro y _ hy
    unfold extWeights
    split_ifs with hv
    · by_contra hne
      exact hy (Finset.mem_map.2 ⟨⟨y, hv⟩, by simpa using hne, rfl⟩)
    · rfl
  have hsum : ∑ j : t, extWeights z j = 1 := by
    rw [Finset.sum_coe_sort t (extWeights z), ← Finset.sum_subset hsub hzero]
    exact sum_extWeights_suppFace hz
  have h := TopComb.RegNbhd.simplexCoord_affineCombination
    (K.indep ht) (fun j => extWeights z j) hsum j
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    Finset.sum_coe_sort t (fun y => extWeights z y • y),
    ← Finset.sum_subset hsub fun y hy hy' => by rw [hzero y hy hy', zero_smul],
    ← baryMap_eq_sum_suppFace] at h
  exact h

/-- The barycentric map is injective on the coordinate image. -/
theorem injOn_baryMap : InjOn (baryMap K) (realizedCoords (vertexComplex K)) := by
  classical
  -- the support of one point lies in the support of the other
  have key : ∀ z ∈ realizedCoords (vertexComplex K), ∀ z' ∈ realizedCoords (vertexComplex K),
      baryMap K z = baryMap K z' → suppFace z ⊆ suppFace z' := by
    intro z hz z' hz' hzz y hy
    by_contra hy'
    set x := baryMap K z
    have hx : x ∈ convexHull ℝ ((suppFace z ∩ suppFace z' : Finset E) : Set E) := by
      rw [Finset.coe_inter]
      exact K.inter_subset_convexHull (suppFace_mem hz) (suppFace_mem hz')
        ⟨baryMap_mem_convexHull hz, hzz ▸ baryMap_mem_convexHull hz'⟩
    have h0 := TopComb.RegNbhd.simplexCoord_eq_zero_of_mem_affineSpan
      (K.indep (suppFace_mem hz)) Finset.inter_subset_left
      (convexHull_subset_affineSpan _ hx) (i := ⟨y, hy⟩)
      (fun h => hy' (Finset.mem_inter.1 h).2)
    rw [simplexCoord_baryMap_of_subset hz (suppFace_mem hz) le_rfl] at h0
    change extWeights z y = 0 at h0
    obtain ⟨v, hv, hvy⟩ := Finset.mem_map.1 hy
    rw [← hvy, Function.Embedding.subtype_apply, extWeights_coe] at h0
    exact (Finset.mem_filter.1 hv).2 h0
  intro z hz z' hz' hzz
  have hsub := key z hz z' hz' hzz
  funext v
  by_cases hv : (v : E) ∈ suppFace z'
  · have h1 := simplexCoord_baryMap_of_subset hz (suppFace_mem hz') hsub ⟨v, hv⟩
    have h2 := simplexCoord_baryMap_of_subset hz' (suppFace_mem hz') le_rfl ⟨v, hv⟩
    rw [hzz, h2] at h1
    simpa [extWeights_coe] using h1.symm
  · have hz'v : z' v = 0 := by
      by_contra hne
      exact hv (Finset.mem_map.2 ⟨v, by simpa using hne, rfl⟩)
    have hzv : z v = 0 := by
      by_contra hne
      exact hv (hsub (Finset.mem_map.2 ⟨v, by simpa using hne, rfl⟩))
    rw [hzv, hz'v]

/-- The barycentric map carries the coordinate image onto `|K|`. -/
theorem image_baryMap : baryMap K '' realizedCoords (vertexComplex K) = K.space := by
  classical
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact SimplicialComplex.convexHull_subset_space (suppFace_mem hz) (baryMap_mem_convexHull hz)
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hxs
  have hsV : ∀ y ∈ s, y ∈ K.vertices := fun y hy => mem_vertices_of_mem_faces hs hy
  set F : Finset K.vertices := s.subtype (· ∈ K.vertices)
  have hF : F.map (Function.Embedding.subtype _) = s := Finset.subtype_map_of_mem hsV
  let z : K.vertices → ℝ := fun v => if v ∈ F then w v else 0
  have hsumR : ∀ g : E → ℝ, ∑ v, (if v ∈ F then g (v : E) else 0) = ∑ y ∈ s, g y := by
    intro g
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← hF, Finset.sum_map]
    rfl
  have hsumE : ∀ g : E → E, ∑ v, (if v ∈ F then g (v : E) else 0) = ∑ y ∈ s, g y := by
    intro g
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← hF, Finset.sum_map]
    rfl
  have hz1 : ∑ v, z v = 1 := (hsumR w).trans hw1
  have hzx : baryMap K z = x := by
    rw [baryMap_apply, ← hwx, ← hsumE fun y => w y • y]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [z]
    split_ifs <;> simp
  refine ⟨z, mem_realizedCoords_iff.2 ⟨fun v => ?_, hz1, ?_⟩, hzx⟩
  · simp only [z]
    split_ifs with hv
    · exact hw0 v (Finset.mem_subtype.1 hv)
    · exact le_rfl
  · rw [mem_vertexComplex]
    refine K.down_closed hs (fun y hy => ?_) ?_
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hy
      have hv' := (Finset.mem_filter.1 hv).2
      simp only [z] at hv'
      split_ifs at hv' with hvF
      · exact Finset.mem_subtype.1 hvF
      · exact absurd rfl hv'
    · rw [Finset.map_nonempty]
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
      simp only [Finset.mem_univ, not_not, true_implies] at hemp
      simp [hemp] at hz1

theorem isCompactPolyhedron_realizedCoords {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : PreAbstractSimplicialComplex ι) : IsCompactPolyhedron (realizedCoords A) := by
  have : realizedCoords A = ⋃ σ : A.faces, stdFace (σ : Finset ι) := by
    ext z
    simp only [mem_iUnion, mem_realizedCoords_iff, mem_stdFace_iff, Subtype.exists]
    constructor
    · rintro ⟨hnn, hsum, hA⟩
      refine ⟨_, hA, hnn, hsum, fun i hi => ?_⟩
      by_contra h
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · rintro ⟨σ, hσ, hnn, hsum, hzero⟩
      refine ⟨hnn, hsum, (A.isRelLowerSet_faces hσ).2 (fun i hi => ?_) ?_⟩
      · by_contra h
        exact (Finset.mem_filter.1 hi).2 (hzero i h)
      · by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
        simp only [Finset.mem_univ, not_not, true_implies] at hemp
        simp [hemp] at hsum
  rw [this]
  exact IsCompactPolyhedron.iUnion fun σ => (isCell_stdFace _).isCompactPolyhedron

end Bary

variable [FiniteDimensional ℝ E]

/-- **A finite geometric complex is PL homeomorphic to the coordinate image of its abstract
complex.** -/
theorem Triangulates.nonempty_plEquiv {K : SimplicialComplex ℝ E} {X : Set E}
    (hK : Triangulates K X) :
    ∃ _ : Fintype K.vertices, Nonempty (PLEquiv (realizedCoords (vertexComplex K)) X) := by
  classical
  let := (finite_vertices hK.1).fintype
  refine ⟨this, ⟨PLEquiv.ofInjOn' (isCompactPolyhedron_realizedCoords _)
    (isPLOn_continuousAffineMap (baryMap K).toContinuousAffineMap _) injOn_baryMap ?_⟩⟩
  rw [← hK.2]
  exact image_baryMap

/-- **Combinatorial balls are PL balls**: if the abstract complex of a triangulation of `X` is a
combinatorial `n`-ball, then `X` is a PL `n`-ball. -/
theorem Triangulates.isPLBall_of_isCombinatorialBall [DecidableEq E] {K : SimplicialComplex ℝ E}
    {X : Set E} (hK : Triangulates K X) {n : ℕ}
    (h : K.toPreAbstractSimplicialComplex.IsCombinatorialBall n) : IsPLBallE n X := by
  classical
  obtain ⟨_, ⟨e⟩⟩ := hK.nonempty_plEquiv
  rw [← map_vertexComplex, isCombinatorialBall_map_iff Subtype.val_injective] at h
  obtain ⟨e₀⟩ := isPLBall_realizedCoords_of_isCombinatorialBall h
  exact ⟨e₀.trans e⟩


/-! ### `Cx N`: compactness and PL maps -/

namespace Cx

open TopComb

variable {N : ℕ}

/-- The space of `K : Cx N` is a compact polyhedron. -/
theorem isCompactPolyhedron_space (K : Cx N) : IsCompactPolyhedron K.space := by
  rw [space_eq_realizedCoords]
  exact isCompactPolyhedron_realizedCoords _

/-- 2612.02152's `IsPLOn K f` (a simplex cover of `|K|` with `f` affine on each simplex) is
TauCeti's `IsPLOn f |K|`. -/
theorem isPLOn_iff (K : Cx N) {d : ℕ} (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) :
    TopComb.IsPLOn K f ↔ TauCeti.IsPLOn f K.space := by
  rw [isPLOn_iff_isPiecewiseAffineOn]
  exact ⟨IsPiecewiseAffineOn.isPLOn, fun h =>
    h.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (isCompactPolyhedron_space K).isCompact⟩

end Cx

end TopComb
