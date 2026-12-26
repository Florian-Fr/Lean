module

public import TopComb.PolyhedralSpaces.Overview

/-!
# Chapter 3, Section 2: polyhedral spaces

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 3.2.1, pp. 67–70.

The polyhedra are listed by types: `t : T` is the type of a polyhedron, `D t` is a polyhedron of
this type in a Euclidean space `X t`, and `A t` is the set of the faces of `P` of this type. The
structure `CellAtlas P D A` consists of an injective map `D t → P` for each `a : A t`, such that the
images cover `P` and the metrics agree on the intersections. A simplex is the convex hull of an
affine basis `b t`. `C.IsSimplicial` says that the intersection of two simplices is empty or a face
of both, and `C.IsPolyhedral κ H` says this for the polyhedra of the half-spaces `H t` in a space of
curvature `κ`. The metric of `P` is the glued one if `C.IsGlued`. Its values may be infinite.
-/

@[expose] public section

open Set TauCeti TopComb TopComb.LengthStructures TopComb.MetricGluing TopComb.MetricGraphs
open TopComb.PolyhedralSpaces
open scoped ENNReal NNReal

namespace MetricGeometry

universe u v

/-! ### Definition -/

section Definition

variable {P I T : Type*} {X : T → Type*} [∀ t, NormedAddCommGroup (X t)]
  [∀ t, InnerProductSpace ℝ (X t)] {ι : T → Type*} (b : ∀ t, AffineBasis (ι t) ℝ (X t))

/-- **Definition 3.2.4** (p. 69), the simplices: let a set `P` be covered by subsets `S i` with
metrics, let `S i` be isometric to the simplex of the type `τ i`, let the intersection of two of the
subsets be empty or a face of both, and let the metrics agree there. These data are an atlas of
simplices in the sense of `CellAtlas.IsSimplicial`. -/
theorem definition_3_2_4 (τ : I → T) (S : I → Set P) [∀ i, MetricSpace (S i)]
    (e : ∀ i, S i ≃ᵢ convexHull ℝ (range (b (τ i)))) (hcover : ∀ x, ∃ i, x ∈ S i)
    (hface : ∀ i j, ∃ J, (fun x => (e i x : X (τ i))) '' {x | (x : P) ∈ S j} =
      convexHull ℝ (b (τ i) '' J))
    (hdist : ∀ i j (x y : P) (hx : x ∈ S i) (hy : y ∈ S i) (hx' : x ∈ S j) (hy' : y ∈ S j),
      dist (⟨x, hx⟩ : S i) ⟨y, hy⟩ = dist (⟨x, hx'⟩ : S j) ⟨y, hy'⟩) :
    ∃ C : CellAtlas P (fun t => convexHull ℝ (range (b t))) (fun t => {i // τ i = t}),
      C.IsSimplicial ∧ ∀ i p, C.chart (⟨i, rfl⟩ : {j // τ j = τ i}) p = (e i).symm p := by
  let ch : ∀ {t : T} (a : {i // τ i = t}), convexHull ℝ (range (b t)) → S a.1 := fun {t} a =>
    match t, a with
    | _, ⟨i, rfl⟩ => (e i).symm
  have hch {t : T} (a : {i // τ i = t}) (p q : convexHull ℝ (range (b t))) :
      dist (ch a p) (ch a q) = dist p q := by
    obtain ⟨i, rfl⟩ := a
    exact (e i).symm.dist_eq _ _
  let C : CellAtlas P (fun t => convexHull ℝ (range (b t))) (fun t => {i // τ i = t}) :=
    { chart := fun a p => ch a p
      exists_chart_eq := fun x => by
        obtain ⟨i, hi⟩ := hcover x
        exact ⟨τ i, ⟨i, rfl⟩, e i ⟨x, hi⟩, congrArg Subtype.val ((e i).symm_apply_apply ⟨x, hi⟩)⟩
      dist_eq := fun {s t a c p p' q q'} h h' => by
        rw [← hch a p p', ← hch c q q']
        have h1 := hdist a.1 c.1 _ _ (ch a p).2 (ch a p').2 (h ▸ (ch c q).2) (h' ▸ (ch c q').2)
        refine h1.trans ?_
        congr 1 <;> exact Subtype.ext (by assumption) }
  refine ⟨C, ?_, fun i p => rfl⟩
  rintro s t ⟨i, rfl⟩ ⟨j, rfl⟩
  obtain ⟨J, hJ⟩ := hface i j
  refine ⟨J, hJ ▸ ?_⟩
  ext p
  constructor
  · rintro ⟨x, ⟨hp, rfl⟩, q, ⟨hq, hx⟩⟩
    refine ⟨(e i).symm ⟨p, hp⟩, ?_, congrArg Subtype.val ((e i).apply_symm_apply ⟨p, hp⟩)⟩
    change ((ch ⟨i, rfl⟩ ⟨p, hp⟩ : S i) : P) ∈ S j
    exact mem_of_eq_of_mem hx.symm (ch ⟨j, rfl⟩ ⟨q, hq⟩).2
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, ⟨(e i x).2, congrArg Subtype.val ((e i).symm_apply_apply x)⟩, _,
      ⟨(e j ⟨x, hx⟩).2, congrArg Subtype.val ((e j).symm_apply_apply ⟨x, hx⟩)⟩⟩

/-- **Definition 3.2.4** (p. 69), the metric: the glued metric is the largest semi-metric, with
values in `[0, ∞]`, that is at most the metric of each polyhedron. -/
theorem definition_3_2_4_metric {X : T → Type*} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
    {A : T → Type*} (C : CellAtlas P D A) [PseudoEMetricSpace P] (hC : C.IsGlued) :
    (∀ {t} (a : A t) (p q : D t), edist (C.chart a p) (C.chart a q) ≤ edist p q) ∧
      ∀ d : P → P → ℝ≥0∞, (∀ x, d x x = 0) → (∀ x y, d x y = d y x) →
        (∀ x y z, d x z ≤ d x y + d y z) →
        (∀ {t} (a : A t) (p q : D t), d (C.chart a p) (C.chart a q) ≤ edist p q) →
        ∀ x y, d x y ≤ edist x y := by
  refine ⟨fun a p q => by simpa using hC.lipschitzWith_chart a p q, fun d h0 hs ht h x y => ?_⟩
  rw [hC x y]
  exact le_familyEDist h0 hs ht (fun i p q => h i.2 p q) x y

/-- **Definition 3.2.4** (p. 69): the simplices are polyhedra, and the spaces glued from simplices
are special cases of the spaces glued from convex polyhedra. -/
theorem definition_3_2_4_polyhedra {X : T → Type u} [∀ t, NormedAddCommGroup (X t)]
    [∀ t, InnerProductSpace ℝ (X t)] [∀ t, FiniteDimensional ℝ (X t)] [∀ t, Finite (ι t)]
    {b : ∀ t, AffineBasis (ι t) ℝ (X t)} {A : T → Type*}
    {C : CellAtlas P (fun t => convexHull ℝ (range (b t))) A} (hC : C.IsSimplicial) :
    ∃ H, C.IsPolyhedral 0 H := hC.exists_isPolyhedral

/-- **Edge lengths** (p. 69): the lengths of the edges and the combinatorial scheme of the gluing
define a polyhedral space. The scheme is an abstract simplicial complex `K` with the vertices `V`,
and `ℓ v w` is the length of the edge between `v` and `w`. Let each face of `K` have the edge
lengths of a Euclidean simplex `b t`. Then there is a space glued from simplices with one simplex
for each numbering of the vertices of a face by the vertices of `b t` that preserves the lengths. -/
theorem polyhedral_space_of_edge_lengths {V : Type*} (K : AbstractSimplicialComplex V)
    (ℓ : V → V → ℝ) {X : T → Type u} [∀ t, NormedAddCommGroup (X t)]
    [∀ t, InnerProductSpace ℝ (X t)] [∀ t, FiniteDimensional ℝ (X t)] [∀ t, Fintype (ι t)]
    (b : ∀ t, AffineBasis (ι t) ℝ (X t))
    (h : ∀ σ ∈ K, ∃ (t : T) (a : EdgeCell K ℓ b t), (σ : Set V) = range a.toFun) :
    ∃ C : CellAtlas K.Realization (fun t => convexHull ℝ (range (b t))) (EdgeCell K ℓ b),
      C.IsSimplicial ∧ ∀ {t} (a : EdgeCell K ℓ b t) p i,
        (C.chart a p).1 (a.toFun i) = (b t).coord i p :=
  ⟨edgeAtlas K ℓ b h, isSimplicial_edgeAtlas h, fun a p i => a.coords_apply p i⟩

end Definition

/-! ### Exercises and examples -/

/-- **Exercise 3.2.2** (p. 68): the flat torus `ℝ² / ℤ²` of Example 3.1.19 is glued from nine
squares with sides of length `1 / 3` such that the intersection of two squares is empty or a face of
both, and its metric is the glued one. -/
theorem exercise_3_2_2 : (gridAtlas (Fin 2)).IsGlued ∧ ∃ H, (gridAtlas (Fin 2)).IsPolyhedral 0 H :=
  ⟨isGlued_gridAtlas, exists_isPolyhedral_gridAtlas⟩

section Polyhedral

variable {P T : Type*} {X : T → Type u} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {H : ∀ t, Set (X t × X t)} {A : T → Type*} {κ : ℝ} {C : CellAtlas P D A}

/-- **Exercise 3.2.6** (p. 70): a polyhedral space is locally finite, that is, every point has a
neighbourhood that intersects only finitely many faces, if and only if every point belongs to
finitely many faces. -/
theorem exercise_3_2_6 [PseudoEMetricSpace P] (h : C.IsPolyhedral κ H) (hC : C.IsGlued) :
    (∀ x : P, ∃ U ∈ nhds x, {a : Σ t, A t | (range (C.chart a.2) ∩ U).Nonempty}.Finite) ↔
      ∀ x, {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite := h.locallyFinite_iff hC

/-- **Polyhedral spaces with finitely many isometry types** of faces and any number of faces are
length spaces and complete, and points with different positions have positive distance. -/
theorem polyhedral_space_complete [PseudoEMetricSpace P] [Finite T] [∀ t, IsModelSpace κ (X t)]
    (h : C.IsPolyhedral κ H) (hC : C.IsGlued) :
    IsLengthSpace P ∧ CompleteSpace P ∧ ∀ x y : P, edist x y = 0 → x = y :=
  ⟨h.isLengthSpace hC, h.completeSpace hC, fun _ _ => h.eq_of_edist_eq_zero hC⟩

end Polyhedral

/-- **Shortest paths**: in a polyhedral space with finitely many isometry types of faces, two points
at finite distance are joined by a shortest path. -/
theorem polyhedral_space_shortest_paths {P T : Type u} {X : T → Type u} [∀ t, MetricSpace (X t)]
    {D : ∀ t, Set (X t)} {H : ∀ t, Set (X t × X t)} {A : T → Type u} {κ : ℝ}
    {C : CellAtlas P D A} [PseudoEMetricSpace P] [Finite T] [∀ t, IsModelSpace κ (X t)]
    (h : C.IsPolyhedral κ H) (hC : C.IsGlued) : IsStrictlyIntrinsic P := h.isStrictlyIntrinsic hC

/-- **Metric graphs are the one-dimensional polyhedral spaces** (p. 70): a space glued from convex
polyhedra of dimension at most one, with finitely many isometry types, is a metric graph. -/
theorem one_dimensional_polyhedral_space {P : Type v} {T : Type*} {X : T → Type u}
    [∀ t, NormedAddCommGroup (X t)] [∀ t, InnerProductSpace ℝ (X t)]
    [∀ t, FiniteDimensional ℝ (X t)] (hdim : ∀ t, Module.finrank ℝ (X t) ≤ 1) {D : ∀ t, Set (X t)}
    {H : ∀ t, Set (X t × X t)} {A : T → Type*} {C : CellAtlas P D A} [EMetricSpace P] [Finite T]
    (h : C.IsPolyhedral 0 H) (hC : C.IsGlued) :
    ∃ (V E : Type v) (Γ : Multigraph V E) (ℓ : E → ℝ≥0), Nonempty (P ≃ᵢ MetricGraph Γ ℓ) := by
  obtain ⟨𝓡, -, h𝓡, hP⟩ := h.exists_hasPattern
  exact hP.exists_isometryEquiv_metricGraph le_rfl h𝓡 hC (fun t => ConeCharts.euclidean (X t))
    (fun t => isOneDimensional_of_isSphereLike fun _ => isSphereLike_angSphere (hdim t))
    fun t _ => h.isCompact t

/-- **Example 3.2.7** (p. 70): the space of all finite sequences of numbers between `0` and `1` is a
polyhedral space with the cubes `[0, 1]ⁱ`, `i = 0, 1, 2, …`. A point `p` of a cube and the point `q`
of the next cube with the same coordinates and the last coordinate `0` are equal, and the distance
of two sequences is the Euclidean one. -/
theorem example_3_2_7 : (∃ H, infiniteCube.atlas.IsPolyhedral 0 H) ∧ infiniteCube.atlas.IsGlued ∧
    (∀ (i : ℕ) (p : infiniteCube.cube i) (q : infiniteCube.cube (i + 1)),
      (∀ k : Fin i, q.1 k.castSucc = p.1 k) → q.1 (Fin.last i) = 0 →
        infiniteCube.atlas.chart () p = infiniteCube.atlas.chart () q) ∧
    ∀ (x y : infiniteCube) (N : ℕ), (∀ k, N ≤ k → x.1 k = 0) → (∀ k, N ≤ k → y.1 k = 0) →
      edist x y = ENNReal.ofReal √(∑ k ∈ Finset.range N, (x.1 k - y.1 k) ^ 2) := by
  refine ⟨infiniteCube.exists_isPolyhedral, infiniteCube.isGlued_atlas, fun i p q h h0 => ?_,
    fun x y N => infiniteCube.edist_eq x y⟩
  refine Subtype.ext (Finsupp.ext fun k => ?_)
  change infiniteCube.extend p.1 k = infiniteCube.extend q.1 k
  rcases lt_trichotomy k i with hk | rfl | hk
  · exact (infiniteCube.extend_apply p.1 ⟨k, hk⟩).trans ((h ⟨k, hk⟩).symm.trans
      (infiniteCube.extend_apply q.1 (Fin.castSucc ⟨k, hk⟩)).symm)
  · rw [infiniteCube.extend_of_le p.1 le_rfl]
    exact (h0.symm.trans (infiniteCube.extend_apply q.1 (Fin.last k)).symm)
  · rw [infiniteCube.extend_of_le p.1 hk.le, infiniteCube.extend_of_le q.1 hk]

end MetricGeometry
