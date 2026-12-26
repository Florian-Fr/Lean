module

public import TopComb.PolyhedralSpaces.Faces

/-!
# Polyhedral spaces

A *polyhedral space* of curvature `κ` is glued from convex polyhedra of model spaces of curvature
`κ`, and the intersection of two of the polyhedra is empty or a face of both. The dimensions of the
polyhedra can be different. The polyhedra are compact, and their diameters are less than `π / √κ`,
which is no condition for `κ ≤ 0`.

The index set `T` of the family of shapes is the set of isometry types; `[Finite T]` says that there
are only finitely many isometry types. The number of the cells is arbitrary.

* `CellAtlas.IsPolyhedral C κ H`: the atlas `C` describes a polyhedral space of curvature `κ`.
* `CellAtlas.IsPolyhedral.exists_hasPattern`: finitely many isometry types can be glued in only
  finitely many ways.
* `CellAtlas.IsPolyhedral.completeSpace`, `CellAtlas.IsPolyhedral.isStrictlyIntrinsic`: a polyhedral
  space with finitely many isometry types is a complete length space with shortest paths.
* `CellAtlas.IsPolyhedral.exists_isConeRadius`, `CellAtlas.IsPolyhedral.exists_ballEquiv`: a small
  ball is isometric to the ball in the cone of curvature `κ` over the link.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 3.2.1, 3.6.
* M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  Chapter I.7.
-/

@[expose] public section

open Set Filter Real TauCeti TopComb.MetricCones TopComb.LengthStructures
open scoped Topology ENNReal

namespace TopComb.PolyhedralSpaces

universe u

namespace CellAtlas

variable {P T : Type*} {X : T → Type u} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {H : ∀ t, Set (X t × X t)} {A : T → Type*} {κ : ℝ}

/-- The atlas `C` describes a **polyhedral space** of curvature `κ`: the shapes are compact convex
polyhedra of diameter less than `π / √κ`, given by the finite sets `H t` of half-spaces, and the
intersection of two cells is empty or a face of both. -/
structure IsPolyhedral (C : CellAtlas P D A) (κ : ℝ) (H : ∀ t, Set (X t × X t)) : Prop where
  shape_eq : ∀ t, D t = polyhedron (H t)
  finite : ∀ t, (H t).Finite
  isCompact : ∀ t, IsCompact (D t)
  sqrt_mul_dist_lt : ∀ t, ∀ p ∈ D t, ∀ q ∈ D t, √κ * dist p q < π
  isFace_overlap : ∀ {s t} (a : A s) (b : A t), IsFace (H s) (C.overlap a b)

namespace IsPolyhedral

variable {C : CellAtlas P D A} (h : C.IsPolyhedral κ H)
include h

/-- The pattern of all isometries between faces of the shapes. -/
theorem exists_hasPattern [Finite T] [∀ t, IsModelSpace κ (X t)] :
    ∃ 𝓡 : GluingPattern D, 𝓡.types = univ ∧ 𝓡.IsPolyhedral ∧
      C.HasPattern 𝓡 := by
  obtain rfl : D = fun t => polyhedron (H t) := funext h.shape_eq
  choose K n hK hK2 _ using fun t => IsModelSpace.exists_coneCharts κ (X t)
  let rel (s t : T) : Set (Set (X s × X t)) :=
    {R | (∀ {p p' q q'}, (p, q) ∈ R → (p', q') ∈ R → dist p p' = dist q q') ∧
      IsFace (H s) (Prod.fst '' R) ∧ IsFace (H t) (Prod.snd '' R)}
  have hcl {t : T} {F : Set (X t)} (hF : IsFace (H t) F) : IsClosed F := by
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact isClosed_empty
    · obtain ⟨H', hH', rfl⟩ := hF.exists_eq_polyhedron (h.finite t) hne
      exact (isPolyhedralSet_polyhedron hH').isClosed
  have hpoly {t : T} {F : Set (X t)} (hF : IsFace (H t) F) (hne : F.Nonempty) :
      IsPolyhedralSet F := by
    obtain ⟨H', hH', rfl⟩ := hF.exists_eq_polyhedron (h.finite t) hne
    exact isPolyhedralSet_polyhedron hH'
  have hfin (s t : T) : (rel s t).Finite := by
    refine (((finite_setOf_isFace (h.finite s)).biUnion fun F hF =>
      (finite_setOf_isFace (h.finite t)).biUnion
        (t := fun F' => {R | (∀ {p p' q q'}, (p, q) ∈ R → (p', q') ∈ R → dist p p' = dist q q') ∧
          Prod.fst '' R = F ∧ Prod.snd '' R = F'}) fun F' hF' => ?_)).subset ?_
    · rcases F.eq_empty_or_nonempty with rfl | hne
      · exact (finite_singleton ∅).subset fun R hR => image_eq_empty.1 hR.2.1
      rcases F'.eq_empty_or_nonempty with rfl | hne'
      · exact (finite_singleton ∅).subset fun R hR => image_eq_empty.1 hR.2.2
      have hc := (h.isCompact s).of_isClosed_subset (hcl hF) hF.subset
      have hs : ∀ p ∈ F, ∀ q ∈ F, √κ * dist p q < π := fun p hp q hq =>
        h.sqrt_mul_dist_lt s p (hF.subset hp) q (hF.subset hq)
      have hs' : ∀ p ∈ F', ∀ q ∈ F', √κ * dist p q < π := fun p hp q hq =>
        h.sqrt_mul_dist_lt t p (hF'.subset hp) q (hF'.subset hq)
      obtain ⟨H₁, hH₁, rfl⟩ := hF.exists_eq_polyhedron (h.finite s) hne
      obtain ⟨H₂, hH₂, rfl⟩ := hF'.exists_eq_polyhedron (h.finite t) hne'
      exact finite_setOf_partialIsometry (hK s) (hK2 s) (hK t) (hK2 t) hH₁ hH₂ hc hs hs'
    · exact fun R hR => mem_biUnion hR.2.1 (mem_biUnion hR.2.2 ⟨hR.1, rfl, rfl⟩)
  let 𝓡 : GluingPattern (fun t => polyhedron (H t)) :=
    { types := univ
      finite_types := finite_univ
      rel := rel
      finite_rel := hfin
      subset_prod := fun hR z hz =>
        ⟨hR.2.1.subset ⟨z, hz, rfl⟩, hR.2.2.subset ⟨z, hz, rfl⟩⟩
      dist_eq := fun hR => hR.1
      isClosed_fst := fun hR => hcl hR.2.1
      isClosed_snd := fun hR => hcl hR.2.2 }
  refine ⟨𝓡, rfl, ?_, ?_⟩
  · exact ⟨fun t _ => isPolyhedralSet_polyhedron (h.finite t), fun hR hne => hpoly hR.2.1
      (hne.image _), fun hR hne => hpoly hR.2.2 (hne.image _)⟩
  · refine ⟨fun _ => mem_univ _, fun a b => ⟨dist_eq_of_mem_trans, ?_, ?_⟩⟩
    · rw [fst_image_trans]
      exact h.isFace_overlap a b
    · rw [snd_image_trans]
      exact h.isFace_overlap b a

/-! ### Neighbourhoods -/

/-- **Cone radii**: each point of a polyhedral space with finitely many isometry types has a cone
radius. -/
theorem exists_isConeRadius [Finite T] [∀ t, IsModelSpace κ (X t)]
    (K : ∀ t, ConeCharts κ (X t)) (x : P) : ∃ ρ, C.IsConeRadius K x ρ := by
  obtain ⟨𝓡, -, h𝓡, hC⟩ := h.exists_hasPattern
  exact hC.exists_isConeRadius h𝓡 K x

/-- **Cone radii** at a point that belongs to only finitely many cells. -/
theorem exists_isConeRadius_of_finite (K : ∀ t, ConeCharts κ (X t)) {x : P}
    (hx : {a : Σ t, A t | ∃ p, C.Carries a.2 p x}.Finite) : ∃ ρ, C.IsConeRadius K x ρ := by
  refine (eventually_isConeRadius_of_finite K hx (fun s a _ => ?_)
    (fun s a _ => h.shape_eq s ▸ isPolyhedralSet_polyhedron (h.finite s)) fun s t a b _ hne =>
      ?_).exists
  · refine (finite_setOf_isFace (h.finite s)).subset ?_
    rintro _ ⟨b, rfl⟩
    exact h.isFace_overlap a b.2
  · obtain ⟨H', hH', he⟩ := (h.isFace_overlap a b).exists_eq_polyhedron (h.finite s) hne
    exact he ▸ isPolyhedralSet_polyhedron hH'

/-- **Neighbourhoods are cones over links**: a small ball around a point of a polyhedral space of
curvature `κ` with finitely many isometry types is isometric to the ball with the same radius around
the apex of the cone of curvature `κ` over the link of the point. -/
theorem exists_ballEquiv [EMetricSpace P] (hC : C.IsGlued) [Finite T] [∀ t, IsModelSpace κ (X t)]
    (K : ∀ t, ConeCharts κ (X t)) (x : P) :
    ∃ r > 0, Nonempty (Metric.eball x (ENNReal.ofReal r) ≃ᵢ
      Metric.ball (KCone.apex : KCone κ (Link C K x)) r) := by
  obtain ⟨ρ, hρ⟩ := h.exists_isConeRadius K x
  exact ⟨ρ / 3, by linarith [hρ.pos], ⟨hρ.ballEquiv hC le_rfl⟩⟩

/-- **Neighbourhoods are cones over links** at a point that belongs to only finitely many cells. -/
theorem exists_ballEquiv_of_finite [EMetricSpace P] (hC : C.IsGlued)
    (K : ∀ t, ConeCharts κ (X t)) {x : P}
    (hx : {a : Σ t, A t | ∃ p, C.Carries a.2 p x}.Finite) :
    ∃ r > 0, Nonempty (Metric.eball x (ENNReal.ofReal r) ≃ᵢ
      Metric.ball (KCone.apex : KCone κ (Link C K x)) r) := by
  obtain ⟨ρ, hρ⟩ := h.exists_isConeRadius_of_finite K hx
  exact ⟨ρ / 3, by linarith [hρ.pos], ⟨hρ.ballEquiv hC le_rfl⟩⟩

/-! ### The glued metric -/

/-- The shapes of a polyhedral space have shortest paths. -/
theorem isGeodesicSpace_shape [∀ t, IsModelSpace κ (X t)] (t : T) :
    IsGeodesicSpace (D t) := by
  obtain rfl : D = fun t => polyhedron (H t) := funext h.shape_eq
  obtain ⟨K, -⟩ := IsModelSpace.exists_coneCharts κ (X t)
  exact K.isGeodesicSpace_polyhedron (h.sqrt_mul_dist_lt t)

section Metric

variable [PseudoEMetricSpace P] (hC : C.IsGlued)

include hC

/-- A polyhedral space is a length space, for any number of isometry types. -/
theorem isLengthSpace [∀ t, IsModelSpace κ (X t)] : IsLengthSpace P := by
  have := h.isGeodesicSpace_shape
  exact hC.isLengthSpace

variable [Finite T] [∀ t, IsModelSpace κ (X t)]

/-- The glued semi-metric is a metric if there are finitely many isometry types. -/
theorem eq_of_edist_eq_zero {x y : P} (hxy : edist x y = 0) : x = y := by
  obtain ⟨𝓡, -, -, h𝓡⟩ := h.exists_hasPattern
  exact h𝓡.eq_of_edist_eq_zero hC hxy

/-- **Completeness**: a polyhedral space with finitely many isometry types is complete. -/
theorem completeSpace : CompleteSpace P := by
  obtain ⟨𝓡, -, -, h𝓡⟩ := h.exists_hasPattern
  exact h𝓡.completeSpace hC fun t _ => h.isCompact t

end Metric

end IsPolyhedral

section ShortestPaths

variable {P T : Type u} {X : T → Type u} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {H : ∀ t, Set (X t × X t)} {A : T → Type u} {κ : ℝ} {C : CellAtlas P D A} (h : C.IsPolyhedral κ H)
  [Finite T] [∀ t, IsModelSpace κ (X t)] [PseudoEMetricSpace P] (hC : C.IsGlued)
include h hC

/-- **Shortest strings**: in a polyhedral space with finitely many isometry types the distance of
two points at finite distance is the length of a string. -/
theorem IsPolyhedral.exists_joined_eq {x y : P} (hxy : edist x y ≠ ∞) :
    ∃ N, C.Joined N x y (edist x y).toReal := by
  obtain ⟨𝓡, -, h𝓡, hP⟩ := h.exists_hasPattern
  choose K n _ _ hK using fun t => IsModelSpace.exists_coneCharts κ (X t)
  obtain ⟨m, hm⟩ := (finite_range n).bddAbove
  exact hP.exists_joined_eq hC h𝓡 (fun t _ => h.isCompact t) K
    (fun t p => (hK t p).mono (hm (mem_range_self t))) hxy

/-- **Shortest paths** (M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*,
1999, Theorem I.7.19): in a polyhedral space with finitely many isometry types two points at finite
distance are joined by a shortest path. -/
theorem IsPolyhedral.isStrictlyIntrinsic : IsStrictlyIntrinsic P := by
  have := h.isGeodesicSpace_shape
  exact hC.isStrictlyIntrinsic fun _ _ hxy => h.exists_joined_eq hC hxy

end ShortestPaths

/-- A connected polyhedral space with finitely many isometry types is a geodesic space. -/
theorem IsPolyhedral.isGeodesicSpace {P T : Type u} {X : T → Type u} [∀ t, MetricSpace (X t)]
    {D : ∀ t, Set (X t)} {H : ∀ t, Set (X t × X t)} {A : T → Type u} {κ : ℝ}
    {C : CellAtlas P D A} (h : C.IsPolyhedral κ H) [Finite T]
    [∀ t, IsModelSpace κ (X t)] [MetricSpace P] (hC : C.IsGlued) :
    IsGeodesicSpace P := by
  have := h.isStrictlyIntrinsic hC
  exact isStrictlyIntrinsic_iff_isGeodesicSpace.1 this

end CellAtlas

end TopComb.PolyhedralSpaces
