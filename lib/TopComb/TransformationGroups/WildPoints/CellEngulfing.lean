module

public import DifferentialGeometry.Topology.Engulfing.CellEngulfing
public import DifferentialGeometry.Topology.Engulfing.ConnellCover
public import DifferentialGeometry.Topology.Engulfing.NewmanTheorem

/-!
# Engulfing a chart by an open cell and a neighbourhood of infinity

Let `V` be a contractible `n`-manifold, `n ≥ 5`, let `u` be an open `n`-cell in `V` and `U` an open
subset, for instance a neighbourhood of infinity. One step of the engulfing argument of Newman and
Connell: if the pairs `(V - C', U - C')` are 2-connected for sufficiently large closed sets
`C' ⊆ U`, then a compact subset of `u`, a closed subset of `U` and a compact subset of a chart are
covered by an open cell and the image of `U` under a homeomorphism of `V`
(`TopComb.exists_cell_union_engulfing`). The skeleton of dimension `n - 3` of a triangulation of the
chart is engulfed by the cell, the dual 2-dimensional complex by `U`.

`DifferentialGeometry.Topology.Engulfing.NewmanConnectivity M U p` says that the pair `(M, U)` is
`p`-connected.
-/

@[expose] public section

open Set Metric Topology Geometry
open scoped ContinuousMap

namespace TopComb

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Engulfing
open DifferentialGeometry.Topology.SimplicialComplex

/-- Null-homotopy of maps from a space is invariant under homeomorphisms of the target. -/
theorem nullhomotopic_of_homeomorph {S X Y : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (f : C(S, X)) (h : ((e : C(X, Y)).comp f).Nullhomotopic) :
    f.Nullhomotopic := by
  have h₁ := h.comp_right (e.symm : C(Y, X))
  rwa [show (e.symm : C(Y, X)).comp ((e : C(X, Y)).comp f) = f from
    ContinuousMap.ext fun x => e.symm_apply_apply (f x)] at h₁

section

variable {V : Type*} [MetricSpace V] {n p : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) V]
  [ContractibleSpace V]

/-- **Balls in open cells of a contractible manifold**: a compact subset `B` of an open cell of the
contractible `n`-manifold `V` lies in a compact subset `C` of the cell such that the pair
`(V - C, cell - C)` is `p`-connected, for `p + 3 ≤ n`. -/
theorem exists_core_of_contractibleSpace (hpn : p + 3 ≤ n) {j : EuclideanSpace ℝ (Fin n) → V}
    (hj : IsOpenEmbedding j) {B : Set V} (hB : IsCompact B) (hBU : B ⊆ range j) :
    ∃ C : Set V, IsCompact C ∧ B ⊆ C ∧ C ⊆ range j ∧
      NewmanConnectivity (Cᶜ : Set V) (Subtype.val ⁻¹' range j) p := by
  let oldCharts : ChartedSpace (EuclideanSpace ℝ (Fin n)) V := inferInstance
  let allCharts : ChartedSpace (EuclideanSpace ℝ (Fin n)) V :=
    { atlas := univ
      chartAt := oldCharts.chartAt
      mem_chart_source := oldCharts.mem_chart_source
      chart_mem_atlas := fun _ => mem_univ _ }
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) V := allCharts
  have hpre : IsCompact (j ⁻¹' B) := hj.isEmbedding.isInducing.isCompact_preimage' hB hBU
  obtain ⟨R, hR, hnorm⟩ := hpre.isBounded.exists_pos_norm_le
  let e : Disk n → V := fun x => j ((2 * R) • x.1)
  have he : isChartDisk e := by
    refine ⟨(hj.toOpenPartialHomeomorph j).symm, 0, 2 * R, mem_univ _, by positivity, ?_, ?_⟩
    · change closedBall 0 (2 * R) ⊆ (hj.toOpenPartialHomeomorph j).source
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
      exact subset_univ _
    · intro x
      change j ((2 * R) • x.1) = (hj.toOpenPartialHomeomorph j) (0 + (2 * R) • x.1)
      rw [zero_add, IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  have heU : range e ⊆ range j := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  let C := e '' halfDisk n
  have hBC : B ⊆ C := by
    intro y hy
    obtain ⟨x, rfl⟩ := hBU hy
    have hh : ‖(2 * R)⁻¹ • x‖ ≤ (1 / 2 : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
      linarith [hnorm x hy]
    refine ⟨⟨(2 * R)⁻¹ • x, mem_closedBall_zero_iff.2 (hh.trans (by norm_num))⟩, hh, ?_⟩
    change j ((2 * R) • (2 * R)⁻¹ • x) = j x
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have hne : (Subtype.val ⁻¹' range j : Set (Cᶜ : Set V)).Nonempty := by
    let v : Disk n := ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩
    have hv : e v ∉ C := by
      rintro ⟨w, hw, hwv⟩
      obtain rfl : w = v := he.injective hwv
      have h : ‖(EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 2 :=
        hw
      norm_num at h
    exact ⟨⟨e v, hv⟩, heU (mem_range_self v)⟩
  have : ContractibleSpace (range j) := hj.isEmbedding.toHomeomorph.symm.contractibleSpace
  have : ContractibleSpace (univ : Set V) := (Homeomorph.Set.univ V).contractibleSpace
  refine ⟨C, he.isCompact_image_halfDisk, hBC, (image_subset_range e _).trans heU,
    .of_nullhomotopic hne (fun k hk f => ?_) fun k hk f => ?_⟩
  · let a : (Cᶜ : Set V) ≃ₜ (univ \ C : Set V) := Homeomorph.setCongr (compl_eq_univ_sdiff C)
    exact nullhomotopic_of_homeomorph a f
      (he.nullhomotopic_sdiff_halfDisk_of_contractible (by omega) (subset_univ _) _)
  · let a : (Subtype.val ⁻¹' range j : Set (Cᶜ : Set V)) ≃ₜ (range j \ C : Set V) :=
      { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact nullhomotopic_of_homeomorph a f
      (he.nullhomotopic_sdiff_halfDisk_of_contractible (by omega) heU _)

/-- **Engulfing by cells in contractible manifolds**: let `B` be a compact subset of an open cell of
the contractible `n`-manifold `V`, and `K` a finite complex of dimension `p ≤ n - 3` in a chart `j`.
Then `B` and `j(K)` lie in a common open cell. -/
theorem exists_cell_engulfing_of_contractibleSpace (hpn : p + 3 ≤ n)
    {u j : EuclideanSpace ℝ (Fin n) → V} (hu : IsOpenEmbedding u) (hj : IsOpenEmbedding j)
    {B : Set V} (hB : IsCompact B) (hBU : B ⊆ range u)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))) (hK : K.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ p + 1) :
    ∃ v : EuclideanSpace ℝ (Fin n) → V,
      IsOpenEmbedding v ∧ B ⊆ range v ∧ j '' K.space ⊆ range v := by
  obtain ⟨C, hC, hBC, hCU, hconn⟩ := exists_core_of_contractibleSpace hpn hu hB hBU
  obtain ⟨H, hfix, hcover, -⟩ := exists_protected_chart_polyhedron_engulfing
    hC.isClosed hu.isOpen_range hCU hpn hconn (relative_newman_at _ _ _ _) K hK hdim hj
  refine ⟨H ∘ u, H.isOpenEmbedding.comp hu, fun x hx => ?_, by rwa [range_comp]⟩
  obtain ⟨y, hy⟩ := hBU hx
  exact ⟨y, by rw [Function.comp_apply, hy, hfix x (hBC hx)]⟩

/-- **One step of the engulfing argument.** Let `V` be a contractible `n`-manifold, `n ≥ 5`, let `B`
be a compact subset of an open cell `u`, let `C` be a closed subset of the open set `U`, and let `R`
be a compact subset of `ℝⁿ` and `j` a chart. Suppose that each compact subset `Q` of `U` lies,
together with `C`, in a closed subset `C'` of `U` such that the pair `(V - C', U - C')` is
2-connected. Then `B`, `C` and `j(R)` are covered by an open cell and the image of `U` under a
homeomorphism of `V`. -/
theorem exists_cell_union_engulfing (hn : 5 ≤ n) {u j : EuclideanSpace ℝ (Fin n) → V}
    (hu : IsOpenEmbedding u) (hj : IsOpenEmbedding j) {B C U : Set V} (hB : IsCompact B)
    (hBu : B ⊆ range u) (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hconn : ∀ Q : Set V, IsCompact Q → Q ⊆ U → ∃ C' : Set V, IsClosed C' ∧ C ∪ Q ⊆ C' ∧ C' ⊆ U ∧
      NewmanConnectivity (C'ᶜ : Set V) (Subtype.val ⁻¹' U) 2)
    {R : Set (EuclideanSpace ℝ (Fin n))} (hR : IsCompact R) :
    ∃ (v : EuclideanSpace ℝ (Fin n) → V) (H : V ≃ₜ V), IsOpenEmbedding v ∧
      B ∪ C ∪ j '' R ⊆ range v ∪ H '' U := by
  classical
  -- a triangulation of a simplex around `R`
  obtain ⟨b, hb⟩ := PiecewiseLinear.Polyhedral.Geometry.exists_bounded_subset_interior_simplex
    hR.isBounded
  let K := Barycentric.Subdivision.barycentricComplex b b.ind
  have hK : K.faces.Finite := Barycentric.Subdivision.barycentricComplex_finite_faces b b.ind
  have hKs : K.space = convexHull ℝ (range b) :=
    Barycentric.Subdivision.barycentricComplex_space_eq b b.ind
  have hRK : R ⊆ interior K.space := hKs ▸ hb
  have hKc : IsCompact K.space :=
    PiecewiseLinear.Approximation.isCompact_space_of_finite_faces K hK
  have hCK : IsCompact (C ∩ j '' K.space) := (hKc.image hj.continuous).inter_left hC
  obtain ⟨D, hD, hDs, -, hint, hPB, hPC, hPBu, hPCU⟩ := exists_connell_chart_preparation hj K hK hR
    hRK hB hCK hu.isOpen_range hU hBu (inter_subset_left.trans hCU)
  have hDs' : (Barycentric.Subdivision.barycentricSubdivision D).space = K.space :=
    (Barycentric.Subdivision.barycentricSubdivision_space D).trans hDs
  have hDdim : ∀ s ∈ D.faces, s.card ≤ n + 1 := fun s hs => by
    simpa only [Fintype.card_coe, finrank_euclideanSpace_fin] using
      (D.indep hs).card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  -- the skeleton is engulfed by the cell
  obtain ⟨u₁, hu₁, hBu₁, hlow⟩ := exists_cell_engulfing_of_contractibleSpace
    (by omega : n - 3 + 3 ≤ n) hu hj hPB hPBu (Weights.skeleton D (n - 3))
    (hD.subset fun _ hs => hs.1) fun _ hs => hs.2
  -- the dual complex is engulfed by the image of `U`
  obtain ⟨C', hC', hCC', hC'U, hcon⟩ := hconn _ hPC hPCU
  obtain ⟨H, hfix, hhigh, -⟩ := exists_protected_chart_polyhedron_engulfing hC' hU hC'U
    (by omega : 2 + 3 ≤ n) hcon (relative_newman_at _ _ _ _)
    (Stellar.vertexRestriction (Barycentric.Subdivision.barycentricSubdivision D)
      (Weights.lowCentroids D (n - 3))ᶜ)
    ((Barycentric.Subdivision.barycentricSubdivision_finite_faces D hD).subset fun _ hs => hs.1)
    (fun s hs => (Weights.vertexRestriction_dual_face_card_le D (n - 3) hDdim s hs).trans
      (by omega)) hj
  have hC'H : C' ⊆ H '' U := fun x hx => ⟨x, hC'U hx, hfix x hx⟩
  -- the cell is stretched away from the dual complex
  have hCp : chartProtectedCore (Barycentric.Subdivision.barycentricSubdivision D) j C ⊆
      H '' U := by
    refine chartProtectedCore_subset _ j (subset_union_left.trans (hCC'.trans hC'H)) fun s hs => ?_
    obtain ⟨x, hxs, hxC⟩ := hs.2
    have hxK : x ∈ K.space := hDs' ▸
      (Barycentric.Subdivision.barycentricSubdivision D).convexHull_subset_space hs.1 hxs
    exact (image_mono (convexHull_subset_faceNeighborhood _ _
      ⟨hs.1, x, hxs, show j x ∈ C ∩ j '' K.space from ⟨hxC, mem_image_of_mem j hxK⟩⟩)).trans
        (subset_union_right.trans (subset_union_right.trans (hCC'.trans hC'H)))
  obtain ⟨G, -, -, -, hcover⟩ := exists_connell_cover_three_cores hj
    (Barycentric.Subdivision.barycentricSubdivision D)
    (Barycentric.Subdivision.barycentricSubdivision_finite_faces D hD)
    (hDs' ▸ hKs ▸ convex_convexHull ℝ _) (Weights.lowCentroids D (n - 3)) (B₁ := B) (B₂ := C) hR
    (hDs' ▸ hRK.trans interior_subset) hu₁.isOpen_range (H.isOpenMap _ hU)
    (by simpa only [hDs', hDs] using hint) hBu₁ hCp
    (by simpa only [Weights.vertexRestriction_lowCentroids_space] using hlow) hhigh
  exact ⟨G ∘ u₁, H, G.isOpenEmbedding.comp hu₁, by rwa [range_comp]⟩

end

end TopComb
