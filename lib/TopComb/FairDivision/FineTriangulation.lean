module

public import TopComb.FairDivision.Pseudomanifold
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Analysis.Convex.OpenSimplex
public import TauCeti.Analysis.Convex.Intrinsic

@[expose] public section

/-!
# Fine triangulations of the simplex

The standard simplex has finite geometric triangulations all of whose faces have diameter at most
any given `ε > 0` (`TopComb.FairDivision.exists_fine_triangulation`). They are obtained from the
single-simplex triangulation (`simplexComplex`) by repeated subdivision from the centroids, as in
the barycentric subdivision (Tau Ceti's `Geometry.SimplicialComplex.exists_subdivision`). Every
simplex of the subdivision of a face `s` lies in `s` and has the centroid of `s` as a vertex; the
centroid of a simplex with `k ≤ n + 1` vertices is within `(k - 1) / k ≤ n / (n + 1)` times its
vertex distance of each point of the simplex, so each subdivision shrinks the largest vertex
distance by the factor `n / (n + 1)` (`exists_subdivision_mesh_le`).
-/

noncomputable section

-- The fair-division library uses Mathlib's set-valued standard simplex.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

open Set Finset Geometry.SimplicialComplex
open scoped BigOperators

namespace TopComb.FairDivision

variable {n : ℕ}

/-- The triangulation of the standard simplex by a single simplex: its faces are the nonempty sets
of unit vectors. -/
def simplexComplex (n : ℕ) : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ) where
  faces := {s | s.Nonempty ∧ s ⊆ Finset.univ.image (Geometry.SimplexTriangulation.simplexVertex n)}
  indep := fun {s} hs =>
    (Geometry.SimplexTriangulation.affineIndependent_simplexVertex n).range.mono fun v hv => by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (hs.2 hv)
      exact ⟨c, rfl⟩
  isRelLowerSet_faces := fun {s} hs => ⟨hs.1, fun _ hts ht => ⟨ht, hts.trans hs.2⟩⟩
  inter_subset_convexHull := fun {s t} hs ht => by
    classical
    have hind : AffineIndependent ℝ ((↑) : (s ∪ t : Finset _) → Fin (n + 1) → ℝ) :=
      (Geometry.SimplexTriangulation.affineIndependent_simplexVertex n).range.mono fun v hv => by
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ((Finset.union_subset hs.2 ht.2) hv)
        exact ⟨c, rfl⟩
    exact (hind.convexHull_inter (s := s ∪ t)
      Finset.subset_union_left Finset.subset_union_right).symm.subset

theorem finite_simplexComplex (n : ℕ) : (simplexComplex n).faces.Finite :=
  (Finset.univ.image (Geometry.SimplexTriangulation.simplexVertex n)).powerset.finite_toSet.subset
    fun _ hs => Finset.mem_powerset.mpr hs.2

theorem space_simplexComplex (n : ℕ) :
    (simplexComplex n).space = stdSimplex ℝ (Fin (n + 1)) := by
  classical
  rw [← geometry_stdSimplex_eq, ← Geometry.SimplexTriangulation.convexHull_finset_simplexVertex]
  ext x
  rw [mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    exact convexHull_mono (Finset.coe_subset.mpr hs.2) hx
  · intro hx
    exact ⟨_, ⟨⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩, subset_rfl⟩, hx⟩

theorem dist_le_one_of_mem_stdSimplex {p q : Fin (n + 1) → ℝ}
    (hp : p ∈ stdSimplex ℝ (Fin (n + 1))) (hq : q ∈ stdSimplex ℝ (Fin (n + 1))) :
    dist p q ≤ 1 := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => ?_)
  rw [Real.norm_eq_abs, Pi.sub_apply]
  have h1 := hp.1 j
  have h2 := coord_le_one hp j
  have h3 := hq.1 j
  have h4 := coord_le_one hq j
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem simplexComplex_mesh_le (n : ℕ) :
    ∀ s ∈ (simplexComplex n).faces, ∀ u ∈ s, ∀ v ∈ s, dist u v ≤ 1 := by
  intro s hs u hu v hv
  have hsp := space_simplexComplex n
  exact dist_le_one_of_mem_stdSimplex (hsp ▸ (simplexComplex n).subset_space hs hu)
    (hsp ▸ (simplexComplex n).subset_space hs hv)

/-- Every point of a simplex with `k` vertices at mutual distance at most `δ` is within
`(k - 1) / k * δ` of its centroid. -/
theorem dist_centroid_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset E}
    (hs : s.Nonempty) {δ : ℝ} (hδ : ∀ u ∈ s, ∀ v ∈ s, dist u v ≤ δ) {w : E}
    (hw : w ∈ convexHull ℝ (s : Set E)) :
    dist w (s.centroid ℝ id) ≤ ((s.card : ℝ) - 1) / s.card * δ := by
  classical
  have hk : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hc : s.centroid ℝ id = ∑ y ∈ s, (s.card : ℝ)⁻¹ • y := by
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ s hs)]
    rfl
  refine convexHull_min (fun x hx => ?_) (convex_closedBall _ _) hw
  rw [Finset.mem_coe] at hx
  rw [Metric.mem_closedBall, hc, dist_eq_norm]
  have key : x - ∑ y ∈ s, (s.card : ℝ)⁻¹ • y = ∑ y ∈ s, (s.card : ℝ)⁻¹ • (x - y) := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_const]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  have hcard1 : ((s.erase x).card : ℝ) = (s.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hx, Nat.cast_sub hs.card_pos, Nat.cast_one]
  calc ‖x - ∑ y ∈ s, (s.card : ℝ)⁻¹ • y‖ = ‖∑ y ∈ s, (s.card : ℝ)⁻¹ • (x - y)‖ := by rw [key]
    _ ≤ ∑ y ∈ s, ‖(s.card : ℝ)⁻¹ • (x - y)‖ := norm_sum_le _ _
    _ = ∑ y ∈ s, (s.card : ℝ)⁻¹ * dist x y := by
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk), dist_eq_norm]
    _ = ∑ y ∈ s.erase x, (s.card : ℝ)⁻¹ * dist x y :=
      (Finset.sum_erase _ (by simp)).symm
    _ ≤ ∑ y ∈ s.erase x, (s.card : ℝ)⁻¹ * δ :=
      Finset.sum_le_sum (fun y hy => mul_le_mul_of_nonneg_left
        (hδ x hx y (Finset.mem_of_mem_erase hy)) (inv_nonneg.mpr hk.le))
    _ = ((s.card : ℝ) - 1) / s.card * δ := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard1]
      field_simp


/-- **One subdivision step.** A finite triangulation of the simplex whose faces have vertex
distances at most `δ` has a finite subdivision, by coning from the centroids, whose faces have
vertex distances at most `n / (n + 1) * δ`. -/
theorem exists_subdivision_mesh_le {K : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hfin : K.faces.Finite) (hspace : K.space = stdSimplex ℝ (Fin (n + 1))) {δ : ℝ}
    (hδ : ∀ s ∈ K.faces, ∀ u ∈ s, ∀ v ∈ s, dist u v ≤ δ) :
    ∃ L : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ), L.faces.Finite ∧
      L.space = stdSimplex ℝ (Fin (n + 1)) ∧
      ∀ t ∈ L.faces, ∀ u ∈ t, ∀ v ∈ t, dist u v ≤ n / (n + 1) * δ := by
  classical
  have : Finite K.faces := hfin.to_subtype
  have hK : LocallyFinite fun s : K.faces => convexHull ℝ (s : Set (Fin (n + 1) → ℝ)) :=
    locallyFinite_of_finite _
  -- the hypotheses of Tau Ceti's subdivision theorem, as in its barycentric subdivision
  have hc : ∀ s : K.faces, s.1.centroid ℝ id ∈
      intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin (n + 1) → ℝ))) := by
    intro s
    have : Nonempty s.1 := (K.nonempty_of_mem_faces s.2).coe_sort
    rw [← Finset.centroid_univ, ← Finset.setOfPred_mem, ← Subtype.range_coe_subtype]
    exact (K.indep s.2).centroid_mem_intrinsicInterior_convexHull
  have hfr : ∀ s : K.faces, intrinsicFrontier ℝ (convexHull ℝ (s : Set (Fin (n + 1) → ℝ))) ⊆
      ⋃ (t : K.faces) (_ : t ≠ s ∧ convexHull ℝ (t : Set (Fin (n + 1) → ℝ)) ⊆
        convexHull ℝ (s : Set (Fin (n + 1) → ℝ))), convexHull ℝ (t : Set (Fin (n + 1) → ℝ)) := by
    intro s x hx
    obtain ⟨t, ht, h⟩ := mem_iUnion₂.1 (intrinsicFrontier_convexHull_subset_iUnion s.2 hx)
    obtain ⟨⟨hne, hsub⟩, hxt⟩ := mem_iUnion.1 h
    exact mem_iUnion₂.2 ⟨⟨t, ht⟩, ⟨fun h => hne (congrArg Subtype.val h), hsub⟩, hxt⟩
  have hri : Pairwise fun s t : K.faces =>
      Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin (n + 1) → ℝ))))
        (intrinsicInterior ℝ (convexHull ℝ (t : Set (Fin (n + 1) → ℝ)))) := fun s t hst =>
    Set.disjoint_left.2 fun _ hxs hxt =>
      hst (Subtype.ext (eq_of_mem_intrinsicInterior s.2 t.2 hxs hxt))
  obtain ⟨L, hLs, hLP, hLf, -⟩ :=
    exists_subdivision (fun s : K.faces => convexHull ℝ (s : Set (Fin (n + 1) → ℝ)))
      (fun s => s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) (fun _ => convex_convexHull ℝ _)
      (fun s => s.1.centroid ℝ id) hc hK hri hfr
  refine ⟨L, ?_, ?_, ?_⟩
  · refine (Set.finite_iUnion fun s : K.faces => (hLP s).2).subset (fun t ht => ?_)
    obtain ⟨s, -, hts⟩ := hLf t ht
    exact mem_iUnion.2 ⟨s, mem_restrict_faces.mpr ⟨ht, hts⟩⟩
  · rw [hLs, ← hspace]
    ext x
    rw [mem_space_iff, mem_iUnion]
    exact ⟨fun ⟨s, hx⟩ => ⟨s.1, s.2, hx⟩, fun ⟨s, hs, hx⟩ => ⟨⟨s, hs⟩, hx⟩⟩
  · have hq : ∀ s ∈ K.faces, ((s.card : ℝ) - 1) / s.card * δ ≤ n / (n + 1) * δ := by
      intro s hs
      have hδ0 : 0 ≤ δ := by
        obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces hs
        simpa using hδ s hs x hx x hx
      have hk : (0 : ℝ) < s.card := by exact_mod_cast (K.nonempty_of_mem_faces hs).card_pos
      have hkn : (s.card : ℝ) ≤ n + 1 := by exact_mod_cast card_face_le hspace hs
      refine mul_le_mul_of_nonneg_right ?_ hδ0
      rw [div_le_div_iff₀ hk (by positivity)]
      nlinarith
    have main : ∀ k : ℕ, ∀ t ∈ L.faces, t.card = k → ∀ u ∈ t, ∀ v ∈ t,
        dist u v ≤ n / (n + 1) * δ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro t ht hk u hu v hv
        obtain ⟨s, hcs, hts⟩ := hLf t ht
        have hball : ∀ w ∈ t, dist w (s.1.centroid ℝ id) ≤ n / (n + 1) * δ := fun w hw =>
          (dist_centroid_le (K.nonempty_of_mem_faces s.2) (hδ s.1 s.2) (hts hw)).trans
            (hq s.1 s.2)
        by_cases huc : u = s.1.centroid ℝ id
        · rw [huc, dist_comm]
          exact hball v hv
        by_cases hvc : v = s.1.centroid ℝ id
        · rw [hvc]
          exact hball u hu
        have hu' : u ∈ t.erase (s.1.centroid ℝ id) := Finset.mem_erase.mpr ⟨huc, hu⟩
        have hv' : v ∈ t.erase (s.1.centroid ℝ id) := Finset.mem_erase.mpr ⟨hvc, hv⟩
        have ht' : t.erase (s.1.centroid ℝ id) ∈ L.faces :=
          L.down_closed ht (Finset.erase_subset _ _) ⟨u, hu'⟩
        exact ih _ (hk ▸ Finset.card_erase_lt_of_mem hcs) _ ht' rfl u hu' v hv'
    exact fun t ht => main t.card t ht rfl

/-- **Fine triangulations.** For every `ε > 0` the standard simplex has a finite geometric
triangulation all of whose faces have vertex distances (equivalently, diameters) at most `ε`. -/
theorem exists_fine_triangulation (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ), T.faces.Finite ∧
      T.space = stdSimplex ℝ (Fin (n + 1)) ∧ ∀ s ∈ T.faces, ∀ u ∈ s, ∀ v ∈ s, dist u v ≤ ε := by
  set q : ℝ := n / (n + 1) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hqdef, div_lt_one (by positivity)]; linarith
  have step : ∀ N : ℕ, ∃ T : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ), T.faces.Finite ∧
      T.space = stdSimplex ℝ (Fin (n + 1)) ∧ ∀ s ∈ T.faces, ∀ u ∈ s, ∀ v ∈ s, dist u v ≤ q ^ N := by
    intro N
    induction N with
    | zero =>
      exact ⟨simplexComplex n, finite_simplexComplex n, space_simplexComplex n,
        by simpa using simplexComplex_mesh_le n⟩
    | succ N ih =>
      obtain ⟨T, hfin, hspace, hmesh⟩ := ih
      obtain ⟨L, hLfin, hLspace, hLmesh⟩ := exists_subdivision_mesh_le hfin hspace hmesh
      exact ⟨L, hLfin, hLspace, fun t ht u hu v hv => (hLmesh t ht u hu v hv).trans
        (by rw [pow_succ, mul_comm])⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hq1
  obtain ⟨T, hfin, hspace, hmesh⟩ := step N
  exact ⟨T, hfin, hspace, fun s hs u hu v hv => (hmesh s hs u hu v hv).trans hN.le⟩

end TopComb.FairDivision
