module

public import TopComb.PLMfd.Geometric

@[expose] public section

/-!
# Global barycentric coordinates and half-stars (for `PushOffStmt 1`)

For a finite geometric simplicial complex `K`, every point `x ∈ |K|` has unique barycentric
coordinates `TopComb.MW.HalfStar.lam K x : E → ℝ` (zero off the vertices), read off from the inverse of
the barycentric map `TopComb.baryMap` (`TopComb.injOn_baryMap`, `TopComb.image_baryMap`). In every face
`σ` containing `x` they are the barycentric coordinates of `x` in `σ`
(`TopComb.MW.HalfStar.simplexCoord_eq_lam`), and they vanish off `σ`.

**Half-stars.** The points `lineMap w ℓ α` with `ℓ` in the link of the vertex `w` and
`α ≤ 1/2` have coordinate `1 - α ≥ 1/2` at `w` (`TopComb.MW.HalfStar.lam_lineMap`). A point with
coordinate `≥ 1/2` at two distinct vertices is their midpoint (`TopComb.MW.HalfStar.eq_midpoint`). So
the half-stars of two distinct vertices meet at most in the midpoint of the edge joining them.
-/

noncomputable section

open Set Finset Geometry TauCeti PreAbstractSimplicialComplex TopComb.RegNbhd

namespace TopComb.MW

namespace HalfStar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : SimplicialComplex ℝ E)
  [Fintype K.vertices] [DecidableEq K.vertices]

/-- The barycentric coordinate vector of a point of `|K|`. -/
def gc (x : E) : K.vertices → ℝ :=
  Function.invFunOn (baryMap K) (realizedCoords (vertexComplex K)) x

/-- The barycentric coordinates of `x ∈ |K|`, as a function on `E` (zero off the vertices). -/
def lam (x y : E) : ℝ := extWeights (gc K x) y

variable {K}

theorem gc_spec {x : E} (hx : x ∈ K.space) :
    gc K x ∈ realizedCoords (vertexComplex K) ∧ baryMap K (gc K x) = x := by
  rw [← image_baryMap] at hx
  exact ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩

/-- The support of the coordinates of a point of a face lies in the face. -/
theorem suppFace_gc_subset {σ : Finset E} (hσ : σ ∈ K.faces) {x : E}
    (hx : x ∈ convexHull ℝ (σ : Set E)) : suppFace (gc K x) ⊆ σ := by
  classical
  have hxK : x ∈ K.space := K.convexHull_subset_space hσ hx
  obtain ⟨hz, hzx⟩ := gc_spec hxK
  generalize gc K x = z at hz hzx ⊢
  subst hzx
  intro y hy
  by_contra hyσ
  have hx' : baryMap K z ∈ convexHull ℝ ((suppFace z ∩ σ : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull (suppFace_mem hz) hσ ⟨baryMap_mem_convexHull hz, hx⟩
  have h0 := simplexCoord_eq_zero_of_mem_affineSpan (K.indep (suppFace_mem hz))
    Finset.inter_subset_left (convexHull_subset_affineSpan _ hx') (i := ⟨y, hy⟩)
    (fun h => hyσ (Finset.mem_inter.1 h).2)
  rw [simplexCoord_baryMap_of_subset hz (suppFace_mem hz) le_rfl] at h0
  change extWeights z y = 0 at h0
  obtain ⟨v, hv, hvy⟩ := Finset.mem_map.1 hy
  rw [← hvy, Function.Embedding.subtype_apply, extWeights_coe] at h0
  exact (Finset.mem_filter.1 hv).2 h0

/-- **In a face, the global coordinates are the barycentric coordinates of the face.** -/
theorem simplexCoord_eq_lam {σ : Finset E} (hσ : σ ∈ K.faces) {x : E}
    (hx : x ∈ convexHull ℝ (σ : Set E)) (j : σ) :
    simplexCoord (K.indep hσ) j x = lam K x j := by
  obtain ⟨hz, hzx⟩ := gc_spec (K.convexHull_subset_space hσ hx)
  have := simplexCoord_baryMap_of_subset hz hσ (suppFace_gc_subset hσ hx) j
  rwa [hzx] at this

/-- The global coordinates of a point of a face vanish off the face. -/
theorem lam_eq_zero_of_notMem {σ : Finset E} (hσ : σ ∈ K.faces) {x : E}
    (hx : x ∈ convexHull ℝ (σ : Set E)) {y : E} (hy : y ∉ σ) : lam K x y = 0 := by
  unfold lam extWeights
  split_ifs with hyK
  · by_contra hne
    exact hy (suppFace_gc_subset hσ hx (Finset.mem_map.2 ⟨⟨y, hyK⟩, by simpa using hne, rfl⟩))
  · rfl

theorem lam_nonneg {x : E} (hx : x ∈ K.space) (y : E) : 0 ≤ lam K x y := by
  unfold lam extWeights
  split_ifs with hyK
  · exact (mem_realizedCoords_iff.1 (gc_spec hx).1).1 _
  · exact le_rfl

/-- **A point with coordinate `≥ 1/2` at two distinct vertices is their midpoint.** -/
theorem eq_midpoint {x v w : E} (hx : x ∈ K.space) (hvw : v ≠ w) (hv : 1 / 2 ≤ lam K x v)
    (hw : 1 / 2 ≤ lam K x w) : x = (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w := by
  obtain ⟨hz, hzx⟩ := gc_spec hx
  set z := gc K x
  have hvK : v ∈ K.vertices := by
    by_contra h; simp only [lam, extWeights, h, ↓reduceDIte] at hv; linarith
  have hwK : w ∈ K.vertices := by
    by_contra h; simp only [lam, extWeights, h, ↓reduceDIte] at hw; linarith
  set v' : K.vertices := ⟨v, hvK⟩
  set w' : K.vertices := ⟨w, hwK⟩
  have hv' : 1 / 2 ≤ z v' := by simpa [lam, extWeights, hvK] using hv
  have hw' : 1 / 2 ≤ z w' := by simpa [lam, extWeights, hwK] using hw
  have hne : w' ≠ v' := fun h => hvw (congrArg Subtype.val h).symm
  obtain ⟨hnn, hsum, -⟩ := mem_realizedCoords_iff.1 hz
  have hw'mem : w' ∈ (Finset.univ : Finset K.vertices).erase v' := Finset.mem_erase.2 ⟨hne, mem_univ _⟩
  have hsplit : ∀ g : K.vertices → E, ∑ u, g u =
      g v' + (g w' + ∑ u ∈ ((Finset.univ : Finset K.vertices).erase v').erase w', g u) := by
    intro g
    rw [← Finset.add_sum_erase _ _ (mem_univ v'), ← Finset.add_sum_erase _ _ hw'mem]
  have hsplitR : ∑ u, z u =
      z v' + (z w' + ∑ u ∈ ((Finset.univ : Finset K.vertices).erase v').erase w', z u) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ v'), ← Finset.add_sum_erase _ _ hw'mem]
  have hrest0 : 0 ≤ ∑ u ∈ ((Finset.univ : Finset K.vertices).erase v').erase w', z u :=
    Finset.sum_nonneg fun u _ => hnn u
  have hrest : ∑ u ∈ ((Finset.univ : Finset K.vertices).erase v').erase w', z u = 0 := by
    linarith
  have hzv : z v' = 1 / 2 := by linarith
  have hzw : z w' = 1 / 2 := by linarith
  have heach := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hnn u).1 hrest
  rw [← hzx, baryMap_apply, hsplit, Finset.sum_eq_zero fun u hu => by rw [heach u hu, zero_smul],
    add_zero, hzv, hzw]

/-- **The coordinate at `w` along a segment from `w` into its link.** -/
theorem lam_lineMap [DecidableEq E] {w ℓ : E} {τ : Finset E} (hτ : insert w τ ∈ K.faces) (hwτ : w ∉ τ)
    (hℓ : ℓ ∈ convexHull ℝ (τ : Set E)) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    lam K (AffineMap.lineMap w ℓ α) w = 1 - α := by
  have hx : AffineMap.lineMap w ℓ α ∈ convexHull ℝ ((insert w τ : Finset E) : Set E) := by
    rw [AffineMap.lineMap_apply_module]
    refine convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
      (convexHull_mono (by simp [Set.subset_insert]) hℓ) (by linarith [hα.2]) hα.1 (by ring)
  have h := simplexCoord_eq_lam hτ hx ⟨w, Finset.mem_insert_self w τ⟩
  rw [← h, simplexCoord_lineMap, simplexCoord_self,
    simplexCoord_eq_zero_of_mem_affineSpan (K.indep hτ) (Finset.subset_insert w τ)
      (convexHull_subset_affineSpan _ hℓ) hwτ]
  ring

end HalfStar

end TopComb.MW
