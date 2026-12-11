module

public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TopComb.Homotopy.GrassmannStability
public import TopComb.Cohomology.Flags.RankTwo
public import TopComb.Cohomology.Grassmann.Defs
public import TopComb.Cohomology.Grassmann.Duality

public section

/-!
# Orthogonal blocks of flags

Insert a flag and an independently varying complex line in orthogonal blocks.
The old planes and the new hyperplane have independent projections on this family.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/FlagBlocks.lean`.
-/

noncomputable section
namespace TopComb.Geometry

open TauCeti TauCeti.finiteGrassmannian ContinuousMap
open scoped InnerProductSpace

abbrev flagPlane {n : ℕ} (i : Fin n) : C(Flags n, CGr i.val n) :=
  ⟨fun F => F.val i, (continuous_apply i).comp continuous_subtype_val⟩

private def wholePlane (n : ℕ) : CGr n n :=
  ⟨⊤, by simp⟩

private def cappedFlag {n : ℕ} (F : Flags n) : (i : Fin (n+1)) → CGr i.val n :=
  Fin.lastCases (wholePlane n) F.val

private theorem cappedFlag_mono {n : ℕ} (F : Flags n) (i j : Fin (n+1)) (h : i ≤ j) :
    (cappedFlag F i).val ≤ (cappedFlag F j).val := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [cappedFlag, Fin.lastCases_last, Fin.lastCases_castSucc]
  · exact le_rfl
  · exact False.elim ((Fin.castSucc_lt_last _).not_ge h)
  · exact le_top
  · exact F.property _ _ (Fin.castSucc_le_castSucc_iff.mp h)

private theorem continuous_cappedFlag {n : ℕ} (i : Fin (n+1)) : Continuous (fun F : Flags n => cappedFlag F i) := by
  induction i using Fin.lastCases <;> simp only [cappedFlag, Fin.lastCases_last, Fin.lastCases_castSucc]
  · exact continuous_const
  · exact (flagPlane _).continuous

private theorem plane_le_iff {r s n : ℕ} (V : CGr r n) (W : CGr s n) :
    V.val ≤ W.val ↔ V.toEuclidean ≤ W.toEuclidean :=
  ⟨fun h _ hx => mem_toEuclidean.mpr (h (mem_toEuclidean.mp hx)),
    fun h x hx => mem_toEuclidean.mp (h (mem_toEuclidean.mpr (show WithLp.ofLp (WithLp.toLp 2 x) ∈ V.val from hx)))⟩

variable {n : ℕ}
variable (L : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n+2)))
variable (J : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n+2)))

/-- The hyperplane perpendicular to the moving line in the two-dimensional block. -/
def flagBlockHyperplane : C(CGr 1 2, CGr (n+1) (n+2)) :=
  (grassmannDuality ℂ (k := 1) (l := n+1) (by omega : 1+(n+1)=n+2)).toHomotopyEquiv.toFun.comp
    (grassmannIsometricMap J 1)

/-- The moving hyperplane induces an isomorphism on degree-two cohomology in every positive old rank. -/
theorem flagBlockHyperplane_connected (hn : 0 < n) : (flagBlockHyperplane J).IsNConnected 3 := by
  let e := grassmannDuality ℂ (k := 1) (l := n+1) (by omega : 1+(n+1)=n+2)
  have hJ := complex_grassmannian_inclusion_connected J (by decide : 1 < 2) (by omega)
  exact (e.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected 3).comp (hJ.mono (by decide))

private def blockPlanes (F : Flags n) (v : CGr 1 2) : (i : Fin (n+2)) → CGr i.val (n+2) :=
  Fin.lastCases (flagBlockHyperplane J v) (fun i => grassmannIsometricMap L i.val (cappedFlag F i))

private theorem blockPlanes_mono (hL : L.toLinearMap.range ≤ J.toLinearMap.rangeᗮ)
    (F : Flags n) (v : CGr 1 2) (i j : Fin (n+2)) (h : i ≤ j) :
    (blockPlanes L J F v i).val ≤ (blockPlanes L J F v j).val := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [blockPlanes, Fin.lastCases_last, Fin.lastCases_castSucc]
  · exact le_rfl
  · exact False.elim ((Fin.castSucc_lt_last _).not_ge h)
  · apply (plane_le_iff _ _).2
    change (grassmannIsometricMap L _ _).toEuclidean ≤
      (orthogonalPlane (by omega : 1+(n+1)=n+2) (grassmannIsometricMap J 1 v)).toEuclidean
    rw [toEuclidean_orthogonalPlane, grassmannIsometricMap_toEuclidean, grassmannIsometricMap_toEuclidean]
    exact LinearMap.map_le_range.trans (hL.trans (Submodule.orthogonal_le LinearMap.map_le_range))
  · apply (plane_le_iff _ _).2
    rw [grassmannIsometricMap_toEuclidean, grassmannIsometricMap_toEuclidean]
    exact Submodule.map_mono ((plane_le_iff _ _).1 (cappedFlag_mono F _ _ (Fin.castSucc_le_castSucc_iff.mp h)))

/-- Combine an `n`-dimensional flag and a line in an orthogonal two-plane into a full flag. -/
def flagBlockMap (hL : L.toLinearMap.range ≤ J.toLinearMap.rangeᗮ) : C(Flags n × CGr 1 2, Flags (n+2)) :=
  ⟨fun p => ⟨blockPlanes L J p.1 p.2, blockPlanes_mono L J hL p.1 p.2⟩,
   (continuous_pi fun i => by
     induction i using Fin.lastCases <;> simp only [blockPlanes, Fin.lastCases_last, Fin.lastCases_castSucc]
     · exact (flagBlockHyperplane J).continuous.comp continuous_snd
     · exact (grassmannIsometricMap L _).continuous.comp ((continuous_cappedFlag _).comp continuous_fst)).subtype_mk _⟩

/-- The two coordinate blocks can be chosen orthogonally in every rank. -/
theorem exists_flag_blocks (n : ℕ) :
    ∃ (L : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n+2)))
      (J : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n+2))),
      L.toLinearMap.range ≤ J.toLinearMap.rangeᗮ := by
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n+2))) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simp)
  let P := L.toLinearMap.rangeᗮ
  have h := L.toLinearMap.range.finrank_add_finrank_orthogonal
  rw [LinearMap.finrank_range_of_inj L.injective] at h
  simp only [finrank_euclideanSpace_fin] at h
  have hP : Module.finrank ℂ P = 2 := by dsimp [P]; omega
  let J := ((stdOrthonormalBasis ℂ P).reindex (finCongr hP)).repr.symm.toLinearIsometry
  refine ⟨L, P.subtypeₗᵢ.comp J, L.toLinearMap.range.le_orthogonal_orthogonal.trans (Submodule.orthogonal_le ?_)⟩
  rintro _ ⟨x, rfl⟩
  exact (J x).property

theorem flagBlock_old_plane (hL : L.toLinearMap.range ≤ J.toLinearMap.rangeᗮ) (i : Fin n) :
    (flagPlane i.castSucc.castSucc).comp (flagBlockMap L J hL) =
      (grassmannIsometricMap L i.val).comp ((flagPlane i).comp ContinuousMap.fst) := by
  ext p : 1
  simp only [ContinuousMap.comp_apply]
  change blockPlanes L J _ _ i.castSucc.castSucc = _
  simp [blockPlanes, cappedFlag]

theorem flagBlock_last_plane (hL : L.toLinearMap.range ≤ J.toLinearMap.rangeᗮ) :
    (flagPlane (Fin.last (n+1))).comp (flagBlockMap L J hL) = (flagBlockHyperplane J).comp ContinuousMap.snd := by
  ext p : 1
  change blockPlanes L J _ _ (Fin.last (n+1)) = _
  simp [blockPlanes]

end TopComb.Geometry
