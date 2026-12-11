module

public import TopComb.Cohomology.Flags.Staircase
public import TopComb.Cohomology.Flags.Blocks
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TopComb.Cohomology.Flags.OrthogonalCuts
public import TopComb.Cohomology.Grassmann.Defs
public import TopComb.Cohomology.Projective.LineProjection

public section

/-!
# Flags as ordered orthogonal lines

Ordered orthogonal lines and nested subspaces give the same topology on
the full flag manifold. The last line is determined by the first `n-1`.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/OrthogonalFlags.lean`.
-/

noncomputable section
namespace TopComb.Geometry.LineConfigurations
open TauCeti Module ContinuousMap Projectivization
open scoped InnerProductSpace

abbrev OrthogonalLines (N m : ℕ) := Config N m (fun i j : Fin m => i<j)

instance (N m : ℕ) : CompactSpace (OrthogonalLines N m) := by
  let f (i : Fin m) (p : Fin m → ComplexLines N) := (p i).submodule.starProjection
  have hf (i : Fin m) : Continuous (f i) := (continuous_line_starProjection N).comp (continuous_apply i)
  have hc : IsClosed {p : Fin m → ComplexLines N | ∀ i j : Fin m, i<j → (p j).submodule ≤ (p i).submoduleᗮ} := by
    have eq : {p : Fin m → ComplexLines N | ∀ i j : Fin m, i<j → (p j).submodule ≤ (p i).submoduleᗮ} =
        ⋂ (i : Fin m) (j : Fin m) (_ : i<j), {p | (f j p).comp (f i p) = 0} := by
      ext p
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
      exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ =>
        (Submodule.starProjection_comp_starProjection_eq_zero_iff).symm
    rw [eq]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq ((hf j).clm_comp (hf i)) continuous_const
  exact isCompact_iff_compactSpace.mp hc.isCompact

variable {N m : ℕ}
private def partialSpan (p : OrthogonalLines N m) (k : ℕ) : Submodule ℂ (ComplexEuclidean N) :=
  ⨆ (i : Fin m) (_ : i.val<k), (p.val i).submodule

private theorem prefix_zero (p : OrthogonalLines N m) : partialSpan p 0 = ⊥ := by simp [partialSpan]
private theorem prefix_mono (p : OrthogonalLines N m) {k l : ℕ} (h : k ≤ l) : partialSpan p k ≤ partialSpan p l :=
  iSup_le fun i => iSup_le fun hi => le_iSup_of_le i (le_iSup_of_le (hi.trans_le h) le_rfl)

private theorem prefix_succ (p : OrthogonalLines N m) (i : Fin m) :
    partialSpan p (i.val+1) = partialSpan p i.val ⊔ (p.val i).submodule := by
  apply le_antisymm
  · refine iSup_le fun j => iSup_le fun hj => ?_
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · exact (le_iSup_of_le j (le_iSup_of_le h le_rfl) : _ ≤ partialSpan p i.val).trans le_sup_left
    · exact (Fin.ext h) ▸ le_sup_right
  · exact sup_le (prefix_mono p (Nat.le_succ _)) (le_iSup_of_le i (le_iSup_of_le (Nat.lt_succ_self _) le_rfl))

private theorem prefix_ortho (p : OrthogonalLines N m) (i : Fin m) :
    partialSpan p i.val ≤ (p.val i).submoduleᗮ :=
  iSup_le fun j => iSup_le fun h => (Submodule.IsOrtho.symm (p.property j i h)).le

private theorem rank_add {U W : Submodule ℂ (ComplexEuclidean N)} (h : U ≤ Wᗮ) :
    finrank ℂ ↥(U ⊔ W) = finrank ℂ U + finrank ℂ W := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq U W
  rwa [(Submodule.IsOrtho.disjoint h).eq_bot,finrank_bot,add_zero] at e

private theorem prefix_rank (p : OrthogonalLines N m) (k : ℕ) (hk : k ≤ m) : finrank ℂ (partialSpan p k) = k := by
  induction k with
  | zero => simp [prefix_zero]
  | succ k ih =>
    let i : Fin m := ⟨k,by omega⟩
    rw [prefix_succ p i, rank_add (prefix_ortho p i), finrank_submodule, ih (by omega)]

private theorem starProjection_sup {U W : Submodule ℂ (ComplexEuclidean N)} (h : U ≤ Wᗮ) :
    (U ⊔ W).starProjection = U.starProjection + W.starProjection := by
  ext v : 1
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact Submodule.add_mem _ ((show U ≤ U ⊔ W from le_sup_left) (U.starProjection_apply_mem v))
      ((show W ≤ U ⊔ W from le_sup_right) (W.starProjection_apply_mem v))
  · rw [←Submodule.inf_orthogonal]
    constructor
    · change v-(U.starProjection v + W.starProjection v) ∈ Uᗮ
      rw [←sub_sub]
      exact Uᗮ.sub_mem (U.sub_starProjection_mem_orthogonal v) ((Submodule.IsOrtho.symm h).le (W.starProjection_apply_mem v))
    · change v-(U.starProjection v + W.starProjection v) ∈ Wᗮ
      rw [add_comm,←sub_sub]
      exact Wᗮ.sub_mem (W.sub_starProjection_mem_orthogonal v) (h (U.starProjection_apply_mem v))

private theorem continuous_prefix (k : ℕ) (hk : k ≤ m) :
    Continuous fun p : OrthogonalLines N m => (partialSpan p k).starProjection := by
  induction k with
  | zero =>
    have hc : Continuous (fun _ : OrthogonalLines N m => (⊥ : Submodule ℂ (ComplexEuclidean N)).starProjection) := continuous_const
    exact hc.congr fun p => congrArg (fun V : Submodule ℂ (ComplexEuclidean N) => V.starProjection) (prefix_zero p).symm
  | succ k ih =>
    let i : Fin m := ⟨k,by omega⟩
    have he (p : OrthogonalLines N m) : (partialSpan p (k+1)).starProjection =
        (partialSpan p k).starProjection + (p.val i).submodule.starProjection :=
      (congrArg (fun V : Submodule ℂ (ComplexEuclidean N) => V.starProjection) (prefix_succ p i)).trans
        (starProjection_sup (prefix_ortho p i))
    exact ((ih (by omega)).add ((continuous_line_starProjection N).comp
      (line (N := N) (R := fun a b : Fin m => a<b) i).continuous)).congr fun p => (he p).symm

private def prefixPlane (p : OrthogonalLines N m) (k : ℕ) (hk : k ≤ m) : CGr k N :=
  ⟨(partialSpan p k).map (EuclideanSpace.equiv _ ℂ).toLinearMap,
    ((EuclideanSpace.equiv _ ℂ).toLinearEquiv.finrank_map_eq _).trans (prefix_rank p k hk)⟩

private theorem euclidean_prefixPlane (p : OrthogonalLines N m) (k : ℕ) (hk : k ≤ m) :
    (prefixPlane p k hk).toEuclidean = partialSpan p k := by
  ext v
  rw [finiteGrassmannian.mem_toEuclidean]
  exact Submodule.mem_map_equiv (e := (EuclideanSpace.equiv _ ℂ).toLinearEquiv) _

private theorem continuous_prefixPlane (k : ℕ) (hk : k ≤ m) :
    Continuous fun p : OrthogonalLines N m => prefixPlane p k hk := by
  have h := (finiteGrassmannian.continuous_starProjection_toEuclidean (𝕜 := ℂ) (r := k) (N := N)).isClosedEmbedding
    (fun V W eq => finiteGrassmannian.toEuclidean_injective (by
      simpa only [Submodule.range_starProjection] using congrArg (fun P : ComplexEuclidean N →L[ℂ] ComplexEuclidean N => P.range) eq))
  apply h.isEmbedding.isInducing.continuous_iff.2
  simpa only [Function.comp_def,euclidean_prefixPlane] using continuous_prefix (N := N) k hk

/-- Forget the order and decomposition of the lines and retain their span. -/
def spanPlane (N m : ℕ) : C(OrthogonalLines N m, CGr m N) :=
  ⟨fun p => prefixPlane p m le_rfl, continuous_prefixPlane m le_rfl⟩

theorem toEuclidean_spanPlane (p : OrthogonalLines N m) :
    (spanPlane N m p).toEuclidean = ⨆ i, (p.val i).submodule := by
  change (prefixPlane p m le_rfl).toEuclidean = _
  simp [euclidean_prefixPlane,partialSpan]

/-- Take the successive spans of an ordered tuple of orthogonal lines. -/
def spans (m : ℕ) : C(OrthogonalLines (m+1) m, Flags (m+1)) :=
  ⟨fun p => ⟨fun i => prefixPlane p i.val (by omega), fun i j hij => Submodule.map_mono (prefix_mono p hij)⟩,
   (continuous_pi fun i => continuous_prefixPlane i.val (by omega)).subtype_mk _⟩

private def plane (F : Flags (m+1)) (i : Fin (m+1)) := (F.val i).toEuclidean
private theorem plane_mono (F : Flags (m+1)) {i j : Fin (m+1)} (h : i ≤ j) : plane F i ≤ plane F j :=
  fun _ hv => finiteGrassmannian.mem_toEuclidean.mpr (F.property i j h (finiteGrassmannian.mem_toEuclidean.mp hv))
private def layer (F : Flags (m+1)) (i : Fin m) := (plane F i.castSucc)ᗮ ⊓ plane F i.succ

private theorem plane_add_layer (F : Flags (m+1)) (i : Fin m) :
    plane F i.castSucc ⊔ layer F i = plane F i.succ :=
  Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (plane_mono F (Fin.castSucc_le_succ i))

private theorem layer_rank (F : Flags (m+1)) (i : Fin m) : finrank ℂ (layer F i) = 1 := by
  have h := rank_add (U := plane F i.castSucc) (W := layer F i) (Submodule.IsOrtho.symm (show layer F i ≤ _ from inf_le_left)).le
  rw [plane_add_layer] at h
  have hr (j : Fin (m+1)) : finrank ℂ (plane F j) = j.val := finiteGrassmannian.finrank_toEuclidean (F.val j)
  rw [hr,hr] at h
  exact (Nat.add_left_cancel (show i.val+1 = i.val+finrank ℂ (layer F i) from h)).symm

private def splitLines (F : Flags (m+1)) : OrthogonalLines (m+1) m :=
  ⟨fun i => Projectivization.mk'' _ (layer_rank F i), fun i j h => by
    simp only [Projectivization.submodule_mk'']
    exact (show layer F j ≤ (plane F j.castSucc)ᗮ from inf_le_left).trans <|
      Submodule.orthogonal_le ((show layer F i ≤ plane F i.succ from inf_le_right).trans
        (plane_mono F (show i.succ ≤ j.castSucc from h)))⟩

private theorem split_prefix (F : Flags (m+1)) (i : Fin (m+1)) :
    partialSpan (splitLines F) i.val = plane F i := by
  induction i using Fin.induction with
  | zero =>
    rw [Fin.val_zero,prefix_zero]
    exact (Submodule.finrank_eq_zero.mp (finiteGrassmannian.finrank_toEuclidean (F.val 0))).symm
  | succ i ih =>
    rw [Fin.val_succ,prefix_succ]
    change partialSpan (splitLines F) i.castSucc.val ⊔ (Projectivization.mk'' _ (layer_rank F i)).submodule = _
    rw [ih, Projectivization.submodule_mk'', plane_add_layer]

private theorem split_spans (p : OrthogonalLines (m+1) m) : splitLines (spans m p) = p := by
  apply Subtype.ext
  funext i
  apply Projectivization.submodule_injective
  change (Projectivization.mk'' _ (layer_rank (spans m p) i)).submodule = (p.val i).submodule
  rw [Projectivization.submodule_mk'']
  symm
  apply Submodule.eq_of_le_of_finrank_eq _ ((finrank_submodule _).trans (layer_rank ..).symm)
  change (p.val i).submodule ≤ (prefixPlane p i.val (by omega)).toEuclideanᗮ ⊓
    (prefixPlane p (i.val+1) (by omega)).toEuclidean
  rw [euclidean_prefixPlane, euclidean_prefixPlane, prefix_succ]
  exact le_inf (Submodule.IsOrtho.symm (prefix_ortho p i)).le le_sup_right

/-- Full flags as ordered orthogonal lines, with the last line implicit. -/
def orthogonalLinesFlags (m : ℕ) : OrthogonalLines (m+1) m ≃ₜ Flags (m+1) := by
  let e : OrthogonalLines (m+1) m ≃ Flags (m+1) := {
    toFun := spans m
    invFun := splitLines
    left_inv := split_spans
    right_inv := fun F => by
      apply Subtype.ext
      funext i
      apply finiteGrassmannian.toEuclidean_injective
      exact (euclidean_prefixPlane (splitLines F) i.val (by omega)).trans (split_prefix F i) }
  exact Continuous.homeoOfEquivCompactToT2 (f := e) (spans m).continuous

end TopComb.Geometry.LineConfigurations
