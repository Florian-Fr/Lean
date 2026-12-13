module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FreeQuotientCovering
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

/-!
# Simplicial actions on joins

A simplicial action on each factor induces an action on their join, acting separately on
the two tagged vertex sets. The inclusions of the factors are equivariant simplicial maps.
On realizations the action permutes barycentric coordinates by the inverse vertex action.
-/

noncomputable section

namespace TopComb.SimplicialJoin

open AbstractSimplicialComplex
open PreAbstractSimplicialComplex.SimplicialMap

variable {V W : Type*} (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W)

/-- The separate vertex actions give a simplicial action on the join. -/
instance isSimplicialAction (G : Type*) [Group G] [MulAction G V] [MulAction G W]
    [K.IsSimplicialAction G] [L.IsSimplicialAction G] :
    (K.join L).IsSimplicialAction G where
  smul_mem g σ hσ := by
    classical
    rw [Finset.map_eq_image]
    change σ.image (Sum.map (g • ·) (g • ·)) ∈ K.join L
    obtain ⟨hne, hK, hL⟩ := AbstractSimplicialComplex.mem_join_iff.mp hσ
    refine AbstractSimplicialComplex.mem_join_iff.mpr ⟨hne.image _, ?_, ?_⟩
    · rw [Finset.toLeft_image_sumMap]
      exact hK.elim (fun h => Or.inl (by simp [h]))
        (fun h => Or.inr (IsSimplicialAction.image_smul_mem g h))
    · rw [Finset.toRight_image_sumMap]
      exact hL.elim (fun h => Or.inl (by simp [h]))
        (fun h => Or.inr (IsSimplicialAction.image_smul_mem g h))

/-- The coefficient at a vertex after acting by `g` is the coefficient at its inverse image. -/
theorem realization_smul_apply {G : Type*} [Group G] [MulAction G V]
    [K.IsSimplicialAction G] (g : G) (x : K.Realization) (v : V) :
    letI := K.realizationMulAction G
    (g • x : K.Realization).1 v = x.1 (g⁻¹ • v) := by
  classical
  let := K.realizationMulAction G
  rw [realizationMulAction_smul_val K g x]
  change Finsupp.mapDomain (MulAction.toPerm g) x.1 v = _
  rw [Finsupp.mapDomain_equiv_apply]
  rfl

/-- A simplicial map equivariant on vertices is equivariant on realizations. -/
theorem realizationMap_smul [DecidableEq W] {G : Type*} [Group G]
    [MulAction G V] [MulAction G W] [K.IsSimplicialAction G] [L.IsSimplicialAction G]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : ∀ (g : G) (v : V), f (g • v) = g • f v) (g : G) (x : K.Realization) :
    letI := K.realizationMulAction G
    letI := L.realizationMulAction G
    f.realizationMap (g • x) = g • f.realizationMap x := by
  classical
  let := K.realizationMulAction G
  let := L.realizationMulAction G
  apply Subtype.ext
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    realizationMulAction_smul_val K, realizationMulAction_smul_val L,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  exact funext (hf g)

/-- Inclusion of the left factor as a simplicial map. -/
def inlMap [DecidableEq V] [DecidableEq W] :
    PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex (K.join L).toPreAbstractSimplicialComplex where
  toFun := Sum.inl
  map_face' _ hσ := by
    simpa only [Finset.map_eq_image, funext Function.Embedding.inl_apply,
      mem_toPreAbstractSimplicialComplex] using
      AbstractSimplicialComplex.map_inl_mem_join (L := L) hσ

/-- Inclusion of the right factor as a simplicial map. -/
def inrMap [DecidableEq V] [DecidableEq W] :
    PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex (K.join L).toPreAbstractSimplicialComplex where
  toFun := Sum.inr
  map_face' _ hσ := by
    simpa only [Finset.map_eq_image, funext Function.Embedding.inr_apply,
      mem_toPreAbstractSimplicialComplex] using
      AbstractSimplicialComplex.map_inr_mem_join (K := K) hσ

@[simp] theorem inlMap_apply [DecidableEq V] [DecidableEq W] (v : V) :
    inlMap K L v = Sum.inl v := rfl

@[simp] theorem inrMap_apply [DecidableEq V] [DecidableEq W] (w : W) :
    inrMap K L w = Sum.inr w := rfl

/-- The left inclusion commutes with the realization actions. -/
theorem inlMap_smul [DecidableEq V] [DecidableEq W] {G : Type*} [Group G]
    [MulAction G V] [MulAction G W] [K.IsSimplicialAction G] [L.IsSimplicialAction G]
    (g : G) (x : K.Realization) :
    letI := K.realizationMulAction G
    letI := (K.join L).realizationMulAction G
    (inlMap K L).realizationMap (g • x) = g • (inlMap K L).realizationMap x :=
  realizationMap_smul K (K.join L) (inlMap K L) (fun _ _ => rfl) g x

/-- The right inclusion commutes with the realization actions. -/
theorem inrMap_smul [DecidableEq V] [DecidableEq W] {G : Type*} [Group G]
    [MulAction G V] [MulAction G W] [K.IsSimplicialAction G] [L.IsSimplicialAction G]
    (g : G) (x : L.Realization) :
    letI := L.realizationMulAction G
    letI := (K.join L).realizationMulAction G
    (inrMap K L).realizationMap (g • x) = g • (inrMap K L).realizationMap x :=
  realizationMap_smul L (K.join L) (inrMap K L) (fun _ _ => rfl) g x

private theorem image_sumEmpty [DecidableEq V] [IsEmpty W] (σ : Finset (V ⊕ W)) :
    σ.image (Equiv.sumEmpty V W) = σ.toLeft := by
  ext v
  simp [Finset.mem_image, Equiv.sumEmpty]

private theorem image_emptySum [DecidableEq W] [IsEmpty V] (σ : Finset (V ⊕ W)) :
    σ.image (Equiv.emptySum V W) = σ.toRight := by
  ext w
  simp [Finset.mem_image, Equiv.emptySum, Equiv.sumEmpty]

/-- Projection to the left factor when the right vertex type is empty. -/
def leftProjection [DecidableEq V] [DecidableEq W] [IsEmpty W] :
    PreAbstractSimplicialComplex.SimplicialMap
      (K.join L).toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex where
  toFun := Equiv.sumEmpty V W
  map_face' σ hσ := by
    rw [image_sumEmpty]
    obtain ⟨hne, hK, _⟩ := AbstractSimplicialComplex.mem_join_iff.mp hσ
    apply hK.resolve_left
    intro h
    obtain ⟨v | w, hv⟩ := hne
    · have hv' := Finset.mem_toLeft.mpr hv
      simp [h] at hv'
    · exact isEmptyElim w

/-- Projection to the right factor when the left vertex type is empty. -/
def rightProjection [DecidableEq V] [DecidableEq W] [IsEmpty V] :
    PreAbstractSimplicialComplex.SimplicialMap
      (K.join L).toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex where
  toFun := Equiv.emptySum V W
  map_face' σ hσ := by
    rw [image_emptySum]
    obtain ⟨hne, _, hL⟩ := AbstractSimplicialComplex.mem_join_iff.mp hσ
    apply hL.resolve_left
    intro h
    obtain ⟨v | w, hw⟩ := hne
    · exact isEmptyElim v
    · have hw' := Finset.mem_toRight.mpr hw
      simp [h] at hw'

@[simp] theorem leftProjection_apply [DecidableEq V] [DecidableEq W] [IsEmpty W]
    (v : V ⊕ W) : leftProjection K L v = Equiv.sumEmpty V W v := rfl

@[simp] theorem rightProjection_apply [DecidableEq V] [DecidableEq W] [IsEmpty V]
    (v : V ⊕ W) : rightProjection K L v = Equiv.emptySum V W v := rfl

/-- Projection away from an empty right factor is equivariant. -/
theorem leftProjection_smul [DecidableEq V] [DecidableEq W] [IsEmpty W]
    {G : Type*} [Group G] [MulAction G V] [MulAction G W]
    [K.IsSimplicialAction G] [L.IsSimplicialAction G] (g : G) (x : (K.join L).Realization) :
    letI := (K.join L).realizationMulAction G
    letI := K.realizationMulAction G
    (leftProjection K L).realizationMap (g • x) =
      g • (leftProjection K L).realizationMap x := by
  apply realizationMap_smul
  intro g v
  cases v with
  | inl _ => rfl
  | inr w => exact isEmptyElim w

/-- Projection away from an empty left factor is equivariant. -/
theorem rightProjection_smul [DecidableEq V] [DecidableEq W] [IsEmpty V]
    {G : Type*} [Group G] [MulAction G V] [MulAction G W]
    [K.IsSimplicialAction G] [L.IsSimplicialAction G] (g : G) (x : (K.join L).Realization) :
    letI := (K.join L).realizationMulAction G
    letI := L.realizationMulAction G
    (rightProjection K L).realizationMap (g • x) =
      g • (rightProjection K L).realizationMap x := by
  apply realizationMap_smul
  intro g v
  cases v with
  | inl v => exact isEmptyElim v
  | inr _ => rfl

@[simp] theorem leftProjection_comp_inlMap [DecidableEq V] [DecidableEq W] [IsEmpty W] :
    (leftProjection K L).comp (inlMap K L) =
      PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex := by
  apply DFunLike.ext
  intro v
  simp only [comp_apply, inlMap_apply, leftProjection_apply, Equiv.sumEmpty_apply_inl, id_apply]

@[simp] theorem inlMap_comp_leftProjection [DecidableEq V] [DecidableEq W] [IsEmpty W] :
    (inlMap K L).comp (leftProjection K L) =
      PreAbstractSimplicialComplex.SimplicialMap.id (K.join L).toPreAbstractSimplicialComplex := by
  apply DFunLike.ext
  intro v
  cases v with
  | inl _ => simp only [comp_apply, leftProjection_apply, Equiv.sumEmpty_apply_inl,
      inlMap_apply, id_apply]
  | inr w => exact isEmptyElim w

@[simp] theorem rightProjection_comp_inrMap [DecidableEq V] [DecidableEq W] [IsEmpty V] :
    (rightProjection K L).comp (inrMap K L) =
      PreAbstractSimplicialComplex.SimplicialMap.id L.toPreAbstractSimplicialComplex := by
  apply DFunLike.ext
  intro w
  simp only [comp_apply, inrMap_apply, rightProjection_apply, Equiv.emptySum_apply_inr, id_apply]

@[simp] theorem inrMap_comp_rightProjection [DecidableEq V] [DecidableEq W] [IsEmpty V] :
    (inrMap K L).comp (rightProjection K L) =
      PreAbstractSimplicialComplex.SimplicialMap.id (K.join L).toPreAbstractSimplicialComplex := by
  apply DFunLike.ext
  intro v
  cases v with
  | inl v => exact isEmptyElim v
  | inr _ => simp only [comp_apply, rightProjection_apply, Equiv.emptySum_apply_inr,
      inrMap_apply, id_apply]

/-- Removing an empty right factor gives the left realization. -/
def emptyRightHomeomorph [DecidableEq V] [DecidableEq W] [IsEmpty W] :
    (K.join L).Realization ≃ₜ K.Realization :=
  (leftProjection K L).realizationHomeomorph (inlMap K L)
    (inlMap_comp_leftProjection K L) (leftProjection_comp_inlMap K L)

/-- Removing an empty left factor gives the right realization. -/
def emptyLeftHomeomorph [DecidableEq V] [DecidableEq W] [IsEmpty V] :
    (K.join L).Realization ≃ₜ L.Realization :=
  (rightProjection K L).realizationHomeomorph (inrMap K L)
    (inrMap_comp_rightProjection K L) (rightProjection_comp_inrMap K L)

end TopComb.SimplicialJoin
