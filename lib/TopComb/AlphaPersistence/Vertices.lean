module

public import TopComb.HomologyInference.OffsetFiltrations
public import TopComb.AlphaPersistence.Reflection
public import TopComb.PersistentCech.Bound

/-!
# The Alpha inclusion in positive degree

At nonnegative scales each site is a vertex. Relabeling the nerve
equivalence on the sites allows the simplicial inclusion to be used
directly on reduced homology.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex TopComb.Persistence TopComb.SetChain
open TopComb.HomologyInference TopComb.PersistentCech
open scoped ContinuousMap Classical

namespace TopComb.AlphaPersistence

variable {α : Type}

/-- Relabel the vertices by the ambient type when every singleton occurs. -/
def put (K : AbstractSimplicialComplex α) :
    SimplicialMap K.toPreAbstractSimplicialComplex
      (onVertices K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex where
  toFun x := ⟨x, K.singleton_mem x⟩
  map_face' σ h := by
    rw [mem_onVertices, Finset.image_image]
    change σ.image id ∈ K.toPreAbstractSimplicialComplex
    rwa [Finset.image_id]

/-- Forget the proof of membership in the vertex set. -/
def drop (K : AbstractSimplicialComplex α) :
    SimplicialMap (onVertices K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex where
  toFun := Subtype.val
  map_face' _ h := mem_onVertices.mp h

/-- The homeomorphism given by the relabeling. -/
def sitesEquiv (K : AbstractSimplicialComplex α) :
    K.Realization ≃ₜ (onVertices K.toPreAbstractSimplicialComplex).Realization where
  toFun := (put K).realizationMap
  invFun := (drop K).realizationMap
  continuous_toFun := (put K).realizationMap.continuous
  continuous_invFun := (drop K).realizationMap.continuous
  left_inv x := by
    have h : (drop K).comp (put K) = SimplicialMap.id _ :=
      DFunLike.coe_injective (by rw [SimplicialMap.coe_comp, SimplicialMap.coe_id]; rfl)
    exact DFunLike.congr_fun (show (drop K).realizationMap.comp (put K).realizationMap =
      ContinuousMap.id _ by rw [← SimplicialMap.realizationMap_comp, h,
        SimplicialMap.realizationMap_id]) x
  right_inv x := by
    have h : (put K).comp (drop K) = SimplicialMap.id _ :=
      DFunLike.coe_injective (by rw [SimplicialMap.coe_comp, SimplicialMap.coe_id]; rfl)
    exact DFunLike.congr_fun (show (put K).realizationMap.comp (drop K).realizationMap =
      ContinuousMap.id _ by rw [← SimplicialMap.realizationMap_comp, h,
        SimplicialMap.realizationMap_id]) x

variable {K L : PreAbstractSimplicialComplex α}

theorem on_sites (hk : ∀ x, {x} ∈ K) (hl : ∀ x, {x} ∈ L)
    (h : K ≤ L) (h' : ∀ σ ∈ K, σ.image id ∈ L)
    (he : ∃ e : (onVertices K).Realization ≃ₕ (onVertices L).Realization,
      e.toFun = (onVerticesMap id h').realizationMap) :
    let A : AbstractSimplicialComplex α := ⟨K, hk⟩
    let B : AbstractSimplicialComplex α := ⟨L, hl⟩
    ∃ e : A.Realization ≃ₕ B.Realization,
      e.toFun = (SimplicialMap.inclusion (K := A.toPreAbstractSimplicialComplex)
        (K' := B.toPreAbstractSimplicialComplex) h).realizationMap := by
  intro A B
  obtain ⟨e, he⟩ := he
  refine ⟨((sitesEquiv A).toHomotopyEquiv.trans e).trans
    (sitesEquiv B).symm.toHomotopyEquiv, ?_⟩
  change (drop B).realizationMap.comp (e.toFun.comp (put A).realizationMap) = _
  rw [he, ← SimplicialMap.realizationMap_comp, ← SimplicialMap.realizationMap_comp]
  congr 1
  apply DFunLike.coe_injective
  simp only [SimplicialMap.coe_comp, SimplicialMap.coe_inclusion]
  rfl

variable {d : ℕ} (k : Type) [Field k] (S : Finset (EuclideanSpace ℝ (Fin d)))
  [LinearOrder S] {t : ℝ}

/-- Alpha complex on the sites. -/
abbrev alpha (t : ℝ) := alphaFiltration (Subtype.val : S → EuclideanSpace ℝ (Fin d)) t

omit [LinearOrder S] in
theorem alpha_le (t : ℝ) : alpha S t ≤ cech S t := by
  rw [cech, ambientCechComplex_univ_eq_nerve]
  exact alphaFiltration_le_nerve _ _

/-- The inclusion of the Alpha complex in the ambient Čech complex reflects
boundaries of positive-dimensional cycles. -/
theorem alpha_injective (ht : 0 ≤ t) (m : ℕ) :
    Function.Injective (inclusion k (alpha_le S t) (m + 1)) := by
  have hk (x : S) : {x} ∈ alpha S t := by
    refine mem_alphaFiltration.mpr ⟨Finset.singleton_nonempty _, x.val, ?_⟩
    intro i hi
    simp [Finset.mem_singleton.mp hi, ht, dist_nonneg]
  have hn := exists_homotopyEquiv_alphaFiltration_inclusion
    (Subtype.val : S → EuclideanSpace ℝ (Fin d)) t
  have ha := alphaFiltration_le_nerve (Subtype.val : S → EuclideanSpace ℝ (Fin d)) t
  have hs := on_sites hk (fun x => ha (hk x)) ha _ hn
  let A : AbstractSimplicialComplex S := ⟨alpha S t, hk⟩
  let B : AbstractSimplicialComplex S := ⟨_, fun x => ha (hk x)⟩
  have hnew : Function.Injective (inclusion k ha (m+1)) := by
    apply reflects k (K := A) (L := B) ha m
    let Q : DecidableEq S → Prop := fun dec =>
      letI := dec
      ∃ e : A.Realization ≃ₕ B.Realization, e.toFun =
        (SimplicialMap.inclusion (K := A.toPreAbstractSimplicialComplex)
          (K' := B.toPreAbstractSimplicialComplex) ha).realizationMap
    have hq : Q (fun a b => Classical.propDecidable (a = b)) := hs
    have hq' (dec : DecidableEq S) : Q dec :=
      (congrArg Q (Subsingleton.elim _ dec)).mp hq
    exact hq' (LinearOrder.toDecidableEq (α := S))
  suffices aux : ∀ h : alpha S t ≤ cech S t, Function.Injective (inclusion k h (m+1)) from
    aux _
  unfold cech
  rw [ambientCechComplex_univ_eq_nerve]
  exact fun _ => hnew

end TopComb.AlphaPersistence
