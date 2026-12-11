module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# Open vertex stars in the realization of a simplicial complex

Open stars `Stars.star K i` of vertices cover the geometric realization; nonempty intersections of
stars are contractible and pairwise overlaps are preconnected.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/Stars.lean`.
-/

noncomputable section
open Set Topology
namespace TopComb

namespace Stars
open AbstractSimplicialComplex TauCeti.SetLike
variable {V : Type*} [Finite V] (K : AbstractSimplicialComplex V)
attribute [local instance] Classical.decEq

def star (i : V) := {x : K.Realization | 0 < x.val i}
def common (T : Finset V) := {x : K.Realization | ∀ i ∈ T, 0 < x.val i}

omit [Finite V] in
theorem open_star (i : V) : IsOpen (star K i) :=
  isOpen_lt continuous_const ((continuous_apply i).comp K.continuous_realization_coe)

omit [Finite V] in
theorem covered (x : K.Realization) : ∃ i, x ∈ star K i := by
  obtain ⟨i,hi⟩ := K.isRelLowerSet_faces.prop_of_mem (K.support_mem x)
  exact ⟨i, Realization.pos_of_mem_support K x hi⟩

theorem contraction (T : Finset V) (hne : T.Nonempty) (h : (common K T).Nonempty) :
    ContractibleSpace (common K T) := by
  let _ := Fintype.ofFinite V
  let U := common K T
  have sub (x : U) : T ⊆ x.val.val.support :=
    fun i hi => Finsupp.mem_support_iff.mpr (x.property i hi).ne'
  obtain ⟨z,hz⟩ := h
  let F : Face K := ⟨T,K.isRelLowerSet_faces.mem_of_le (K.support_mem z) (sub ⟨z,hz⟩) hne⟩
  let b := K.faceBarycenter F
  have pos (i : V) (hi : i ∈ T) : 0 < b i := by
    simp only [b, faceBarycenter_apply, F, hi, ite_true]
    exact inv_pos.mpr (Nat.cast_pos.mpr hne.card_pos)
  let o : U := ⟨⟨b,mem_realization_iff.mpr ⟨T,F.property,K.faceBarycenter_mem F⟩⟩,pos⟩
  let f (w : unitInterval × U) := (1-w.1.val) • w.2.val.val + w.1.val • b
  have hf (w : unitInterval × U) : f w ∈ (K.standardGeometricComplex).space := by
    let x := w.2.val
    have hb : b ∈ convexHull ℝ ((x.val.support.image (fun v => Finsupp.single v (1 : ℝ))) : Set (V →₀ ℝ)) :=
      convexHull_mono (Finset.coe_subset.mpr (Finset.image_mono _ (sub w.2))) (K.faceBarycenter_mem F)
    have hm := K.mem_convexHull_carrier x
    rw [carrier_val] at hm
    exact mem_realization_iff.mpr ⟨x.val.support,K.support_mem x,
      convex_convexHull _ _ hm hb (sub_nonneg.mpr w.1.property.2)
        w.1.property.1 (sub_add_cancel _ _)⟩
  have hpos (w : unitInterval × U) : (⟨f w,hf w⟩ : K.Realization) ∈ U := by
    intro i hi
    have ha := w.2.property i hi
    have hb := pos i hi
    change 0 < (1-w.1.val) * w.2.val.val i + w.1.val * b i
    rcases eq_or_lt_of_le w.1.property.1 with he | he
    · rw [← he]; simpa using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr w.1.property.2) ha.le) (mul_pos he hb)
  have cont : Continuous (fun w : unitInterval × U => (⟨f w,hf w⟩ : K.Realization)) := by
    apply (K.isClosedEmbedding_realization_coe (Set.toFinite _)).isEmbedding.isInducing.continuous_iff.mpr
    apply continuous_pi
    intro i
    have ht : Continuous (fun w : unitInterval × U => w.1.val) := continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun w : unitInterval × U => w.2.val.val i) :=
      ((continuous_apply i).comp K.continuous_realization_coe).comp (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_const.sub ht).mul hx).add (ht.mul continuous_const)
  apply (contractible_iff_id_nullhomotopic U).mpr
  refine ⟨o, ⟨{ toFun := fun w => ⟨⟨f w,hf w⟩,hpos w⟩
                continuous_toFun := cont.subtype_mk _
                map_zero_left := ?_
                map_one_left := ?_ }⟩⟩
  · intro x; apply Subtype.ext; apply Subtype.ext; simp [f]
  · intro x; apply Subtype.ext; apply Subtype.ext; simp [f,o]

theorem single (i : V) : ContractibleSpace (star K i) := by
  have he : star K i = common K {i} := by ext; simp [star,common]
  rw [he]
  exact contraction K _ (by simp) ⟨K.vertex i,by simp [common,vertex_val]⟩

theorem overlap (i j : V) : IsPreconnected (star K i ∩ star K j) := by
  have he : star K i ∩ star K j = common K {i,j} := by ext; simp [star,common]
  rw [he]
  rcases eq_empty_or_nonempty (common K {i,j}) with e|ne
  · rw [e]; exact isPreconnected_empty
  have := contraction K _ (by simp) ne
  exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

end Stars

end TopComb
