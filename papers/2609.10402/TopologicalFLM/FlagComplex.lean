module

public import TopologicalFLM.Rank
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TopComb.Index.FlagComplex

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Flag
open TopComb.FlagComplex
open TauCeti.SetLike PreAbstractSimplicialComplex AbstractSimplicialComplex
attribute [local instance] Classical.decEq
variable {V W : Type*} (G : Data V) (H : Data W)

variable {G H} {h : Refl G} {l : Refl H}

theorem map_bound [Fintype W] [Nontrivial W] (h : Refl G) (l : Refl H)
    (f : V → W) (hf : ∀ i j, G.R i j → H.R (f i) (f j)) (he : ∀ i, f (G.s i) = H.s (f i))
    {k : ℕ} (hk : 0 < k) (hr : RankLE H k) :
    index (action h) ≤ ↑(4*(k : ℝ)*Real.log (Fintype.card W)^2 : ℝ) := by
  let m := map (h := h) (l := l) f hf
  let L := complex H l
  have hcomm : m.comp (deck h) = (deck l).comp m := by
    ext i
    change (m.comp (deck h)) i = ((deck l).comp m) i
    rw [SimplicialMap.comp_apply,SimplicialMap.comp_apply]; exact he i
  let p : C((complex G h).Realization,W → ℝ) :=
    ⟨fun x => (m.realizationMap x).val,L.continuous_realization_coe.comp m.realizationMap.continuous⟩
  refine flag_bound H hk hr _ p ?_ ?_ ?_
  · intro x
    refine ⟨Realization.nonneg _ _,?_⟩
    change (∑ j, (m.realizationMap x).val j) = 1
    rw [← Finsupp.sum_fintype _ (fun _ r => r) (fun _ => rfl)]
    exact Realization.sum_eq_one _ _
  · intro x
    have h' := congrArg (fun q => q.realizationMap x) hcomm
    rw [SimplicialMap.realizationMap_comp,SimplicialMap.realizationMap_comp] at h'
    change m.realizationMap (action h x) = (deck l).realizationMap (m.realizationMap x) at h'
    funext i
    change (m.realizationMap (action h x)).val i = (m.realizationMap x).val (H.s i)
    rw [h',SimplicialMap.realizationMap_val]
    have hx := Finsupp.mapDomain_apply_of_injective H.s.injective (m.realizationMap x).val (H.s i)
    rw [H.ss] at hx
    exact hx
  · intro x i j hi hj
    exact (L.support_mem (m.realizationMap x)).2 _ (Finsupp.mem_support_iff.mpr hi) _ (Finsupp.mem_support_iff.mpr hj)

/-- Theorem 30 (37) for the abstract flag complex with its weak realization. -/
theorem complex_bound [Fintype V] [Nontrivial V] (h : Refl G) :
    index (action h) ≤ ↑(4*(rank G : ℝ)*Real.log (Fintype.card V)^2 : ℝ) :=
  map_bound h h id (fun _ _ hi => hi) (fun _ => rfl) (rank_spec G).1 (rank_spec G).2

end Flag

end TopologicalFLM
