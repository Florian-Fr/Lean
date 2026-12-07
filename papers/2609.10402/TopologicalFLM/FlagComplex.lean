module

public import TopologicalFLM.Rank
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM

namespace Flag
open TauCeti.SetLike PreAbstractSimplicialComplex AbstractSimplicialComplex
attribute [local instance] Classical.decEq
variable {V W : Type*} (G : Data V) (H : Data W)
def Refl := ∀ i, G.R i i

def complex (h : Refl G) : AbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∀ i ∈ s, ∀ j ∈ s, G.R i j}
  isRelLowerSet_faces := fun _ ha => ⟨ha.1,fun _ hb hn => ⟨hn,fun i hi j hj => ha.2 i (hb hi) j (hb hj)⟩⟩
  singleton_mem i := by simpa using h i

variable {G H} {h : Refl G} {l : Refl H}

def map (f : V → W) (hf : ∀ i j, G.R i j → H.R (f i) (f j)) :
    SimplicialMap (complex G h).toPreAbstractSimplicialComplex (complex H l).toPreAbstractSimplicialComplex where
  toFun := f
  map_face' := by
    intro σ hσ
    refine ⟨hσ.1.image _,?_⟩
    intro i hi j hj
    obtain ⟨_,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_,hb,rfl⟩ := Finset.mem_image.mp hj
    exact hf _ _ (hσ.2 _ ha _ hb)

def deck (h : Refl G) : SimplicialMap (complex G h).toPreAbstractSimplicialComplex
    (complex G h).toPreAbstractSimplicialComplex := map G.s (fun i j hij => (G.swap i (G.s j)).mpr (by rw [G.ss]; exact hij))

def action (h : Refl G) := (deck h).realizationMap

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
