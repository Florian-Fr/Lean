module

public import TopComb.RealChains.Image
public import TopComb.RealChains.Minor

/-!
# Recovering a tuple from its graphs and blocks

The range determines the graph slope. The differential vanishes
on the next graph and is determined by its values on the complement.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains

variable {n : ℕ} {a r : ℕ → ℕ}
variable (e : Axes n a r) (j : Columns n a r) (d : Ambient n a) (z : Param n a r)

/-- The boundary graphs of a tuple in fixed coordinates. -/
def Represents (t : Slopes n a r) :=
  ∀ i : Fin (n+1), (graph (e i) (t i)).toLinearMap.range = boundary d i

variable {t : Slopes n a r}

theorem rebuild (hd : d ∈ locus n a) (ht : Represents e d t) :
    pack e (t,blocks e d) = d := by
  funext i
  apply ContinuousLinearMap.ext
  intro x
  have hx := decompose (e i.succ) (t i.succ) x
  have hs : d i (graph (e i.succ) (t i.succ) (fstCoord (e i.succ) x)) = 0 := by
    apply hd i
    rw [← ht]
    exact ⟨_,rfl⟩
  have hk := congrArg (d i) hx
  rw [map_add,hs,zero_add] at hk
  have hb : d i x ∈ (graph (e i.castSucc) (t i.castSucc)).toLinearMap.range := by
    rw [ht,boundary_eq]
    exact ⟨x,rfl⟩
  obtain ⟨u,hu⟩ := hb
  change graph _ _ u = d i x at hu
  rw [pack_apply]
  simp only [blocks,ContinuousLinearMap.comp_apply,hk,← hu,fst_graph]

theorem unique {w : Slopes n a r} (ht : Represents e d t) (hw : Represents e d w) :
    t = w := by
  funext i
  apply ContinuousLinearMap.ext
  intro u
  have h : graph (e i) (t i) u ∈ (graph (e i) (w i)).toLinearMap.range := by
    rw [hw,← ht]
    exact ⟨u,rfl⟩
  have he := (graph_iff _ _).mp h
  rwa [snd_graph,fst_graph] at he

theorem block_surjective (hd : d ∈ locus n a) (ht : Represents e d t) :
    Full (blocks e d) := by
  intro i u
  have h : graph (e i.castSucc) (t i.castSucc) u ∈ (d i).toLinearMap.range := by
    rw [← boundary_eq,← ht]
    exact ⟨u,rfl⟩
  obtain ⟨x,hx⟩ := h
  change d i x = graph _ _ _ at hx
  refine ⟨residue (e i.succ) (t i.succ) x,?_⟩
  have he := DFunLike.congr_fun (congrFun (rebuild e d hd ht) i) x
  rw [pack_apply,hx] at he
  exact (Function.LeftInverse.injective (fst_graph (e i.castSucc) (t i.castSucc))) he

end TopComb.RealChains
