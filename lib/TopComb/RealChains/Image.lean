module

public import TopComb.RealChains.Model
public import TopComb.RealChains.Splitting

/-!
# Feasible ranks and the image of a chart

Surjective rectangular blocks give exactly the boundary graphs.
Vanishing of each differential on the next graph imposes all the
chain equations at once.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains

variable {n : ℕ} {a r : ℕ → ℕ}
variable (e : Axes n a r) (j : Columns n a r) (d : Ambient n a) (z : Param n a r)

/-- Surjectivity of the blocks. -/
def Full (l : Blocks n a r) := ∀ i, Function.Surjective (l i)

theorem full_exists (h : Feasible n a r) :
    ∃ l : Blocks n a r, ∃ j : Columns n a r, ∀ i, (l i).comp (j i) = 1 := by
  have he (i : Fin n) : r (i.val+1) ≤ a (i.val+1) - r (i.val+2) :=
    Nat.le_sub_of_add_le (h.2.2 (i.val+1) i.isLt)
  choose l j hj using fun i => onto (he i)
  exact ⟨l,j,hj⟩

theorem axes_exists (h : Feasible n a r) : Nonempty (Axes n a r) := by
  refine ⟨fun i => ContinuousLinearEquiv.ofFinrankEq ?_⟩
  have := h.2.2 i.val (Nat.le_of_lt_succ i.isLt)
  simp only [Vec,I,W,finrank_prod,finrank_pi,Fintype.card_fin]
  omega

theorem range_pack (h : Feasible n a r) (hz : Full z.2) (i : Fin (n+1)) :
    boundary (pack e z) i = (graph (e i) (z.1 i)).toLinearMap.range := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [boundary_last]
    apply Submodule.eq_of_le_of_finrank_le bot_le
    rw [graph_dim,finrank_bot]
    simp [I,Vec,h.2.1]
  rw [boundary_eq]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨z.2 k (residue (e k.succ) (z.1 k.succ) x),rfl⟩
  rintro _ ⟨u,rfl⟩
  obtain ⟨w,rfl⟩ := hz k u
  refine ⟨side (e k.succ) w,?_⟩
  change pack e z k _ = graph _ _ _
  rw [pack_apply,side_id]

theorem pack_mem (h : Feasible n a r) (hz : Full z.2) :
    pack e z ∈ stratum n a r := by
  refine ⟨?_,h.1,?_⟩
  · intro i x hx
    erw [range_pack e z h hz] at hx
    obtain ⟨u,rfl⟩ := hx
    change pack e z i (graph _ _ _) = 0
    rw [pack_apply,cancel,map_zero,map_zero]
  intro i
  erw [range_pack e z h hz,graph_dim]
  simp [I,Vec]

end TopComb.RealChains
