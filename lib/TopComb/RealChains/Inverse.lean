module

public import TopComb.RealChains.Coordinates

/-!
# The two inverse laws on the rank stratum

The columns selected by an invertible minor span a subspace of the
boundary of the same dimension. This recovers the whole graph.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains

variable {n : ℕ} {a r : ℕ → ℕ}
variable (e : Axes n a r) (j : Columns n a r) (d : Ambient n a) (z : Param n a r)

theorem selected (hd : d ∈ regular e j) (i : Fin n) (u : I r i.val) :
    graph (e i.castSucc) (slopes e j d i.castSucc) u =
      d i (side (e i.succ) (j i (Ring.inverse (minor e j d i) u))) := by
  apply (e i.castSucc).injective
  rw [graph_apply,ContinuousLinearEquiv.apply_symm_apply]
  exact Prod.ext (cancel_minor e j d hd i u).symm (slopes_at e j d i u)

theorem recover (h : d ∈ stratum n a r) (hd : d ∈ regular e j) :
    Represents e d (slopes e j d) := by
  intro i
  apply Submodule.eq_of_le_of_finrank_le
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · apply le_of_eq
      symm
      apply Submodule.eq_of_le_of_finrank_le
      · rw [boundary_last]
        exact bot_le
      erw [graph_dim,h.2.2]
      simp [I,Vec]
    rw [boundary_eq]
    rintro _ ⟨u,rfl⟩
    exact ⟨_,(selected e j d hd k u).symm⟩
  rw [h.2.2,graph_dim]
  simp [I,Vec]

theorem right_inverse (h : d ∈ stratum n a r) (hd : d ∈ regular e j) :
    pack e (unpack e j d) = d :=
  rebuild e d h.1 (recover e j d h hd)

theorem full_of_regular (hz : pack e z ∈ regular e j) : Full z.2 := by
  intro i u
  refine ⟨j i (Ring.inverse (minor e j (pack e z) i) u),?_⟩
  have h := cancel_minor e j (pack e z) hz i u
  unfold minor at h ⊢
  rw [blocks_pack] at h ⊢
  exact h

theorem left_inverse (h : Feasible n a r) (hz : pack e z ∈ regular e j) :
    unpack e j (pack e z) = z := by
  have hf := full_of_regular e j z hz
  refine Prod.ext (unique e (pack e z) (recover e j _ (pack_mem e z h hf) hz) ?_)
    (blocks_pack e z)
  exact fun i => (range_pack e z h hf i).symm

end TopComb.RealChains
