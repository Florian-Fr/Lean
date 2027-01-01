module

public import TopComb.RealChains.Count
public import TopComb.RealChains.Inverse

/-!
# Open charts on every nonempty rank stratum

An adapted basis at a given tuple puts its boundary graphs at zero.
Surjectivity gives sections, so the selected minors are identities.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains

variable {n : ℕ} {a r : ℕ → ℕ}
variable (e : Axes n a r) (j : Columns n a r) (d : Ambient n a) (z : Param n a r)

theorem chart_at (h : d ∈ stratum n a r) :
    ∃ g : Axes n a r, ∃ s : Columns n a r, d ∈ regular g s := by
  have hr := feasible h
  have ht (i : Fin (n+1)) : ∃ g : Vec (a i.val) ≃L[ℝ] I r i.val × W a r i.val,
      (graph g 0).toLinearMap.range = boundary d i := by
    apply adapted
    · rw [h.2.2]
      simp [Vec,I]
    have := hr.2.2 i.val (Nat.le_of_lt_succ i.isLt)
    simp only [I,W,Vec,finrank_pi,Fintype.card_fin]
    omega
  choose g hg using ht
  have hf := block_surjective g d h.1 (t := 0) hg
  choose s hs using fun i => right_inv (blocks g d i) (hf i)
  exact ⟨g,s,fun i => (show minor g s d i = 1 from hs i).symm ▸ isUnit_one⟩

theorem parameter_open : IsOpen (pack e ⁻¹' regular e j) :=
  (regular_open e j).preimage (differentiable_pack e).continuous

theorem parameter_exists (h : Feasible n a r) :
    ∃ g : Axes n a r, ∃ s : Columns n a r, (pack g ⁻¹' regular g s).Nonempty := by
  obtain ⟨g⟩ := axes_exists h
  obtain ⟨l,s,hs⟩ := full_exists h
  refine ⟨g,s,(0,l),fun i => ?_⟩
  rw [minor,blocks_pack]
  exact (show (l i).comp (s i) = 1 from hs i).symm ▸ isUnit_one

/-- Proposition 2.1. The arrow ranks outside the complex are zero. -/
theorem exists_iff : (stratum n a r).Nonempty ↔ Feasible n a r := by
  refine ⟨fun ⟨_,h⟩ => feasible h,fun h => ?_⟩
  obtain ⟨g,s,p,hp⟩ := parameter_exists h
  exact ⟨pack g p,pack_mem g p h (full_of_regular g s p hp)⟩

theorem open_image (h : Feasible n a r) :
    pack e ⁻¹' regular e j ⊆ unpack e j '' (stratum n a r ∩ regular e j) :=
  fun p hp => ⟨pack e p,⟨pack_mem e p h (full_of_regular e j p hp),hp⟩,
    left_inverse e j p h hp⟩

end TopComb.RealChains
