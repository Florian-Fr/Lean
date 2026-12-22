module

public import TopComb.Index.GroupGenusGIndex
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# A genus bound from a rank and a label

Suppose a finite group acts on a metric space. A labeling of the space by
group elements need only be locally constant on each level of an invariant
rank. If the labeling is equivariant, each level yields one open slice.
The group need not act by isometries.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb.GroupGenus

variable {G Y : Type*} [Group G] [Finite G] [MetricSpace Y] [MulAction G Y]
    [ContinuousConstSMul G Y]

/-- Thicken a set to an open slice if no nonidentity translate of one of
its points belongs to its closure. -/
theorem exists_openSlice_of_separated (A : Set Y)
    (h : ∀ x ∈ A, ∀ g : G, g ≠ 1 → g • x ∉ closure A) :
    ∃ V : Set Y, IsOpenSlice G V ∧ A ⊆ V := by
  let V := ⋂ g : {g : G // g ≠ 1}, {y : Y | infDist y A < infDist (g.val • y) A}
  have mem (y : Y) : y ∈ V ↔ ∀ g : G, g ≠ 1 → infDist y A < infDist (g • y) A := by
    simp [V]
  refine ⟨V, ⟨isOpen_iInter_of_finite fun g => isOpen_lt (continuous_infDist_pt A)
    ((continuous_infDist_pt A).comp (continuous_const_smul g.val)), ?_⟩, ?_⟩
  · intro g x hx hg
    by_contra hn
    have ha := (mem x).mp hx g hn
    have hb := (mem (g • x)).mp hg g⁻¹ (inv_ne_one.mpr hn)
    rw [inv_smul_smul] at hb
    exact ha.not_ge hb.le
  · intro x hx
    apply (mem x).mpr
    intro g hg
    rw [infDist_zero_of_mem hx]
    exact (infDist_pos_iff_notMem_closure ⟨x, hx⟩).mp (h x hx g hg)

/-- An equivariant label locally constant on each of the `m` ranks gives
an open cover by the translates of `m` slices. -/
theorem genusLE_of_separatedRanks {m : ℕ} (r : Y → ℕ) (c : Y → G)
    (hr : ∀ y, r y < m) (hi : ∀ g : G, ∀ y, r (g • y) = r y)
    (he : ∀ g : G, ∀ y, c (g • y) = g * c y)
    (hloc : ∀ y, ∀ᶠ z in 𝓝 y, r z = r y → c z = c y) :
    GenusLE G Y m := by
  let A (i : Fin m) := {y : Y | r y = i.val ∧ c y = 1}
  have hsep (i : Fin m) : ∀ y ∈ A i, ∀ g : G, g ≠ 1 → g • y ∉ closure (A i) := by
    intro y hy g hg
    rw [mem_closure_iff_frequently, not_frequently]
    filter_upwards [hloc (g • y)] with z hz
    intro h
    have hlabel := hz (h.1.trans ((hi g y).trans hy.1).symm)
    rw [he, hy.2, mul_one, h.2] at hlabel
    exact hg hlabel.symm
  choose V hV hs using fun i => exists_openSlice_of_separated (A i) (hsep i)
  refine ⟨V, hV, fun y => ⟨⟨r y, hr y⟩, (c y)⁻¹, hs _ ?_⟩⟩
  exact ⟨hi _ _, by rw [he, inv_mul_cancel]⟩

end TopComb.GroupGenus
