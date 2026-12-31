module

public import TopComb.GraphConstancy.Range

/-!
# Half-open regularity for closed sublevel and superlevel sets

The lower threshold may itself be exceptional. For a reflected
threshold the direction is reversed. A constant part outside the
radial range requires no deformation.
-/

@[expose] public section

noncomputable section

open Set TopComb.GraphDiagrams TopComb.ThinBands TopComb.ZigzagDistance
open CategoryTheory AlgebraicTopology TauCeti
open scoped ContinuousMap Classical

universe u

namespace TopComb.GraphConstancy

variable (G : Network.{u}) (v : G.Space) {s t R : ℝ}

theorem lower (h : s ≤ t) (hd : Disjoint (Ioc s t) (cuts G v))
    (hi : {x | dist x v ≤ s} ⊆ {x | dist x v ≤ t}) : RegularInclusion hi := by
  by_cases hx : ∃ x, dist x v ∈ Ioc s t
  · obtain ⟨x,hx⟩ := hx
    have he := avoid G v isPreconnected_Ioc hd x hx
    have hf : Continuous (fun y => dist y v) := continuous_id.dist continuous_const
    let S : Split (fun y => dist y v) s t s :=
      ⟨hf,⟨le_rfl,h⟩,G.regular v isPreconnected_Ico (by simp),G.regular v isPreconnected_Ioc he⟩
    refine Patch.regular ⟨S,isClosed_le hf continuous_const,?_,?_,?_⟩ hi
    · intro y hy h'
      exact le_antisymm hy h'.1
    · intro y hy
      exact hy.le
    intro y
    change dist y v ≤ t ↔ dist y v ≤ s ∨ dist y v ∈ Icc s t
    rw [mem_Icc]
    grind
  refine regular_equal hi ?_
  intro y hy
  exact le_of_not_gt (fun hn => hx ⟨y,hn,hy⟩)

theorem reflected (h : s ≤ t)
    (hd : Disjoint (Ioc s t) ((fun y => 2*R - y) '' cuts G v))
    (hi : {x | 2*R - dist x v ≤ s} ⊆ {x | 2*R - dist x v ≤ t}) :
    RegularInclusion hi := by
  have he : Disjoint (Ico (2*R - t) (2*R - s)) (cuts G v) := by
    apply disjoint_left.mpr
    intro y hy hc
    have hm : 2*R - y ∈ Ioc s t := ⟨by linarith [hy.2],by linarith [hy.1]⟩
    exact disjoint_left.mp hd hm ⟨y,hc,rfl⟩
  by_cases hx : ∃ x, dist x v ∈ Ico (2*R - t) (2*R - s)
  · obtain ⟨x,hx⟩ := hx
    have hj := avoid G v isPreconnected_Ico he x hx
    have hf : Continuous (fun y => dist y v) := continuous_id.dist continuous_const
    let S : Split (fun y => dist y v) (2*R-t) (2*R-s) (2*R-s) :=
      ⟨hf,⟨by linarith,le_rfl⟩,G.regular v isPreconnected_Ico hj,
        G.regular v isPreconnected_Ioc (by simp)⟩
    have hc : IsClosed {y | 2*R - dist y v ≤ s} :=
      isClosed_le (continuous_const.sub hf) continuous_const
    refine Patch.regular ⟨S,hc,?_,?_,?_⟩ hi
    · intro y hy h'
      change 2*R - dist y v ≤ s at hy
      exact le_antisymm h'.2 (by linarith)
    · intro y hy
      change 2*R - dist y v ≤ s
      linarith
    intro y
    change 2*R - dist y v ≤ t ↔ 2*R - dist y v ≤ s ∨ dist y v ∈ Icc (2*R-t) (2*R-s)
    rw [mem_Icc]
    grind
  refine regular_equal hi ?_
  intro y hy
  change 2*R - dist y v ≤ t at hy
  change 2*R - dist y v ≤ s
  by_contra! hn
  exact hx ⟨y,by linarith,by linarith⟩

end TopComb.GraphConstancy
