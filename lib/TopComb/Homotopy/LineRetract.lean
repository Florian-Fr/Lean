module

public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.UnitInterval

@[expose] public section

/-!
# Straight-line deformation retractions

`TopComb.nonempty_homotopyEquiv_of_lineRetract`: if `P ⊆ Q` are subsets of a real normed space
and `r` retracts `Q` onto `P` such that the segment from every `x ∈ Q` to `r x` stays in `Q`,
then `Q` and `P` are homotopy equivalent (the straight-line homotopy from the identity to `r`).
-/

noncomputable section

open scoped unitInterval ContinuousMap

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A straight-line deformation retraction of `Q` onto `P ⊆ Q` gives a homotopy equivalence. -/
theorem nonempty_homotopyEquiv_of_lineRetract {Q P : Set E} (hPQ : P ⊆ Q) (r : E → E)
    (hr : ContinuousOn r Q) (hrP : ∀ x ∈ Q, r x ∈ P) (hfix : ∀ x ∈ P, r x = x)
    (hline : ∀ x ∈ Q, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • x + t • r x ∈ Q) :
    Nonempty (↥Q ≃ₕ ↥P) := by
  have hrc : Continuous fun x : Q => r x := continuousOn_iff_continuous_domRestrict.mp hr
  let f : C(↥Q, ↥P) := ⟨fun x => ⟨r x, hrP x x.2⟩, hrc.subtype_mk _⟩
  let g : C(↥P, ↥Q) := ⟨fun x => ⟨x, hPQ x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hH : Continuous fun p : I × ↥Q => (1 - (p.1 : ℝ)) • (p.2 : E) + (p.1 : ℝ) • r p.2 := by
    have h1 : Continuous fun p : I × ↥Q => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : I × ↥Q => (p.2 : E) := continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub h1).smul h2).add (h1.smul (hrc.comp continuous_snd))
  let H : ContinuousMap.Homotopy (ContinuousMap.id ↥Q) (g.comp f) :=
    { toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (p.2 : E) + (p.1 : ℝ) • r p.2,
        hline p.2 p.2.2 p.1 p.1.2.1 p.1.2.2⟩
      continuous_toFun := hH.subtype_mk _
      map_zero_left := fun x => by ext; simp
      map_one_left := fun x => by ext; simp [f, g] }
  have hfg : f.comp g = ContinuousMap.id ↥P := by
    ext x
    simp [f, g, hfix x x.2]
  refine ⟨⟨f, g, ⟨H.symm⟩, ?_⟩⟩
  rw [hfg]

end TopComb
