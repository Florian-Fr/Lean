module

public import TopComb.Dimension.Covering
public import PaperLib.Topology.Dimension.CoveringDimension

/-!
# Covering dimension: the library form and the vendored PaperLib form

The library has two forms of the Čech–Lebesgue covering dimension bound `dim X ≤ n`:
* `TopComb.CoveringDimLE X n` (`Dimension/Covering.lean`), the refinement form of J. Matoušek,
  *Using the Borsuk–Ulam Theorem*, p. 96, footnote 2: every finite open cover has a finite open
  refinement in which every point lies in at most `n + 1` members;
* `HasCoveringDimLE X n` of the vendored PaperLib (`PaperLib/Topology/Dimension`), the shrinking
  form used for Section II.9 of G. E. Bredon, *Introduction to Compact Transformation Groups*:
  every open cover indexed by `Fin k` has an open shrinking, with the same index set, in which
  every point lies in at most `n + 1` members.

`coveringDimLE_iff_hasCoveringDimLE` shows that they agree for every space: a refinement is
grouped into a shrinking by a choice of a member containing each of its sets (PaperLib's
`exists_open_shrinking_of_refinement`), and a shrinking is a refinement. PaperLib's notion, with
its larger API (sum theorems, local dimension), is the one for new library work.

`Dimension/Covering.lean` does not import this module, so that it does not depend on a vendored
module; the modules stating results for both forms (`Dimension/Refinement.lean`) import it.
-/

@[expose] public section

open Set

namespace TopComb

/-- **The two forms of covering dimension agree**: `TopComb.CoveringDimLE X n` (finite open
refinements of order at most `n + 1`) holds exactly when the vendored PaperLib
`HasCoveringDimLE X n` (open shrinkings of finite open covers of order at most `n + 1`) does. -/
theorem coveringDimLE_iff_hasCoveringDimLE {X : Type*} [TopologicalSpace X] {n : ℕ} :
    CoveringDimLE X n ↔ HasCoveringDimLE X n := by
  constructor
  · intro h k U hU hcov
    obtain ⟨κ, hκ, V, hVo, hVc, hVr, hVord⟩ := h (Fin k) U hU hcov
    have := hκ
    refine exists_open_shrinking_of_refinement hVo hVr hVc fun x => ?_
    have hx := hVord x
    rw [← (Set.toFinite {j | x ∈ V j}).cast_ncard_eq] at hx
    exact_mod_cast hx
  · intro h ι _ U hU hcov
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    obtain ⟨V, hVo, hVs, hVc, hVord⟩ := h m (U ∘ e.symm) (fun i => hU _) (by
      rw [← hcov]
      ext x
      simp only [mem_iUnion, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩⟩)
    refine ⟨Fin m, inferInstance, V, hVo, hVc, fun j => ⟨e.symm j, hVs j⟩, fun x => ?_⟩
    rw [← (Set.toFinite {j | x ∈ V j}).cast_ncard_eq]
    exact_mod_cast hVord x

end TopComb
