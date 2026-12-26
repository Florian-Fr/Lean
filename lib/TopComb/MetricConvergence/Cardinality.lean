module

public import Mathlib.SetTheory.Cardinal.Continuum
public import TopComb.GromovHausdorff.SpaceTopology
public import TopComb.MetricConvergence.Convergence
import Mathlib.Analysis.Real.Cardinality

/-!
# The number of compact metric spaces

There are exactly continuum many isometry classes of compact metric spaces (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry* (2001), Remark 7.2.5).

* `mk_GHSpace`: the Gromov–Hausdorff space has the cardinality of the continuum.
* `mk_le_continuum_of_pairwise_not_isometric`: a family of compact metric spaces no two of which are
  isometric has at most this cardinality.
-/

@[expose] public section

open Cardinal GromovHausdorff Set Topology

namespace TopComb.MetricConvergence

/-- A second-countable space in which points are determined by their neighborhoods has at most
continuum many points. -/
theorem mk_le_continuum_of_secondCountable (X : Type*) [TopologicalSpace X] [T0Space X]
    [SecondCountableTopology X] : #X ≤ 𝔠 := by
  have hc := TopologicalSpace.countable_countableBasis X
  have hinj : Function.Injective fun x : X ↦ {U : TopologicalSpace.countableBasis X | x ∈ U.1} := by
    refine fun x y h ↦ (TopologicalSpace.isBasis_countableBasis X).inseparable_iff.2 ?_ |>.eq
    exact fun U hU ↦ by
      simpa using congrArg (fun s ↦ (⟨U, hU⟩ : TopologicalSpace.countableBasis X) ∈ s) h
  refine (mk_le_of_injective hinj).trans ?_
  rw [mk_set, ← two_power_aleph0]
  exact power_le_power_left two_ne_zero (mk_le_aleph0_iff.2 hc.to_subtype)

/-- The Gromov–Hausdorff space has the cardinality of the continuum. -/
theorem mk_GHSpace : #GHSpace = 𝔠 := by
  refine le_antisymm (mk_le_continuum_of_secondCountable GHSpace) ?_
  obtain ⟨r, hr⟩ := GHSpace.exists_isometry_ray
  have h := mk_le_of_injective hr.injective
  rwa [show #NNReal = 𝔠 from Cardinal.mk_Ici_real 0] at h

/-- **At most continuum many compact metric spaces**: a family of compact metric spaces no two of
which are isometric has at most the cardinality of the continuum. -/
theorem mk_le_continuum_of_pairwise_not_isometric {ι : Type*} (X : ι → Type*)
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    (h : ∀ i j, Nonempty (X i ≃ᵢ X j) → i = j) : #ι ≤ 𝔠 := by
  classical
  let f (i : ι) : Option GHSpace :=
    if hi : Nonempty (X i) then some (toGHSpace (X i)) else none
  have hf : Function.Injective f := fun i j hij ↦ by
    by_cases hi : Nonempty (X i) <;> by_cases hj : Nonempty (X j)
    · simp only [f, dite_eq_left hi, dite_eq_left hj, Option.some.injEq] at hij
      exact h i j (toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 hij)
    · simp [f, hi, hj] at hij
    · simp [f, hi, hj] at hij
    · rw [not_nonempty_iff] at hi hj
      exact h i j ⟨⟨Equiv.equivOfIsEmpty _ _, fun x ↦ isEmptyElim x⟩⟩
  have h2 := lift_mk_le_lift_mk_of_injective hf
  rw [mk_option, mk_GHSpace] at h2
  simpa [add_eq_left aleph0_le_continuum (one_le_aleph0.trans aleph0_le_continuum)] using h2

end TopComb.MetricConvergence
