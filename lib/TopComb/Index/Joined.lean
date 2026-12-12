module

public import TopComb.Index.Connectivity
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-!
# Coindex one and paths between a point and its image

An equivariant map from the antipodal circle is equivalent to a path from a point to its
image under a continuous involution. This is the general form of Lemma 2.1 of
arXiv:2010.11996. The "if" direction is `ConnectedCover.next` for `n = 0`: a path from `x` to
`τ x` makes the equivariant map `S⁰ → X` with values `x` and `τ x` nullhomotopic.
-/

noncomputable section

namespace TopComb

open Examples

private instance : Finite (Sphere 0) := by
  apply Finite.of_injective fun z : Sphere 0 => decide (0 ≤ z.val 0)
  intro x y h
  have hh : (0 ≤ x.val 0) ↔ (0 ≤ y.val 0) := by simpa using h
  ext i
  obtain rfl : i = 0 := Fin.eq_zero i
  rcases sq_eq_one_iff.mp (ConnectedCover.zero_sq x) with h | h <;>
    rcases sq_eq_one_iff.mp (ConnectedCover.zero_sq y) with h' | h' <;>
    rw [h, h'] at hh ⊢ <;> norm_num at hh

/-- Lemma 2.1 of arXiv:2010.11996, for an arbitrary continuous involution. An equivariant
circle is equivalent to a path from some point to its image under the involution. -/
theorem coindexGE_one_iff {X : Type*} [TopologicalSpace X] {τ : X → X}
    (hτ : Continuous τ) (hinv : Function.Involutive τ) :
    CoindexGE τ 1 ↔ ∃ x, Joined x (τ x) := by
  constructor
  · rintro ⟨f, hf⟩
    have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [← Module.finrank_eq_rank]
      norm_num
    have : PathConnectedSpace (Sphere 1) :=
      isPathConnected_iff_pathConnectedSpace.mp
        (isPathConnected_sphere hdim (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num))
    let z : Sphere 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    refine ⟨f z, ?_⟩
    have h := (PathConnectedSpace.joined z (-z)).map f.continuous
    rwa [hf z] at h
  · rintro ⟨x, ⟨γ⟩⟩
    let τ' : C(X, X) := ⟨τ, hτ⟩
    let f : C(Sphere 0, X) :=
      ⟨fun z => if 0 ≤ z.val 0 then x else τ x, continuous_of_discreteTopology⟩
    have hf (z : Sphere 0) : f (-z) = τ' (f z) := by
      change (if 0 ≤ -z.val 0 then x else τ x) = τ (if 0 ≤ z.val 0 then x else τ x)
      rcases sq_eq_one_iff.mp (ConnectedCover.zero_sq z) with h | h <;> norm_num [h, hinv x]
    have hc (z : Sphere 0) :
        Continuous fun t : unitInterval => if 0 ≤ z.val 0 then x else γ.symm t := by
      by_cases h : 0 ≤ z.val 0
      · simp only [h, ite_true]
        exact continuous_const
      · simp only [h, ite_false]
        exact γ.symm.continuous
    let H : ContinuousMap.Homotopy f (ContinuousMap.const (Sphere 0) x) :=
      { toFun := fun p => if 0 ≤ p.2.val 0 then x else γ.symm p.1
        continuous_toFun := continuous_prod_of_discrete_right.mpr hc
        map_zero_left := fun z => by
          by_cases h : 0 ≤ z.val 0
          · simp [f, h]
          · simp [f, h]
        map_one_left := fun z => by
          by_cases h : 0 ≤ z.val 0
          · simp [h]
          · simp [h] }
    exact ConnectedCover.next (τ := τ') hinv f hf ⟨x, ⟨H⟩⟩

end TopComb
