module

public import TopComb.Cohomology.CircleBorelModel

/-!
# The invariant cohomology term for circle actions

Every element of the circle acts by a map homotopic to the identity. This
identifies the two upper bounds in tom Dieck III(4.18) degree by degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module
open scoped DirectSum

namespace TopComb.CircleBorel

variable (k X : Type) [Field k] [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]

/-- The pullback along the action of a circle element. -/
def actionPull (n : ℕ) (g : Circle) : H k X n →ₗ[k] H k X n :=
  (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
    (TopCat.ofHom (⟨fun x => g • x, continuous_const_smul g⟩ : C(X,X))) n).hom

/-- A path in the circle connects each action map to the identity. -/
theorem actionPull_eq_id (n : ℕ) (g : Circle) : actionPull k X n g = LinearMap.id := by
  let a := PathConnectedSpace.somePath g 1
  let f : C(X,X) := ⟨fun x => g • x, continuous_const_smul g⟩
  let h : f.Homotopy (ContinuousMap.id X) := {
    toFun := fun z => a z.1 • z.2
    continuous_toFun := (a.continuous.comp continuous_fst).smul continuous_snd
    map_zero_left := fun x => by simp [f]
    map_one_left := fun x => by simp }
  have e := TopCat.Homotopy.congr_singularCohomologyMap
    (f := TopCat.ofHom f) (g := 𝟙 (TopCat.of X)) h (ModuleCat.of k k) k (ModuleCat.of k k) n
  rw [TopCat.singularCohomologyMap_id] at e
  exact congrArg ModuleCat.Hom.hom e

/-- The subspace fixed by every circle element. -/
def invariants (n : ℕ) : Submodule k (H k X n) :=
  ⨅ g : Circle, LinearMap.ker (actionPull k X n g - LinearMap.id)

theorem invariants_eq_top (n : ℕ) : invariants k X n = ⊤ := by
  simp [invariants, actionPull_eq_id]

/-- The indices of the cohomology summands contributing to degree n. -/
abbrev Degrees (n : ℕ) := ↥((Finset.range (n + 1)).filter fun i => i % 2 = n % 2)

variable {k X}

/-- Both bounds of III(4.18) for single spaces, with the two direct sums
having the same dimension. -/
theorem dimension_sums (hX : ∀ i, FiniteDimensional k (H k X i)) (n : ℕ) :
    finrank k (H k (Base X) n) ≤
      finrank k (⨁ i : Degrees n, ↥(invariants k X i.val)) ∧
    finrank k (⨁ i : Degrees n, ↥(invariants k X i.val)) =
      finrank k (⨁ i : Degrees n, ↥(H k X i.val)) := by
  have : ∀ i : Degrees n, FiniteDimensional k (H k X i.val) := fun i => hX _
  rw [Module.finrank_directSum, Module.finrank_directSum]
  have hf (i : ℕ) : finrank k (invariants k X i) = finrank k (H k X i) := by
    rw [invariants_eq_top, finrank_top]
  simp_rw [hf]
  refine ⟨(dimension_borel hX n).2.trans_eq ?_, trivial⟩
  exact (Finset.sum_coe_sort _ (fun i => finrank k (H k X i))).symm

end TopComb.CircleBorel
