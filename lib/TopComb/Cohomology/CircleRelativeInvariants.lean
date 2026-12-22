module

public import TopComb.Cohomology.CircleRelativeBorel
public import TopComb.Cohomology.CircleBorelInvariants

/-!
# The invariant term for pairs

A path in the circle gives a homotopy of pairs. Thus every circle
element induces the identity on relative singular cohomology, and the
two upper bounds of III(4.18) agree.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module
open scoped DirectSum

namespace TopComb.CircleRelative

variable (k : Type) [Field k] {X : Type} [TopologicalSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X] (A : SubMulAction Circle X)

/-- The action of a circle element on the underlying pair. -/
def action (g : Circle) : underlying A ⟶ underlying A :=
  TopPair.ofSubsetMap (TopCat.ofHom (⟨fun x => g • x, continuous_const_smul g⟩ : C(X,X)))
    (fun _ hx => A.smul_mem g hx)

/-- The induced pullback on relative singular cohomology. -/
abbrev actionPull (i : ℕ) (g : Circle) : Coh k (underlying A) i →ₗ[k] Coh k (underlying A) i :=
  PairLocalization.rel (ModuleCat.of k k) (action A g) i

/-- Paths in the group realize the triviality of the relative action. -/
theorem actionPull_eq_id (i : ℕ) (g : Circle) : actionPull k A i g = LinearMap.id := by
  let a := PathConnectedSpace.somePath g 1
  let f : C(X,X) := ⟨fun x => g • x, continuous_const_smul g⟩
  let H : f.Homotopy (ContinuousMap.id X) := {
    toFun := fun z => a z.1 • z.2
    continuous_toFun := (a.continuous.comp continuous_fst).smul continuous_snd
    map_zero_left := fun x => by simp [f]
    map_one_left := fun x => by simp }
  have h := TopPair.ofSubsetHomotopy (g₀ := TopCat.ofHom f) (g₁ := 𝟙 (TopCat.of X))
    (B := (A : Set X)) (B' := (A : Set X)) H (fun t _ hx => A.smul_mem (a t) hx)
  have h' : TopPair.Homotopy (action A g) (𝟙 (underlying A)) := by
    have he : TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (B := (A : Set X))
        (B' := (A : Set X)) (fun _ hx => hx) = 𝟙 (underlying A) := TopPair.ofSubsetMap_id _
    rw [← he]
    exact h
  have e := TopPair.Homotopy.congr_singularCohomologyMap h' (ModuleCat.of k k) k (ModuleCat.of k k) i
  rw [TopPair.singularCohomologyMap_id] at e
  exact congrArg ModuleCat.Hom.hom e

/-- The relative cohomology classes fixed by the circle. -/
def invariants (i : ℕ) : Submodule k (Coh k (underlying A) i) :=
  ⨅ g : Circle, LinearMap.ker (actionPull k A i g - LinearMap.id)

theorem invariants_eq_top (i : ℕ) : invariants k A i = ⊤ := by
  simp [invariants, actionPull_eq_id]

open CircleBorel (Degrees)

variable {k}

/-- The parity sum as the dimension of a direct sum of relative groups. -/
theorem parity_eq_finrank {P : TopPair.{0}} (h : ∀ i, FiniteDimensional k (Coh k P i)) (n : ℕ) :
    parity (fun i => finrank k (Coh k P i)) n =
      finrank k (⨁ i : Degrees n, ↥(Coh k P i.val)) := by
  have : ∀ i : Degrees n, FiniteDimensional k (Coh k P i.val) := fun i => h _
  rw [Module.finrank_directSum]
  exact (Finset.sum_coe_sort _ (fun i => finrank k (Coh k P i))).symm

/-- **tom Dieck III(4.18)** for a pair, with the direct sum of the
invariants as the intermediate term. -/
theorem dimension_sums (h : ∀ i, FiniteDimensional k (Coh k (underlying A) i)) (n : ℕ) :
    finrank k (Coh k (borel A) n) ≤
      finrank k (⨁ i : Degrees n, ↥(invariants k A i.val)) ∧
    finrank k (⨁ i : Degrees n, ↥(invariants k A i.val)) =
      finrank k (⨁ i : Degrees n, ↥(Coh k (underlying A) i.val)) := by
  have he : finrank k (⨁ i : Degrees n, ↥(invariants k A i.val)) =
      finrank k (⨁ i : Degrees n, ↥(Coh k (underlying A) i.val)) := by
    have : ∀ i : Degrees n, FiniteDimensional k (Coh k (underlying A) i.val) := fun i => h _
    rw [Module.finrank_directSum, Module.finrank_directSum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [invariants_eq_top, finrank_top]
  exact ⟨(dimension_borel_pair A h n).2.trans_eq ((parity_eq_finrank h n).trans he.symm),he⟩

end TopComb.CircleRelative
