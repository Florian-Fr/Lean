module

public import TopologicalFLM.SphereProducts
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Section
public import TopComb.Cohomology.Dimension.Aspherical

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Postnikov
open TopComb TopComb.Postnikov

open CategoryTheory Limits TauCeti Module
local notation "F" => ZMod 2
local instance (M : ModuleCat.{0} F) : HasProjectiveDimensionLE M 1 := ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing M
variable (X E : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]

variable {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
/-- Corollaries 8 and 26 for closed aspherical manifolds, using their
mod-two top class. No orientation hypothesis is needed. -/
theorem aspherical (ht : Truncated.IsType X 1) (e : ContinuousMap.HomotopyEquiv K.Realization X) :
    Estimates 1 (finrank ℝ E) (Fintype.card V) := by
  let n := finrank ℝ E
  rcases Nat.eq_zero_or_pos n with he|hn
  · obtain ⟨i,_⟩ := Stars.covered K (e.invFun (Classical.arbitrary X))
    have : Nonempty V := ⟨i⟩
    change Estimates 1 n _
    have hp := constant_pos 1
    rw [he,Estimates,Nat.cast_zero,zero_div,Real.sqrt_zero,Real.exp_zero]
    exact ⟨by positivity,by exact_mod_cast Fintype.card_pos (α := V)⟩
  let M := hom X n
  obtain ⟨x,hx⟩ := top_class X E
  have h : pull e.toFun M n x ≠ 0 := by
    intro he
    have hg := pull_comp e.invFun e.toFun M n x
    rw [he,map_zero,pull_homotopic e.right_inv] at hg
    apply hx; simpa [pull] using hg
  apply detection K (nodes K hn h) ht e.toFun
  intro m hm Z a b hb
  have : Subsingleton (H Z.set M n) :=
    ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty_cell_gt Z.set _ M Z.dim hm)
  apply h
  rw [←pull_homotopic hb,pull_comp,Subsingleton.elim (pull b M n x) 0,map_zero]
end TopologicalFLM.Postnikov
