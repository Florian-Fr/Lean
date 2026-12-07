module

public import TopologicalFLM.SphereProducts
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Section

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Postnikov

open CategoryTheory Limits TauCeti Module
local notation "F" => ZMod 2
local instance (M : ModuleCat.{0} F) : HasProjectiveDimensionLE M 1 := ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing M
abbrev C₂ := ModuleCat.of F F
abbrev hom (X : Type) [TopologicalSpace X] (n : ℕ) :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F) n).obj C₂).obj (TopCat.of X)
variable (X E : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]

theorem top_homology : ∃ z : ((TopCat.toSSet.obj (TopCat.of X)).homology C₂ (finrank ℝ E) : ModuleCat F), z ≠ 0 := by
  let n := finrank ℝ E
  let e := localHomologySingletonLinearEquiv (M := X) (E := E) C₂ rfl (LinearEquiv.refl F F)
  let a := fun x => (e x).symm 1
  have ha (x) : a x ≠ 0 := by simp [a]
  have hu (x : X) (y : (localHomology C₂ {x} n : ModuleCat F)) (hy : y ≠ 0) : y = a x := by
    have hh : e x y ≠ 0 := by simpa using hy
    have hm : ∀ t : ZMod 2,t ≠ 0 → t = 1 := by decide
    apply (e x).injective; simpa [a] using hm _ hh
  have hi {x y : FundamentalGroupoid X} (f : x ⟶ y) : localHomologyTransport C₂ X E n f (a x.as) = a y.as := by
    apply hu
    intro hz
    have h := localHomologyTransport_comp C₂ X E n f (inv f)
    rw [IsIso.hom_inv_id,localHomologyTransport_id] at h
    have hh := ConcreteCategory.congr_hom h (a x.as)
    simp [hz] at hh
    exact ha x.as hh
  obtain ⟨z,hz,_⟩ := existsUnique_singularHomology_localHomologyRestriction_eq_of_invariant C₂ (E := E) rfl a hi
  refine ⟨z,fun h => ?_⟩
  let x := Classical.arbitrary X
  have he := hz x
  rw [h,map_zero] at he
  exact ha x he.symm

theorem top_class : ∃ x : H X (hom X (finrank ℝ E)) (finrank ℝ E),x ≠ 0 := by
  let n := finrank ℝ E
  let M := hom X n
  let e := (TopCat.of X).singularKroneckerEquivOfProjectiveHomology C₂ M n
  obtain ⟨z,hz⟩ := top_homology X E
  refine ⟨e.symm (𝟙 M),fun h => ?_⟩
  have hh := congrArg e h
  rw [e.apply_symm_apply,map_zero] at hh
  exact hz (ConcreteCategory.congr_hom hh z)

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
