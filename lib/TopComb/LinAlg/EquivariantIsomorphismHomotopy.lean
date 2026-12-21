module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.UnitInterval

/-!
# Equivariant isomorphisms of complex representations are homotopic

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, Lemma II (6.1), p. 140: two
`G`-isomorphisms `f₀, f₁ : U → V` of complex `G`-modules are homotopic through
`G`-isomorphisms.

The proof here does not use Schur's lemma: the linear maps `(1 - z) f₀ + z f₁`, `z ∈ ℂ`, are
`G`-equivariant, and they fail to be invertible only at the finitely many roots of the polynomial
`z ↦ det(1 + z (f₀⁻¹ f₁ - 1))`, which is `1` at `z = 0`. The complement of a finite set in `ℂ`
is path connected, so a path from `0` to `1` avoiding the roots gives the homotopy. In particular
no topology or compactness of `G` is needed.

* `exists_equivariant_linearEquiv_homotopy`: the homotopy `H : I × U → V`, with each `H(t, -)`
  an equivariant linear isomorphism.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace TopComb

variable {G : Type*} [Monoid G] {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [FiniteDimensional ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The roots of `z ↦ det(1 + z B)` for an endomorphism `B` of a finite-dimensional complex
vector space form a countable set. -/
theorem countable_setOf_det_one_add_smul_eq_zero (B : U →ₗ[ℂ] U) :
    {z : ℂ | LinearMap.det (LinearMap.id + z • B) = 0}.Countable := by
  classical
  let b := Module.finBasis ℂ U
  let M := LinearMap.toMatrix b b B
  let P : ℂ[X] := (1 + (X : ℂ[X]) • M.map C).det
  have hP : ∀ z : ℂ, P.eval z = LinearMap.det (LinearMap.id + z • B) := by
    intro z
    rw [← LinearMap.det_toMatrix b, map_add, map_smul, LinearMap.toMatrix_id]
    simp [P, eval_det, ← Matrix.smul_eq_mul_diagonal]
    rfl
  have hP0 : P ≠ 0 := by
    intro h
    have := hP 0
    rw [h, eval_zero, zero_smul, add_zero, LinearMap.det_id] at this
    exact zero_ne_one this
  refine (P.roots.toFinset.finite_toSet.subset fun z hz => ?_).countable
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, hP]
  exact hz

/-- **Lemma II (6.1)** (tom Dieck, *Transformation Groups*, p. 140). Two `G`-isomorphisms
`f₀, f₁ : U → V` between finite-dimensional complex representations of a monoid `G` are
homotopic through `G`-isomorphisms: there is a continuous `H : I × U → V` with `H(0, -) = f₀`,
`H(1, -) = f₁` and every `H(t, -)` a `G`-equivariant linear isomorphism. -/
theorem exists_equivariant_linearEquiv_homotopy (ρ : Representation ℂ G U)
    (σ : Representation ℂ G V) (f₀ f₁ : U ≃ₗ[ℂ] V)
    (h₀ : ∀ (g : G) (x : U), f₀ (ρ g x) = σ g (f₀ x))
    (h₁ : ∀ (g : G) (x : U), f₁ (ρ g x) = σ g (f₁ x)) :
    ∃ H : C(unitInterval × U, V), (∀ x, H (0, x) = f₀ x) ∧ (∀ x, H (1, x) = f₁ x) ∧
      ∀ t : unitInterval, ∃ e : U ≃ₗ[ℂ] V, (∀ x, H (t, x) = e x) ∧
        ∀ (g : G) (x : U), e (ρ g x) = σ g (e x) := by
  let B : U →ₗ[ℂ] U := (f₀.symm : V →ₗ[ℂ] U) ∘ₗ (f₁ : U →ₗ[ℂ] V) - LinearMap.id
  let S := {z : ℂ | LinearMap.det (LinearMap.id + z • B) = 0}
  have hS : IsPathConnected Sᶜ :=
    (countable_setOf_det_one_add_smul_eq_zero B).isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  have h0 : (0 : ℂ) ∈ Sᶜ := by
    simp [S]
  have h1 : (1 : ℂ) ∈ Sᶜ := by
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, one_smul, B, add_sub_cancel]
    exact (LinearEquiv.isUnit_det' (f₁.trans f₀.symm : U ≃ₗ[ℂ] U)).ne_zero
  let γ := (hS.joinedIn 0 h0 1 h1).somePath
  have hγ : ∀ t, γ t ∈ Sᶜ := (hS.joinedIn 0 h0 1 h1).somePath_mem
  have hf₀ : Continuous f₀ := LinearMap.continuous_of_finiteDimensional (f₀ : U →ₗ[ℂ] V)
  have hf₁ : Continuous f₁ := LinearMap.continuous_of_finiteDimensional (f₁ : U →ₗ[ℂ] V)
  refine ⟨⟨fun p => (1 - γ p.1) • f₀ p.2 + γ p.1 • f₁ p.2, by fun_prop⟩, fun x => ?_,
    fun x => ?_, fun t => ?_⟩
  · simp
  · simp
  · have hdet : LinearMap.det (LinearMap.id + γ t • B) ≠ 0 := hγ t
    let e : U ≃ₗ[ℂ] V := (LinearMap.equivOfDetNeZero _ hdet).trans f₀
    have he : ∀ x, e x = (1 - γ t) • f₀ x + γ t • f₁ x := by
      intro x
      simp only [e, B, LinearEquiv.trans_apply, LinearEquiv.ofIsUnitDet_apply, LinearMap.add_apply,
        LinearMap.id_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, map_add, map_smul, map_sub, LinearEquiv.apply_symm_apply]
      module
    refine ⟨e, fun x => (he x).symm, fun g x => ?_⟩
    rw [he, he, h₀, h₁, map_add, map_smul, map_smul]
