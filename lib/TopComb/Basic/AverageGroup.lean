module

public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Equivariant extension for a finite group

Let a finite group `G` act on a space `X` by continuous maps `actX g` and on a finite-dimensional
real normed space `V` by linear maps `actV g`. For `h : X → V`, the average
`groupAverage actX actV h x = |G|⁻¹ ∑_g (actV g⁻¹) (h (actX g x))` is equivariant, continuous where
`h` is, and equal to `h` at points where `h` is already equivariant. With Tietze's extension
theorem this extends an equivariant map from a closed invariant subset `A ⊆ X` with values in an
invariant subspace `S ⊆ V` to an equivariant map on `X` with values in `S`
(`exists_equivariant_extension_group`). The case `G = 𝔖_r` acting on `W_r^{⊕D}` is
`exists_equivariant_extension` (`Basic/Average.lean`).

The actions are given as functions (`IsGroupAct`), as in `Basic/Average.lean`, so that several
actions on the same type can coexist.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

variable {G : Type*} [Group G]

/-- `act` is a (left) action of the group `G`. -/
structure IsGroupAct {X : Type*} (act : G → X → X) : Prop where
  one : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g * h) x = act g (act h x)

/-- An action by linear maps is an action. -/
structure IsLinearGroupAct {V : Type*} [AddCommGroup V] [Module ℝ V] (act : G → V →ₗ[ℝ] V) :
    Prop where
  one : ∀ v, act 1 v = v
  mul : ∀ g h v, act (g * h) v = act g (act h v)

variable {X V : Type*} [AddCommGroup V] [Module ℝ V]

theorem IsLinearGroupAct.inv_apply {act : G → V →ₗ[ℝ] V} (hact : IsLinearGroupAct act) (g : G)
    (v : V) : act g⁻¹ (act g v) = v := by
  rw [← hact.mul, inv_mul_cancel, hact.one]

variable [Fintype G]

/-- The average `|G|⁻¹ ∑_g g⁻¹ • h (g • x)`. -/
def groupAverage (actX : G → X → X) (actV : G → V →ₗ[ℝ] V) (h : X → V) (x : X) : V :=
  ((Fintype.card G : ℝ))⁻¹ • ∑ g, actV g⁻¹ (h (actX g x))

theorem groupAverage_equivariant {actX : G → X → X} (hX : IsGroupAct actX)
    {actV : G → V →ₗ[ℝ] V} (hV : IsLinearGroupAct actV) (h : X → V) (σ : G) (x : X) :
    groupAverage actX actV h (actX σ x) = actV σ (groupAverage actX actV h x) := by
  unfold groupAverage
  have hsum : ∑ g, actV g⁻¹ (h (actX g (actX σ x))) = ∑ τ, actV σ (actV τ⁻¹ (h (actX τ x))) := by
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun g => ?_
    simp only [Equiv.coe_mulRight, ← hX.mul, ← hV.mul, mul_inv_rev, mul_inv_cancel_left]
  rw [hsum, ← map_sum, map_smul]

/-- On points where `h` is already equivariant, averaging does nothing. -/
theorem groupAverage_eq_of_equivariant {actX : G → X → X} {actV : G → V →ₗ[ℝ] V}
    (hV : IsLinearGroupAct actV) {h : X → V} {x : X} (hx : ∀ g, h (actX g x) = actV g (h x)) :
    groupAverage actX actV h x = h x := by
  unfold groupAverage
  simp only [hx, hV.inv_apply, sum_const, card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne', one_smul]

/-- The average of a map with values in an invariant subspace has values in it. -/
theorem groupAverage_mem {actX : G → X → X} {actV : G → V →ₗ[ℝ] V} {S : Submodule ℝ V}
    (hS : ∀ g, ∀ v ∈ S, actV g v ∈ S) {h : X → V} {x : X} (hx : ∀ g, h (actX g x) ∈ S) :
    groupAverage actX actV h x ∈ S :=
  S.smul_mem _ (S.sum_mem fun g _ => hS _ _ (hx g))

theorem continuous_groupAverage [TopologicalSpace X] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {actX : G → X → X} {actV : G → V →ₗ[ℝ] V}
    (hcX : ∀ g, Continuous (actX g)) (hcV : ∀ g, Continuous (actV g)) {h : X → V}
    (hh : Continuous h) : Continuous (groupAverage actX actV h) := by
  unfold groupAverage
  exact continuous_const.smul (continuous_finsetSum _ fun g _ =>
    (hcV g⁻¹).comp (hh.comp (hcX g)))

/-- **Equivariant extension for a finite group.** Let a finite group `G` act continuously on a
normal space `X` and linearly on a finite-dimensional real normed space `V`, let `A ⊆ X` be
closed and invariant and `S ⊆ V` an invariant subspace. Every map `f : X → V`, continuous on
`A`, equivariant on `A` and with values in `S` on `A`, agrees on `A` with a continuous
equivariant map `X → V` with values in `S`: extend by Tietze's theorem into `S`, then average
over `G`. -/
theorem exists_equivariant_extension_group [TopologicalSpace X] [NormalSpace X]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {actX : G → X → X} (hX : IsGroupAct actX) (hcX : ∀ g, Continuous (actX g))
    {actV : G → V →ₗ[ℝ] V} (hV : IsLinearGroupAct actV)
    {A : Set X} (hA : IsClosed A) (hAinv : ∀ g, Set.MapsTo (actX g) A A)
    {S : Submodule ℝ V} (hS : ∀ g, ∀ v ∈ S, actV g v ∈ S)
    {f : X → V} (hf : ContinuousOn f A) (hfS : ∀ x ∈ A, f x ∈ S)
    (hfeq : ∀ g, ∀ x ∈ A, f (actX g x) = actV g (f x)) :
    ∃ F : X → V, Continuous F ∧ (∀ x, F x ∈ S) ∧ (∀ g x, F (actX g x) = actV g (F x)) ∧
      ∀ x ∈ A, F x = f x := by
  let f₀ : C(A, S) := ⟨fun x => ⟨f x, hfS x x.2⟩,
    (hf.domRestrict).subtype_mk _⟩
  obtain ⟨g₀, hg₀⟩ := f₀.exists_restrict_eq hA
  have hg₀A : ∀ x ∈ A, (g₀ x : V) = f x := fun x hx =>
    congrArg Subtype.val (DFunLike.congr_fun hg₀ ⟨x, hx⟩)
  have hcV : ∀ g, Continuous (actV g) := fun g => (actV g).continuous_of_finiteDimensional
  refine ⟨groupAverage actX actV (fun x => (g₀ x : V)),
    continuous_groupAverage hcX hcV (continuous_subtype_val.comp g₀.continuous),
    fun x => groupAverage_mem hS fun g => (g₀ _).2, groupAverage_equivariant hX hV _, ?_⟩
  intro x hx
  rw [groupAverage_eq_of_equivariant hV fun g => ?_]
  · exact hg₀A x hx
  · rw [hg₀A _ (hAinv g hx), hg₀A x hx, hfeq g x hx]

end TopComb

end
