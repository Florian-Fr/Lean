module

public import TopComb.EquivariantHomotopy.LinearDimensions
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Stabilizers on a linear sphere

For tom Dieck II(10.14) and Exercise II(10.28).3. If there are only
finitely many stabilizers, a vector in a nonzero fixed space can avoid
the proper fixed subspaces of all of them. This gives the maximal
overgroup preserving the dimension as a stabilizer, and realizes binary
intersections of stabilizers.
-/

@[expose] public section

namespace TopComb.LinearSphere

open MulAction Module

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MulAction G V] (h : IsLinearIsometricAction G V)
  (ha : ∀ (g : G) (u v : V), g • (u + v) = g • u + g • v)
  (hf : (Set.range (fun v : V => stabilizer G v)).Finite)

include hf in
/-- A generic unit vector of a nonzero fixed space has the pointwise stabilizer
of the whole fixed space. -/
theorem hull_stabilizer (H : Subgroup G) (hne : Nontrivial (fixedSubspace h ha H)) :
    ∃ x : h.sphere, stabilizer G x = hull h ha H := by
  let W := fixedSubspace h ha H
  let bad := {K : Subgroup G | K ∈ Set.range (fun v : V => stabilizer G v) ∧ ¬ K ≤ hull h ha H}
  have : Finite bad := (hf.subset (show bad ⊆ _ from fun _ h => h.1)).to_subtype
  let P : Option bad → Submodule ℝ W
    | none => ⊥
    | some K => (fixedSubspace h ha K.val).comap W.subtype
  have hp (i) : P i ≠ ⊤ := by
    cases i with
    | none => exact bot_ne_top
    | some K =>
      intro he
      apply K.property.2
      intro g hg
      apply (mem_fixingSubgroup_iff G).mpr
      intro v hv
      have hh : (⟨v, hv⟩ : W) ∈ P (some K) := by rw [he]; exact Submodule.mem_top
      exact hh g hg
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hp
  have hv0 : (v : V) ≠ 0 := fun he => hv none (show v = 0 from Subtype.ext he)
  have he : stabilizer G (v : V) = hull h ha H := by
    refine le_antisymm ?_ (fun g hg => (mem_fixingSubgroup_iff G).mp hg (v : V) v.property)
    by_contra hbad
    apply hv (some ⟨_, Set.mem_range_self (v : V), hbad⟩)
    exact fun _ hg => hg
  have hn := norm_ne_zero_iff.mpr hv0
  have hu : ‖(v : V)‖⁻¹ • (v : V) ∈ h.sphere := by
    rw [h.mem_sphere_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn]
  exact ⟨⟨_, hu⟩, (SubMulAction.stabilizer_of_subMul _).trans
    ((h.stabilizer_real_smul (inv_ne_zero hn) _).trans he)⟩

include ha hf in
/-- Binary intersections of stabilizers on a sphere are stabilizers on that sphere.
The two initial vectors ensure the relevant fixed subspace is nonzero. -/
theorem intersection (x y : h.sphere) :
    ∃ z : h.sphere, stabilizer G z = stabilizer G x ⊓ stabilizer G y := by
  let H := stabilizer G x ⊓ stabilizer G y
  have hx : (x : V) ∈ fixedSubspace h ha H := fun g hg => congrArg Subtype.val
    ((mem_stabilizer_iff (G := G)).mp hg.1)
  have hy : (y : V) ∈ fixedSubspace h ha H := fun g hg => congrArg Subtype.val
    ((mem_stabilizer_iff (G := G)).mp hg.2)
  have hn : Nontrivial (fixedSubspace h ha H) := by
    refine ⟨⟨⟨_, hx⟩, 0, fun he => ?_⟩⟩
    have he' : (x : V) = 0 := congrArg Subtype.val he
    have hh := h.norm_coe_sphere x
    rw [he', norm_zero] at hh
    exact zero_ne_one hh
  obtain ⟨z, hz⟩ := hull_stabilizer h ha hf H hn
  refine ⟨z, hz.trans (le_antisymm ?_ (le_hull h ha H))⟩
  intro g hg
  have he := (mem_fixingSubgroup_iff G).mp hg
  exact ⟨Subtype.ext (he _ hx), Subtype.ext (he _ hy)⟩

end TopComb.LinearSphere
