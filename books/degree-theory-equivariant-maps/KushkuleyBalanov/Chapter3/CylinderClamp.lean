module

public import KushkuleyBalanov.Chapter3.CylinderPosition

/-!
# Chapter 3. Extending the time coordinate

Clamping real time to the unit interval extends cylinder maps to a manifold
without boundary and leaves the germ at every interior time unchanged.
-/

@[expose] public section

open Set Filter Topology unitInterval

namespace KushkuleyBalanov

variable (M : Type*) [TopologicalSpace M]

/-- Clamp the time variable to the closed interval. -/
noncomputable def cylinderClamp : C(M × ℝ, M × I) :=
  ⟨fun p => (p.1, projIcc 0 1 zero_le_one p.2),
    continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)⟩

theorem cylinderClamp_incl (p : M × I) : cylinderClamp M (cylinderIncl M p) = p := by
  exact Prod.ext rfl (projIcc_of_mem zero_le_one p.2.property)

/-- The other composite agrees with the identity near each interior point. -/
theorem cylinderIncl_clamp (p : M × I) (h₀ : p.2 ≠ 0) (h₁ : p.2 ≠ 1) :
    cylinderIncl M ∘ cylinderClamp M =ᶠ[𝓝 (cylinderIncl M p)] id := by
  have hp : (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨p.2.property.1.lt_of_ne (fun h => h₀ (Subtype.ext h.symm)),
      p.2.property.2.lt_of_ne (fun h => h₁ (Subtype.ext h))⟩
  filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
    (show cylinderIncl M p ∈ Prod.snd ⁻¹' Ioo (0 : ℝ) 1 from hp)] with q hq
  exact Prod.ext rfl (congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hq)))

end KushkuleyBalanov
