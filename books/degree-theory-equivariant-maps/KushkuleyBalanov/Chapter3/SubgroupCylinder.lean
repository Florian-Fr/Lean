module

public import KushkuleyBalanov.Chapter3.CylinderLift

/-!
# Chapter 3. The last step at a normal subgroup

When the action is free outside the H-fixed sphere, normal data need
to be equivariant for the whole group. The end maps can be prescribed
independently of the normal map. If the H-fixed cylinder has no zeros,
no normal map is needed.
-/

@[expose] public section

noncomputable section

open Metric Set Module Submodule Filter Topology MulAction
open scoped unitInterval RealInnerProductSpace

namespace KushkuleyBalanov

variable {G : Type*} [Group G] {E V : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* E ≃ₗᵢ[ℝ] E) (μ : G →* V ≃ₗᵢ[ℝ] V) (H : Subgroup G) [H.Normal]

local notation "R" => ρ.comp H.subtype
local notation "W" => μ.comp H.subtype
local notation "P" => sphereFixedSpace R
local notation "Q" => sphereFixedSpace W
local notation "S" => sphere (0 : E) 1
local notation "B" => sphere (0 : P) 1
local notation "D" => sphere (0 : ↥Pᗮ) 1
local notation "T" => sphere (0 : ↥Qᗮ) 1

variable [Finite G] [FiniteDimensional ℝ V] {n : ℕ} [hd : Fact (finrank ℝ E = n + 1)]
  (hfree : ∀ x : sphere (0 : E) 1, x.val ∉ sphereFixedSpace (ρ.comp H.subtype) →
    ∀ g, ρ g x.val = x.val → g = 1)
  (hdim : finrank ℝ E ≤ finrank ℝ V)
  (φ ψ : C(sphere (0 : E) 1, V)) (hφ : ∀ g x, φ (orthogonalSphereMap ρ g x) = μ g (φ x))
  (hψ : ∀ g x, ψ (orthogonalSphereMap ρ g x) = μ g (ψ x))
  (hbφ : ∀ x, ‖φ x‖ = 1) (hbψ : ∀ x, ‖ψ x‖ = 1)
  (f : C(sphere (0 : sphereFixedSpace (ρ.comp H.subtype)) 1 × I,
    sphereFixedSpace (μ.comp H.subtype))) (hb : ∀ p, ‖f p‖ ≤ 1)
  (hf : ∀ q x t, f (orthogonalSphereMap (fixedQuotient ρ H) q x, t) =
    fixedQuotient μ H q (f (x, t)))
  (h₀ : ∀ x, (f (x, 0) : V) = φ (fixedSphereIncl (ρ.comp H.subtype) x))
  (h₁ : ∀ x, (f (x, 1) : V) = ψ (fixedSphereIncl (ρ.comp H.subtype) x))

include hfree hdim hφ hψ hbφ hbψ hb hf h₀ h₁

/-- **Case of Lemma 3.8 for a prescribed H-fixed cylinder and normal map.**
All zeros inherited from the H-fixed cylinder have the given model. -/
theorem lemma_3_8_subgroup_prescribed (w : C(D, T))
    (hw : ∀ (g : G) (x y : D), ρ g x.val.val = y.val.val →
      μ g (w x).val.val = (w y).val.val) :
    ∃ F : C(S × I, V), (∀ g x t, F (orthogonalSphereMap ρ g x, t) = μ g (F (x, t))) ∧
      IsSemifreeCylinder (n := n) R W φ ψ f F ∧
      ∀ p, f p = 0 → F =ᶠ[𝓝 (fixedSphereIncl R p.1, p.2)] normalModel R W f hb w := by
  refine exists_cylinder_of_subaction_model (n := n) ρ μ hdim φ ψ hφ hψ hbφ hbψ H.subtype
    (mem_subgroupFixed_translate ρ H) hfree f h₀ h₁ (normalModel R W f hb w)
    (subgroupNormalModel_equivariant ρ μ H f hb w (quotientCylinder_equivariant ρ μ H f hf) hw)
    (normalModel_norm_le R W f hb w) (normalModel_fixed R W f hb w) ?_
  intro p _ _
  exact Eventually.of_forall fun q hq => by
    obtain ⟨x, hx, -⟩ := (normalModel_eq_zero_iff R W f hb w q).mp hq
    exact ⟨x, hx⟩

/-- The zero-free side requires no inequality on the normal ranks. -/
theorem exists_subgroupCylinder_of_nonzero (hno : ¬ ∃ p, f p = 0) :
    ∃ F : C(S × I, V), (∀ g x t, F (orthogonalSphereMap ρ g x, t) = μ g (F (x, t))) ∧
      IsSemifreeCylinder (n := n) R W φ ψ f F := by
  let A := fixedModel R W f hb
  have hz (p : S × I) (hp : p.1 ∈ range (fixedSphereIncl R)) (he : A p = 0) :
      ∀ᶠ q in 𝓝 p, A q = 0 → q.1 ∈ range (fixedSphereIncl R) := by
    obtain ⟨x, hx⟩ := hp
    have heq : (fixedSphereIncl R x, p.2) = p := Prod.ext hx rfl
    exact (hno ⟨(x, p.2), Submodule.coe_eq_zero.mp ((fixedModel_fixed R W f hb x p.2).symm.trans
      ((congrArg A heq).trans he))⟩).elim
  obtain ⟨F, he, hF, -⟩ := exists_cylinder_of_subaction_model (n := n) ρ μ hdim
    φ ψ hφ hψ hbφ hbψ H.subtype (mem_subgroupFixed_translate ρ H) hfree f h₀ h₁ A
    (subgroupFixedModel_equivariant ρ μ H f hb (quotientCylinder_equivariant ρ μ H f hf))
    (fixedModel_norm_le R W f hb) (fixedModel_fixed R W f hb) hz
  exact ⟨F, he, hF⟩

/-- **Case of Lemma 3.8, extension from a normal subgroup.** The normal rank
condition is needed only in the presence of prescribed zeros. -/
theorem lemma_3_8_subgroup (hn : (∃ p, f p = 0) → finrank ℝ ↥Pᗮ ≤ finrank ℝ ↥Qᗮ) :
    ∃ F : C(S × I, V), (∀ g x t, F (orthogonalSphereMap ρ g x, t) = μ g (F (x, t))) ∧
      IsSemifreeCylinder (n := n) R W φ ψ f F ∧ HasNormalGerms R W f hb F := by
  by_cases hz : ∃ p, f p = 0
  · obtain ⟨w, hw⟩ := exists_subgroupDirection ρ μ H hfree (hn hz)
    obtain ⟨F, he, hF, hg⟩ := lemma_3_8_subgroup_prescribed (n := n) ρ μ H hfree hdim
      φ ψ hφ hψ hbφ hbψ f hb hf h₀ h₁ w hw
    exact ⟨F, he, hF, fun _ => ⟨w, fun g => hw g.val, hg⟩⟩
  obtain ⟨F, he, hF⟩ := exists_subgroupCylinder_of_nonzero (n := n) ρ μ H hfree hdim
    φ ψ hφ hψ hbφ hbψ f hb hf h₀ h₁ hz
  exact ⟨F, he, hF, fun h => (hz h).elim⟩

end KushkuleyBalanov
