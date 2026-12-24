module

public import KushkuleyBalanov.Chapter3.SubgroupModel
public import KushkuleyBalanov.Chapter3.NormalCoordinates
public import KushkuleyBalanov.Chapter3.SemifreeExtension

/-!
# Chapter 3. Lifting a correction of a fixed cylinder

Two maps on a fixed cylinder that agree near a point have homogeneous
extensions agreeing near that point in the ambient cylinder. Extending the
difference therefore changes the fixed restriction without changing the
prescribed local models at its zeros.
-/

@[expose] public section

noncomputable section

open Metric Set Submodule Module Filter Topology TauCeti TopComb TopComb.SphereTube
open scoped unitInterval RealInnerProductSpace

namespace KushkuleyBalanov

variable {G : Type*} [Group G] {E V : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* E ≃ₗᵢ[ℝ] E) (μ : G →* V ≃ₗᵢ[ℝ] V)

/-- Equality of germs lifts from the zero section of the normal chart. -/
theorem fixedModel_congr_germ
    (f d : C(sphere (0 : sphereFixedSpace ρ) 1 × I, sphereFixedSpace μ))
    (hb : ∀ p, ‖f p‖ ≤ 1) (hd : ∀ p, ‖d p‖ ≤ 1)
    (x : sphere (0 : sphereFixedSpace ρ) 1) (t : I)
    (hg : f =ᶠ[𝓝 (x, t)] d) :
    fixedModel ρ μ f hb =ᶠ[𝓝 (fixedSphereIncl ρ x, t)] fixedModel ρ μ d hd := by
  let y := ((x, t), (0 : ↥(sphereFixedSpace ρ)ᗮ))
  rw [← normalCylinderChart_zero ρ x t,
    ← (isOpenEmbedding_normalCylinderChart ρ).map_nhds_eq]
  change ∀ᶠ p in 𝓝 y, fixedModel ρ μ f hb (normalCylinderChart ρ p) =
    fixedModel ρ μ d hd (normalCylinderChart ρ p)
  filter_upwards [hg.comp_tendsto (continuous_fst.tendsto y)] with p hp
  have hl : 0 ≤ ‖p.1.1.val.val + p.2.val‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  change f p.1 = d p.1 at hp
  simp only [fixedModel, normalCylinderChart, ContinuousMap.coe_mk, normalChart_fst,
    sphereCone_smul_coe hl, ContinuousMap.smul_apply, ContinuousMap.curry_apply, hp]

variable (H : Subgroup G) [H.Normal]

local notation "R" => ρ.comp H.subtype
local notation "W" => μ.comp H.subtype
local notation "P" => sphereFixedSpace R
local notation "Q" => sphereFixedSpace W
local notation "S" => sphere (0 : E) 1
local notation "B" => sphere (0 : P) 1

omit [FiniteDimensional ℝ E] in
/-- Restriction of a G-map to the H-fixed sphere intertwines the quotient actions. -/
theorem fixedEnd_quotient (φ : C(S, V))
    (hφ : ∀ g x, φ (orthogonalSphereMap ρ g x) = μ g (φ x))
    (q : G ⧸ H) (x : B) :
    fixedEnd R W φ (fun h => hφ h.val) (orthogonalSphereMap (fixedQuotient ρ H) q x) =
      fixedQuotient μ H q (fixedEnd R W φ (fun h => hφ h.val) x) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact Subtype.ext (hφ g (fixedSphereIncl R x))

omit [FiniteDimensional ℝ E] in
/-- Express quotient equivariance as an equality in the ambient vector space. -/
theorem quotientCylinder_equivariant (f : C(B × I, Q))
    (hf : ∀ q x t, f (orthogonalSphereMap (fixedQuotient ρ H) q x, t) =
      fixedQuotient μ H q (f (x, t))) (g : G) (x y : B)
    (h : ρ g x.val.val = y.val.val) (t : I) :
    μ g (f (x, t)).val = (f (y, t)).val := by
  have he : orthogonalSphereMap (fixedQuotient ρ H) (QuotientGroup.mk g) x = y :=
    Subtype.ext (Subtype.ext h)
  rw [← he]
  exact congrArg Subtype.val (hf (QuotientGroup.mk g) x t).symm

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

include hfree hdim hφ hψ hbφ hbψ hb hf h₀ h₁ in
/-- Extend a prescribed middle cylinder f, keeping an ambient model A
that agrees on the middle cylinder only near the zeros of f. This permits
a model built over a smaller fixed set. -/
theorem exists_cylinder_of_restriction
    (A : C(S × I, V)) (he : ∀ g x t, A (orthogonalSphereMap ρ g x, t) = μ g (A (x, t)))
    (ha : ∀ p, ‖A p‖ ≤ 1) (hz : ∀ p, A p = 0 → p.1 ∈ range (fixedSphereIncl R))
    (r : C(B × I, Q)) (hr : ∀ x t, A (fixedSphereIncl R x, t) = (r (x, t) : V))
    (hg : ∀ p, f p = 0 → f =ᶠ[𝓝 p] r) :
    ∃ F : C(S × I, V), (∀ g x t, F (orthogonalSphereMap ρ g x, t) = μ g (F (x, t))) ∧
      IsSemifreeCylinder (n := n) R W φ ψ f F ∧
      ∀ p, f p = 0 → F =ᶠ[𝓝 (fixedSphereIncl R p.1, p.2)] A := by
  have hrb (p) : ‖r p‖ ≤ 1 := by
    have h := ha (fixedSphereIncl R p.1, p.2)
    rw [hr] at h
    exact h
  have hre (g : G) (x y : B) (h : ρ g x.val.val = y.val.val) (t : I) :
      μ g (r (x, t)).val = (r (y, t)).val := by
    rw [← hr, ← hr, ← he, show orthogonalSphereMap ρ g (fixedSphereIncl R x) =
      fixedSphereIncl R y from Subtype.ext h]
  let C₀ := fixedModel R W f hb
  let C₁ := fixedModel R W r hrb
  let K := A + (C₀ - C₁)
  let M : C(S × I, V) := ⟨fun p => FrProd.ballRetract (K p),
    FrProd.continuous_ballRetract.comp K.continuous⟩
  have hM (g) (x) (t) : M (orthogonalSphereMap ρ g x, t) = μ g (M (x, t)) := by
    have hk : K (orthogonalSphereMap ρ g x, t) = μ g (K (x, t)) := by
      simp only [K, C₀, C₁, ContinuousMap.add_apply, ContinuousMap.sub_apply, he, map_add, map_sub,
        subgroupFixedModel_equivariant ρ μ H f hb (quotientCylinder_equivariant ρ μ H f hf),
        subgroupFixedModel_equivariant ρ μ H r hrb hre]
    change FrProd.ballRetract (K _) = μ g (FrProd.ballRetract (K _))
    rw [hk, FrProd.ballRetract, FrProd.ballRetract, (μ g).norm_map, map_smul]
  have hfix (x) (t) : M (fixedSphereIncl R x, t) = (f (x, t) : V) := by
    have hk : K (fixedSphereIncl R x, t) = (f (x, t) : V) := by
      simp only [K, C₀, C₁, ContinuousMap.add_apply, ContinuousMap.sub_apply, hr, fixedModel_fixed]
      abel
    change FrProd.ballRetract (K _) = _
    rw [hk]
    exact FrProd.ballRetract_of_mem (mem_closedBall_zero_iff.mpr (hb _))
  have hnear (p) (hp : f p = 0) : M =ᶠ[𝓝 (fixedSphereIncl R p.1, p.2)] A := by
    filter_upwards [fixedModel_congr_germ R W f r hb hrb p.1 p.2 (hg p hp)] with q hq
    change C₀ q = C₁ q at hq
    change FrProd.ballRetract (A q + (C₀ q - C₁ q)) = A q
    rw [hq, sub_self, add_zero]
    exact FrProd.ballRetract_of_mem (mem_closedBall_zero_iff.mpr (ha q))
  have hiso (p : S × I) (h : p.1 ∈ range (fixedSphereIncl R)) (hp : M p = 0) :
      ∀ᶠ q in 𝓝 p, M q = 0 → q.1 ∈ range (fixedSphereIncl R) := by
    rcases p with ⟨x, t⟩
    obtain ⟨y, rfl⟩ := show x ∈ range (fixedSphereIncl R) from h
    have hfy := Submodule.coe_eq_zero.mp ((hfix y t).symm.trans hp)
    filter_upwards [hnear (y, t) hfy] with q heq
    exact fun hq => hz _ (heq.symm.trans hq)
  obtain ⟨F, hF, hS, hFM⟩ := exists_cylinder_of_subaction_model (n := n) ρ μ hdim
    φ ψ hφ hψ hbφ hbψ H.subtype (mem_subgroupFixed_translate ρ H) hfree f h₀ h₁ M hM
    (fun _ => mem_closedBall_zero_iff.mp (FrProd.ballRetract_mem _)) hfix hiso
  exact ⟨F, hF, hS, fun p hp => (hFM p hp).trans (hnear p hp)⟩

end KushkuleyBalanov
