module

public import KushkuleyBalanov.Chapter3.SubgroupCylinder
public import KushkuleyBalanov.Chapter3.RestrictModel
public import KushkuleyBalanov.Chapter3.NestedModel

/-!
# Chapter 3. Cylinder extension along a chain of stabilizers

The H-fixed sphere carries a semifree quotient action. Zeros of its cylinder
map on the quotient-free part require equal H-fixed ranks. In strict deficit
every zero lies on the full fixed cylinder. We can then extend the full fixed
normal model directly and correct its restriction without changing those germs.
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
local notation "U" => fixedQuotient ρ H
local notation "Y" => fixedQuotient μ H
local notation "A" => sphereFixedSpace U
local notation "Z" => sphereFixedSpace Y
local notation "C₀" => sphere (0 : A) 1

variable [Finite G] [FiniteDimensional ℝ V] {n m : ℕ}
  [hd : Fact (finrank ℝ E = n + 1)]
  [hp : Fact (finrank ℝ (sphereFixedSpace (ρ.comp H.subtype)) = m + 1)]
  (hs : letI := orthogonalSphereMulAction ρ
        ∀ x : sphere (0 : E) 1,
          stabilizer G x = ⊤ ∨ stabilizer G x = H ∨ stabilizer G x = ⊥)
  (hdim : finrank ℝ E ≤ finrank ℝ V)
  (φ ψ : C(sphere (0 : E) 1, V)) (hφ : ∀ g x, φ (orthogonalSphereMap ρ g x) = μ g (φ x))
  (hψ : ∀ g x, ψ (orthogonalSphereMap ρ g x) = μ g (ψ x))
  (hbφ : ∀ x, ‖φ x‖ = 1) (hbψ : ∀ x, ‖ψ x‖ = 1)

local notation "φH" => fixedEnd R W φ (fun h => hφ (Subtype.val h))
local notation "ψH" => fixedEnd R W ψ (fun h => hψ (Subtype.val h))

variable (f : C(sphere (0 : sphereFixedSpace (ρ.comp H.subtype)) 1 × I,
    sphereFixedSpace (μ.comp H.subtype)))
  (d : C(sphere (0 : sphereFixedSpace (fixedQuotient ρ H)) 1 × I,
    sphereFixedSpace (fixedQuotient μ H))) (hb : ∀ p, ‖d p‖ ≤ 1)

local notation "δ" => ambientFixedMap ρ μ H d
local notation "hδ" => ambientFixedMap_norm_le ρ μ H d hb

include hs hdim hbφ hbψ

/-- **Case of Lemma 3.8 for a chain with strict inequality at the middle subgroup.**
The direction map on the smaller normal sphere extends across a free complement.
No dimension inequality between the two H-moving summands is needed. -/
theorem lemma_3_8_chain_deficit (hmid : finrank ℝ P < finrank ℝ Q)
    (hm : IsSemifreeCylinder (n := m) U Y φH ψH d f)
    (hg : HasNormalGerms U Y d hb f)
    (htop : (∃ p, d p = 0) → finrank ℝ (sphereFixedSpace ρ) = finrank ℝ (sphereFixedSpace μ)) :
    ∃ F : C(S × I, V), (∀ g x t, F (orthogonalSphereMap ρ g x, t) = μ g (F (x, t))) ∧
      IsSemifreeCylinder (n := n) R W φ ψ f F ∧ HasNormalGerms ρ μ δ hδ F := by
  have hf := free_off_subgroupFixed ρ H hs
  have h₀ (x) : (f (x, 0) : V) = φ (fixedSphereIncl R x) := congrArg Subtype.val (hm.left x)
  have h₁ (x) : (f (x, 1) : V) = ψ (fixedSphereIncl R x) := congrArg Subtype.val (hm.right x)
  have hz (p) (h : f p = 0) :
      ∃ z : C₀ × I, d z = 0 ∧ (fixedSphereIncl U z.1, z.2) = p := by
    have he : p ∈ f ⁻¹' {0} := h
    rw [IsSemifreeCylinder.zeroSet_of_lt U Y φH ψH d hm hmid] at he
    exact he
  by_cases hn : ∃ p, d p = 0
  · obtain ⟨u, hu, hfu⟩ := hg hn
    obtain ⟨v, hv, hvu⟩ := extend_chainDirection ρ μ H hs hdim (htop hn) u hu
    let M := normalModel ρ μ δ hδ v
    let r := normalModel U Y d hb u
    have hM (p) (hpM : M p = 0) : p.1 ∈ range (fixedSphereIncl R) := by
      obtain ⟨x, hx, -⟩ := (normalModel_eq_zero_iff ρ μ δ hδ v p).mp hpM
      exact ⟨fixedSphereIncl U ((ambientFixedSphereEquiv ρ H).symm x), hx⟩
    have hr (p) (hp' : f p = 0) : f =ᶠ[𝓝 p] r := by
      obtain ⟨z, hd', rfl⟩ := hz p hp'
      exact hfu z hd'
    obtain ⟨F, he, hF, hnear⟩ := exists_cylinder_of_restriction (n := n) ρ μ H hf hdim
      φ ψ hφ hψ hbφ hbψ f hm.bound hm.equivariant h₀ h₁ M
      (normalModel_equivariant ρ μ δ hδ v hv) (normalModel_norm_le ρ μ δ hδ v) hM
      r (normalModel_restrict ρ μ H d hb u v hvu) hr
    refine ⟨F, he, hF, fun _ => ⟨v, hv, ?_⟩⟩
    rintro ⟨x, t⟩ hx
    obtain ⟨y, rfl⟩ := (ambientFixedSphereEquiv ρ H).surjective x
    have hy := (ambientFixedMap_eq_zero_iff ρ μ H d y t).mp hx
    exact hnear (fixedSphereIncl U y, t) ((hm.fixed y t).trans (Submodule.coe_eq_zero.mpr hy))
  have hno : ¬ ∃ p, f p = 0 := by
    rintro ⟨p, h⟩
    obtain ⟨z, h', -⟩ := hz p h
    exact hn ⟨z, h'⟩
  obtain ⟨F, he, hF⟩ := exists_subgroupCylinder_of_nonzero (n := n) ρ μ H hf hdim
    φ ψ hφ hψ hbφ hbψ f hm.bound hm.equivariant h₀ h₁ hno
  refine ⟨F, he, hF, ?_⟩
  rintro ⟨⟨x, t⟩, hx⟩
  obtain ⟨y, rfl⟩ := (ambientFixedSphereEquiv ρ H).surjective x
  exact (hn ⟨(y, t), (ambientFixedMap_eq_zero_iff ρ μ H d y t).mp hx⟩).elim

omit hs hdim hbφ hbψ

variable {l : ℕ}

/-- Three restrictions of a single cylinder map. Each free part is regular.
The maps have common normal germs for the full fixed set, and also for the
intermediate fixed set in equal intermediate ranks. -/
structure IsChainCylinder (l : ℕ)
    [Fact (finrank ℝ (sphereFixedSpace (fixedQuotient ρ H)) = l + 1)]
    (F : C(S × I, V)) : Prop where
  equivariant : ∀ g x t, F (orthogonalSphereMap ρ g x, t) = μ g (F (x, t))
  outer : IsSemifreeCylinder (n := n) R W φ ψ f F
  middle : IsSemifreeCylinder (n := m) U Y φH ψH d f
  regular : RegularCylinderOff (EuclideanSpace ℝ (Fin l)) ∅ d
  innerGerms : HasNormalGerms U Y d hb f
  outerGerms : finrank ℝ P = finrank ℝ Q → HasNormalGerms R W f middle.bound F
  ambientGerms : HasNormalGerms ρ μ δ hδ F

section Properties

variable [Fact (finrank ℝ (sphereFixedSpace (fixedQuotient ρ H)) = l + 1)]
  {F : C(sphere (0 : E) 1 × I, V)}

omit [Finite G] [FiniteDimensional ℝ V] in
/-- The outer extension restricts to the original fixed data under the
isometry identifying the fixed vectors of the two actions. -/
theorem IsChainCylinder.fixed
    (c : IsChainCylinder (n := n) (m := m) ρ μ H φ ψ hφ hψ f d hb l F)
    (x : sphere (0 : sphereFixedSpace ρ) 1) (t : I) :
    F (fixedSphereIncl ρ x, t) = (δ (x, t) : V) := by
  obtain ⟨y, rfl⟩ := (ambientFixedSphereEquiv ρ H).surjective x
  rw [fixedSphereIncl_ambientFixedSphereEquiv, c.outer.fixed, c.middle.fixed]
  rfl

omit [Finite G] [FiniteDimensional ℝ V] in
/-- The zero set consists of three finite parts, over the full fixed
sphere, over the points of exact intermediate type and over the free part. -/
theorem IsChainCylinder.zeroSet
    (c : IsChainCylinder (n := n) (m := m) ρ μ H φ ψ hφ hψ f d hb l F) :
    F ⁻¹' {0} =
      Prod.map (fixedSphereIncl R) id ''
        (Prod.map (fixedSphereIncl U) id '' (d ⁻¹' {0}) ∪
          {p | p.1 ∉ range (fixedSphereIncl U) ∧ f p = 0}) ∪
      {p | p.1 ∉ range (fixedSphereIncl R) ∧ F p = 0} := by
  rw [IsSemifreeCylinder.zeroSet R W φ ψ f c.outer,
    IsSemifreeCylinder.zeroSet U Y φH ψH d c.middle]

omit [Finite G] [FiniteDimensional ℝ V] in
theorem IsChainCylinder.finite
    (c : IsChainCylinder (n := n) (m := m) ρ μ H φ ψ hφ hψ f d hb l F) :
    (F ⁻¹' {0}).Finite := by
  apply IsSemifreeCylinder.finite R W φ ψ f c.outer
  apply IsSemifreeCylinder.finite U Y φH ψH d c.middle
  exact c.regular.1.subset fun _ h => ⟨notMem_empty _, h⟩

end Properties

variable [hl : Fact (finrank ℝ (sphereFixedSpace (fixedQuotient ρ H)) = l + 1)]

include hs hdim hbφ hbψ

/-- **Case of Lemma 3.8, last extension for three stabilizers.** The middle map
can be prescribed. The normal model at every full fixed zero is obtained
either by extending the inner direction or by combining two cones. -/
theorem lemma_3_8_chain_relative (hmid : finrank ℝ P ≤ finrank ℝ Q)
    (htop : finrank ℝ (sphereFixedSpace ρ) ≤ finrank ℝ (sphereFixedSpace μ))
    (hm : IsSemifreeCylinder (n := m) U Y φH ψH d f)
    (hg : HasNormalGerms U Y d hb f)
    (hr : RegularCylinderOff (EuclideanSpace ℝ (Fin l)) ∅ d) :
    ∃ F : C(S × I, V), IsChainCylinder (n := n) (m := m) ρ μ H φ ψ hφ hψ f d hb l F := by
  rcases hmid.eq_or_lt with heq | hlt
  · have hnormal : finrank ℝ ↥Pᗮ ≤ finrank ℝ ↥Qᗮ := by
      have := (P).finrank_add_finrank_orthogonal
      have := (Q).finrank_add_finrank_orthogonal
      omega
    have hf := free_off_subgroupFixed ρ H hs
    obtain ⟨w, hw⟩ := exists_subgroupDirection ρ μ H hf hnormal
    have h₀ (x) : (f (x, 0) : V) = φ (fixedSphereIncl R x) :=
      congrArg Subtype.val (hm.left x)
    have h₁ (x) : (f (x, 1) : V) = ψ (fixedSphereIncl R x) :=
      congrArg Subtype.val (hm.right x)
    obtain ⟨F, he, hF, hwF⟩ := lemma_3_8_subgroup_prescribed (n := n) ρ μ H hf hdim
      φ ψ hφ hψ hbφ hbψ f hm.bound hm.equivariant h₀ h₁ w hw
    refine ⟨F, he, hF, hm, hr, hg, fun _ _ => ⟨w, fun g => hw g.val, hwF⟩, ?_⟩
    rintro ⟨⟨x, t⟩, hx⟩
    obtain ⟨y, rfl⟩ := (ambientFixedSphereEquiv ρ H).surjective x
    obtain ⟨u, hu, hfu⟩ := hg ⟨(y, t), (ambientFixedMap_eq_zero_iff ρ μ H d y t).mp hx⟩
    obtain ⟨v, hv, hvu⟩ := exists_nestedDirection ρ μ H d hb u hu w hw
    refine ⟨v, hv, ?_⟩
    rintro ⟨a, s⟩ ha
    obtain ⟨b, rfl⟩ := (ambientFixedSphereEquiv ρ H).surjective a
    have hdb := (ambientFixedMap_eq_zero_iff ρ μ H d b s).mp ha
    have hfb := (hm.fixed b s).trans (Submodule.coe_eq_zero.mpr hdb)
    have hfix := fixedModel_congr_germ R W f _ hm.bound (normalModel_norm_le U Y d hb u)
      (fixedSphereIncl U b) s (hfu (b, s) hdb)
    rw [← hvu]
    refine (hwF (fixedSphereIncl U b, s) hfb).trans ?_
    filter_upwards [hfix] with q hq
    exact congrArg (· + _) hq
  have hforced (h : ∃ p, d p = 0) :
      finrank ℝ (sphereFixedSpace ρ) = finrank ℝ (sphereFixedSpace μ) := by
    refine htop.eq_or_lt.resolve_right fun h' => ?_
    have hlt' : finrank ℝ (EuclideanSpace ℝ (Fin l)) + 1 < finrank ℝ Z := by
      rwa [finrank_euclideanSpace_fin, ← hl.out, fixedQuotient_finrank, fixedQuotient_finrank]
    exact hr.2.1 hlt' h.choose h.choose_spec
  obtain ⟨F, he, hF, hv⟩ := lemma_3_8_chain_deficit (n := n) (m := m) ρ μ H hs hdim
    φ ψ hφ hψ hbφ hbψ f d hb hlt hm hg hforced
  exact ⟨F, he, hF, hm, hr, hg, fun h => (hlt.ne h).elim, hv⟩

/-- **Case of Lemma 3.8 for three stabilizers on a representation sphere.**
The source stabilizers lie in the chain 1 ≤ H ≤ G. The dimension bounds
at these three groups suffice for an extension of arbitrary equivariant
sphere-valued ends with finitely many zeros and compatible normal models. -/
theorem lemma_3_8_three_stabilizers
    (hmid : finrank ℝ P ≤ finrank ℝ Q)
    (htop : finrank ℝ (sphereFixedSpace ρ) ≤ finrank ℝ (sphereFixedSpace μ)) :
    ∃ (F : C(S × I, V)) (f : C(B × I, Q)) (d : C(C₀ × I, Z)) (hb : ∀ p, ‖d p‖ ≤ 1),
      IsChainCylinder (n := n) (m := m) ρ μ H φ ψ hφ hψ f d hb l F ∧ (F ⁻¹' {0}).Finite := by
  have hq : finrank ℝ A ≤ finrank ℝ Z := by
    rwa [fixedQuotient_finrank, fixedQuotient_finrank]
  obtain ⟨g, a, ha, hm, -, hr, hg⟩ := lemma_3_8_semifree (n := m) (m := l) U Y
    (fixedQuotient_semifree ρ H hs) hmid hq φH ψH
    (fixedEnd_quotient ρ μ H φ hφ) (fixedEnd_quotient ρ μ H ψ hψ)
    (fun x => hbφ (fixedSphereIncl R x)) (fun x => hbψ (fixedSphereIncl R x))
  obtain ⟨F, hF⟩ := lemma_3_8_chain_relative (n := n) (m := m) (l := l) ρ μ H hs hdim
    φ ψ hφ hψ hbφ hbψ g a ha hmid htop hm hg hr
  exact ⟨F, g, a, ha, hF, IsChainCylinder.finite ρ μ H φ ψ hφ hψ g a ha hF⟩

end KushkuleyBalanov
