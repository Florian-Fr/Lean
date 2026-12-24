module

public import KushkuleyBalanov.Chapter3.SemifreeCylinder
public import KushkuleyBalanov.Chapter3.NormalDirection
public import KushkuleyBalanov.Chapter3.RegularCylinder

/-!
# Chapter 3. Cylinder extension for semifree orthogonal actions

First extend on the fixed sphere. If the fixed dimension inequality is
strict the fixed cylinder has no zeros. Otherwise the normal rank inequality
follows from the ambient one. A single equivariant map of normal spheres
then prescribes the germ at every fixed zero.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Module Metric Submodule
open scoped unitInterval RealInnerProductSpace

namespace KushkuleyBalanov

variable {G : Type*} [Group G] {E V : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (ρ : G →* E ≃ₗᵢ[ℝ] E) (μ : G →* V ≃ₗᵢ[ℝ] V)

local notation "P" => sphereFixedSpace ρ
local notation "Q" => sphereFixedSpace μ
local notation "S" => sphere (0 : E) 1
local notation "B" => sphere (0 : P) 1
local notation "D" => sphere (0 : ↥Pᗮ) 1
local notation "T" => sphere (0 : ↥Qᗮ) 1

/-- Restriction to the fixed sphere with values in the fixed vector space. -/
def fixedEnd (φ : C(S, V)) (hφ : ∀ g x, φ (orthogonalSphereMap ρ g x) = μ g (φ x)) :
    C(B, Q) :=
  ⟨fun x => ⟨φ (fixedSphereIncl ρ x), fun g =>
    (hφ g (fixedSphereIncl ρ x)).symm.trans
      (congrArg φ (Subtype.ext (x.val.property g)))⟩,
    (φ.continuous.comp (fixedSphereIncl ρ).continuous).subtype_mk _⟩

/-- One common normal map determines the germ at each fixed zero, if any. -/
def HasNormalGerms (f : C(B × I, Q)) (hb : ∀ p, ‖f p‖ ≤ 1) (F : C(S × I, V)) : Prop :=
  (∃ p, f p = 0) → ∃ u : C(D, T),
    (∀ (g : G) (x y : D), ρ g x.val.val = y.val.val → μ g (u x).val.val = (u y).val.val) ∧
    ∀ p : B × I, f p = 0 →
      F =ᶠ[𝓝 (fixedSphereIncl ρ p.1, p.2)] normalModel ρ μ f hb u

/-- Near each fixed zero the inverse image of the fixed target is exactly
the fixed cylinder. This is the local inverse image condition of Lemma 3.5. -/
theorem HasNormalGerms.eventually_mem_fixed_iff
    {f : C(B × I, Q)} {hb : ∀ p, ‖f p‖ ≤ 1} {F : C(S × I, V)}
    (h : HasNormalGerms ρ μ f hb F) (p : B × I) (hp : f p = 0) :
    ∀ᶠ q in 𝓝 (fixedSphereIncl ρ p.1, p.2), F q ∈ Q ↔ q.1.val ∈ P := by
  obtain ⟨u, -, hu⟩ := h ⟨p, hp⟩
  filter_upwards [hu p hp] with q hq
  rw [hq, normalModel_mem_fixed_iff]

variable [Finite G] {n m : ℕ} [hd : Fact (finrank ℝ E = n + 1)]
  [hp : Fact (finrank ℝ (sphereFixedSpace ρ) = m + 1)]

/-- **Case of Lemma 3.8, semifree representation spheres.** Given equivariant
sphere-valued ends, the two dimension bounds suffice for a finite zero set,
regularity on each of the two strata, avoidance in strict deficit and
compatible normal germs at all fixed zeros. The target action is arbitrary. -/
theorem lemma_3_8_semifree
    (hs : letI := orthogonalSphereMulAction ρ
          IsSemifreeAction G S)
    (hdim : finrank ℝ E ≤ finrank ℝ V) (hfix : finrank ℝ P ≤ finrank ℝ Q)
    (φ ψ : C(S, V)) (hφ : ∀ g x, φ (orthogonalSphereMap ρ g x) = μ g (φ x))
    (hψ : ∀ g x, ψ (orthogonalSphereMap ρ g x) = μ g (ψ x))
    (hbφ : ∀ x, ‖φ x‖ = 1) (hbψ : ∀ x, ‖ψ x‖ = 1) :
    ∃ (F : C(S × I, V)) (f : C(B × I, Q)) (hb : ∀ p, ‖f p‖ ≤ 1),
      IsSemifreeCylinder (n := n) ρ μ φ ψ f F ∧ (F ⁻¹' {0}).Finite ∧
      RegularCylinderOff (EuclideanSpace ℝ (Fin m)) ∅ f ∧ HasNormalGerms ρ μ f hb F := by
  have hm : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 ≤ finrank ℝ Q := by
    rwa [finrank_euclideanSpace_fin, ← hp.out]
  obtain ⟨f, h₀, h₁, hb, hf, hstrict, H, hH, hreg⟩ :=
    exists_regular_cylinder (fixedEnd ρ μ φ hφ) (fixedEnd ρ μ ψ hψ)
      (fun x => hbφ (fixedSphereIncl ρ x)) (fun x => hbψ (fixedSphereIncl ρ x)) hm
  have hr : RegularCylinderOff (EuclideanSpace ℝ (Fin m)) ∅ f :=
    ⟨hf.subset (fun _ h => h.2), fun hl p h => (hstrict hl p h).elim,
      H, hH, fun p _ => hreg p⟩
  have h₀' (x : B) : (f (x, 0) : V) = φ (fixedSphereIncl ρ x) :=
    congrArg Subtype.val (h₀ x)
  have h₁' (x : B) : (f (x, 1) : V) = ψ (fixedSphereIncl ρ x) :=
    congrArg Subtype.val (h₁ x)
  by_cases hz : ∃ p, f p = 0
  · have he : finrank ℝ P = finrank ℝ Q := by
      refine hfix.eq_or_lt.resolve_right fun hl => ?_
      exact hstrict (by rwa [finrank_euclideanSpace_fin, ← hp.out]) hz.choose hz.choose_spec
    have hnormal : finrank ℝ ↥Pᗮ ≤ finrank ℝ ↥Qᗮ := by
      have := (P).finrank_add_finrank_orthogonal
      have := (Q).finrank_add_finrank_orthogonal
      omega
    obtain ⟨u, hu⟩ := exists_normalDirection ρ μ hs hnormal
    obtain ⟨F, hF, hg⟩ := lemma_3_8_semifree_prescribed (n := n) ρ μ hs hdim
      φ ψ hφ hψ hbφ hbψ f hb h₀' h₁' u hu
    exact ⟨F, f, hb, hF, IsSemifreeCylinder.finite ρ μ φ ψ f hF hf, hr, fun _ => ⟨u, hu, hg⟩⟩
  have hno (p : S × I) (h : p.1 ∈ range (fixedSphereIncl ρ))
      (he : fixedModel ρ μ f hb p = 0) : False := by
    obtain ⟨x, hx⟩ := h
    have h' : p = (fixedSphereIncl ρ x, p.2) := Prod.ext hx.symm rfl
    rw [h', fixedModel_fixed] at he
    exact hz ⟨_, Submodule.coe_eq_zero.mp he⟩
  obtain ⟨F, hF, -⟩ := exists_semifreeCylinder_of_model (n := n) ρ μ hs hdim φ ψ
    hφ hψ hbφ hbψ f h₀' h₁' (fixedModel ρ μ f hb) (fixedModel_equivariant ρ μ f hb)
    (fixedModel_norm_le ρ μ f hb) (fixedModel_fixed ρ μ f hb) (fun p h he => (hno p h he).elim)
  exact ⟨F, f, hb, hF, IsSemifreeCylinder.finite ρ μ φ ψ f hF hf, hr, fun h => (hz h).elim⟩

end KushkuleyBalanov
