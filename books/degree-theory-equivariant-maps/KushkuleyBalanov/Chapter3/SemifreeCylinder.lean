module

public import KushkuleyBalanov.Chapter3.CylinderModel
public import KushkuleyBalanov.Chapter3.NormalModel
public import KushkuleyBalanov.Chapter3.StratumProduct

/-!
# Chapter 3. Prescribed normal germs on a semifree cylinder

An equivariant map on the moving spheres gives a conical extension of
the data on the fixed cylinder. After changing its ends and perturbing
on the free part, the same normal map works near every fixed zero.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Module Metric MulAction Submodule TopComb
open scoped Manifold ContDiff unitInterval RealInnerProductSpace

namespace KushkuleyBalanov

variable {G : Type*} [Group G] [Finite G] {E V : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (ρ : G →* E ≃ₗᵢ[ℝ] E) (μ : G →* V ≃ₗᵢ[ℝ] V)

local notation "P" => sphereFixedSpace ρ
local notation "Q" => sphereFixedSpace μ
local notation "S" => sphere (0 : E) 1
local notation "B" => sphere (0 : P) 1
local notation "D" => sphere (0 : ↥Pᗮ) 1
local notation "T" => sphere (0 : ↥Qᗮ) 1

variable {n : ℕ} [hd : Fact (finrank ℝ E = n + 1)]
  (hs : letI := orthogonalSphereMulAction ρ
        IsSemifreeAction G (sphere (0 : E) 1))
  (hdim : finrank ℝ E ≤ finrank ℝ V)
  (φ ψ : C(sphere (0 : E) 1, V))
  (hφ : ∀ g x, φ (orthogonalSphereMap ρ g x) = μ g (φ x))
  (hψ : ∀ g x, ψ (orthogonalSphereMap ρ g x) = μ g (ψ x))
  (hbφ : ∀ x, ‖φ x‖ = 1) (hbψ : ∀ x, ‖ψ x‖ = 1)
  (f : C(sphere (0 : sphereFixedSpace ρ) 1 × I, sphereFixedSpace μ)) (hb : ∀ p, ‖f p‖ ≤ 1)
  (h₀ : ∀ x, (f (x, 0) : V) = φ (fixedSphereIncl ρ x))
  (h₁ : ∀ x, (f (x, 1) : V) = ψ (fixedSphereIncl ρ x))

/-- The cylinder equation with prescribed ends and fixed restriction, and
regular zeros on the free part, including avoidance in strict deficit. -/
structure IsSemifreeCylinder (F : C(S × I, V)) : Prop where
  equivariant : ∀ g x t, F (orthogonalSphereMap ρ g x, t) = μ g (F (x, t))
  left : ∀ x, F (x, 0) = φ x
  right : ∀ x, F (x, 1) = ψ x
  bound : ∀ p, ‖F p‖ ≤ 1
  fixed : ∀ x t, F (fixedSphereIncl ρ x, t) = (f (x, t) : V)
  regular : RegularCylinderOff (EuclideanSpace ℝ (Fin n)) (range (fixedSphereIncl ρ)) F

include hdim hφ hψ hbφ hbψ in
/-- Adjoin a free complement to the cylinder over the fixed points of a
subgroup action. The extension retains the larger group symmetry as well
as the model at all zeros of the prescribed cylinder. -/
theorem exists_cylinder_of_subaction_model {J : Type*} [Group J] (ι : J →* G)
    (hi : ∀ g x, x ∈ sphereFixedSpace (ρ.comp ι) → ρ g x ∈ sphereFixedSpace (ρ.comp ι))
    (hf : ∀ x : S, x.val ∉ sphereFixedSpace (ρ.comp ι) → ∀ g, ρ g x.val = x.val → g = 1)
    (d : C(sphere (0 : sphereFixedSpace (ρ.comp ι)) 1 × I, sphereFixedSpace (μ.comp ι)))
    (hleft : ∀ x, (d (x, 0) : V) = φ (fixedSphereIncl (ρ.comp ι) x))
    (hright : ∀ x, (d (x, 1) : V) = ψ (fixedSphereIncl (ρ.comp ι) x))
    (A : C(S × I, V)) (he : ∀ g x t, A (orthogonalSphereMap ρ g x, t) = μ g (A (x, t)))
    (ha : ∀ p, ‖A p‖ ≤ 1)
    (hh : ∀ x t, A (fixedSphereIncl (ρ.comp ι) x, t) = (d (x, t) : V))
    (hz : ∀ p, p.1 ∈ range (fixedSphereIncl (ρ.comp ι)) → A p = 0 →
      ∀ᶠ q in 𝓝 p, A q = 0 → q.1 ∈ range (fixedSphereIncl (ρ.comp ι))) :
    ∃ F : C(S × I, V), (∀ g x t, F (orthogonalSphereMap ρ g x, t) = μ g (F (x, t))) ∧
      IsSemifreeCylinder (n := n) (ρ.comp ι) (μ.comp ι) φ ψ d F ∧
      ∀ p, d p = 0 → F =ᶠ[𝓝 (fixedSphereIncl (ρ.comp ι) p.1, p.2)] A := by
  let _ := orthogonalSphereMulAction ρ
  let τ := MulAction.toPermHom G S
  have hτ (g : G) : ContMDiff (𝓡 n) (𝓡 n) ∞ (τ g) :=
    ((ρ g).contDiff.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere
      (fun x => (τ g x).property)
  let N := range (fixedSphereIncl (ρ.comp ι))
  have hc : IsClosed N := (isCompact_range (fixedSphereIncl (ρ.comp ι)).continuous).isClosed
  have hN (g : G) (x) (hx : x ∈ N) : τ g x ∈ N :=
    (mem_range_fixedSphereIncl (ρ.comp ι) _).mpr
      (hi g _ ((mem_range_fixedSphereIncl (ρ.comp ι) x).mp hx))
  have hfree (x) (hx : x ∉ N) (g) (hg : τ g x = x) : g = 1 :=
    hf x (mt (mem_range_fixedSphereIncl (ρ.comp ι) x).mpr hx) g (congrArg Subtype.val hg)
  have hv : finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 ≤ finrank ℝ V := by
    rw [finrank_euclideanSpace_fin, ← hd.out]
    exact hdim
  have ha₀ : ∀ x ∈ N, A (x, 0) = φ x := by
    rintro _ ⟨x, rfl⟩
    exact (hh x 0).trans (hleft x)
  have ha₁ : ∀ x ∈ N, A (x, 1) = ψ x := by
    rintro _ ⟨x, rfl⟩
    exact (hh x 1).trans (hright x)
  obtain ⟨F, hF, hF₀, hF₁, hFb, hFN, hnear, hreg⟩ :=
    lemma_3_8_cylinder_model τ hτ (orthogonalLinearRep μ) (fun g => (μ g).norm_map)
      hv hc hN hfree φ ψ hφ hψ hbφ hbψ A he ha ha₀ ha₁ hz
  refine ⟨F, hF, ⟨fun g => hF (ι g), hF₀, hF₁, hFb,
    fun x t => (hFN _ (mem_range_self x)).trans (hh x t),
    hreg⟩, fun p hp => hnear _ (mem_range_self p.1) ?_⟩
  rw [hh, show d (p.1, p.2) = 0 from hp, Submodule.coe_zero]

include hs hdim hφ hψ hbφ hbψ h₀ h₁ in
/-- A model need only be isolating near the prescribed zeros. -/
theorem exists_semifreeCylinder_of_model
    (A : C(S × I, V)) (he : ∀ g x t, A (orthogonalSphereMap ρ g x, t) = μ g (A (x, t)))
    (ha : ∀ p, ‖A p‖ ≤ 1)
    (hh : ∀ x t, A (fixedSphereIncl ρ x, t) = (f (x, t) : V))
    (hz : ∀ p, p.1 ∈ range (fixedSphereIncl ρ) → A p = 0 →
      ∀ᶠ q in 𝓝 p, A q = 0 → q.1 ∈ range (fixedSphereIncl ρ)) :
    ∃ F : C(S × I, V), IsSemifreeCylinder (n := n) ρ μ φ ψ f F ∧
      ∀ p : B × I, f p = 0 → F =ᶠ[𝓝 (fixedSphereIncl ρ p.1, p.2)] A := by
  let _ := orthogonalSphereMulAction ρ
  have hf (x : S) (hx : x.val ∉ P) (g : G) (hg : ρ g x.val = x.val) : g = 1 := by
    rcases hs x with ht | ht
    · exact (hx (fun k =>
        congrArg Subtype.val (mem_stabilizer_iff.mp
          (show k ∈ stabilizer G x by rw [ht]; exact Subgroup.mem_top _)))).elim
    · have h : g ∈ stabilizer G x := mem_stabilizer_iff.mpr (Subtype.ext hg)
      rwa [ht, Subgroup.mem_bot] at h
  have hi (g : G) (x : E) (hx : x ∈ P) : ρ g x ∈ P := by rwa [hx g]
  obtain ⟨F, -, hF, hg⟩ := exists_cylinder_of_subaction_model (n := n) ρ μ hdim φ ψ hφ hψ hbφ hbψ
    (MonoidHom.id G) hi hf f h₀ h₁ A he ha hh hz
  exact ⟨F, hF, hg⟩

include hs hdim hφ hψ hbφ hbψ h₀ h₁ in
/-- **Case of Lemma 3.8 for semifree actions with a prescribed normal map.**
The germ at every fixed zero is exactly the conical model. -/
theorem lemma_3_8_semifree_prescribed (u : C(D, T))
    (hu : ∀ (g : G) (x y : D), ρ g x.val.val = y.val.val →
      μ g (u x).val.val = (u y).val.val) :
    ∃ F : C(S × I, V), IsSemifreeCylinder (n := n) ρ μ φ ψ f F ∧
      ∀ p : B × I, f p = 0 →
        F =ᶠ[𝓝 (fixedSphereIncl ρ p.1, p.2)] normalModel ρ μ f hb u := by
  refine exists_semifreeCylinder_of_model ρ μ hs hdim φ ψ hφ hψ hbφ hbψ f h₀ h₁
    (normalModel ρ μ f hb u) (normalModel_equivariant ρ μ f hb u hu)
    (normalModel_norm_le ρ μ f hb u) (normalModel_fixed ρ μ f hb u) ?_
  intro p _ _
  exact Eventually.of_forall fun q hq => by
    obtain ⟨x, hx, -⟩ := (normalModel_eq_zero_iff ρ μ f hb u q).mp hq
    exact ⟨x, hx⟩

variable {F : C(sphere (0 : E) 1 × I, V)}
  (h : IsSemifreeCylinder (n := n) ρ μ φ ψ f F)

omit [Finite G] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
include h in
/-- The zeros split into the image of the fixed zeros and the zeros
outside the fixed cylinder. -/
theorem IsSemifreeCylinder.zeroSet :
    F ⁻¹' {0} = Prod.map (fixedSphereIncl ρ) id '' (f ⁻¹' {0}) ∪
      {p | p.1 ∉ range (fixedSphereIncl ρ) ∧ F p = 0} := by
  ext ⟨x, t⟩
  constructor
  · intro hx
    by_cases h' : x ∈ range (fixedSphereIncl ρ)
    · obtain ⟨y, rfl⟩ := h'
      exact Or.inl ⟨(y, t), Submodule.coe_eq_zero.mp ((h.fixed y t).symm.trans hx), rfl⟩
    exact Or.inr ⟨h', hx⟩
  · rintro (⟨⟨y, s⟩, hz, he⟩ | h')
    · change (fixedSphereIncl ρ y, s) = (x, t) at he
      cases he
      exact (h.fixed y t).trans (Submodule.coe_eq_zero.mpr hz)
    exact h'.2

omit [Finite G] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
include h in
/-- If the fixed zeros are finite, the entire zero set is finite. -/
theorem IsSemifreeCylinder.finite (hf : (f ⁻¹' {0}).Finite) : (F ⁻¹' {0}).Finite := by
  rw [h.zeroSet]
  exact (hf.image _).union h.regular.1

omit [Finite G] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
include h in
/-- In strict dimension deficit the zeros consist precisely of the
prescribed zeros on the fixed cylinder. -/
theorem IsSemifreeCylinder.zeroSet_of_lt (hlt : finrank ℝ E < finrank ℝ V) :
    F ⁻¹' {0} = Prod.map (fixedSphereIncl ρ) id '' (f ⁻¹' {0}) := by
  have he : finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 < finrank ℝ V := by
    rwa [finrank_euclideanSpace_fin, ← hd.out]
  rw [h.zeroSet, union_eq_left]
  exact fun p hp => (hp.1 (h.regular.2.1 he p hp.2)).elim

end KushkuleyBalanov
