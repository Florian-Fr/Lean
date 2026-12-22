module

public import KushkuleyBalanov.Chapter3.GeneralPosition
public import KushkuleyBalanov.Chapter3.SphereTube
public import TopComb.Dimension.RegularImage
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Chapter 3. Dimension estimates for the tube retraction

For arbitrary subsets the input is a Hausdorff dimension bound. For traces
produced by transverse perturbation the bound follows from the submersion
charts and holds simultaneously for all differentiable projections.
-/

@[expose] public section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti TopComb TopComb.SphereTube
open scoped Manifold ContDiff ENNReal

namespace KushkuleyBalanov

section Perturbation

variable {G M E V ι : Type*} [Group G] [Finite G] [Finite ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [MetrizableSpace M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Lemma B with a simultaneous estimate on every differentiable image of
the traces. The same perturbation works for every choice of projection. -/
theorem lemma_B_approx_dimH (τ : G →* Equiv.Perm M)
    (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
    (ρ : G →* (V ≃L[ℝ] V)) (L : ι → Submodule ℝ V)
    {F : M → V} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ F)
    (hFe : ∀ g x, F (τ g x) = ρ g (F x))
    {C : Set M} (hC : IsCompact C) (hfree : ∀ x ∈ C, ∀ g, τ g x = x → g = 1)
    {A : Set M} (ho : IsOpen A) (ha : ∀ g x, x ∈ A → τ g x ∈ A) (hCA : C ⊆ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : M → V, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H ∧ (∀ g x, H (τ g x) = ρ g (H x)) ∧
      (∀ x, ‖H x - F x‖ < ε) ∧ (∀ x ∉ A, H x = F x) ∧
      (∀ i, GeneralPositionInDim (finrank ℝ E) (L i) (subspaceTrace ρ (L i) C H)) ∧
      ∀ (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (p : M → Y),
        MDifferentiableOn 𝓘(ℝ, E) 𝓘(ℝ, Y) p C → ∀ i,
          dimH (p '' subspaceTrace ρ (L i) C H) ≤ ↑(finrank ℝ E - finrank ℝ (V ⧸ L i) : ℕ) := by
  have (i : ι) : IsClosed (L i : Set V) := (L i).isClosed_of_finiteDimensional
  obtain ⟨H, hH, he, hd, ha', hreg⟩ :=
    lemma_B_approx_transverse τ hτ ρ L hF hFe hC hfree ho ha hCA hε
  refine ⟨H, hH, he, hd, ha',
    fun i => generalPositionInDim_of_transverse ρ (L i) hC hH (hreg i), fun Y _ _ p hp i => ?_⟩
  rw [subspaceTrace_eq_quotient_zeros]
  exact dimH_image_regular_levels (r := ∞) (J := 𝓘(ℝ, V ⧸ L i))
    (N := V ⧸ L i) (ι := G) (φ := fun g y => (L i).mkQL (ρ g⁻¹ (H y)))
    (b := fun _ => 0) (by simp) isOpen_univ (subset_univ C)
    (fun g => ((L i).mkQL.contMDiff.comp ((ρ g⁻¹).contDiff.contMDiff.comp hH)).contMDiffOn)
    (hreg i) hp

end Perturbation

variable {E G : Type*} [Group G] [Finite G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (ρ : G →* E ≃ₗᵢ[ℝ] E)
  {n : ℕ} [hdim : Fact (finrank ℝ E = n + 1)] {r : ℝ}

local notation "S" => sphere (0 : E) 1
local notation "F₀" => sphereFixedSpace ρ

include hdim in
/-- **Remark 3.2** for semifree representation spheres, dimension control for
the retraction supplied by `remark_3_2_orthogonal`. It applies to arbitrary
subsets of the closed tube, including the central sphere and the outer
boundary. -/
theorem remark_3_2_dimension_orthogonal (hne : ∃ g, ρ g ≠ 1)
    (hs : letI := orthogonalSphereMulAction ρ
          IsSemifreeAction G S) (hr : 0 < r) (hr1 : r < 1) :
    letI := orthogonalSphereMulAction ρ
    let N := {x : S | ¬ IsPrincipalOrbit G x}
    let D := closure (tube F₀ r)
    ∃ π : C(↥D, ↥N),
      (∀ x, (π x).val.val = base F₀ x.val) ∧
      (∀ x, x.val ∈ N → (π x).val = x.val) ∧
      (∀ (g : G) x y, g • x.val = y.val → g • (π x).val = (π y).val) ∧
      ∀ A : Set D, dimH (π '' A) ≤ dimH A ∧
        ∀ k : ℕ, dimH A < ↑(k + 1 : ℕ) → HasCoveringDimLE (π '' A) k := by
  let _ := orthogonalSphereMulAction ρ
  let N := {x : S | ¬ IsPrincipalOrbit G x}
  let D := closure (tube F₀ r)
  let j : D → E := fun x => x.val.val
  let i : N → E := fun x => x.val.val
  have hj : Isometry j := isometry_subtype_coe.comp isometry_subtype_coe
  have hi : Isometry i := isometry_subtype_coe.comp isometry_subtype_coe
  obtain ⟨π, hp, hid, he, -, -⟩ :=
    remark_3_2_orthogonal (n := n) ρ hne hs hr hr1
  refine ⟨π, hp, hid, he, fun A => ?_⟩
  have hb : DifferentiableOn ℝ (base F₀) (j '' A) := by
    rintro _ ⟨x, -, rfl⟩
    have hx := ((mem_closure_tube_iff F₀ hr hr1 _).mp x.property).trans_lt hr1
    exact ((contDiffAt_base F₀ (norm_eq_of_mem_sphere x.val) hx).differentiableAt
      (by simp)).differentiableWithinAt
  have hi' : i '' (π '' A) = base F₀ '' (j '' A) := by
    rw [image_image, image_image]
    exact congrArg (fun f : D → E => f '' A) (funext hp)
  have hd : dimH (i '' (π '' A)) ≤ dimH A :=
    hi' ▸ hb.dimH_image_le.trans_eq (hj.dimH_image A)
  refine ⟨(hi.dimH_image _).symm.trans_le hd, fun k hk => ?_⟩
  exact (hi.isEmbedding.comp IsEmbedding.subtypeVal |>.codRestrict (i '' (π '' A))
    (fun x => mem_image_of_mem i x.property)).hasCoveringDimLE
      (hasCoveringDimLE_of_dimH_lt (hd.trans_lt hk))

variable {V ι : Type*} [Finite ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- On a compact part of the punctured tube, an arbitrarily small perturbation
controls the dimension of every translated subspace trace and its projection
onto the nonprincipal locus. The central sphere is left unchanged. -/
theorem lemma_B_sphereTube (hne : ∃ g, ρ g ≠ 1)
    (hs : letI := orthogonalSphereMulAction ρ
          IsSemifreeAction G S) (hr : 0 < r) (hr1 : r < 1)
    (σ : G →* (V ≃L[ℝ] V)) (L : ι → Submodule ℝ V)
    {F : S → V} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ F)
    (he : letI := orthogonalSphereMulAction ρ
          ∀ (g : G) (x : S), F (g • x) = σ g (F x))
    {K : Set S} (hk : IsCompact K) (hp : K ⊆ punctured F₀ r) {ε : ℝ} (hε : 0 < ε) :
    letI := orthogonalSphereMulAction ρ
    let N := {x : S | ¬ IsPrincipalOrbit G x}
    let D := closure (tube F₀ r)
    ∃ (π : C(↥D, ↥N)) (H : S → V),
      (∀ x, (π x).val.val = base F₀ x.val) ∧
      (∀ x, x.val ∈ N → (π x).val = x.val) ∧
      (∀ (g : G) x y, g • x.val = y.val → g • (π x).val = (π y).val) ∧
      ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ H ∧ (∀ (g : G) x, H (g • x) = σ g (H x)) ∧
      (∀ x, ‖H x - F x‖ < ε) ∧ (∀ x ∈ N, H x = F x) ∧
      ∀ i, let T := subspaceTrace σ (L i) K H
           let d := n - finrank ℝ (V ⧸ L i)
           dimH T ≤ d ∧ HasCoveringDimLE (π '' (((↑) : D → S) ⁻¹' T)) d := by
  let _ := orthogonalSphereMulAction ρ
  let τ := MulAction.toPermHom G S
  have hτ (g : G) : ContMDiff (𝓡 n) (𝓡 n) ∞ (τ g) :=
    ((ρ g).contDiff.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere
      (fun x => (τ g x).property)
  let A := {x : S | 0 < radius F₀ x}
  have ho : IsOpen A :=
    isOpen_lt continuous_const ((continuous_radius F₀).comp continuous_subtype_val)
  have ha (g : G) (x : S) (hx : x ∈ A) : τ g x ∈ A :=
    lt_of_lt_of_eq hx (sphereTube_radius_invariant ρ g x).symm
  have hka : K ⊆ A := fun _ hx => (hp hx).1
  have hfree : ∀ x ∈ K, ∀ g, τ g x = x → g = 1 := by
    intro x hx g hg
    rcases hs x with ht | hb
    · have hfix : (x : E) ∈ F₀ := fun a => congrArg Subtype.val (mem_stabilizer_iff.mp
        (show a ∈ stabilizer G x by rw [ht]; exact Subgroup.mem_top _))
      exact ((hp hx).1.ne ((radius_zero_iff F₀ x).mpr hfix).symm).elim
    · have hm : g ∈ stabilizer G x := mem_stabilizer_iff.mpr hg
      rwa [hb, Subgroup.mem_bot] at hm
  obtain ⟨π, hπ, hid, heq, hdimπ⟩ :=
    remark_3_2_dimension_orthogonal (n := n) ρ hne hs hr hr1
  obtain ⟨H, hH, hHe, hdist, hfix, -, hdimH⟩ :=
    lemma_B_approx_dimH τ hτ σ L hf he hk hfree ho ha hka hε
  refine ⟨π, H, hπ, hid, heq, hH, hHe, hdist, ?_, fun i => ?_⟩
  · intro x hx
    have hz := (radius_zero_iff F₀ x).mpr ((nonprincipal_iff_mem_fixed ρ hne hs x).mp hx)
    exact hfix x (not_lt_of_ge hz.le)
  · let T := subspaceTrace σ (L i) K H
    let D := closure (tube F₀ r)
    let T' := ((↑) : D → S) ⁻¹' T
    have h := hdimH E Subtype.val ((contMDiff_coe_sphere (n := n) (m := ∞)).mdifferentiable
      (by simp)).mdifferentiableOn i
    rw [isometry_subtype_coe.dimH_image, finrank_euclideanSpace_fin] at h
    have ht : dimH T' ≤ dimH T :=
      (isometry_subtype_coe.dimH_image T').symm.trans_le (dimH_mono (image_preimage_subset _ _))
    exact ⟨h, (hdimπ T').2 _ (ht.trans_lt (h.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _))))⟩

end KushkuleyBalanov
