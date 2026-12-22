module

public import KushkuleyBalanov.Chapter3.ArrangementTube
public import KushkuleyBalanov.Chapter3.TubeDimension

/-!
# Chapter 3, §3.3. General position throughout a deformation

For the deformation onto the nonprincipal locus of a representation sphere,
the same perturbation controls the images of all the regular traces at all
times, including at the retraction. No differentiability across intersections
of fixed subspaces is required.
-/

@[expose] public section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti TopComb
open scoped Manifold ContDiff ENNReal unitInterval

namespace KushkuleyBalanov

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ}

local notation "S" => sphere (0 : E) 1

omit [FiniteDimensional ℝ V] in
/-- Pass all three dimension conclusions to a time slice on a closed tube. -/
theorem GeneralPositionInDim.deform {L : Submodule ℝ V} {T D : Set S}
    (h : GeneralPositionInDim n L T) (ht : dimH T ≤ ↑(n - finrank ℝ (V ⧸ L) : ℕ))
    (f : D → D) (hf : ∀ B, dimH (f '' B) ≤ dimH B) :
    GeneralPositionInDim n L (f '' ((↑) ⁻¹' T : Set D)) := by
  let A := ((↑) ⁻¹' T : Set D)
  let j : D → E := fun x => x.val.val
  have hj : Isometry j := isometry_subtype_coe.comp isometry_subtype_coe
  have ha : dimH A ≤ dimH T :=
    (isometry_subtype_coe.dimH_image A).symm.trans_le (dimH_mono (image_preimage_subset _ _))
  refine ⟨?_, fun he => by rw [h.2.1 he, preimage_empty, image_empty],
    fun he => ((h.2.2 he).preimage Subtype.val_injective.injOn).image _⟩
  have hb := (hj.dimH_image (f '' A)).trans_le ((hf A).trans (ha.trans ht))
  exact (hj.isEmbedding.comp IsEmbedding.subtypeVal |>.codRestrict (j '' (f '' A))
    (fun x => mem_image_of_mem j x.property)).hasCoveringDimLE (hasCoveringDimLE_of_dimH_le hb)

variable {G : Type*} [Group G] [Finite G] (ρ : G →* E ≃ₗᵢ[ℝ] E)
  [hdim : Fact (finrank ℝ E = n + 1)]

/-- **Lemma B and Remark 3.2 in part**, on a representation sphere. On a
compact free set, control every translated trace and its images throughout
the deformation of a tube inside W. Choose the tube before the compact free
set, so the latter can be taken inside the tube. The perturbation fixes the
complement of A. -/
theorem lemma_B_arrangement {W : Set S} (ho : IsOpen W)
    (hw : letI := orthogonalSphereMulAction ρ
          {x : S | ¬ IsPrincipalOrbit G x} ⊆ W) :
    letI := orthogonalSphereMulAction ρ
    let N := {x : S | ¬ IsPrincipalOrbit G x}
    ∃ U : Set S, IsOpen U ∧ N ⊆ U ∧ closure U ⊆ W ∧
      (∀ (g : G), ∀ x ∈ U, g • x ∈ U) ∧
      ∃ D : C(I × ↥(closure U), ↥(closure U)),
        (∀ x, D (0, x) = x) ∧ (∀ x, (D (1, x)).val ∈ N) ∧
        (∀ t (x : closure U), x.val ∈ N → D (t, x) = x) ∧
        (∀ t : I, 0 < t → ∀ x, (D (t, x)).val ∈ U) ∧
        (∀ t (B : Set (closure U)), dimH ((fun x => D (t, x)) '' B) ≤ dimH B) ∧
        (∀ (g : G) t (x y : closure U),
          g • x.val = y.val → g • (D (t, x)).val = (D (t, y)).val) ∧
        ∀ {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Finite ι],
        ∀ (μ : G →* (V ≃L[ℝ] V)) (L : ι → Submodule ℝ V) {F : S → V},
        ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ F → (∀ (g : G) x, F (g • x) = μ g (F x)) →
        ∀ {K : Set S}, IsCompact K → (∀ x ∈ K, ∀ g : G, g • x = x → g = 1) →
        ∀ {A : Set S}, IsOpen A → (∀ (g : G), ∀ x ∈ A, g • x ∈ A) → K ⊆ A →
        ∀ {ε : ℝ}, 0 < ε → ∃ H : S → V,
        ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ H ∧ (∀ (g : G) x, H (g • x) = μ g (H x)) ∧
        (∀ x, ‖H x - F x‖ < ε) ∧ (∀ x ∉ A, H x = F x) ∧
        ∀ i, let T := subspaceTrace μ (L i) K H
             GeneralPositionInDim n (L i) T ∧
             ∀ t, GeneralPositionInDim n (L i)
               ((fun x => D (t, x)) '' (((↑) : closure U → S) ⁻¹' T)) := by
  let _ := orthogonalSphereMulAction ρ
  let τ := MulAction.toPermHom G S
  have hτ (g : G) : ContMDiff (𝓡 n) (𝓡 n) ∞ (τ g) :=
    ((ρ g).contDiff.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere
      (fun x => (τ g x).property)
  obtain ⟨U, hu, hn, hc, hU, D, h₀, h₁, hfix, ht, hd, heq⟩ :=
    exists_nonprincipal_strong_deformation ρ ho hw
  refine ⟨U, hu, hn, hc, hU, D, h₀, h₁, hfix, ht, hd, heq, ?_⟩
  intro V ι _ _ _ _ μ L F hf he K hk hfree A ha hi hka ε hε
  obtain ⟨H, hH, hHe, hdist, hold, hg, hdimH⟩ :=
    lemma_B_approx_dimH τ hτ μ L hf he hk hfree ha hi hka hε
  refine ⟨H, hH, hHe, hdist, hold, fun i => ?_⟩
  have h := hdimH E Subtype.val ((contMDiff_coe_sphere (n := n) (m := ∞)).mdifferentiable
    (by simp)).mdifferentiableOn i
  have hgi := hg i
  rw [isometry_subtype_coe.dimH_image, finrank_euclideanSpace_fin] at h
  rw [finrank_euclideanSpace_fin] at hgi
  exact ⟨hgi, fun t => hgi.deform h _ (hd t)⟩

end KushkuleyBalanov
