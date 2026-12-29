module

public import TopComb.TopologicalPach.LowerFaceBound
public import TopComb.TopologicalPach.CochainSharp

/-! # Combining low-face avoidance with a coboundary certificate

A heavy lower-dimensional face family already gives the sharp Pach bound.
Otherwise a supported intersection construction may provide a dense exact top
cochain. This assembly keeps the geometric construction as a precise separate
input, and covers small positive part sizes by a one-vertex family.
-/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset Expansion Real

/-- The direct lower-face alternative and a dense exact top cochain together
suffice for a uniform sharp Pach bound. The certificate hypothesis is only
required when every lower-dimensional hitting family has small density. -/
theorem sharp_pach_of_low_face_coboundary {d : ℕ} (hd : 2 ≤ d)
    {M : Type*} [TopologicalSpace M] {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 < μ)
    (hcertificate : ∀ (n : ℕ) [NeZero n]
      (f : C((complex d n).Realization, M)),
      (∀ (p : M) (r : ℕ), 1 ≤ r → r ≤ d →
        (normalizedNorm (multipartite (Fin (d+1)) (Fin n))).norm
          (multipartite (Fin (d+1)) (Fin n)) r (faceHitIndicator f p) ≤ θ) →
      ∃ (p : M) (z : Finset (Vert d n) → ZMod 2),
        IsCoboundary (multipartite (Fin (d+1)) (Fin n)) (d+1) z ∧
        μ ≤ (normalizedNorm (multipartite (Fin (d+1)) (Fin n))).norm
          (multipartite (Fin (d+1)) (Fin n)) (d+1) z ∧
        ∀ a : Fin (d+1) → Fin n, z (transversal a) ≠ 0 → a ∈ hitIn f p) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n]
      (f : C((complex d n).Realization, M)),
      ∃ (p : M) (s : ℕ), c * (log n) ^ ((d-1:ℕ):ℝ)⁻¹ ≤ s ∧
        ∃ P : Fin (d+1) → Finset (Fin n), (∀ i, #(P i) = s) ∧
          ∀ a : Fin (d+1) → Fin n, (∀ i, a i ∈ P i) →
            ∃ x, x.val.support ⊆ transversal a ∧ f x = p := by
  classical
  obtain ⟨c₁, hc₁, hlow⟩ := exists_uniform_lower_face_bound hd hθ
  obtain ⟨c₂, hc₂, htop⟩ := sharp_Pach_of_dense_coboundary hd hμ
  let c := min 1 (min c₁ c₂)
  have hc : 0 < c := lt_min zero_lt_one (lt_min hc₁ hc₂)
  have hc1 : c ≤ c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hc2 : c ≤ c₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hcOne : c ≤ 1 := min_le_left _ _
  refine ⟨c, hc, ?_⟩
  intro n _ f
  have hlog0 : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast NeZero.pos n)
  have hpow0 : 0 ≤ (log (n : ℝ)) ^ ((d-1:ℕ):ℝ)⁻¹ := rpow_nonneg hlog0 _
  by_cases hlog : 1 ≤ log (n : ℝ)
  · by_cases hsmall : ∀ (p : M) (r : ℕ), 1 ≤ r → r ≤ d →
        (normalizedNorm (multipartite (Fin (d+1)) (Fin n))).norm
          (multipartite (Fin (d+1)) (Fin n)) r (faceHitIndicator f p) ≤ θ
    · obtain ⟨p, z, hz, hden, hhit⟩ := hcertificate n f hsmall
      obtain ⟨s, hs, hP⟩ := htop n f p z hz hden hhit
      exact ⟨p, s, (mul_le_mul_of_nonneg_right hc2 hpow0).trans hs, hP⟩
    · push Not at hsmall
      obtain ⟨p, r, hr, hrd, hden⟩ := hsmall
      obtain ⟨s, hs, hbox⟩ := hlow n M f p r hr hrd hlog hden.le
      exact ⟨p, s, (mul_le_mul_of_nonneg_right hc1 hpow0).trans hs,
        exists_PachFamily_of_hasBox_hitIn hbox⟩
  · obtain ⟨p, hp⟩ := exists_hitIn_hasBox_one f
    refine ⟨p, 1, ?_, exists_PachFamily_of_hasBox_hitIn hp⟩
    have hpow : (log (n : ℝ)) ^ ((d-1:ℕ):ℝ)⁻¹ ≤ 1 :=
      rpow_le_one hlog0 (le_of_not_ge hlog) (by positivity)
    exact_mod_cast (calc
      c * (log (n : ℝ)) ^ ((d-1:ℕ):ℝ)⁻¹ ≤ 1 * 1 :=
        mul_le_mul hcOne hpow hpow0 zero_le_one
      _ = 1 := one_mul 1)

end TopComb.TopologicalPach
