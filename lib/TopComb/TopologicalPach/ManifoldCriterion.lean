module

public import TopComb.TopologicalPach.CriterionAssembly
public import TopComb.TopologicalPach.GenericCertificate

/-! # The supported-diagonal criterion for sharp Pach families

A supported degree-d diagonal class and a homology class of slice degree one
suffice for the sharp Pach lower bound for every continuous map with zero
top-degree cohomology pullback. The target need only be Hausdorff; no
triangulation, approximation, or assumed geometric intersection certificate is
used. The proof uses the relative class and small singular chains internally.
-/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset Expansion Real CategoryTheory TauCeti AlgebraicTopology
open TopComb.Postnikov (H pull)

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- An actual supported relative diagonal class, a top-dimensional homology class
with degree-one point-slice pairings, and vanishing of the top cohomology pullback
suffice for the improved logarithmic bound on actual colorful simplex images.
The positive constant is chosen before both the part size and the continuous map. -/
theorem sharp_pach_of_supported_diagonal {d : ℕ} (hd : 2 ≤ d)
    {M : TopCat.{0}} [T2Space M]
    (Δ : (diagPair M).singularCohomology coeffTwo (ZMod 2) coeffTwo d)
    (m : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) d).obj coeffTwo).obj M)
    (hslice : ∀ y : M, M.singularKronecker (ZMod 2) d
      (TopCat.singularCohomologyMap (fixingFirst M M y) d
        ((diagPair M).singularCohomologyπ coeffTwo (ZMod 2) coeffTwo d Δ)) m = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n]
      (f : C((complex d n).Realization, M)),
      (∀ u : H M coeffTwo d, pull f coeffTwo d u = 0) →
      ∃ (p : M) (s : ℕ), c * (log n) ^ ((d-1:ℕ):ℝ)⁻¹ ≤ s ∧
        ∃ P : Fin (d+1) → Finset (Fin n), (∀ i, #(P i) = s) ∧
          ∀ a : Fin (d+1) → Fin n, (∀ i, a i ∈ P i) →
            ∃ x, x.val.support ⊆ transversal a ∧ f x = p := by
  classical
  obtain ⟨μ, hμ, hcertificate⟩ := diagonal_dense_coboundary_of_small_lower hd Δ m hslice
  obtain ⟨c₁, hc₁, hlow⟩ := exists_uniform_lower_face_bound hd hμ
  obtain ⟨c₂, hc₂, htop⟩ := sharp_Pach_of_dense_coboundary hd hμ
  let c := min 1 (min c₁ c₂)
  have hc : 0 < c := lt_min zero_lt_one (lt_min hc₁ hc₂)
  have hc1 : c ≤ c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hc2 : c ≤ c₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hcOne : c ≤ 1 := min_le_left _ _
  refine ⟨c, hc, ?_⟩
  intro n _ f hpull
  have hlog0 : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast NeZero.pos n)
  have hpow0 : 0 ≤ (log (n : ℝ)) ^ ((d-1:ℕ):ℝ)⁻¹ := rpow_nonneg hlog0 _
  by_cases hlog : 1 ≤ log (n : ℝ)
  · by_cases hsmall : ∀ (p : M) (r : ℕ), 1 ≤ r → r ≤ d →
        (normalizedNorm (multipartite (Fin (d+1)) (Fin n))).norm
          (multipartite (Fin (d+1)) (Fin n)) r (faceHitIndicator f p) ≤ μ
    · obtain ⟨p, z, hz, hden, hhit⟩ := hcertificate n f hpull hsmall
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

/-- When the degree-d mod-two cohomology of the target has just one nonzero
class, it suffices to check zero pullback of that class. -/
theorem sharp_pach_of_supported_diagonal_one_class {d : ℕ} (hd : 2 ≤ d)
    {M : TopCat.{0}} [T2Space M]
    (Δ : (diagPair M).singularCohomology coeffTwo (ZMod 2) coeffTwo d)
    (m : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) d).obj coeffTwo).obj M)
    (hslice : ∀ y : M, M.singularKronecker (ZMod 2) d
      (TopCat.singularCohomologyMap (fixingFirst M M y) d
        ((diagPair M).singularCohomologyπ coeffTwo (ZMod 2) coeffTwo d Δ)) m = 1)
    (u : H M coeffTwo d) (huniq : ∀ v : H M coeffTwo d, v ≠ 0 → v = u) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n]
      (f : C((complex d n).Realization, M)),
      pull f coeffTwo d u = 0 →
      ∃ (p : M) (s : ℕ), c * (log n) ^ ((d-1:ℕ):ℝ)⁻¹ ≤ s ∧
        ∃ P : Fin (d+1) → Finset (Fin n), (∀ i, #(P i) = s) ∧
          ∀ a : Fin (d+1) → Fin n, (∀ i, a i ∈ P i) →
            ∃ x, x.val.support ⊆ transversal a ∧ f x = p := by
  obtain ⟨c, hc, h⟩ := sharp_pach_of_supported_diagonal hd Δ m hslice
  refine ⟨c, hc, fun n _ f hpull => h n f ?_⟩
  intro v
  by_cases hv : v = 0
  · rw [hv, map_zero]
  · rw [huniq v hv]
    exact hpull

end TopComb.TopologicalPach
