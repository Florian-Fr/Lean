module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

@[expose] public section

/-!
# Degree-two inflation with trivial coefficients

When the kernel of a surjection has exponent prime to the coefficient exponent,
a primitive of an inflated two-cocycle descends to the quotient. This gives
injectivity on second cohomology.
-/

noncomputable section

open TauCeti TauCeti.ContCohomology

namespace TopComb

/-- Inflation is injective for a surjection of discrete groups with trivial
coefficients if multiplication by an exponent of its kernel is injective on
the coefficient group. -/
theorem injective_explicitMap2_of_pow_eq_one_on_kernel
    {G H M : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [DiscreteTopology G] [DiscreteTopology H] [ContinuousMul G] [ContinuousMul H]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [DistribMulAction H M] [ContinuousSMul G M] [ContinuousSMul H M]
    (φ : G →ₜ* H) (hφ : Function.Surjective φ)
    (hG : ∀ (g : G) (m : M), g • m = m) (hH : ∀ (h : H) (m : M), h • m = m)
    (n : ℕ) (hker : ∀ g : G, φ g = 1 → g ^ n = 1)
    (hn : Function.Injective (n • · : M → M)) :
    Function.Injective (explicitMap2 H M G M φ (AddMonoidHom.id M) continuous_id
      (fun g m => (hH (φ g) m).trans (hG g m).symm)) := by
  let hacts (g : G) (m : M) : (AddMonoidHom.id M) (φ g • m) = g • (AddMonoidHom.id M) m :=
    (hH (φ g) m).trans (hG g m).symm
  let F := explicitMap2 H M G M φ (AddMonoidHom.id M) continuous_id hacts
  change Function.Injective F
  apply (injective_iff_map_eq_zero F).mpr
  intro a
  induction a using QuotientAddGroup.induction_on with
  | H c =>
    intro hz
    change explicitMap2 H M G M φ (AddMonoidHom.id M) continuous_id hacts (c : H2 H M) = 0 at hz
    rw [explicitMap2_mk] at hz
    obtain ⟨b, -, hb⟩ := mem_B2_iff'.mp (H2pi_eq_zero_iff.mp hz)
    have hcomp (x y : G) : b y - b (x * y) + b x = (c : H × H → M) (φ x, φ y) := by
      simpa only [hG, cocyclesMap2_apply, AddMonoidHom.id_apply] using hb x y
    have hone : (c : H × H → M) (1, 1) = b 1 := by
      simpa using (hcomp 1 1).symm
    have hadd (x y : G) (hx : φ x = 1) (hy : φ y = 1) :
        b (x * y) - b 1 = (b x - b 1) + (b y - b 1) := by
      have h := hcomp x y
      rw [hx, hy, hone] at h
      rw [← h]
      abel
    have hbker (x : G) (hx : φ x = 1) : b x = b 1 := by
      have hp (j : ℕ) : b (x ^ j) - b 1 = j • (b x - b 1) := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ, hadd _ _ (by simp [hx]) hx, ih, succ_nsmul]
      have hz : n • (b x - b 1) = n • 0 := by
        rw [← hp, hker x hx, sub_self, nsmul_zero]
      exact sub_eq_zero.mp (hn hz)
    have hconst (x y : G) (hxy : φ x = φ y) : b x = b y := by
      let u := x⁻¹ * y
      have hu : φ u = 1 := by simp [u, hxy]
      have hu' : x * u = y := by simp [u]
      have h₁ := hcomp x u
      have h₂ := hcomp x 1
      rw [hu, hu', hbker u hu] at h₁
      rw [map_one, mul_one] at h₂
      have h := add_right_cancel (h₁.trans h₂.symm)
      exact neg_injective (add_left_cancel (by simpa only [sub_eq_add_neg] using h.symm))
    let d (y : H) := b (Function.surjInv hφ y)
    have hd (x : G) : d (φ x) = b x := hconst _ _ (Function.rightInverse_surjInv hφ _)
    apply H2pi_eq_zero_iff.mpr
    refine mem_B2_iff'.mpr ⟨d, continuous_of_discreteTopology, fun y z => ?_⟩
    obtain ⟨u, rfl⟩ := hφ y
    obtain ⟨v, rfl⟩ := hφ z
    rw [hH, ← map_mul, hd, hd, hd]
    exact hcomp u v

end TopComb
