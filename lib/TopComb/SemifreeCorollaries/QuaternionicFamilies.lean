module

public import TopComb.KTheory.FixedPointRepresentationExamples.UnitaryOddHomotopy
public import TopComb.KTheory.UnitaryHomotopyConjugation

@[expose] public section

/-!
# Families of quaternionic linear automorphisms over spheres of dimension `4j + 1`

A quaternionic structure on a complex vector space `V` is a conjugate linear map `J` with
`J² = -1`. Let `f` be a family of automorphisms of `V` over the sphere `S^{4j+1}` that commute with
`J`. The bundle over `S^{4j+2}` with the clutching function `f` is stably trivial: the class of
`f ⊕ f` is invariant under conjugation, and `K(S^{4j+2})` is torsion-free.

* `TopComb.SemifreeCorollaries.exists_homotopy_of_quaternionic`: `f ⊕ 1` is homotopic to a
  constant family of complex automorphisms;
* `TopComb.SemifreeCorollaries.exists_real_homotopy_of_quaternionic`: the same statement for the
  underlying real automorphisms.

Reference: M. F. Atiyah, *K-theory*, Sections 1.4 and 2.3.
-/

noncomputable section

open Set Topology Function CategoryTheory
open Metric (sphere)
open Module (finrank)
open Algebra (GrothendieckAddGroup)
open scoped unitInterval

namespace TopComb.SemifreeCorollaries

open LinearBundle KTheory Bundle TopVectorBundle

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Twice an element of `K(ΣS)`, `S` a sphere of odd dimension, is a multiple of the unit only if
the element is one. -/
theorem exists_eq_zsmul_of_two_nsmul {n : ℕ} (hn : n ≠ 0) (hE : finrank ℝ E = 2 * n)
    {a : TopVectorBundle.KGroup.{0, 0, 0} ℂ (Suspension (sphere (0 : E) 1))} {m : ℤ}
    (ha : 2 • a = m • GrothendieckAddGroup.of (TopVectorBundle.lineClass ℂ _)) :
    ∃ m : ℤ, a = m • GrothendieckAddGroup.of (TopVectorBundle.lineClass ℂ _) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nonempty (sphere (0 : E) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let X := Suspension (sphere (0 : E) 1)
  let s : X := .mk (Classical.arbitrary _) 0
  obtain ⟨φ, hφ⟩ := exists_suspensionDegree hn hE
  obtain ⟨b, rfl⟩ := (kBundleEquiv X).surjective a
  have h2 : (2 : ℕ) • b = m := (kBundleEquiv X).injective (by
    rw [map_nsmul, ha, kBundleEquiv_intCast])
  have h3 : 2 * K.rankAt s b = m := by
    have := congrArg (K.rankAt s) h2
    rwa [map_nsmul, map_intCast, nsmul_eq_mul] at this
  have h4 : 2 • (b - (K.rankAt s b : ℤ)) = 0 := by
    rw [smul_sub, h2, ← h3]
    push_cast
    rw [nsmul_eq_mul, Nat.cast_ofNat, sub_self]
  have h5 : φ (kBundleEquiv X (b - (K.rankAt s b : ℤ))) = 0 := by
    have h6 : 2 • φ (kBundleEquiv X (b - (K.rankAt s b : ℤ))) = 0 := by
      rw [← map_nsmul, ← map_nsmul, h4, map_zero, map_zero]
    simpa using h6
  obtain ⟨k, hk⟩ := hφ _ h5
  refine ⟨k + K.rankAt s b, ?_⟩
  rw [map_sub, kBundleEquiv_intCast, sub_eq_iff_eq_add] at hk
  rw [hk, add_smul]

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]

/-- **Families of quaternionic linear automorphisms**: let `f` be a continuous family of
automorphisms of the complex vector space `V` over the sphere of dimension `4j + 1`, and let `J` be
a conjugate linear map of `V` with `J² = -1` that commutes with the automorphisms `f(x)`. Then
`f ⊕ 1` is homotopic to a constant family, for a trivial summand of sufficiently large
dimension. -/
theorem exists_homotopy_of_quaternionic {j : ℕ} (hE : finrank ℝ E = 4 * j + 2)
    {f : sphere (0 : E) 1 → V ≃ₗ[ℂ] V} (hf : IsContinuousFamily f) (J : V →ₛₗ[starRingEnd ℂ] V)
    (hJ : ∀ v, J (J v) = -v) (hJc : Continuous J) (hfJ : ∀ x v, f x (J v) = J (f x v)) :
    ∃ (m : ℕ) (H : sphere (0 : E) 1 × I → (V × (Fin m → ℂ)) ≃ₗ[ℂ] V × (Fin m → ℂ))
      (L : (V × (Fin m → ℂ)) ≃ₗ[ℂ] V × (Fin m → ℂ)),
      IsContinuousFamily H ∧ (∀ x, H (x, 0) = L) ∧
        ∀ x, H (x, 1) = (f x).prodCongr (.refl ℂ _) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nonempty (sphere (0 : E) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨D, hD⟩ := exists_isClutching hf
  refine hD.exists_homotopy_of_eq_zsmul ?_
  have hs : ConjSign 1 (Suspension (sphere (0 : E) 1)) :=
    (conjSign_sphere (WithLp 2 (E × ℝ)) (j := j)
      (by rw [finrank_withLp_prod_real, hE])).of_homeomorph
      (Suspension.sphereHomeomorph E).symm
  let κ : V × V →ₛₗ[starRingEnd ℂ] V × V :=
    { toFun := fun v => (-J v.2, J v.1)
      map_add' := fun v w => by simp [add_comm]
      map_smul' := fun a v => by simp }
  obtain ⟨b, hb, hb'⟩ := (hD.whitneySum hD).exists_conjK_eq (hf.prodCongr hf) κ
    (fun v => by simp [κ, hJ]) ((hJc.comp continuous_snd).neg.prodMk (hJc.comp continuous_fst))
    fun x v => by simp [κ, hfJ]
  obtain ⟨m, rfl⟩ := hs b 0 (by rw [one_smul, Int.cast_zero, add_zero, hb'])
  refine exists_eq_zsmul_of_two_nsmul (n := 2 * j + 1) (by omega) (by omega) (m := m) ?_
  rw [← kBundleEquiv_intCast, hb, TopVectorBundle.cls_whitneySum, map_add, two_nsmul]

/-- **Families of quaternionic linear automorphisms, as real automorphisms**: in the situation of
`TopComb.SemifreeCorollaries.exists_homotopy_of_quaternionic`, the family of the real
automorphisms `f(x) ⊕ 1` is homotopic to a constant family. -/
theorem exists_real_homotopy_of_quaternionic [Module ℝ V] [IsScalarTower ℝ ℂ V] {j : ℕ}
    (hE : finrank ℝ E = 4 * j + 2)
    {f : sphere (0 : E) 1 → V ≃ₗ[ℂ] V} (hf : IsContinuousFamily f) (J : V →ₛₗ[starRingEnd ℂ] V)
    (hJ : ∀ v, J (J v) = -v) (hJc : Continuous J) (hfJ : ∀ x v, f x (J v) = J (f x v)) :
    ∃ (m : ℕ) (H : sphere (0 : E) 1 × I → (V × (Fin m → ℝ)) ≃ₗ[ℝ] V × (Fin m → ℝ))
      (L : (V × (Fin m → ℝ)) ≃ₗ[ℝ] V × (Fin m → ℝ)),
      IsContinuousFamily H ∧ (∀ x, H (x, 0) = L) ∧
        ∀ x, H (x, 1) = ((f x).restrictScalars ℝ).prodCongr (.refl ℝ _) := by
  obtain ⟨m, H, L, hH, h0, h1⟩ := exists_homotopy_of_quaternionic hE hf J hJ hJc hfJ
  let e : (V × (Fin m → ℂ)) ≃L[ℝ] V × (Fin (finrank ℝ (Fin m → ℂ)) → ℝ) :=
    (ContinuousLinearEquiv.refl ℝ V).prodCongr (.ofFinrankEq (by simp))
  let T : ((V × (Fin m → ℂ)) ≃ₗ[ℂ] V × (Fin m → ℂ)) →
      (V × (Fin (finrank ℝ (Fin m → ℂ)) → ℝ)) ≃ₗ[ℝ] V × (Fin (finrank ℝ (Fin m → ℂ)) → ℝ) :=
    fun F => (e.symm.toLinearEquiv.trans (F.restrictScalars ℝ)).trans e.toLinearEquiv
  refine ⟨_, fun p => T (H p), T L, ?_, fun x => congrArg T (h0 x), fun x =>
    LinearEquiv.ext fun w => ?_⟩
  · exact e.continuous.comp (hH.continuous.comp
      (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  · change e (H (x, 1) (e.symm w)) = _
    rw [h1]
    exact Prod.ext rfl (congrArg Prod.snd (e.apply_symm_apply w) :)

end TopComb.SemifreeCorollaries
