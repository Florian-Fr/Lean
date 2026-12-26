module

public import TopComb.RealSphereBundles.PowerSumIntegrality
public import TopComb.RealSphereBundles.RealBundles

/-!
# Characteristic numbers of real bundles over spheres of dimension `4r`, `r` odd

Let `X` be a sphere of dimension `2m`, `m > 0`. The number `s_m(E)[X] / m!` is an integer for every
complex vector bundle `E` over `X`. If `m = 2r` with an odd number `r`, then this number is even for
the complexification of a real vector bundle.

* `TopComb.RealSphereBundles.exists_topEval_kPowerSum_eq`,
  `TopComb.RealSphereBundles.exists_topEval_powerSum_eq`: **integrality** for elements of the
  K-group and for complex bundles, with the evaluation on a fundamental class;
* `TopComb.RealSphereBundles.exists_topEval_powerSum_complexify_eq`: **the number of a real bundle
  is even**;
* `TopComb.RealSphereBundles.exists_topEval_kPowerSum_realProj_eq`: the same for a continuous family
  of idempotent symmetric real matrices;
* `TopComb.RealSphereBundles.exists_kPowerSum_eq`,
  `TopComb.RealSphereBundles.exists_powerSum_complexify_eq`: the statements in the cohomology, with
  a generator of the integral cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Module Matrix Metric
open TopComb.KTheory TopComb.FramedManifolds

namespace TopComb.RealSphereBundles

variable {X : Type} [TopologicalSpace X] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] {m r k N : ℕ}

omit [FiniteDimensional ℝ S] in
/-- A sphere of positive dimension is connected. -/
theorem connectedSpace_of_homeomorph_sphere (e : X ≃ₜ sphere (0 : S) 1)
    (hS : finrank ℝ S = 2 * m + 1) (hm : 0 < m) : ConnectedSpace X := by
  have h : ConnectedSpace (sphere (0 : S) 1) := isConnected_iff_connectedSpace.1
    (isConnected_sphere (one_lt_rank_of_one_lt_finrank (by omega)) 0 zero_le_one)
  exact e.symm.surjective.connectedSpace e.symm.continuous

section Cohomology

/-- **Integral power sums in the cohomology of an even sphere.** There is a generator `g` of
`H²ᵐ(X; ℤ)`, `X` a sphere of dimension `2m > 0`, such that for every element `x` of `K(X)` there is
an integer `n` with `s_m(x) = m! n g` in the cohomology with coefficients in every field. -/
theorem exists_kPowerSum_eq [ConnectedSpace X] (e : X ≃ₜ sphere (0 : S) 1)
    (hS : finrank ℝ S = 2 * m + 1) (hm : 0 < m) :
    ∃ g : CohomologyGroup ℤ (TopCat.of X) (2 * m), (∀ x, ∃ n : ℤ, x = n • g) ∧
      (∀ n : ℤ, n • g = 0 → n = 0) ∧ ∀ x : K X, ∃ n : ℤ, ∀ (F : Type) [Field F],
        kPowerSum X F hm x = (m.factorial * n : ℤ) • changeRing (Int.castRingHom F) _ g := by
  obtain ⟨g, h1, h2, β, -, h3, h4⟩ := exists_generator_kPowerSum e hS hm
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  refine ⟨g, h1, h2, fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := h3 x₀ x
  refine ⟨n, fun F _ ↦ ?_⟩
  have h5 (z : ℤ) : kPowerSum X F hm (z : K X) = 0 := by
    have h6 : (z : K X) = z • ((1 : ℕ) : K X) := by rw [Nat.cast_one, zsmul_one]
    rw [h6, map_zsmul, kPowerSum_natCast, smul_zero]
  rw [hn, map_add, h5, zero_add, map_zsmul, h4 F, smul_smul, mul_comm n]

/-- **Even power sums of real bundles in the cohomology.** Let `X` be a sphere of dimension `4r`,
`r` odd. There is a generator `g` of `H⁴ʳ(X; ℤ)` such that for every real vector bundle `E` over `X`
there is an integer `n` with `s_{2r}(E ⊗ ℂ) = (2r)! 2 n g` in the cohomology with coefficients in
every field. -/
theorem exists_powerSum_complexify_eq (e : X ≃ₜ sphere (0 : S) 1)
    (hS : finrank ℝ S = 4 * r + 1) (hr : Odd r) :
    ∃ g : CohomologyGroup ℤ (TopCat.of X) (2 * (2 * r)), (∀ x, ∃ n : ℤ, x = n • g) ∧
      (∀ n : ℤ, n • g = 0 → n = 0) ∧ ∀ {V ι : Type} [Fintype ι] [NormedAddCommGroup V]
        [InnerProductSpace ℝ V] {E : ProjectionBundle X V} {k : ℕ} (hk : E.HasRank k)
        (b : OrthonormalBasis ι ℝ V), ∃ n : ℤ, ∀ (F : Type) [Field F],
          (hk.complexify b).powerSum F (2 * r) =
            ((2 * r).factorial * (2 * n) : ℤ) • changeRing (Int.castRingHom F) _ g := by
  have hm : 0 < 2 * r := by have := hr.pos; omega
  have hS' : finrank ℝ S = 2 * (2 * r) + 1 := by rw [hS]; ring
  have := connectedSpace_of_homeomorph_sphere e hS' hm
  have : CompactSpace X := e.symm.compactSpace
  obtain ⟨g, h1, h2, h3⟩ := exists_kPowerSum_eq e hS' hm
  refine ⟨g, h1, h2, fun {V ι} _ _ _ {E k} hk b ↦ ?_⟩
  let c := stdOrthonormalBasis ℂ (EuclideanSpace ℂ ι)
  obtain ⟨u, -, hu⟩ := exists_complexify_toK_eq e hS hr hk b c
  obtain ⟨n, hn⟩ := h3 u
  refine ⟨n, fun F _ ↦ ?_⟩
  have h4 := ((E.complexify b).toProjMap c).powerSum_eq F (hk.complexify b)
    ((hk.complexify b).toProj c) (2 * r)
  have h5 : (hk.complexify b).powerSum F (2 * r) =
      kPowerSum X F hm ((E.complexify b).toProj c).toK := by
    rw [kPowerSum_toK F hm _ ((hk.complexify b).toProj c)]
    exact h4.trans (cohomologyMap_id _ _)
  rw [h5, hu, map_add, kPowerSum_natCast, zero_add, two_mul u, map_add, hn F, ← add_smul]
  congr 1
  ring

end Cohomology

section Numbers

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] [T2Space X]
  [CompactSpace X] [ChartedSpace M X]

/-- **Integrality of the characteristic numbers over even spheres.** Let `X` be an oriented sphere
of dimension `2m > 0`. For every element `x` of `K(X)` the number `s_m(x)[X] / m!` is an integer,
which does not depend on the field of coefficients. -/
theorem exists_topEval_kPowerSum_eq [ConnectedSpace X] (e : X ≃ₜ sphere (0 : S) 1)
    (hS : finrank ℝ S = 2 * m + 1) (hm : 0 < m) (o : HomologicalOrientation X M (2 * m))
    (hM : finrank ℝ M = 2 * m) (x : K X) : ∃ n : ℤ, ∀ (F : Type) [Field F],
      topEval o hM (kPowerSum X F hm x) = (m.factorial : F) * n := by
  obtain ⟨g, -, -, h⟩ := exists_kPowerSum_eq e hS hm
  obtain ⟨n, hn⟩ := h x
  refine ⟨n * evalInt (exists_liftChain_eq o hM).choose g, fun F _ ↦ ?_⟩
  rw [hn F, map_zsmul, topEval, evalInt_changeRing, zsmul_eq_mul]
  push_cast
  ring

/-- **Integrality for complex bundles**: the number `s_m(E)[X] / m!` of a complex vector bundle `E`
over an oriented sphere `X` of dimension `2m > 0` is an integer. -/
theorem exists_topEval_powerSum_eq (e : X ≃ₜ sphere (0 : S) 1) (hS : finrank ℝ S = 2 * m + 1)
    (hm : 0 < m) (o : HomologicalOrientation X M (2 * m)) (hM : finrank ℝ M = 2 * m) {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {E : ComplexProjectionBundle X W} (hk : E.HasRank k) : ∃ n : ℤ, ∀ (F : Type) [Field F],
      topEval o hM (hk.powerSum F m) = (m.factorial : F) * n := by
  have := connectedSpace_of_homeomorph_sphere e hS hm
  let c := stdOrthonormalBasis ℂ W
  obtain ⟨n, hn⟩ := exists_topEval_kPowerSum_eq e hS hm o hM (E.toProj c).toK
  refine ⟨n, fun F _ ↦ (congrArg _ ?_).trans (hn F)⟩
  rw [kPowerSum_toK F hm _ (hk.toProj c)]
  exact ((E.toProjMap c).powerSum_eq F hk (hk.toProj c) m).trans (cohomologyMap_id _ _)

/-- The number of `z + 2 u` is even. -/
theorem exists_topEval_even [ConnectedSpace X] (e : X ≃ₜ sphere (0 : S) 1)
    (hS : finrank ℝ S = 2 * m + 1) (hm : 0 < m) (o : HomologicalOrientation X M (2 * m))
    (hM : finrank ℝ M = 2 * m) {x u : K X} (hx : x = k + 2 * u) : ∃ n : ℤ,
      ∀ (F : Type) [Field F], topEval o hM (kPowerSum X F hm x) = (m.factorial : F) * (2 * n) := by
  obtain ⟨n, hn⟩ := exists_topEval_kPowerSum_eq e hS hm o hM u
  refine ⟨n, fun F _ ↦ ?_⟩
  rw [hx, map_add, kPowerSum_natCast, zero_add, two_mul u, map_add, map_add, hn F]
  ring

/-- **The characteristic numbers of real bundles over `S⁴ʳ`, `r` odd, are even.** Let `X` be an
oriented sphere of dimension `4r` with an odd number `r` and `E` a real vector bundle over `X`. Then
`s_{2r}(E ⊗ ℂ)[X] / (2r)!` is an even integer. -/
theorem exists_topEval_powerSum_complexify_eq (e : X ≃ₜ sphere (0 : S) 1)
    (hS : finrank ℝ S = 4 * r + 1) (hr : Odd r) (o : HomologicalOrientation X M (2 * (2 * r)))
    (hM : finrank ℝ M = 2 * (2 * r)) {V ι : Type} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {E : ProjectionBundle X V} (hk : E.HasRank k)
    (b : OrthonormalBasis ι ℝ V) : ∃ n : ℤ, ∀ (F : Type) [Field F],
      topEval o hM ((hk.complexify b).powerSum F (2 * r)) =
        ((2 * r).factorial : F) * (2 * n) := by
  obtain ⟨g, -, -, h⟩ := exists_powerSum_complexify_eq e hS hr
  obtain ⟨n, hn⟩ := h hk b
  refine ⟨n * evalInt (exists_liftChain_eq o hM).choose g, fun F _ ↦ ?_⟩
  rw [hn F, map_zsmul, topEval, evalInt_changeRing, zsmul_eq_mul]
  push_cast
  ring

/-- **The characteristic numbers of families of real projections over `S⁴ʳ`, `r` odd, are even.**
Let `A` be a continuous family of idempotent symmetric real matrices over an oriented sphere `X` of
dimension `4r` with an odd number `r`, and let `P` be the family of the same matrices with complex
entries. Then `s_{2r}(P)[X] / (2r)!` is an even integer. -/
theorem exists_topEval_kPowerSum_realProj_eq [ConnectedSpace X] (e : X ≃ₜ sphere (0 : S) 1)
    (hS : finrank ℝ S = 4 * r + 1) (hr : Odd r) (hm : 0 < 2 * r)
    (o : HomologicalOrientation X M (2 * (2 * r))) (hM : finrank ℝ M = 2 * (2 * r))
    (A : C(X, Matrix (Fin N) (Fin N) ℝ)) (hA : ∀ x, A x * A x = A x) (hA' : ∀ x, (A x)ᵀ = A x)
    (hk : ∀ x, (A x).rank = k) : ∃ n : ℤ, ∀ (F : Type) [Field F],
      topEval o hM (kPowerSum X F hm (realProj A hA hA').toK) =
        ((2 * r).factorial : F) * (2 * n) := by
  obtain ⟨u, -, hu⟩ := exists_realProj_toK_eq e hS hr A hA hA' hk
  exact exists_topEval_even e (by rw [hS]; ring) hm o hM hu

end Numbers

end TopComb.RealSphereBundles
