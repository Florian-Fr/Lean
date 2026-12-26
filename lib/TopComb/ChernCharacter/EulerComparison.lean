module

public import TopComb.ChernCharacter.PointThomClasses

/-!
# Chern classes and Euler classes of normalized bundles

Let `E` be a complex vector bundle of rank `r ≥ 1` over a path connected space. The Thom class of
`E` and the Thom class of the normalized bundle of `E` (`IndexClasses.OrBundle.ofComplex`), which
restricts to unit classes, differ by the factor `± σ^r`, `σ` as in
`ComplexProjectionBundle.thomScale`. So `c_r(E) = ± σ^r e(E)`
(`ComplexProjectionBundle.exists_chernClass_eq_euler`). In particular the first Chern class of the
tautological line bundle over a projective space is `± σ` times the class
`IndexClasses.tautClass` (`ComplexProjectionBundle.exists_chernClass_linesBundle`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology Module Set TauCeti
open TopComb.FramedManifolds TopComb.InvolutionSignature TopComb.IndexClasses
open TopComb.Geometry

namespace TopComb.IndexClasses

/-- The pull back of a class with unit classes as restrictions along a linear frame of a fibre is a
unit class. -/
theorem isUnitClass_pairPull_frame {K E F : Type} [TopologicalSpace K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : C(K, E →L[ℝ] E)} [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hP : ∀ x, IsIdempotentElem (P x)) {r : ℕ}
    {Θ : PairH ℝ (BaseBordism.Tot P) {z | z.vec ≠ 0} r} {x : K}
    (h : IsUnitClass (fibreClass hP Θ x)) (hF : finrank ℝ F = r)
    {ι : F →L[ℝ] E} (hι : Function.Injective ι)
    {j : C(F, BaseBordism.Tot P)} (hj : ∀ v, (j v).pt = x) (hj' : ∀ v, (j v).vec = ι v)
    (hm : MapsTo j {0}ᶜ {z | z.vec ≠ 0}) : IsUnitClass (pairPull j hm r Θ) := by
  let ι₁ : F →ₗ[ℝ] (P x : E →ₗ[ℝ] E).range := (ι : F →ₗ[ℝ] E).codRestrict _ fun y ↦
    ⟨ι y, by
      have h₀ := (j y).apply_vec
      rw [hj, hj'] at h₀
      exact h₀⟩
  have hi₁ : Function.Injective ι₁ := fun a b hab ↦ hι (congrArg Subtype.val hab)
  let φ : F ≃L[ℝ] (P x : E →ₗ[ℝ] E).range :=
    (LinearEquiv.ofInjectiveOfFinrankEq ι₁ hi₁
      (hF.trans h.finrank_eq.symm)).toContinuousLinearEquiv
  have h₁ : pairPull j hm r Θ = linPull φ r (fibreClass hP Θ x) :=
    (LinearMap.congr_fun (pairPull_congr (ContinuousMap.ext fun y ↦
      BaseBordism.Tot.ext (hj y) (hj' y)) _ _ r) Θ).trans (pairPull_pairPull _ _ _ _ _ _).symm
  exact h₁ ▸ h.linPull φ

end TopComb.IndexClasses

namespace TopComb.ComplexProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (E : ComplexProjectionBundle X V)

theorem isIdempotentElem_pr (x : X) : IsIdempotentElem (E.pr x) :=
  ContinuousLinearMap.ext fun v ↦ E.idem x v

theorem isIdempotentElem_realFam (x : X) : IsIdempotentElem (realFam E.pr x) :=
  ContinuousLinearMap.ext fun v ↦ E.idem x v

/-- The total space of `E` as the total space of a family of real operators. -/
def toRealTot : C(E.Tot, BaseBordism.Tot (realFam E.pr)) :=
  ⟨fun z ↦ .of z.pt z.vec (E.mem_fiber.1 z.vec_mem),
    BaseBordism.Tot.continuous_iff.2 ⟨Tot.continuous_pt, Tot.continuous_vec⟩⟩

theorem mapsTo_toRealTot : MapsTo E.toRealTot {z | z.vec ≠ 0} {z | z.vec ≠ 0} := fun _ h ↦ h

variable {E} [FiniteDimensional ℂ V] {k : ℕ}

/-- A class of the total space that restricts to unit classes is a multiple of the Thom class. -/
theorem HasRank.exists_pairPull_toRealTot [PathConnectedSpace X] (hr : E.HasRank (k + 1))
    {Θ : PairH ℝ (BaseBordism.Tot (realFam E.pr)) {z | z.vec ≠ 0} (2 * (k + 1))}
    (hΘ : ∀ x, IsUnitClass (fibreClass E.isIdempotentElem_realFam Θ x)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ hr.thomClass ℝ =
      (ε * thomScale ^ (k + 1)) •
        pairPull E.toRealTot E.mapsTo_toRealTot (2 * (k + 1)) Θ := by
  obtain ⟨a, ha⟩ := (hr.bijective_thom_degree ℝ (zero_add _)).2
    (pairPull E.toRealTot E.mapsTo_toRealTot (2 * (k + 1)) Θ)
  obtain ⟨c, rfl, -⟩ := existsUnique_smul_one (X := X) a
  have h₁ : pairPull E.toRealTot E.mapsTo_toRealTot (2 * (k + 1)) Θ = c • hr.thomClass ℝ := by
    refine ha.symm.trans ?_
    change PairCohomology.cup _ (cohomologyMap _ 0 (c • cohomologyOne (K := ℝ))) _ = _
    rw [map_smul, cohomologyMap_one, map_smul, LinearMap.smul_apply]
    exact congrArg (c • ·) (PairCohomology.cup_one _ _)
  let x : X := Classical.arbitrary X
  have hF : finrank ℂ (EuclideanSpace ℂ (Fin (k + 1))) = k + 1 := finrank_euclideanSpace_fin
  let e : EuclideanSpace ℂ (Fin (k + 1)) ≃L[ℂ] E.fiber x := .ofFinrankEq (hF.trans (hr x).symm)
  let ι : EuclideanSpace ℂ (Fin (k + 1)) →L[ℂ] V := (E.fiber x).subtypeL.comp (e : _ →L[ℂ] _)
  have hι : Function.Injective ι := Subtype.val_injective.comp e.injective
  have h (v) : ι v ∈ E.fiber x := (e v).2
  obtain ⟨u, hu, hu'⟩ := exists_pointThom_eq hF
  let j := E.toRealTot.comp (E.frameMap x ι h)
  have hj : MapsTo j {0}ᶜ {z | z.vec ≠ 0} := fun v hv ↦ mapsTo_frameMap h hι hv
  have h₂ : pairPull j hj (2 * (k + 1)) Θ = (c * thomScale ^ (k + 1)) • u := by
    rw [mul_smul, ← hu', ← hr.pullback_thomClass ℝ hF h hι, ← map_smul, ← h₁]
    exact (pairPull_pairPull _ _ _ _ _ _).symm
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have h₃ : IsUnitClass (pairPull j hj (2 * (k + 1)) Θ) :=
    isUnitClass_pairPull_frame E.isIdempotentElem_realFam (hΘ x)
      (by rw [finrank_real_of_complex, hF]) (ι := ι.restrictScalars ℝ) hι (fun _ ↦ rfl)
      (fun _ ↦ rfl) hj
  obtain ⟨ε, hε, h₄⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ c * thomScale ^ (k + 1) = ε := by
    refine ⟨_, ?_, rfl⟩
    rcases hu.eq_or_eq_neg h₃ with h₄ | h₄
    · exact .inl (smul_left_injective ℝ hu.ne_zero ((h₂.symm.trans h₄).trans (one_smul ℝ u).symm))
    · exact .inr (smul_left_injective ℝ hu.ne_zero ((h₂.symm.trans h₄).trans
        (neg_one_smul ℝ u).symm))
  refine ⟨ε, hε, ?_⟩
  rw [h₁, smul_smul, mul_assoc, mul_comm _ c, h₄]
  rcases hε with rfl | rfl <;> simp

/-- **The top Chern class and the Euler class**: `c_r(E) = ± σ^r e(E)` for a bundle of rank `r ≥ 1`
over a path connected space, `e(E)` the Euler class of the normalized bundle. -/
theorem HasRank.exists_chernClass_eq_euler [PathConnectedSpace X] (hr : E.HasRank (k + 1))
    (hb : ∃ C : ℝ, ∀ x, ‖E.pr x‖ ≤ C) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      hr.chernClass ℝ (k + 1) = (ε * thomScale ^ (k + 1)) •
        (OrBundle.ofComplex E.pr E.isIdempotentElem_pr hb hr).euler := by
  let ξ := OrBundle.ofComplex E.pr E.isIdempotentElem_pr hb hr
  obtain ⟨ε, hε, h⟩ := hr.exists_pairPull_toRealTot (Θ := ξ.Θ) ξ.unit
  refine ⟨ε, hε, ?_⟩
  rw [← hr.zeroSection_thomClass ℝ, h, map_smul, map_smul]
  refine congrArg (_ • ·) ?_
  refine (congrArg (cohomologyMap (TopCat.ofHom E.zeroSection) (2 * (k + 1)))
    (toAbs_pairPull E.toRealTot E.mapsTo_toRealTot (2 * (k + 1)) ξ.Θ)).trans ?_
  exact absPull_absPull _ _ _ _

/-- The tautological line bundle over the projective space of the lines of `ℂᵐ`. -/
def linesBundle (m : ℕ) : ComplexProjectionBundle (ComplexLines m) (ComplexEuclidean m) where
  pr := lineProj m
  idem := lineProj_apply_apply
  symm L := (isSelfAdjoint_starProjection L.submodule).isSymmetric

theorem hasRank_linesBundle (m : ℕ) : (linesBundle m).HasRank 1 := finrank_range_lineProj

/-- **The first Chern class of the tautological line bundle** is `± σ` times the class
`tautClass`. -/
theorem exists_chernClass_linesBundle (m : ℕ) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    (hasRank_linesBundle (m + 1)).chernClass ℝ 1 = (ε * thomScale) • tautClass m := by
  obtain ⟨ε, hε, h⟩ := (hasRank_linesBundle (m + 1)).exists_chernClass_eq_euler (k := 0)
    (exists_bound_of_compact _)
  exact ⟨ε, hε, h.trans (congrArg (fun a : ℝ ↦ (ε * a) • tautClass m) (pow_one thomScale))⟩

end TopComb.ComplexProjectionBundle
