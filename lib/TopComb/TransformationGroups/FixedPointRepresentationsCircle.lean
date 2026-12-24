module

public import TopComb.TransformationGroups.FixedPointRepresentationsSkeleton
public import TopComb.TransformationGroups.EquivariantJoinMapsFiniteHomotopy

@[expose] public section

/-!
# Circle actions on manifolds with stably trivial tangent bundle over a skeleton

Let the circle group act smoothly on the connected manifold `M`, let the groups `π_{2j}(M)` be
finite for `1 ≤ j ≤ n - 1`, and let the tangent bundle of `M` be stably trivial over the
`2n`-skeleton of a CW-structure of `M`. Then `Θ_x - Θ_y` is divisible by `(1 - t)^{ω(n)}` in
`R(S¹) = ℤ[t, t⁻¹]` for two fixed points `x` and `y`, where `ω(n) = 2[n/2] + 2`.

For a suitable `q ≥ 1` there is a map `ψ : S S(n) → M` which is equivariant for the action
`(c, z) ↦ cᵠ z` on `M` and has the values `x` and `y` in the vertices. The underlying bundle of
`ψ*(TM)` is stably trivial, so that the element `Θ_x - Θ_y` for this action is in the kernel of
`RO(G) → KO_G(S(n + 1))`.

* `TopComb.one_sub_pow_dvd_of_isStablyTrivial`: the theorem.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.11.8 (p. 366).
-/

noncomputable section

open Bundle Set Topology CategoryTheory Function Metric
open Algebra (GrothendieckAddGroup)
open scoped unitInterval Manifold ContDiff LaurentPolynomial

namespace TopComb

open LinearBundle KTheory EquivariantVectorBundle

/-- For a surjective character the set `CyclicSkeleton χ m` is the whole sphere `S(m + 1)`. -/
theorem surjective_cyclicSkeletonIncl {G : Type} [Group G] [TopologicalSpace G] {χ : G →ₜ* Circle}
    (hχ : Surjective χ) (m : ℕ) : Surjective (cyclicSkeletonIncl χ m) := fun z => by
  obtain ⟨⟨v, c⟩, h⟩ := diskJoinMap_surjective z
  obtain ⟨g, rfl⟩ := (surjective_unitOfCircle.comp hχ) c
  exact ⟨⟨z, (v, g), h⟩, rfl⟩

section Tangent

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  [MulAction G M] [ContMDiffSMul J IM ∞ G M] {x y : M}
  (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)
  [FiniteDimensional ℝ EG] [J.Boundaryless] [CompactSpace G] [IsTopologicalGroup G]
  {χ : G →ₜ* Circle}

/-- **Divisibility by `(1 - t)ⁿ⁺¹`**: let `G` be isomorphic to the circle group by `χ`, let `x` and
`y` be fixed points which are joined over the sphere `S(n)`, `n ≥ 1`, and let the pull-back of the
tangent bundle along every map `S S(n) → M` be stably trivial. Then `(1 - t)ⁿ⁺¹` divides
`Θ_x - Θ_y` in `R(G) = ℤ[t, t⁻¹]`. -/
theorem one_sub_pow_dvd_of_joinedOverSphere_of_isStablyTrivial (hχ : Bijective χ) {n : ℕ}
    (hn : n ≠ 0) (h : JoinedOverSphere (unitCharacter χ) (fun g z => g • z) n x y)
    (hT : ∀ ψ : C(Suspension (CSphere n), M),
      ((tangentBundleOf IM M).pullback ψ).IsStablyTrivial) :
    (1 - LaurentPolynomial.T 1) ^ (n + 1) ∣
      (circleRepEquiv χ hχ).symm (tangentDifference J IM hx hy) := by
  have : T2Space G := .of_injective_continuous hχ.1 χ.continuous
  let _ : MulAction G (CSphere n) := .compHom _ (unitCharacter χ)
  have : ContinuousSMul G (CSphere n) :=
    ⟨((continuous_unitCharacter χ).comp continuous_fst).smul continuous_snd⟩
  let _ : MulAction G (CSphere (n + 1)) := .compHom _ (unitCharacter χ)
  have : ContinuousSMul G (CSphere (n + 1)) :=
    ⟨((continuous_unitCharacter χ).comp continuous_fst).smul continuous_snd⟩
  obtain ⟨F, hF, h0, h1⟩ := h
  obtain ⟨a, ψ, ha, hb⟩ := exists_suspension_class IM J hx hy F hF h0 h1
  have h2 := pointPullback_suspensionBeta_skeleton_eq_zero J hχ.1 (fun _ _ => rfl) hn a
    (by rw [ha]; exact (TopVectorBundle.exists_of_eq_zsmul_iff _).2 (hT ψ))
  have h3 := pointPullback_complexGroup_eq_zero J h2
  -- the sphere `S(n + 1)` is the space `CyclicSkeleton χ n`
  have hi := surjective_cyclicSkeletonIncl hχ.2 n
  let e := ((cyclicSkeletonIncl χ n).continuous.isClosedEmbedding
    (injective_cyclicSkeletonIncl χ n)).isEmbedding.toHomeomorphOfSurjective hi
  have h4 : pointPullback ℂ G (CSphere (n + 1)) (complexGroup G (suspensionBeta ℝ G _ a)) = 0 := by
    rw [pointPullback_eq_mapGroup (⟨e.symm, e.symm.continuous⟩ : C(_, CyclicSkeleton χ n))
      (fun g z => ?_), h3, map_zero]
    refine e.injective ?_
    exact (e.apply_symm_apply _).trans
      (congrArg (unitCharacter χ g • ·) (e.apply_symm_apply z)).symm
  have h5 : complexGroup G (suspensionBeta ℝ G _ a) = -tangentDifference J IM hx hy := by
    rw [hb, map_sub, complexGroup_of, complexGroup_of, tangentDifference, neg_sub]
  rw [h5, map_neg, neg_eq_zero] at h4
  rwa [← pointPullback_circleRepEquiv_eq_zero_iff χ (k := n) (fun _ _ => rfl) J hχ,
    AddEquiv.apply_symm_apply]

/-- **Theorem VI.11.8, second half, for maps of spheres**: let `G` be isomorphic to the circle group
by `χ`, let `x` and `y` be fixed points of a smooth action on a connected manifold `M`, let
`π_{2j}(M)` be finite for `1 ≤ j < n`, `n ≥ 1`, and let the pull-back of the tangent bundle along
every map `S S(n) → M` be stably trivial. Then `(1 - t)^{ω(n)}` divides `Θ_x - Θ_y` in
`R(G) = ℤ[t, t⁻¹]`, where `ω(n) = 2[n/2] + 2` (G. E. Bredon, *Introduction to Compact Transformation
Groups*, Theorem VI.11.8 (p. 366)). -/
theorem one_sub_pow_dvd_of_pullback_isStablyTrivial [PathConnectedSpace M] (hχ : Bijective χ)
    {n : ℕ} (hn : n ≠ 0)
    (hM : ∀ j, 1 ≤ j → j < n → Finite (HomotopyGroup (Fin (2 * j)) M x))
    (hT : ∀ ψ : C(Suspension (CSphere n), M),
      ((tangentBundleOf IM M).pullback ψ).IsStablyTrivial) :
    (1 - LaurentPolynomial.T 1) ^ (2 * (n / 2) + 2) ∣
      (circleRepEquiv χ hχ).symm (tangentDifference J IM hx hy) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul («I» := J) (I' := IM) ∞
  have : T2Space G := .of_injective_continuous hχ.1 χ.continuous
  -- the action of the unit complex numbers
  have hb : Bijective (unitCharacter χ) := ⟨injective_unitCharacter hχ.1,
    surjective_unitOfCircle.comp hχ.2⟩
  let e := MulEquiv.ofBijective (unitCharacter χ) hb
  let e' := Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) (continuous_unitCharacter χ)
  have hw : Continuous (e.symm : UnitC →* G) := e'.symm.continuous
  let _ : MulAction UnitC M := .compHom M (e.symm : UnitC →* G)
  have : ContinuousSMul UnitC M := ⟨(hw.comp continuous_fst).smul continuous_snd⟩
  obtain ⟨q, hq, F, hF, h0, h1⟩ := exists_joinedOverSphere_pow_of_finite (M := M) (x := x) (y := y)
    (fun c => hx _) (fun c => hy _) (Nat.one_le_iff_ne_zero.2 hn) hM
  -- the action through the power map
  have hmul : ∀ g h : G, (g * h) ^ q = g ^ q * h ^ q := fun g h => hχ.1 (by
    rw [map_pow, map_mul, map_mul, map_pow, map_pow, mul_pow])
  let φ : G →* G := { toFun := fun g => g ^ q, map_one' := one_pow q, map_mul' := hmul }
  have : ContMDiffSMul J IM ∞ G (ActionThrough φ M) :=
    contMDiffSMul_actionThrough φ J IM (contMDiff_pow q)
  let D := tangentDifference J IM (M := ActionThrough φ M) (x := x) (y := y)
    (fun g => hx (φ g)) (fun g => hy (φ g))
  have h2 : (1 - LaurentPolynomial.T 1) ^ (n + 1) ∣ (circleRepEquiv χ hχ).symm D :=
    one_sub_pow_dvd_of_joinedOverSphere_of_isStablyTrivial IM J (M := ActionThrough φ M) _ _ hχ hn
      ⟨F, fun g v t => (hF (unitCharacter χ g) v t).trans (by
        change e.symm (e g ^ q) • F (v, t) = g ^ q • F (v, t)
        rw [← map_pow, e.symm_apply_apply]), h0, h1⟩ hT
  have h4 : (1 - LaurentPolynomial.T 1) ^ (n + 1) ∣
      (circleRepEquiv χ hχ).symm (tangentDifference J IM hx hy) := by
    refine one_sub_T_pow_dvd_of_substPow hq ?_
    convert h2 using 1
    refine eq_of_traceHom_laurentRep χ hχ.2 fun g => ?_
    have h3 : ∀ a, laurentRep χ ((circleRepEquiv χ hχ).symm a) = a :=
      (circleRepEquiv χ hχ).apply_symm_apply
    rw [h3, traceHom_tangentDifference_actionThrough, traceHom_laurentRep, eval₂_substPow,
      ← map_pow, ← map_pow, ← traceHom_laurentRep, h3]
    rfl
  rcases Nat.even_or_odd n with hn' | hn'
  · refine (pow_dvd_pow _ ?_).trans
      (one_sub_T_pow_succ_dvd hn'.add_one (invert_tangentDifference J IM hx hy hχ) h4)
    obtain ⟨m, hm⟩ := hn'
    omega
  · refine (pow_dvd_pow _ ?_).trans h4
    obtain ⟨m, hm⟩ := hn'
    omega

/-- **Theorem VI.11.8, second half.** Let `G` be isomorphic to the circle group by `χ`, let `x` and
`y` be fixed points of a smooth action on a connected manifold `M`, let `π_i(M)` be finite for all
even `i` with `2 ≤ i ≤ 2n - 2`, and let the tangent bundle of `M` be stably trivial over the
`2n`-skeleton of a CW-structure of `M`. Then `(1 - t)^{ω(n)}` divides `Θ_x - Θ_y` in
`R(G) = ℤ[t, t⁻¹]`, where `ω(n) = 2[n/2] + 2` and `t` is the representation `χ` (G. E. Bredon,
*Introduction to Compact Transformation Groups*, Theorem VI.11.8 (p. 366)). -/
theorem one_sub_pow_dvd_of_isStablyTrivial [PathConnectedSpace M] [T2Space M]
    [CWComplex (univ : Set M)] (hχ : Bijective χ) (n : ℕ)
    (hM : ∀ j, 1 ≤ j → j < n → Finite (HomotopyGroup (Fin (2 * j)) M x))
    (hT : ((tangentBundleOf IM M).pullback
      (Y := (CWComplex.skeleton (univ : Set M) (2 * n : ℕ) : Set M))
        ⟨Subtype.val, continuous_subtype_val⟩).IsStablyTrivial) :
    (1 - LaurentPolynomial.T 1) ^ (2 * (n / 2) + 2) ∣
      (circleRepEquiv χ hχ).symm (tangentDifference J IM hx hy) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact one_sub_pow_dvd_of_finite J IM hx hy hχ 0 hM
  · refine one_sub_pow_dvd_of_pullback_isStablyTrivial IM J hx hy hχ hn hM fun ψ => ?_
    obtain ⟨g, hg⟩ := exists_homotopic_mapsTo_skeleton_suspension hn ψ
    obtain ⟨i⟩ := (tangentBundleOf IM M).nonempty_pullback_iso_of_homotopic hg
    exact (hT.pullback g).of_iso (TopVectorBundle.pullbackPullbackIso _ _ _ ≪≫ i.symm)

end Tangent

end TopComb
