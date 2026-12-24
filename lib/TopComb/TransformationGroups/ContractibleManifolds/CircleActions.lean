module

public import TopComb.BorelCech.CircleGysin
public import TopComb.Cech.CircleRootsQuotient
public import TopComb.Cech.TorusCircleQuotient
public import TopComb.TransformationGroups.ComplementaryDimensionSectionCorrespondence
public import TopComb.TransformationGroups.ContractibleManifolds.OrthogonalActions
public import Mathlib.Analysis.Complex.Isometry

/-!
# Circle actions with fixed point set of codimension two

Corollary V.2.3 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 233. Let the circle act locally smoothly on a compact simply connected `n`-manifold `M`
which is a cohomology `n`-sphere, `n ≥ 2` and `n ≠ 4, 5`. If `M^{S¹}` is homeomorphic to `Sⁿ⁻²`,
then `M` is homeomorphic to `Sⁿ ⊂ ℝⁿ⁺¹`, and the action is equivalent to the rotations `z ↦ zᵏ` in
the first two coordinates for some `k ≥ 1`. If the action is effective, then `k = 1`.

The principal orbits are circles, so that the action has complementary dimension `n - 2` for a
representation `ρ : S¹ → O(2)`. Every element of the circle is a square, so `ρ` is a homomorphism
into the rotations `S¹`, which is a power `z ↦ zᵏ`.

* `TopComb.exists_pow_rotation`: the representations of the circle on `ℝ²` that are transitive on
  the unit circle.
* `TopComb.exists_circle_rotation_homeomorph`: Corollary V.2.3.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace MulAction Module TauCeti Metric
open scoped ComplexConjugate

namespace TopComb

/-- An orthogonal representation of the circle on `ℝ²` acts by rotations. -/
theorem exists_circle_rotation (ρ : Circle →* Matrix.orthogonalGroup (Fin 2) ℝ)
    (J : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ) (z : Circle) :
    ∃ a : Circle, ∀ v, J (orthogonalOp ρ z v) = a * J v := by
  obtain ⟨w, rfl⟩ : ∃ w : Circle, w ^ 2 = z := exists_pow_eq_circle two_pos z
  let L : ℂ →ₗᵢ[ℝ] ℂ :=
    { toLinearMap := J.toLinearEquiv.toLinearMap ∘ₗ (orthogonalOp ρ w).toLinearMap ∘ₗ
        J.symm.toLinearEquiv.toLinearMap
      norm_map' := fun z => by
        change ‖J (orthogonalOp ρ w (J.symm z))‖ = ‖z‖
        rw [J.norm_map, norm_orthogonalOp_apply, J.symm.norm_map] }
  let L' : ℂ ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.ofSurjective L
    (LinearMap.injective_iff_surjective.1 L.injective)
  have hL : ∀ v, J (orthogonalOp ρ w v) = L' (J v) := fun v => by
    change _ = J (orthogonalOp ρ w (J.symm (J v)))
    rw [J.symm_apply_apply]
  have h₂ : ∀ v, J (orthogonalOp ρ (w ^ 2) v) = L' (L' (J v)) := fun v => by
    rw [pow_two, orthogonalOp_mul_apply, hL, hL]
  obtain ⟨a, ha | ha⟩ := linear_isometry_complex L'
  · refine ⟨a * a, fun v => ?_⟩
    rw [h₂, ha, rotation_apply, rotation_apply, Circle.coe_mul, mul_assoc]
  · refine ⟨1, fun v => ?_⟩
    rw [h₂, ha, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, rotation_apply,
      rotation_apply, Complex.conjLIE_apply, Complex.conjLIE_apply, map_mul, Complex.conj_conj,
      ← Circle.coe_inv_eq_conj, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel]

/-- **Representations of the circle on `ℝ²`**: a continuous homomorphism `S¹ → O(2)` that is
transitive on the unit circle is `z ↦ zᵏ` for some `k ≥ 1`, in suitable orthogonal coordinates
`ℝ² ≃ ℂ`. -/
theorem exists_pow_rotation (ρ : Circle →* Matrix.orthogonalGroup (Fin 2) ℝ) (hρ : Continuous ρ)
    (hρt : ∀ u v : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → ‖v‖ = 1 → ∃ g, orthogonalOp ρ g u = v) :
    ∃ k : ℕ, 0 < k ∧ ∃ J : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ, ∀ (z : Circle) v,
      J (orthogonalOp ρ z v) = (z : ℂ) ^ k * J v := by
  let J : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  choose χ hχ using exists_circle_rotation ρ J
  let v₀ : EuclideanSpace ℝ (Fin 2) := J.symm 1
  have hv₀ : J v₀ = 1 := J.apply_symm_apply 1
  have hχ₀ : ∀ z, (χ z : ℂ) = J (orthogonalOp ρ z v₀) := fun z => by rw [hχ, hv₀, mul_one]
  let χ' : Circle →ₜ* Circle :=
    { toFun := χ
      map_one' := Circle.ext (by rw [hχ₀, orthogonalOp_one]; exact hv₀)
      map_mul' := fun z w => Circle.ext (by
        rw [hχ₀, orthogonalOp_mul_apply, hχ, hχ, hv₀, mul_one, Circle.coe_mul])
      continuous_toFun := continuous_induced_rng.2 (by
        refine (J.continuous.comp
          ((continuous_orthogonalOp ρ hρ).clm_apply continuous_const)).congr
            fun z => (hχ₀ z).symm) }
  obtain ⟨k, hk, -⟩ := χ'.existsUnique_circle_eq_zpow
  have hJ : ∀ (z : Circle) v, J (orthogonalOp ρ z v) = (z : ℂ) ^ k * J v := fun z v => by
    rw [hχ, ← Circle.coe_zpow]
    exact congrArg (fun a : Circle => (a : ℂ) * J v) (hk z)
  have hv₁ : ‖v₀‖ = 1 := by rw [← J.norm_map, hv₀, norm_one]
  have hk₀ : k ≠ 0 := by
    rintro rfl
    obtain ⟨z, hz⟩ := hρt v₀ (-v₀) hv₁ (by rw [norm_neg, hv₁])
    have h := hJ z v₀
    rw [hz, map_neg, hv₀, zpow_zero, mul_one] at h
    norm_num at h
  rcases lt_or_gt_of_ne hk₀ with hneg | hpos
  · refine ⟨k.natAbs, Int.natAbs_pos.2 hk₀, J.trans Complex.conjLIE, fun z v => ?_⟩
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hJ,
      Complex.conjLIE_apply, Complex.conjLIE_apply, map_mul, map_zpow₀, ← Circle.coe_inv_eq_conj,
      Circle.coe_inv, inv_zpow', ← zpow_natCast, Int.ofNat_natAbs_of_nonpos hneg.le]
  · refine ⟨k.natAbs, Int.natAbs_pos.2 hk₀, J, fun z v => ?_⟩
    rw [hJ, ← zpow_natCast, Int.natAbs_of_nonneg hpos.le]

/-- **The coordinates of `ℝ² × W`**, where `J : ℝ² ≃ ℂ` is an isometry and `W` has dimension
`m + 1`: an isometry onto `ℝᵐ⁺³` with first two coordinates the real and imaginary part of `J`, and
further coordinates that depend only on `W`. -/
theorem exists_isometry_planar (J : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ) {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {m : ℕ}
    (hW : finrank ℝ W = m + 1) :
    ∃ L : WithLp 2 (EuclideanSpace ℝ (Fin 2) × W) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 3)),
      (∀ w, (L w 0 : ℂ) + L w 1 * Complex.I = J w.fst) ∧
        ∀ w w', w.snd = w'.snd → ∀ i : Fin (m + 3), 2 ≤ (i : ℕ) → L w i = L w' i := by
  let B : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr
  let f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × W) → EuclideanSpace ℝ (Fin (m + 3)) := fun w =>
    WithLp.toLp 2 (Fin.cons (J w.fst).re (Fin.cons (J w.fst).im (B w.snd).ofLp))
  let L : WithLp 2 (EuclideanSpace ℝ (Fin 2) × W) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 3)) :=
    { toFun := f
      map_add' := fun v w => by
        ext i
        refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [f]
      map_smul' := fun c w => by
        ext i
        refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [f]
      norm_map' := fun w => by
        change ‖f w‖ = ‖w‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          EuclideanSpace.real_norm_sq_eq, ← J.norm_map, ← B.norm_map w.snd,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc,
          Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
        rfl }
  have hn : finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 2) × W)) =
      finrank ℝ (EuclideanSpace ℝ (Fin (m + 3))) := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, hW]
    omega
  refine ⟨L.toLinearIsometryEquiv hn, fun w => Complex.re_add_im (J w.fst), fun w w' h i hi => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin (m + 1), i = j.succ.succ :=
    ⟨⟨i - 2, by omega⟩, Fin.ext (by simp only [Fin.val_succ]; omega)⟩
  exact congrArg (fun u => (B u).ofLp j) h

/-- **The representation `ρ ⊕ 1` of the circle on `ℝ² × W`** in the coordinates of `ℝᵐ⁺³`: an action
equivalent to it on the unit sphere is the rotation by `zᵏ` in the first two coordinates, for some
`k ≥ 1`. -/
theorem exists_circle_rotation_homeomorph_of_unitSphere {M : Type*} [TopologicalSpace M]
    [MulAction Circle M] {ρ : Circle →* Matrix.orthogonalGroup (Fin 2) ℝ} (hρ : Continuous ρ)
    (hρt : ∀ u v : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → ‖v‖ = 1 → ∃ g, orthogonalOp ρ g u = v)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {m : ℕ}
    (hW : finrank ℝ W = m + 1)
    (F : M ≃ₜ sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × W)) 1)
    (hF : ∀ (z : Circle) (x : M), (F (z • x)).1 = orthogonalAddTrivial ρ _ z (F x).1) :
    ∃ k : ℕ, 0 < k ∧ ∃ E : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1,
      ∀ (z : Circle) (x : M),
        ((E (z • x)).1 0 : ℂ) + (E (z • x)).1 1 * Complex.I =
            (z : ℂ) ^ k * ((E x).1 0 + (E x).1 1 * Complex.I) ∧
          ∀ i : Fin (m + 3), 2 ≤ (i : ℕ) → (E (z • x)).1 i = (E x).1 i := by
  obtain ⟨k, hk, J, hJ⟩ := exists_pow_rotation ρ hρ hρt
  obtain ⟨L, hL, hL'⟩ := exists_isometry_planar J hW
  let S : sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × W)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 := L.toHomeomorph.subtype fun v => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
    exact (congrArg (· = 1) (L.norm_map v)).to_iff.symm
  refine ⟨k, hk, F.trans S, fun z x => ⟨?_, fun i hi => ?_⟩⟩
  · change (L (F (z • x)).1 0 : ℂ) + L (F (z • x)).1 1 * Complex.I =
      (z : ℂ) ^ k * (L (F x).1 0 + L (F x).1 1 * Complex.I)
    rw [hL, hL, hF, ← hJ]
    rfl
  · exact hL' _ _ (congrArg (fun v => v.snd) (hF z x)) i hi

/-- The quotient of the circle by a proper closed subgroup has dimension one. -/
theorem coveringDim_circle_quotient {H : Subgroup Circle} (hH : IsClosed (H : Set Circle))
    (hne : H ≠ ⊤) : coveringDim (Circle ⧸ H) = 1 := by
  obtain ⟨m, hm, h⟩ := Cech.exists_eq_setOf_pow_eq_one_of_isClosed_circle hH hne
  obtain rfl : H = Cech.circleRoots m := Subgroup.ext fun w => (h w).trans Cech.mem_circleRoots.symm
  rw [(Cech.circleRootsQuotientHomeomorph hm).coveringDim_congr,
    coveringDim_eq_of_chartedSpace (E := EuclideanSpace ℝ (Fin 1)), finrank_euclideanSpace_fin]
  rfl

/-- **Corollary V.2.3** (Bredon, *Introduction to Compact Transformation Groups*, Corollary V.2.3,
p. 233), for `n = m + 2 ≠ 4, 5`. Let the circle act locally smoothly on a compact simply connected
`n`-manifold `M` which is a cohomology `n`-sphere. If `M^{S¹}` is homeomorphic to `Sⁿ⁻²`, then the
action is equivalent to the action on `Sⁿ ⊂ ℝⁿ⁺¹` by the rotations `zᵏ`, `k ≥ 1`, in the first two
coordinates. If the action is effective, then `k = 1`. -/
theorem exists_circle_rotation_homeomorph {m : ℕ} (h₂ : m ≠ 2) (h₃ : m ≠ 3) {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 2))) M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [SimplyConnectedSpace M] [MulAction Circle M]
    [ContinuousSMul Circle M] (hM : IsLocallySmooth Circle M)
    (hS : Cech.IsIntCohomologySphere M (m + 2))
    (e : fixedPoints Circle M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ∃ k : ℕ, 0 < k ∧ (FaithfulSMul Circle M → k = 1) ∧
      ∃ E : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1, ∀ (z : Circle) (x : M),
        ((E (z • x)).1 0 : ℂ) + (E (z • x)).1 1 * Complex.I =
            (z : ℂ) ^ k * ((E x).1 0 + (E x).1 1 * Complex.I) ∧
          ∀ i : Fin (m + 3), 2 ≤ (i : ℕ) → (E (z • x)).1 i = (E x).1 i := by
  have hG := BorelCech.isFiniteDimRealLieGroup_circle
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨v⟩ := this
  obtain ⟨x₀, hx₀⟩ := e.symm v
  have : PreconnectedSpace (orbitRel.Quotient Circle M) :=
    inferInstanceAs (PreconnectedSpace (Quotient _))
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1))
  have hloc : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : fixedPoints Circle M) m := by
    have h := (isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin m))
      (e ⟨x₀, hx₀⟩)).map e.symm.isOpenEmbedding
    rwa [finrank_euclideanSpace_fin, e.symm_apply_apply] at h
  have hx : IsLocallyEuclideanAt x₀ (m + 2) := by
    have h := isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin (m + 2))) x₀
    rwa [finrank_euclideanSpace_fin] at h
  have : Nonempty M := ⟨x₀⟩
  obtain ⟨H, hH, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hM
  have hHc : IsClosed (H : Set Circle) := by
    obtain ⟨x, rfl⟩ := hH.1
    exact TauCeti.isClosed_stabilizer (continuous_id.smul continuous_const)
  -- the action is not trivial
  have hne : H ≠ ⊤ := by
    rintro rfl
    have h : ∀ x : M, x ∈ fixedPoints Circle M := fun x g => by
      obtain ⟨a, ha⟩ := hH.2 x
      exact ha ⟨a⁻¹ * g * a, trivial, by
        change a * (a⁻¹ * g * a) * a⁻¹ = g
        group⟩
    let f : fixedPoints Circle M ≃ₜ M :=
      (Homeomorph.setCongr (eq_univ_of_forall h)).trans (Homeomorph.Set.univ M)
    have h₁ := (hloc.map f.isOpenEmbedding).eq hx
    omega
  have hd := coveringDim_circle_quotient hHc hne
  -- the equivalence
  have key : ∃ k : ℕ, 0 < k ∧ ∃ E : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1,
      ∀ (z : Circle) (x : M),
        ((E (z • x)).1 0 : ℂ) + (E (z • x)).1 1 * Complex.I =
            (z : ℂ) ^ k * ((E x).1 0 + (E x).1 1 * Complex.I) ∧
          ∀ i : Fin (m + 3), 2 ≤ (i : ℕ) → (E (z • x)).1 i = (E x).1 i := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨ρ, hρ, hρt, -, F, hF⟩ := exists_suspension_homeomorph (d := 1) hG hM
        (Cech.isLocallyEuclidean_of_chartedSpace (n := 2)) hS hH hd hx₀ hloc
      exact exists_circle_rotation_homeomorph_of_unitSphere hρ hρt (W := ℝ) (finrank_self ℝ) F
        fun z x => WithLp.ofLp_injective 2 (Prod.ext (hF z x).1 (hF z x).2)
    · obtain ⟨ρ, hρ, h⟩ := isComplementaryAction_of_complementaryDimension (d := 1) hG hM hS hH hd
        (by omega) hx₀ hloc
      change IsComplementaryAction ρ m M at h
      obtain ⟨E⟩ := h.nonempty_quotient_homeomorph_closedBall hG hm.ne' h₂ h₃ e
      obtain ⟨F, hF⟩ := h.exists_homeomorph_unitSphere hG hm.ne' hρ E
      exact exists_circle_rotation_homeomorph_of_unitSphere hρ
        (fun _ _ => h.exists_orthogonalOp_eq) finrank_euclideanSpace_fin F hF
  obtain ⟨k, hk, E, hE⟩ := key
  refine ⟨k, hk, fun _ => ?_, E, hE⟩
  -- a primitive `k`-th root of unity acts trivially
  have hk₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  let z : Circle := Circle.exp (2 * Real.pi / k)
  have hz : (z : ℂ) ^ k = 1 := by
    rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hk₀,
      Circle.exp_two_pi, Circle.coe_one]
  have h₁ : z = 1 := eq_of_smul_eq_smul fun x : M => by
    rw [one_smul]
    refine E.injective (Subtype.ext (PiLp.ext fun i => ?_))
    obtain ⟨h₁, h₂⟩ := hE z x
    rw [hz, one_mul] at h₁
    by_cases hi : 2 ≤ (i : ℕ)
    · exact h₂ i hi
    · have hre := congrArg Complex.re h₁
      have him := congrArg Complex.im h₁
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add] at hre him
      obtain rfl | rfl : i = 0 ∨ i = 1 := by
        rcases Nat.lt_or_ge (i : ℕ) 1 with h | h
        · exact .inl (Fin.ext (by rw [Fin.val_zero]; omega))
        · exact .inr (Fin.ext (by rw [Fin.val_one]; omega))
      · exact hre
      · exact him
  obtain ⟨j, hj⟩ := Circle.exp_eq_one.1 h₁
  have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have h₃ : (1 : ℝ) = j * k := by
    field_simp at hj
    nlinarith
  have h₄ : (1 : ℤ) = j * k := by exact_mod_cast h₃
  exact Nat.cast_eq_one.1 (Int.eq_one_of_dvd_one (Int.natCast_nonneg k) ⟨j, by rw [h₄, mul_comm]⟩)

end TopComb
