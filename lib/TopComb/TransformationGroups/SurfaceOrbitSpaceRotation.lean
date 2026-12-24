module

public import TopComb.Cech.TorsorWinding
public import TopComb.TransformationGroups.CodimensionTwo
public import TopComb.TransformationGroups.OrientableOrbitsStrata
public import Mathlib.Analysis.Complex.Isometry

@[expose] public section

/-!
# Slices with orbits of codimension two over interior points

Let a compact Lie group act locally smoothly on `M` with orbits of codimension two. At a point `x`
over an interior point of the surface `M/G` whose orbit is not singular, the isotropy group acts on
the slice `ℂ` through the rotations of a finite order `k`.

* `TopComb.IsRotationChart`: the slice at such a point with its tube.
* `TopComb.exists_rotation_of_notMem_manifoldBoundary`: the finite groups in `O(2)` with quotient a
  surface without boundary consist of rotations.
* `TopComb.exists_isRotationChart`: the existence of the slice.
-/

noncomputable section

open Set Filter Topology MulAction Function Module
open scoped ContDiff ComplexConjugate

namespace TopComb

universe u

section Orthogonal

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  (ρ : K →* Matrix.orthogonalGroup (Fin 2) ℝ)

/-- **Rotations in codimension two.** Let a compact Lie group `K` act orthogonally on `ℝ²` with
two-dimensional orbit space, of which `K(0)` is not a boundary point. Then `K` acts through
rotations: a reflection would have fixed points on the circle, on orbits that are not principal. -/
theorem exists_rotation_of_notMem_manifoldBoundary
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) (hρ : Continuous ρ)
    (J : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ) :
    letI := orthogonalMulAction ρ
    Dense {q : orbitRel.Quotient K (EuclideanSpace ℝ (Fin 2)) | IsLocallyEuclideanAt q 2} →
      Quotient.mk _ 0 ∉ manifoldBoundary (orbitRel.Quotient K (EuclideanSpace ℝ (Fin 2))) 1 →
      (∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧ ∀ k : K, k • w = w → ∀ v : EuclideanSpace ℝ (Fin 2),
        k • v = v) →
        ∃ r : K →* Circle, ∀ k v, J (orthogonalOp ρ k v) = r k * J v := by
  let _ := orthogonalMulAction ρ
  set h := isLinearIsometricAction_orthogonalMulAction ρ
  have := hK.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  rintro hD hb ⟨w₀, hw₀, hw₀'⟩
  have h1 : ∀ k : K, ∃ a : Circle, ∀ v, J (orthogonalOp ρ k v) = a * J v := fun k => by
    let L : ℂ →ₗᵢ[ℝ] ℂ :=
      { toLinearMap := J.toLinearEquiv.toLinearMap ∘ₗ (orthogonalOp ρ k).toLinearMap ∘ₗ
          J.symm.toLinearEquiv.toLinearMap
        norm_map' := fun z => by
          change ‖J (k • J.symm z)‖ = ‖z‖
          rw [J.norm_map, h.norm_smul_eq, J.symm.norm_map] }
    have hL : ∀ v, L (J v) = J (orthogonalOp ρ k v) := fun v => by
      change J (orthogonalOp ρ k (J.symm (J v))) = _
      rw [J.symm_apply_apply]
    let L' : ℂ ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.ofSurjective L
      (LinearMap.injective_iff_surjective.1 L.injective)
    obtain ⟨a, ha | ha⟩ := linear_isometry_complex L'
    · exact ⟨a, fun v => by rw [← hL, ← rotation_apply, ← ha]; rfl⟩
    · exfalso
      -- the reflection fixes a unit vector
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective a
      let s : Circle := Circle.exp (θ / 2)
      have hs : L' s = s := by
        rw [ha, LinearIsometryEquiv.trans_apply, rotation_apply, Complex.conjLIE_apply,
          ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← hθ, ← Circle.exp_neg, ← Circle.exp_add]
        congr 2
        ring
      let v : EuclideanSpace ℝ (Fin 2) := J.symm s
      have hv : k • v = v := by
        apply J.injective
        change J (orthogonalOp ρ k v) = J v
        rw [← hL, J.apply_symm_apply]
        exact hs
      have hv1 : v ∈ h.sphere := by
        rw [h.mem_sphere_iff, J.symm.norm_map]
        exact Circle.norm_coe s
      have hk : ∀ w : EuclideanSpace ℝ (Fin 2), k • w = w := by
        by_contra! hw
        obtain ⟨w, hw⟩ := hw
        rcases orthogonal_codimTwo_cases ρ hK hρ hD k w hw with ⟨h2, -⟩ | ⟨-, h2, -⟩
        · exact hb h2
        · -- `v` is on an orbit of the type of `w₀`
          let s₀ : h.sphere := ⟨_, h.inv_norm_smul_mem_sphere hw₀⟩
          obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 ((h2 ⟨v, hv1⟩).mk_eq (h2 s₀))
          have h5 : k ∈ stabilizer K (⟨v, hv1⟩ : h.sphere) := Subtype.ext hv
          have h6 : g * k * g⁻¹ ∈ stabilizer K s₀ := by
            rw [← hg]
            exact ⟨k, h5, rfl⟩
          have h7 : (g * k * g⁻¹) • w₀ = w₀ := by
            have h8 : (g * k * g⁻¹) • (‖w₀‖⁻¹ • w₀) = ‖w₀‖⁻¹ • w₀ := congrArg Subtype.val h6
            rw [h.smul_real_smul] at h8
            exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 hw₀)) h8
          refine hw ?_
          have h8 := hw₀' _ h7 (g • w)
          rwa [mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff] at h8
      have h3 : ∀ z, L' z = z := fun z => by
        have h4 := hL (J.symm z)
        rw [J.apply_symm_apply] at h4
        refine h4.trans ?_
        change J (k • J.symm z) = z
        rw [hk, J.apply_symm_apply]
      have h5 := h3 1
      have h6 := h3 Complex.I
      rw [ha, LinearIsometryEquiv.trans_apply, rotation_apply, Complex.conjLIE_apply] at h5 h6
      rw [map_one, mul_one] at h5
      rw [h5, one_mul, Complex.conj_I, neg_eq_iff_add_eq_zero, ← two_mul] at h6
      simp at h6
  choose a ha using h1
  have hinj : ∀ b c : Circle, (∀ v, (b : ℂ) * J v = c * J v) → b = c := fun b c h2 => by
    have := h2 (J.symm 1)
    rw [J.apply_symm_apply, mul_one, mul_one] at this
    exact Circle.ext this
  refine ⟨{ toFun := a, map_one' := ?_, map_mul' := fun k k' => ?_ }, ha⟩
  · refine hinj _ _ fun v => ?_
    rw [← ha, orthogonalOp_one, Circle.coe_one, one_mul]
    rfl
  · refine hinj _ _ fun v => ?_
    rw [← ha, orthogonalOp_mul, Circle.coe_mul, mul_assoc, ← ha k', ← ha k]
    rfl

end Orthogonal

section Chart

variable (G : Type*) [Group G] [TopologicalSpace G] {M : Type*} [TopologicalSpace M]
  [MulAction G M]

/-- **Rotation charts.** A map `η : ℂ → M`, `η(0) = x`, onto a slice at `x`, on which the isotropy
group `G_x` acts through a homomorphism `r` onto the group of the `k`-th roots of unity; the
points `η(v)`, `v ≠ 0`, have the isotropy group `ker r`. The orbits near `G(x)` are in this way
the orbits of a rotation of order `k` of the plane. -/
structure IsRotationChart (x : M) (k : ℕ) (r : stabilizer G x →* Circle) (η : ℂ → M) : Prop where
  continuous : Continuous η
  apply_zero : η 0 = x
  ne_zero : k ≠ 0
  smul : ∀ (h : stabilizer G x) (v : ℂ), η (r h * v) = (h : G) • η v
  exists_eq : ∃ h, (r h : ℂ) = Complex.exp (2 * Real.pi * Complex.I / k)
  exists_zpow : ∀ h, ∃ j : ℤ, (r h : ℂ) = Complex.exp (j * (2 * Real.pi * Complex.I / k))
  mem_stabilizer : ∀ (v : ℂ) (g : G), g • η v = η v → g ∈ stabilizer G x
  exists_of_mk_eq : ∀ v v', Quotient.mk (orbitRel G M) (η v) = Quotient.mk _ (η v') →
    ∃ h, v = r h * v'
  isOpenMap : IsOpenMap fun v => Quotient.mk (orbitRel G M) (η v)
  exists_tube : ∃ (c : ℕ) (τ : EuclideanSpace ℝ (Fin c) → G), τ 0 ∈ stabilizer G x ∧
    IsOpenEmbedding fun p : EuclideanSpace ℝ (Fin c) × ℂ => τ p.1 • η p.2

end Chart

/-- A finite subgroup of the circle is the group of the `k`-th roots of unity. -/
theorem exists_eq_exp_of_finite (P : Subgroup Circle) [Finite P] :
    ∃ k : ℕ, k ≠ 0 ∧ (∀ z ∈ P, ∃ j : ℤ, (z : ℂ) = Complex.exp (j * (2 * Real.pi * Complex.I / k))) ∧
      ∃ z ∈ P, (z : ℂ) = Complex.exp (2 * Real.pi * Complex.I / k) := by
  have hk : Nat.card P ≠ 0 := Nat.card_pos.ne'
  set k := Nat.card P
  have hsub : (fun z : Circle => (z : ℂ)) '' (P : Set Circle) ⊆
      (Polynomial.nthRootsFinset k (1 : ℂ) : Set ℂ) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hk)]
    have h1 : z ^ k = 1 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨z, hz⟩ : P)))
    change (z : ℂ) ^ k = 1
    rw [← Circle.coe_pow, h1, Circle.coe_one]
  have hprim := Complex.isPrimitiveRoot_exp k hk
  have heq := Set.eq_of_subset_of_ncard_le hsub (by
    rw [Set.ncard_image_of_injective (f := fun z : Circle => (z : ℂ)) (P : Set Circle)
      fun _ _ h => Circle.ext h, Set.ncard_coe_finset,
      hprim.card_nthRootsFinset]
    exact (Nat.card_coe_set_eq (P : Set Circle)).le) (Finset.finite_toSet _)
  refine ⟨k, hk, fun z hz => ?_, ?_⟩
  · have h1 : (z : ℂ) ^ k = 1 := (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hk) _).1
      (hsub ⟨z, hz, rfl⟩)
    have : NeZero k := ⟨hk⟩
    obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one h1
    exact ⟨i, by rw [← hi, ← Complex.exp_nat_mul, Int.cast_natCast]⟩
  · have h1 : Complex.exp (2 * Real.pi * Complex.I / k) ∈
        (Polynomial.nthRootsFinset k (1 : ℂ) : Set ℂ) := by
      rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hk)]
      exact hprim.pow_eq_one
    rw [← heq] at h1
    obtain ⟨z, hz, h2⟩ := h1
    exact ⟨z, hz, h2⟩

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {M : Type u} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]

include I

omit [SecondCountableTopology M] in
/-- **Rotation charts at nonsingular orbits in the interior** (Bredon, *Introduction to Compact
Transformation Groups*, p. 207): in codimension two, at a point `x` on a nonsingular orbit that is
not a boundary point of `M/G`, the isotropy group acts on a slice `ℝ²` as a finite group of
rotations. -/
theorem exists_isRotationChart (hM : IsLocallySmooth G M)
    [PreconnectedSpace (orbitRel.Quotient G M)]
    (hD : Dense {q : orbitRel.Quotient G M | IsLocallyEuclideanAt q 2}) {x : M}
    (hns : ¬IsSingularOrbit G x)
    (hb : Quotient.mk (orbitRel G M) x ∉ manifoldBoundary (orbitRel.Quotient G M) 1) :
    ∃ (k : ℕ) (r : stabilizer G x →* Circle) (η : ℂ → M), IsRotationChart G x k r η := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  obtain ⟨S, hS⟩ := hM x
  obtain ⟨m, ρ, e, hρ, he, hx0⟩ := hS.exists_zero
  have := compactSpace_stabilizer (G := G) x
  have hK := isFiniteDimRealLieGroup_stabilizer hG x
  have hKt := hK.isTopologicalGroup
  obtain ⟨rfl, hfinorb⟩ := eq_two_of_not_isSingularOrbit hG hM hD hns hS.1 hρ he
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  obtain ⟨hDK, hiff⟩ := hS.1.dense_and_mk_mem_manifoldBoundary_iff he hx0 hD
  rw [hiff] at hb
  obtain ⟨N, hN, hNd⟩ := exists_isPrincipalIsotropy_orthogonal ρ hK hρ
  obtain ⟨-, hsing, hfin⟩ := isPrincipalIsotropy_slice ρ e hG hM hS.1 hρ he N hN
  obtain ⟨hNn, hker⟩ := hfin (hsing.1 hns)
  obtain ⟨w, hw, hwN⟩ := hNd.inter_open_nonempty {w | w ≠ 0} isOpen_ne
    (exists_ne (0 : EuclideanSpace ℝ (Fin 2)))
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 (hwN : OrbitType.mk _ = OrbitType.mk N).symm
  let J : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨r, hr⟩ := exists_rotation_of_notMem_manifoldBoundary ρ hK hρ J hDK hb ⟨w, hw,
    fun k hk v => (hker k).1 (by
      have h1 : k ∈ stabilizer (stabilizer G x) w := hk
      rw [← hg] at h1
      obtain ⟨n, hn, rfl⟩ := h1
      exact hNn.conj_mem n hn g) v⟩
  -- the image of `r` is finite
  have hfr : Finite r.range := by
    refine Set.Finite.subset (((hfinorb (J.symm 1)).image J).preimage
      Subtype.val_injective.injOn) ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨k • J.symm 1, ⟨k, rfl⟩, ?_⟩
    change J (orthogonalOp ρ k (J.symm 1)) = _
    rw [hr, J.apply_symm_apply, mul_one]
  obtain ⟨k, hk, hpow, z, ⟨h₀, rfl⟩, hz⟩ := exists_eq_exp_of_finite r.range
  obtain ⟨f, hf, hfs⟩ := hS.1.exists_isOpenEmbedding_orbitSpace e he
  obtain ⟨c, -, hc⟩ := exists_coveringDim_quotient_eq hG
    (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const))
  obtain ⟨τ, hτ0, hτ⟩ := hS.1.exists_tubeChart I hc
  let ε : ℂ ≃ₜ S := J.symm.toHomeomorph.trans e.symm
  have hmk : ∀ v, Quotient.mk (orbitRel G M) (ε v : M) = f (Quotient.mk _ (J.symm v)) := fun v => by
    rw [← hfs]
    exact congrArg (fun u => f (Quotient.mk _ u)) (e.apply_symm_apply _)
  refine ⟨k, r, fun v => ε v, ?_, ?_, hk, fun h v => ?_, ⟨h₀, hz⟩, fun h => hpow _ ⟨h, rfl⟩,
    fun v g hg => ?_, fun v v' hv => ?_, ?_, c, τ, hτ0, ?_⟩
  · exact continuous_subtype_val.comp ε.continuous
  · change ((e.symm (J.symm 0) : S) : M) = x
    rw [map_zero, ← hx0, e.symm_apply_apply]
  · change ((e.symm (J.symm (r h * v)) : S) : M) = (h : G) • ((e.symm (J.symm v) : S) : M)
    rw [← he]
    congr 2
    rw [J.symm_apply_eq, hr, J.apply_symm_apply]
  · exact hS.1.mem_stabilizer (ε v).2 (by rw [hg]; exact (ε v).2)
  · rw [hmk, hmk] at hv
    obtain ⟨h, hh⟩ := Quotient.exact (hf.injective hv)
    refine ⟨h, ?_⟩
    have h1 : orthogonalOp ρ h (J.symm v') = J.symm v := hh
    have h2 := hr h (J.symm v')
    rwa [h1, J.apply_symm_apply, J.apply_symm_apply] at h2
  · rw [show (fun v => Quotient.mk (orbitRel G M) (ε v : M)) =
      f ∘ Quotient.mk (orbitRel (stabilizer G x) _) ∘ J.symm from funext hmk]
    exact hf.isOpenMap.comp (MulAction.isOpenQuotientMap_quotientMk.isOpenMap.comp
      J.symm.toHomeomorph.isOpenMap)
  · exact hτ.comp ((Homeomorph.refl _).prodCongr ε).isOpenEmbedding

end Main

end TopComb
