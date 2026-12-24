module

public import TopComb.TransformationGroups.ExercisesIVEvenSpheres
public import TopComb.TransformationGroups.OneOrbitTypeSphereTwoTypes

/-!
# Actions whose principal orbits are even-dimensional spheres: the stationary points

The second part of Exercise IV.12 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 223: if a compact Lie group `G` acts locally smoothly on an `n`-manifold
`M` with `H₁(M; ℤ₂) = 0` and the principal orbits are spheres `S²ᵏ`, `k ≥ 1`, then each component of
`M^G` has dimension `n - 2k - 1`.

Near a stationary point `x` there are two orbit types. By Corollary IV.6.3, `G` is transitive on the
unit sphere of the complement of `V^G` in the slice `V ≅ ℝⁿ` at `x`; the other possibility, a normal
principal isotropy group `H`, is excluded because `H` contains a maximal torus of `G`.

* `isLocallyEuclideanAt_fixedPoints`: `M^G` near a stationary point is `V^G`;
* `exists_eq_add_connectedComponent_fixedPoints`: the components of `M^G` have dimension
  `n - 2k - 1`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace Metric Module Filter

open scoped ContDiff

namespace TopComb

section Chart

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

/-- **The fixed set near a stationary point** (Bredon, *Introduction to Compact Transformation
Groups*, p. 171). Let `S ≅ ℝᵐ` be a linear slice at a stationary point `x`, on which `G = G_x` acts
by `ρ`. Then `X^G` is near `x` homeomorphic to the space of vectors fixed by `ρ`. -/
theorem isLocallyEuclideanAt_fixedPoints {x : X} (hx : x ∈ fixedPoints G X) {S : Set X}
    (hS : IsSlice G x S) {m : ℕ} {ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ}
    {ψ : S ≃ₜ EuclideanSpace ℝ (Fin m)}
    (hψ : ∀ (h : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((ψ.symm (orthogonalOp ρ h v) : S) : X) = (h : G) • (ψ.symm v : X)) :
    IsLocallyEuclideanAt (⟨x, hx⟩ : fixedPoints G X) (finrank ℝ (orthogonalFixed ρ)) := by
  have hfix : ∀ v, (ψ.symm v : X) ∈ fixedPoints G X ↔ v ∈ orthogonalFixed ρ := fun v => by
    rw [mem_orthogonalFixed, mem_fixedPoints]
    constructor
    · intro h k
      exact ψ.symm.injective (Subtype.ext ((hψ k v).trans (h k)))
    · intro h g
      rw [← hψ ⟨g, hx g⟩ v, h]
  let β : orthogonalFixed ρ → fixedPoints G X := fun w => ⟨ψ.symm w, (hfix _).2 w.2⟩
  have hβ : IsEmbedding β := by
    refine (IsEmbedding.subtypeVal.of_comp_iff (f := β)).1 ?_
    exact (IsEmbedding.subtypeVal.comp ψ.symm.isEmbedding).comp IsEmbedding.subtypeVal
  have hr : range β = Subtype.val ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact (ψ.symm w).2
    · intro hy
      refine ⟨⟨ψ ⟨y, hy⟩, (hfix _).1 ?_⟩, Subtype.ext ?_⟩
      · rw [ψ.symm_apply_apply]
        exact y.2
      · change (ψ.symm (ψ ⟨y, hy⟩) : X) = y
        rw [ψ.symm_apply_apply]
  let c : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ))) ≃L[ℝ] orthogonalFixed ρ :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  have hx' : (⟨x, hx⟩ : fixedPoints G X) ∈ range β := by
    rw [hr]
    exact hS.mem
  refine ⟨β ∘ c, ?_, ?_⟩
  · refine IsOpenEmbedding.comp ⟨hβ, ?_⟩ c.toHomeomorph.isOpenEmbedding
    rw [hr]
    exact (hS.isOpen_of_mem_fixedPoints hx).preimage continuous_subtype_val
  · rwa [c.surjective.range_comp]

end Chart

/-- **The dimension of a unit sphere in a subspace of `ℝᵐ`**, in terms of a homeomorphism with a
space of dimension `d`. -/
theorem finrank_eq_of_homeomorph_sphere {Y : Type*} [TopologicalSpace Y] [Nonempty Y] {m d : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin m))} (hY : coveringDim Y = d)
    (f : Y ≃ₜ {w : EuclideanSpace ℝ (Fin m) | w ∈ V ∧ ‖w‖ = 1}) : finrank ℝ V = d + 1 := by
  have e := f.trans (submoduleSphereHomeomorph (stdOrthonormalBasis ℝ V).repr).symm
  obtain ⟨j, hj⟩ : ∃ j, finrank ℝ V = j + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have h1 : Subsingleton (EuclideanSpace ℝ (Fin (finrank ℝ V))) := by
      rw [h0]
      infer_instance
    have h2 := (e (Classical.arbitrary Y)).2
    rw [mem_sphere_zero_iff_norm, Subsingleton.elim ((e (Classical.arbitrary Y)).1) 0,
      norm_zero] at h2
    exact zero_ne_one h2
  rw [hj] at e ⊢
  have h1 := e.coveringDim_congr
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1) := ⟨e (Classical.arbitrary Y)⟩
  rw [hY, coveringDim_eq_of_chartedSpace (E := EuclideanSpace ℝ (Fin j)),
    finrank_euclideanSpace_fin] at h1
  have h2 : d = j := by exact_mod_cast h1
  rw [h2]

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [MulAction G M]
  [ContinuousSMul G M]

include I

/-- **The dimension of the fixed set** (Bredon, *Introduction to Compact Transformation Groups*,
Exercise IV.12, p. 223, second part). Let a compact Lie group `G` act locally smoothly on `M`,
Hausdorff, second countable and locally Euclidean of dimension `n`, with `M/G` connected, and
suppose that `M` has only trivial double covers. If a principal orbit is homeomorphic to `S²ᵏ`,
`k ≥ 1`, and `x` is a stationary point, then `n = (2k + 1) + r` for some `r`, and `M^G` is locally
Euclidean of dimension `r` at `x`. -/
theorem exists_eq_add_isLocallyEuclideanAt_fixedPoints (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) [PreconnectedSpace (orbitRel.Quotient G M)]
    (hT0 : Cech.TrivialDoubleCoversOn (univ : Set M)) {z : M} (hz : IsPrincipalOrbit G z) {k : ℕ}
    (hk : 1 ≤ k) (e : orbit G z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1) {x : M}
    (hx : x ∈ fixedPoints G M) :
    ∃ r, n = 2 * k + 1 + r ∧ IsLocallyEuclideanAt (⟨x, hx⟩ : fixedPoints G M) r := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hxtop : stabilizer G x = ⊤ := eq_top_iff.2 fun g _ => hx g
  have horbP : ∀ {y : M}, IsPrincipalOrbit G y →
      Nonempty (G ⧸ stabilizer G y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1) := by
    intro y hy
    obtain ⟨e₁⟩ := nonempty_orbit_homeomorph (IsPrincipalIsotropy.mk_eq hy hz)
    exact ⟨((quotientStabilizerHomeomorphOrbit y).trans e₁).trans e⟩
  have hdim : ∀ {y : M}, IsPrincipalOrbit G y → coveringDim (G ⧸ stabilizer G y) = (2 * k : ℕ) := by
    intro y hy
    obtain ⟨e₁⟩ := horbP hy
    have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1) :=
      ⟨e₁ ((1 : G) : G ⧸ stabilizer G y)⟩
    rw [e₁.coveringDim_congr, coveringDim_eq_of_chartedSpace (E := EuclideanSpace ℝ (Fin (2 * k))),
      finrank_euclideanSpace_fin]
  -- `x` is not on a principal orbit
  have hxP : ¬IsPrincipalOrbit G x := fun h => by
    have h1 := hdim h
    have : Subsingleton (G ⧸ stabilizer G x) := QuotientGroup.subsingleton_iff.2 hxtop
    have : IsClosed (stabilizer G x : Set G) := isClosed_stabilizer_of_continuousSMul x
    rw [coveringDim_eq_zero_of_finite_of_t1Space] at h1
    have : 0 = 2 * k := by exact_mod_cast h1
    omega
  have h2 : HasTwoOrbitTypesNear G x := (hasTwoOrbitTypesNear_iff hG hM).2 ⟨hxP,
    Eventually.of_forall fun y => (em (IsPrincipalOrbit G y)).imp id fun hy => by
      change OrbitType.mk _ = OrbitType.mk _
      rw [hxtop, show stabilizer G y = ⊤ from eq_top_iff.2 fun g _ =>
        forall_smul_eq_of_not_isPrincipalOrbit I hM hMn hT0 hz hk e hy g]⟩
  -- a principal point `y` in a linear slice at `x`
  obtain ⟨S, hS, m, ρ, ψ, hρ, hψ⟩ := hM x
  let _ := orthogonalMulAction ρ
  have hKL := isFiniteDimRealLieGroup_stabilizer hG x
  have : CompactSpace (stabilizer G x) := compactSpace_stabilizer _
  obtain ⟨L, hL, -⟩ := exists_isPrincipalIsotropy_orthogonal ρ hKL hρ
  obtain ⟨v, rfl⟩ := hL.1
  have hyp : IsPrincipalOrbit G (ψ.symm v : M) :=
    (isPrincipalOrbit_coe_symm_iff ρ ψ hG hM hS hρ hψ v).1 hL
  have hHc := isClosed_stabilizer_of_continuousSMul (G := G) (ψ.symm v : M)
  have hKc := isClosed_stabilizer_of_continuousSMul (G := G) x
  have hle : stabilizer G (ψ.symm v : M) ≤ stabilizer G x := hxtop ▸ le_top
  have hmn : m = n := by
    have hSo : IsOpen S := hS.isOpen_of_mem_fixedPoints hx
    have h3 : IsLocallyEuclideanAt x m :=
      ⟨fun w => ψ.symm w, hSo.isOpenEmbedding_subtypeVal.comp ψ.symm.isOpenEmbedding,
        ψ ⟨x, hS.mem⟩, congrArg Subtype.val (ψ.symm_apply_apply ⟨x, hS.mem⟩)⟩
    exact h3.eq (Cech.isLocallyEuclidean_iff.1 hMn x)
  rcases hasTwoOrbitTypesNear_cases ρ ψ hG hM hS hρ hψ h2 (ψ.symm v).2 hyp with
    ⟨-, ⟨f⟩, -⟩ | ⟨hnorm, -⟩
  · -- the sphere of the complement of the fixed space
    have hdK : coveringDim (stabilizer G x ⧸
        (stabilizer G (ψ.symm v : M)).subgroupOf (stabilizer G x)) = (2 * k : ℕ) := by
      have h3 := coveringDim_quotient_eq_add hG hHc hKc hle
      have : Subsingleton (G ⧸ stabilizer G x) := QuotientGroup.subsingleton_iff.2 hxtop
      have : IsClosed (stabilizer G x : Set G) := hKc
      rw [hdim hyp, coveringDim_eq_zero_of_finite_of_t1Space (X := G ⧸ stabilizer G x),
        zero_add] at h3
      exact h3.symm
    have h4 := finrank_eq_of_homeomorph_sphere hdK f
    have h5 := (orthogonalFixed ρ).finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at h5
    exact ⟨_, by omega, isLocallyEuclideanAt_fixedPoints hx hS hψ⟩
  · -- a normal principal isotropy group contains a maximal torus
    exfalso
    obtain ⟨eS⟩ := horbP hyp
    have hSph : Cech.IsIntCohomologySphere (G ⧸ stabilizer G (ψ.symm v : M)) (2 * k) :=
      (Cech.isIntCohomologySphere_sphere (by omega) (by simp)).of_homeomorph eS.symm
    obtain ⟨T, hT, hTH⟩ := exists_isMaximalTorus_le hG hHc hSph (even_two_mul k)
    have hN : (stabilizer G (ψ.symm v : M)).Normal := ⟨fun h hh g =>
      hnorm.conj_mem ⟨h, hx h⟩ hh ⟨g, hx g⟩⟩
    have hfin := finiteIndex_of_isMaximalTorus_le hG hT hTH
    have := Subgroup.finite_quotient_of_finiteIndex (H := stabilizer G (ψ.symm v : M))
    have : IsClosed (stabilizer G (ψ.symm v : M) : Set G) := hHc
    have h3 := hdim hyp
    rw [coveringDim_eq_zero_of_finite_of_t1Space] at h3
    have : 0 = 2 * k := by exact_mod_cast h3
    omega

/-- **The components of the fixed set** (Bredon, *Introduction to Compact Transformation Groups*,
Exercise IV.12, p. 223, second part). In the situation of
`TopComb.exists_eq_add_isLocallyEuclideanAt_fixedPoints`, the component of `M^G` through a
stationary point is open in `M^G`, is a manifold of dimension `r` with `n = (2k + 1) + r`, and has
covering dimension `r`. -/
theorem exists_eq_add_connectedComponent_fixedPoints (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) [PreconnectedSpace (orbitRel.Quotient G M)]
    (hT0 : Cech.TrivialDoubleCoversOn (univ : Set M)) {z : M} (hz : IsPrincipalOrbit G z) {k : ℕ}
    (hk : 1 ≤ k) (e : orbit G z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1)
    (x : fixedPoints G M) :
    ∃ r, n = 2 * k + 1 + r ∧ IsOpen (connectedComponent x) ∧
      Cech.IsLocallyEuclidean r (connectedComponent x) ∧
        coveringDim (connectedComponent x) = r := by
  obtain ⟨r, hr, -⟩ := exists_eq_add_isLocallyEuclideanAt_fixedPoints I hM hMn hT0 hz hk e x.2
  have hF : Cech.IsLocallyEuclidean r (fixedPoints G M) := Cech.isLocallyEuclidean_iff.2 fun y => by
    obtain ⟨r', hr', h⟩ := exists_eq_add_isLocallyEuclideanAt_fixedPoints I hM hMn hT0 hz hk e y.2
    obtain rfl : r = r' := by omega
    exact h
  have ho := hF.isOpen_connectedComponent x
  have hC := hF.subtype ho
  have : Nonempty (connectedComponent x) := ⟨⟨x, mem_connectedComponent⟩⟩
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hM.metrizableSpace hG
  exact ⟨r, hr, ho, hC, coveringDim_eq_of_forall_isLocallyEuclideanAt
    (Cech.isLocallyEuclidean_iff.1 hC)⟩

end Main

end TopComb
