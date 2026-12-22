module

public import TopComb.TransformationGroups.ComplementaryDimension
public import TopComb.TransformationGroups.FixedTorusSphere
public import TopComb.TransformationGroups.MaximalRankOrbits
public import TopComb.Cech.FloydTorus
public import TopComb.Cech.OrientationProper

/-!
# The complementary dimension theorem: the fixed set of a maximal torus

Steps of the proof of Theorem V.2.1(b) of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), p. 231. Let `G` act locally smoothly on a compact `n`-manifold `M`
that is an integral Čech cohomology `n`-sphere, with principal isotropy group `H`, `d = dim G/H`,
and with `M^G` of dimension `n - d - 1`, so that Theorem V.2.1(a) holds. Let `T` be a maximal
torus of `G`.

* `TopComb.Cech.IsIntCohomologySphere.eq_of_isLocallyEuclideanAt`: an integral Čech cohomology
  `r`-sphere containing a nonempty open and closed set that is locally Euclidean of dimension
  `k ≠ 0` has `r = k` (its top cohomology mod `2` does not vanish);
* `TopComb.exists_isIntCohomologySphere_fixedPoints_torus`: the fixed set of a torus, if
  nonempty, is an integral Čech cohomology sphere (Theorem III.10.2);
* `TopComb.finrank_orthogonalFixed_torus_of_chart`: at a fixed point, if `T ⊆ H`, the fixed
  vectors of `T` in the slice representation have dimension `n - d` (Theorem IV.5.3);
* `TopComb.mulActionOfSurjective`, `TopComb.IsLocallySmooth.of_surjective`: an action of `N` in
  which the kernel of a surjection `N → Γ` acts trivially is an action of `Γ`, locally smooth if
  the action of `N` is (for `Γ` finite).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Module TauCeti.Lie TopologicalSpace Pointwise

universe u

namespace TopComb

/-! ### The dimension of a cohomology sphere that is a manifold -/

namespace Cech

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X]

/-- **The dimension of a cohomology sphere.** If an integral Čech cohomology `r`-sphere `X`
(compact Hausdorff, second countable) contains a nonempty open and closed set `A` that is locally
Euclidean of dimension `k ≠ 0`, then `r = k`: `Ȟᵏ(X; ℤ₂)` does not vanish. -/
theorem IsIntCohomologySphere.eq_of_isLocallyEuclideanAt {r k : ℕ}
    (hS : IsIntCohomologySphere X r) (hk : k ≠ 0) {A : Set X} (hAo : IsOpen A) (hAc : IsClosed A)
    (hAne : A.Nonempty) (hA : ∀ a ∈ A, IsLocallyEuclideanAt a k) : r = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set 𝔽 := Smith.fieldCoeff.{0, u} (ZMod 2)
  have hAk : IsLocallyEuclidean k A := isLocallyEuclidean_iff.2 fun a =>
    (hA a a.2).of_map hAo.isOpenEmbedding_subtypeVal
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨V, hV, -⟩ := hAk ⟨a, ha⟩
  have hprop : IsProperMap ((↑) : A → X) := hAc.isClosedEmbedding_subtypeVal.isProperMap
  have hVe : IsOpenEmbedding (V.domRestrict ((↑) : A → X)) :=
    hAo.isOpenEmbedding_subtypeVal.comp hV.1.isOpenEmbedding_subtypeVal
  have hpre : ((↑) : A → X) ⁻¹' (((↑) : A → X) '' V) = V :=
    Subtype.val_injective.preimage_image V
  have h := nontrivial_cohomology_zmod_two_of_isProperMap k hAk hprop hV hVe hpre
  have hnt : Nontrivial (cohomology PUnit.{1} X ∅ 𝔽 k) :=
    (Equiv.ofBijective _ (bijective_cohomologyMap_coe_onePoint (X := X) 𝔽 k)).symm.nontrivial
  have h2 := hS.isModCohomologySphere 2 k
  by_contra hrk
  simp only [hk, Ne.symm hrk, ↓reduceIte, Nat.add_zero, Nat.cast_zero] at h2
  exact not_subsingleton _ (rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp h2))

end Cech

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type u}
  [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M]

/-! ### The fixed set of a torus -/

/-- **Theorem III.10.2 for a torus in a compact Lie group** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem III.10.2, p. 159). Let a compact Lie group `G` act locally
smoothly on a compact Hausdorff space `M`, locally Euclidean of dimension `n`, which is an
integral Čech cohomology `n`-sphere. If a torus `T ⊆ G` has a fixed point, then `M^T` is an
integral Čech cohomology sphere. -/
theorem exists_isIntCohomologySphere_fixedPoints_torus [T2Space M] [CompactSpace M]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M) {n : ℕ}
    (hn : ∀ x : M, IsLocallyEuclideanAt x n) (hS : Cech.IsIntCohomologySphere M n)
    {T : Subgroup G} (hT : IsTorus T) (hne : (fixedPoints T M).Nonempty) :
    ∃ r, Cech.IsIntCohomologySphere (fixedPoints T M) r := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨hXm, -⟩ :=
    metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt (X := M) fun x => ⟨n, hn x⟩
  have hTc : IsClosed (T : Set G) := hT.isCompact.isClosed
  have hTL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hTc
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isConnected
  have : IsMulCommutative T := hT.isMulCommutative
  obtain ⟨k, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hTL
  let _ := mulActionOfMulEquiv (M := M) e.toMulEquiv
  have := continuousSMul_mulActionOfMulEquiv (M := M) e
  have he : ∀ (g : T) (x : M), e g • x = g • x := mulActionOfMulEquiv_smul_apply e.toMulEquiv
  have hfinT : (range fun x : M => stabilizer T x).Finite := by
    have h := (hM.subgroup hG T hTc).finite_image_orbitTypeOf hTL isCompact_univ
    let _ : CommGroup T := { (inferInstance : Group T) with mul_comm := fun a b => mul_comm' a b }
    refine Set.Finite.of_finite_image ?_ orbitType_mk_injective_of_comm.injOn
    refine h.subset ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, mem_univ x, rfl⟩
  have hfin : (range fun x : M => stabilizer (Fin k → Circle) x).Finite :=
    finite_range_stabilizer_of_mulEquiv e.toMulEquiv he hfinT
  have hdimX : HasCoveringDimLE M n :=
    coveringDim_le_iff.1 (coveringDim_le_of_forall_isLocallyEuclideanAt fun x => ⟨n, le_rfl, hn x⟩)
  have hTF : Cech.TorusFinitistic k M := fun S hSc _ => by
    have hS' : IsClosed (S.comap e.toMonoidHom : Set T) := hSc.preimage e.continuous
    have : CompactSpace (S.comap e.toMonoidHom) := isCompact_iff_compactSpace.mp hS'.isCompact
    obtain ⟨hmet, hdim⟩ := metrizableSpace_hasCoveringDimLE_orbitRel_quotient_of_mulEquiv
      e.toMulEquiv he S ⟨metrizableSpace_orbitRel_quotient_of_metrizableSpace,
        hasCoveringDimLE_orbitRel_quotient (isFiniteDimRealLieGroup_subgroup_of_isClosed hTL _ hS')
          (finite_range_orbitTypeOf_of_finite_range_stabilizer
            (finite_range_stabilizer_subgroup hfinT _)).countable hdimX⟩
    let _ := metrizableSpaceMetric (orbitRel.Quotient S M)
    exact Cech.finitistic_of_coveringDimLE (coveringDimLE_iff_hasCoveringDimLE.2 hdim)
  have hfix := fixedPoints_eq_of_mulEquiv (M := M) e.toMulEquiv he
  rcases Cech.torus_fixed_isIntCohomologySphere_of_torusFinitistic hTF hfin hS with
    ⟨hem, -⟩ | ⟨r, -, hr, -⟩
  · rw [hfix] at hem
    exact absurd hne.to_subtype (not_nonempty_iff.2 hem)
  · rw [hfix] at hr
    exact ⟨r, hr⟩

/-! ### Fixed vectors of a maximal torus in the slice at a fixed point -/

omit [ContinuousSMul G M] in
/-- **The fixed vectors of a maximal torus at a fixed point** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem V.2.1(b), p. 231, with Theorem IV.5.3). Let
`U ≅ ℝᵐ` be an equivariant chart onto an orthogonal representation `ρ` with fixed vectors `V^G`
of dimension `k`, `k + d + 1 = m`, where `d = dim G/H` for a type `G/H` whose points are dense.
Let `T` be a maximal torus of `G` contained in `H`, and let some point of `U` that is not fixed
have isotropy group `H`. Then the fixed vectors of `T` have dimension `k + 1`. -/
theorem finrank_orthogonalFixed_torus_of_chart (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {m : ℕ} {ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ} {U : Set M}
    {f : U ≃ₜ EuclideanSpace ℝ (Fin m)} (hρ : Continuous ρ) (hU : IsOpen U)
    (hf : ∀ (g : G) (v : EuclideanSpace ℝ (Fin m)),
      ((f.symm (orthogonalOp ρ g v) : U) : M) = g • (f.symm v : M)) {H : Subgroup G}
    (hHc : IsClosed (H : Set G)) (hHd : Dense (pointsOfType G H : Set M)) {d : ℕ}
    (hd : coveringDim (G ⧸ H) = d) (hdim : finrank ℝ (orthogonalFixed ρ) + d + 1 = m)
    {T : Subgroup G} (hT : IsMaximalTorus T) (hTH : T ≤ H) {y : U}
    (hyF : (y : M) ∉ fixedPoints G M) (hyH : stabilizer G (y : M) = H) :
    finrank ℝ (orthogonalFixed (ρ.comp T.subtype)) = finrank ℝ (orthogonalFixed ρ) + 1 := by
  have := hG.isTopologicalGroup
  -- the upper bound from Theorem IV.5.3
  obtain ⟨K, hK, hKH⟩ := exists_isPrincipalIsotropy_orthogonal_of_chart hG hρ hU hf hHd
  have hdK : coveringDim (G ⧸ K) = d := (coveringDim_quotient_eq_of_mk_eq hKH).trans hd
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 hKH
  have hrK : lieRank K = lieRank (⊤ : Subgroup G) := by
    rw [← lieRank_map_conj hG K a, ha]
    exact (isMaximalTorusOf_of_isMaximalTorus hG hHc hT hTH).2
  have hle := finrank_orthogonalFixed_add_le m G hG ρ hρ T hT K hK d hdK
  -- the lower bound: `V^G` is a proper subspace
  have hlt : orthogonalFixed ρ < orthogonalFixed (ρ.comp T.subtype) := by
    refine lt_of_le_of_ne (fun v hv => mem_orthogonalFixed.2 fun t =>
      mem_orthogonalFixed.1 hv t) fun h => hyF fun g => (smul_eq_iff_of_chart hf g y).2 ?_
    have hyT : f y ∈ orthogonalFixed (ρ.comp T.subtype) := mem_orthogonalFixed.2 fun t =>
      (smul_eq_iff_of_chart hf (t : G) y).1 (by
        have : (t : G) ∈ stabilizer G (y : M) := hyH ▸ hTH t.2
        exact this)
    rw [← h] at hyT
    exact mem_orthogonalFixed.1 hyT g
  have := Submodule.finrank_lt_finrank_of_lt hlt
  omega

/-! ### Actions of quotient groups -/

section Descent

variable {N Γ X : Type*} [Group N] [Group Γ] [MulAction N X] (φ : N →* Γ) (hφ : Surjective φ)
  (hker : ∀ n : N, φ n = 1 → ∀ x : X, n • x = x)

/-- **The action of a quotient group.** If `φ : N → Γ` is a surjective homomorphism whose kernel
acts trivially on `X`, then `Γ` acts on `X` by `φ(n) • x = n • x`. -/
@[instance_reducible]
def mulActionOfSurjective : MulAction Γ X where
  smul γ x := surjInv hφ γ • x
  one_smul x := hker _ (surjInv_eq hφ 1) x
  mul_smul γ δ x := by
    change surjInv hφ (γ * δ) • x = surjInv hφ γ • surjInv hφ δ • x
    have h : φ ((surjInv hφ γ * surjInv hφ δ)⁻¹ * surjInv hφ (γ * δ)) = 1 := by
      simp [surjInv_eq hφ]
    calc surjInv hφ (γ * δ) • x
        = (surjInv hφ γ * surjInv hφ δ) •
          ((surjInv hφ γ * surjInv hφ δ)⁻¹ * surjInv hφ (γ * δ)) • x := by
          rw [← mul_smul, mul_inv_cancel_left]
      _ = surjInv hφ γ • surjInv hφ δ • x := by rw [hker _ h x, mul_smul]

/-- In the action of `TopComb.mulActionOfSurjective`, `φ(n)` acts as `n`. -/
theorem mulActionOfSurjective_smul (n : N) (x : X) :
    letI := mulActionOfSurjective φ hφ hker
    φ n • x = n • x := by
  change surjInv hφ (φ n) • x = n • x
  have h : φ (n⁻¹ * surjInv hφ (φ n)) = 1 := by simp [surjInv_eq hφ]
  calc surjInv hφ (φ n) • x = n • (n⁻¹ * surjInv hφ (φ n)) • x := by
        rw [← mul_smul, mul_inv_cancel_left]
    _ = n • x := by rw [hker _ h x]

end Descent

section DescentSmooth

variable {N Γ X : Type*} [Group N] [Group Γ] [TopologicalSpace N] [IsTopologicalGroup N]
  [CompactSpace N] [TopologicalSpace Γ] [DiscreteTopology Γ] [IsTopologicalGroup Γ] [Finite Γ]
  [TopologicalSpace X] [T1Space X] [MulAction N X] [ContinuousSMul N X] [MulAction Γ X]
  [ContinuousSMul Γ X]

/-- **Local smoothness passes to quotient groups.** Let `φ : N → Γ` be a surjective homomorphism
onto a finite discrete group, with `φ(n) • x = n • x`. If the action of the compact group `N` is
locally smooth, then so is the action of `Γ`: a linear slice for `N` at `x` is a linear slice
for `Γ`, with the representation of `N_x` descended to `Γ_x`. -/
theorem IsLocallySmooth.of_surjective (φ : N →* Γ) (hφ : Surjective φ)
    (hφX : ∀ (n : N) (x : X), φ n • x = n • x) (hX : IsLocallySmooth N X) :
    IsLocallySmooth Γ X := by
  have : CompactSpace Γ := Finite.compactSpace
  intro x
  obtain ⟨S, hS, m, ρ, e, -, he⟩ := hX x
  have hstab : ∀ n : N, φ n ∈ stabilizer Γ x ↔ n ∈ stabilizer N x := fun n => by
    rw [mem_stabilizer_iff, mem_stabilizer_iff, hφX]
  have hsat : (univ : Set Γ) • S = (univ : Set N) • S := by
    ext y
    simp only [mem_univ_smul_iff]
    constructor
    · rintro ⟨γ, hγ⟩
      obtain ⟨n, rfl⟩ := hφ γ
      exact ⟨n, by rwa [← map_inv, hφX] at hγ⟩
    · rintro ⟨n, hn⟩
      exact ⟨φ n, by rwa [← map_inv, hφX]⟩
  obtain ⟨h1, h2, h3, h4⟩ := (isSlice_iff hS.1).1 hS
  have hS' : IsSlice Γ x S := by
    refine (isSlice_iff hS.1).2 ⟨hsat ▸ h1, hsat ▸ h2, fun γ hγ s hs => ?_,
      fun γ s hs hγs => ?_⟩
    · obtain ⟨n, rfl⟩ := hφ γ
      rw [hφX]
      exact h3 n ((hstab n).1 hγ) s hs
    · obtain ⟨n, rfl⟩ := hφ γ
      rw [hφX] at hγs
      exact (hstab n).2 (h4 n s hs hγs)
  -- the representation of `Γ_x`
  let ψ : stabilizer N x →* stabilizer Γ x :=
    { toFun := fun n => ⟨φ (n : N), (hstab n).2 n.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ (a : N) b) }
  have hψ : Surjective ψ := fun γ => by
    obtain ⟨n, hn⟩ := hφ γ
    exact ⟨⟨n, (hstab n).1 (hn ▸ γ.2)⟩, Subtype.ext hn⟩
  have hk : ψ.ker ≤ ρ.ker := fun n hn => by
    have hn' : φ n = 1 := congrArg Subtype.val hn
    have hop : orthogonalOp ρ n = orthogonalOp ρ 1 := by
      rw [orthogonalOp_one]
      ext1 v
      have := he n v
      rw [← hφX, hn', one_smul] at this
      exact e.symm.injective (Subtype.ext this)
    have hmat : ((ρ n : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) =
        ((ρ 1 : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) :=
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective hop
    exact Subtype.ext (hmat.trans (by rw [map_one]))
  let ρΓ := ψ.liftOfRightInverse (surjInv hψ) (rightInverse_surjInv hψ) ⟨ρ, hk⟩
  refine ⟨S, hS', m, ρΓ, e, continuous_of_discreteTopology, fun γ v => ?_⟩
  obtain ⟨n, rfl⟩ := hψ γ
  have hρΓ : orthogonalOp ρΓ (ψ n) = orthogonalOp ρ n := by
    rw [orthogonalOp, orthogonalOp, MonoidHom.liftOfRightInverse_comp_apply]
  rw [hρΓ, he n v]
  exact (hφX _ _).symm

end DescentSmooth

end TopComb
