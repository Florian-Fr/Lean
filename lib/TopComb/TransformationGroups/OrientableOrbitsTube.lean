module

public import TopComb.Cech.DoubleCoverLinear
public import TopComb.TransformationGroups.OrientableOrbitsPrincipal

@[expose] public section

/-!
# Orbits of maximal dimension are orientable

Bredon, *Introduction to Compact Transformation Groups*, Corollary IV.4.5 (p. 188). Let a compact
Lie group `G` act locally smoothly on `M`, locally Euclidean of dimension `n`, with `M/G` connected
and connected orbits, and suppose that `M` has only trivial double covers (`Ȟ¹(M; ℤ₂) = 0`).
Then every orbit of maximal dimension is orientable
(`TopComb.isOrientable_orbit_of_not_isSingularOrbit`).

Let `V` be a linear slice at such a point `x`, `K = G_x`, and let `H ⊆ K` be the kernel of the
action of `K` on `V`; it has finite index in `K` and is a principal isotropy group.

* Every `k ∈ K` acts on `V` with determinant one (`TopComb.det_orthogonalIsometry_eq_one`): the
  principal part `A` of `V` is connected and open, `A → A/K` is a local homeomorphism into the
  orientable space of the principal orbits, and `k` acts on `A` as a deck transformation.
* `G/H × V → M`, `(gH, v) ↦ g v`, is a local homeomorphism into an orientable space, so that its
  deck transformations `(gH, v) ↦ (g k⁻¹ H, k v)` preserve the orientation of `G/H × V`. By the
  first step so do the maps `(gH, v) ↦ (g k⁻¹ H, v)`, the deck transformations of
  `G/H × V → G/K × V`. So `G/K × V` is orientable, and so is `G/K`.
-/

noncomputable section

open Set Filter Topology MulAction Function Module
open scoped ContDiff

namespace TopComb

universe u

/-! ### Orthogonal representations as linear isometries -/

section Isometry

variable {L : Type*} [Group L] {m : ℕ}

/-- The linear isometry `ρ(k)` of `ℝᵐ`. -/
def orthogonalIsometry (ρ : L →* Matrix.orthogonalGroup (Fin m) ℝ) (k : L) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun := orthogonalOp ρ k
  invFun := orthogonalOp ρ k⁻¹
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv v := by rw [← orthogonalOp_mul_apply, inv_mul_cancel, orthogonalOp_one]; rfl
  right_inv v := by rw [← orthogonalOp_mul_apply, mul_inv_cancel, orthogonalOp_one]; rfl
  norm_map' v := by
    have h := dist_orthogonalMulAction_smul ρ k v 0
    rw [orthogonalMulAction_smul, orthogonalMulAction_smul, map_zero, dist_zero_right,
      dist_zero_right] at h
    exact h

@[simp]
theorem orthogonalIsometry_apply (ρ : L →* Matrix.orthogonalGroup (Fin m) ℝ) (k : L)
    (v : EuclideanSpace ℝ (Fin m)) : orthogonalIsometry ρ k v = orthogonalOp ρ k v :=
  rfl

end Isometry

/-! ### Local homeomorphisms -/

section LocalHomeomorph

/-- If a compact group `K` acts on a Hausdorff space and all isotropy elements of `x₀` lie in the
open subgroup `H`, then `x₀` has a neighbourhood `D` such that only elements of `H` carry a point of
`D` into `D`. -/
theorem exists_isOpen_forall_mem_of_smul_mem {K X : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace X] [T2Space X] [MulAction K X] [ContinuousSMul K X]
    {H : Subgroup K} (hH : IsOpen (H : Set K)) {x₀ : X} (hx₀ : ∀ k : K, k • x₀ = x₀ → k ∈ H) :
    ∃ D : Set X, IsOpen D ∧ x₀ ∈ D ∧ ∀ (k : K) (x : X), x ∈ D → k • x ∈ D → k ∈ H := by
  have hc : IsCompact ((H : Set K)ᶜ) := hH.isClosed_compl.isCompact
  have h1 : ∀ᶠ p : X × X in 𝓝 (x₀, x₀), ∀ k ∈ (H : Set K)ᶜ, k • p.1 ≠ p.2 := by
    refine hc.eventually_forall_of_forall_eventually fun k hk => ?_
    have hne : k • x₀ ≠ x₀ := fun h => hk (hx₀ k h)
    have hcont : Continuous fun q : (X × X) × K => (q.2 • q.1.1, q.1.2) := by fun_prop
    exact (isClosed_diagonal.isOpen_compl.preimage hcont).mem_nhds
      (show ((x₀, x₀), k) ∈ _ from hne)
  obtain ⟨U, V, hU, hxU, hV, hxV, hUV⟩ := mem_nhds_prod_iff'.1 h1
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, fun k x hx hkx => ?_⟩
  by_contra hk
  exact hUV (show (x, k • x) ∈ U ×ˢ V from ⟨hx.1, hkx.2⟩) k hk rfl

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N K : Subgroup G}

/-- For subgroups `N ⊆ K` with `N` open in `K`, the projection `G/N → G/K` is a local
homeomorphism. -/
theorem exists_isOpenEmbedding_quotientMapOfLE (hNK : N ≤ K)
    (hN : IsOpen ((N.subgroupOf K : Subgroup K) : Set K)) (q : G ⧸ N) :
    ∃ D : Set (G ⧸ N), IsOpen D ∧ q ∈ D ∧
      IsOpenEmbedding (D.domRestrict (Subgroup.quotientMapOfLE hNK)) := by
  induction q using QuotientGroup.induction_on with | H g => ?_
  obtain ⟨O, hO, hON⟩ := isOpen_induced_iff.1 hN
  have h1O : (1 : G) ∈ O := by
    have : (1 : K) ∈ Subtype.val ⁻¹' O := hON ▸ one_mem (N.subgroupOf K)
    exact this
  have hONK : ∀ a ∈ O, a ∈ K → a ∈ N := fun a ha haK => by
    have : (⟨a, haK⟩ : K) ∈ ((N.subgroupOf K : Subgroup K) : Set K) := hON ▸ ha
    exact this
  have hcont : Continuous fun p : G × G => p.1⁻¹ * p.2 := by fun_prop
  obtain ⟨U, V, hU, hgU, hV, hgV, hUV⟩ := mem_nhds_prod_iff'.1
    (hcont.continuousAt.preimage_mem_nhds (x := (g, g)) (hO.mem_nhds (by simpa using h1O)))
  refine ⟨QuotientGroup.mk '' (U ∩ V), QuotientGroup.isOpenMap_coe _ (hU.inter hV),
    ⟨g, ⟨hgU, hgV⟩, rfl⟩, isOpenEmbedding_domRestrict_of_injOn (continuous_quotientMapOfLE hNK)
      (isOpenMap_quotientMapOfLE hNK) (QuotientGroup.isOpenMap_coe _ (hU.inter hV)) ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  change ((a : G ⧸ K)) = (b : G ⧸ K) at hab
  exact QuotientGroup.eq.2 (hONK _ (hUV (show (a, b) ∈ U ×ˢ V from ⟨ha.1, hb.2⟩))
    (QuotientGroup.eq.1 hab))

end LocalHomeomorph

/-! ### Linear isometries acting on a slice -/

section SliceIsometry

variable {S : Type*} [TopologicalSpace S] {m : ℕ} (ψ : S ≃ₜ EuclideanSpace ℝ (Fin m))

/-- The homeomorphism of `S ≅ ℝᵐ` given by a linear isometry of `ℝᵐ`. -/
def sliceIsometry (φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) : S ≃ₜ S :=
  (ψ.trans φ.toHomeomorph).trans ψ.symm

theorem sliceIsometry_apply (φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (s : S) : sliceIsometry ψ φ s = ψ.symm (φ (ψ s)) :=
  rfl

theorem isometryLift_slice : Cech.IsometryLift ψ (sliceIsometry ψ) where
  continuous := ψ.continuous
  surjective := ψ.surjective
  mul φ φ' s := by
    simp only [sliceIsometry_apply, ψ.apply_symm_apply]
    rfl
  apply φ s := ψ.apply_symm_apply _
  fix φ s h := by rw [sliceIsometry_apply, h, ψ.symm_apply_apply]

theorem isometryLift_prod_slice (X : Type*) [TopologicalSpace X] [Nonempty X] :
    Cech.IsometryLift (fun p : X × S => ψ p.2)
      fun φ => (Homeomorph.refl X).prodCongr (sliceIsometry ψ φ) where
  continuous := ψ.continuous.comp continuous_snd
  surjective v := ⟨(Classical.arbitrary X, ψ.symm v), ψ.apply_symm_apply v⟩
  mul φ φ' p := Prod.ext rfl ((isometryLift_slice ψ).mul φ φ' p.2)
  apply φ p := (isometryLift_slice ψ).apply φ p.2
  fix φ p h := Prod.ext rfl ((isometryLift_slice ψ).fix φ p.2 h)

omit [TopologicalSpace S] in
theorem isLocallyEuclidean_slice [TopologicalSpace S] (ψ : S ≃ₜ EuclideanSpace ℝ (Fin m)) :
    Cech.IsLocallyEuclidean m S :=
  Cech.isLocallyEuclidean_euclideanSpace.homeomorph ψ.symm

end SliceIsometry

theorem isOrientable_slice {S : Type u} [TopologicalSpace S] {m : ℕ}
    (ψ : S ≃ₜ EuclideanSpace ℝ (Fin m)) : Cech.IsOrientable ℤ m S := by
  have := ψ.symm.t2Space
  have := (isLocallyEuclidean_slice ψ).locallyCompactSpace
  refine Cech.TrivialDoubleCoversOn.isOrientable ?_ (isLocallyEuclidean_slice ψ)
  have h := (Cech.trivialDoubleCoversOn_of_starConvex isOpen_univ (mem_univ _)
    (starConvex_univ (0 : EuclideanSpace ℝ (Fin m)))).image ψ.symm.isOpenEmbedding
  rwa [image_univ, ψ.symm.range_coe] at h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {M : Type u} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]
  [PreconnectedSpace (orbitRel.Quotient G M)] {x : M} {S : Set M} {m : ℕ}
  {ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ} {ψ : S ≃ₜ EuclideanSpace ℝ (Fin m)}

include I

omit [SecondCountableTopology M] in
/-- **The kernel of the action on a slice of a nonsingular orbit** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem IV.3.2 (ii), p. 181): it is an open subgroup `N` of `G_x`, and it
contains the elements that fix a point of the slice on a principal orbit. No orbit through the slice
is singular. -/
theorem exists_kernel_slice (hM : IsLocallySmooth G M) (hS : IsSlice G x S) (hρ : Continuous ρ)
    (hψ : ∀ (h : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((ψ.symm (orthogonalOp ρ h v) : S) : M) = (h : G) • (ψ.symm v : M))
    (hx : ¬IsSingularOrbit G x) :
    ∃ N : Subgroup (stabilizer G x), IsOpen (N : Set (stabilizer G x)) ∧
      (∀ k ∈ N, ∀ v, orthogonalOp ρ k v = v) ∧
      (∀ v, IsPrincipalOrbit G (ψ.symm v : M) → ∀ k, orthogonalOp ρ k v = v → k ∈ N) ∧
      (∃ v₀, IsPrincipalOrbit G (ψ.symm v₀ : M)) ∧ ∀ v, ¬IsSingularOrbit G (ψ.symm v : M) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  let _ := orthogonalMulAction ρ
  have := compactSpace_stabilizer (G := G) x
  have := continuousSMul_orthogonalMulAction ρ hρ
  have hK := isFiniteDimRealLieGroup_stabilizer hG x
  obtain ⟨N, hN, -⟩ := exists_isPrincipalIsotropy_orthogonal ρ hK hρ
  have hpr : ∀ v : EuclideanSpace ℝ (Fin m), IsPrincipalOrbit G (ψ.symm v : M) →
      ∀ k : stabilizer G x, k • v = v → ∀ w : EuclideanSpace ℝ (Fin m), k • w = w :=
    fun v hv k hk => by
      have h1 : IsPrincipalIsotropy (stabilizer G x) (EuclideanSpace ℝ (Fin m))
          (stabilizer (stabilizer G x) v) :=
        (isPrincipalOrbit_coe_symm_iff ρ ψ hG hM hS hρ hψ v).2 hv
      obtain ⟨-, h2, h3⟩ := isPrincipalIsotropy_slice ρ ψ hG hM hS hρ hψ _ h1
      exact ((h3 (h2.1 hx)).2 k).1 hk
  obtain ⟨h1, h2, h3⟩ := isPrincipalIsotropy_slice ρ ψ hG hM hS hρ hψ N hN
  have hfin := h2.1 hx
  obtain ⟨-, h4⟩ := h3 hfin
  obtain ⟨v₀, hv₀⟩ := id hN.1
  refine ⟨N, Subgroup.isOpen_of_isClosed_of_finiteIndex _ hN.isClosed, fun k hk v => (h4 k).1 hk v,
    fun v hv k hk => (h4 k).2 (hpr v hv k hk), ⟨v₀, ?_⟩, fun v => ?_⟩
  swap
  · have hle : N.map (stabilizer G x).subtype ≤ stabilizer G (ψ.symm v : M) := by
      rintro _ ⟨k, hk, rfl⟩
      have h5 := hψ k v
      rw [show orthogonalOp ρ k v = v from (h4 k).1 hk v] at h5
      exact h5.symm
    have hle' : stabilizer G (ψ.symm v : M) ≤ stabilizer G x := fun g hg =>
      hS.mem_stabilizer (ψ.symm v).2 (by rw [mem_stabilizer_iff.1 hg]; exact (ψ.symm v).2)
    rw [isSingularOrbit_iff hG h1 hle, not_not]
    have h6 : ((N.map (stabilizer G x).subtype).subgroupOf (stabilizer G x)).FiniteIndex := by
      rwa [subgroupOf_map_subtype_self]
    refine ⟨left_ne_zero_of_mul (b := (stabilizer G (ψ.symm v : M)).relIndex (stabilizer G x)) ?_⟩
    change (N.map (stabilizer G x).subtype).relIndex _ * _ ≠ 0
    rw [Subgroup.relIndex_mul_relIndex _ _ _ hle hle']
    exact h6.index_ne_zero
  refine (isPrincipalOrbit_coe_symm_iff ρ ψ hG hM hS hρ hψ v₀).1 ?_
  rw [IsPrincipalOrbit, hv₀]
  exact hN

/-- **Isotropy groups of orbits of maximal dimension preserve the orientation of the slice**, if all
orbits are connected and `M` has only trivial double covers. -/
theorem det_orthogonalIsometry_eq_one (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) (horb : ∀ y : M, IsPreconnected (orbit G y))
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) (hS : IsSlice G x S) (hρ : Continuous ρ)
    (hψ : ∀ (h : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((ψ.symm (orthogonalOp ρ h v) : S) : M) = (h : G) • (ψ.symm v : M))
    (hx : ¬IsSingularOrbit G x) (k : stabilizer G x) :
    LinearMap.det ((orthogonalIsometry ρ k).toLinearEquiv :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) = 1 := by
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · exact LinearMap.det_eq_one_of_finrank_eq_zero finrank_euclideanSpace_fin _
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have := hM.metrizableSpace hG
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := M)
  have := compactSpace_stabilizer (G := G) x
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  have hq := MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := M)
  obtain ⟨N, hNo, hN, hNpr, ⟨v₀, hv₀⟩, -⟩ := exists_kernel_slice I hM hS hρ hψ hx
  -- the principal part `A` of the slice
  let A : Set S := {s | IsPrincipalOrbit G (s : M)}
  have hAo : IsOpen A := by
    have := (isOpen_stratumCodim_le (exists_strataChart I hM hMn) 0).preimage
      (continuous_subtype_val : Continuous (Subtype.val : S → M))
    convert this using 1
    ext s
    rw [mem_ofPred_eq, mem_preimage, mem_ofPred_eq,
      isPrincipalOrbit_iff_stratumCodim_eq_zero I hM hMn, Nat.le_zero]
  have hA0 : ψ.symm v₀ ∈ A := hv₀
  have hAc : IsPreconnected A := by
    have h1 := isPreconnected_setOf_isPrincipalOrbit_slice I hM hMn horb hT hS ψ
    have h2 := h1.image ψ.symm ψ.symm.continuous.continuousOn
    convert h2 using 1
    ext s
    exact ⟨fun hs => ⟨ψ s, by rw [mem_ofPred_eq, ψ.symm_apply_apply]; exact hs,
      ψ.symm_apply_apply s⟩, by rintro ⟨v, hv, rfl⟩; exact hv⟩
  have := Subtype.preconnectedSpace hAc
  -- the map to the space of principal orbits
  let π : A → principalOrbits G M := fun a => ⟨Quotient.mk _ (a.1 : M), a.1, a.2, rfl⟩
  have hπc : Continuous π := (hq.continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  obtain ⟨f, hf, hfs⟩ := hS.exists_isOpenEmbedding_orbitSpace ψ hψ
  have : Nonempty M := ⟨x⟩
  obtain ⟨K, hK, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth (X := M) hG hM
  obtain ⟨d, hd, -⟩ := exists_coveringDim_quotient_eq hG hK.isClosed
  obtain ⟨hPo, hPe⟩ := isLocallyEuclidean_principalOrbits I hM hMn hK hd
  have hπo : IsOpenMap π := by
    rw [hPo.isOpenEmbedding_subtypeVal.isOpenMap_iff]
    have h1 : Subtype.val ∘ π = (f ∘ Quotient.mk _) ∘ ψ ∘ Subtype.val :=
      funext fun a => (hfs a.1).symm
    rw [h1]
    exact (hf.isOpenMap.comp (MulAction.isOpenQuotientMap_quotientMk (Γ := stabilizer G x)
      (T := EuclideanSpace ℝ (Fin (l + 1)))).isOpenMap).comp
        (ψ.isOpenMap.comp hAo.isOpenMap_subtype_val)
  have hπloc : ∀ a, ∃ D : Set A, IsOpen D ∧ a ∈ D ∧ IsOpenEmbedding (D.domRestrict π) := by
    intro a
    obtain ⟨D, hD, haD, hDN⟩ := exists_isOpen_forall_mem_of_smul_mem hNo (x₀ := ψ a.1)
      fun k hk => hNpr (ψ a.1) (by rw [ψ.symm_apply_apply]; exact a.2) k hk
    have hD' : IsOpen {b : A | ψ b.1 ∈ D} :=
      hD.preimage (ψ.continuous.comp continuous_subtype_val)
    refine ⟨{b : A | ψ b.1 ∈ D}, hD', haD, isOpenEmbedding_domRestrict_of_injOn hπc hπo hD' ?_⟩
    intro b hb b' hb' hbb
    have h1 : f (Quotient.mk _ (ψ b.1)) = f (Quotient.mk _ (ψ b'.1)) := by
      rw [hfs, hfs]
      exact congrArg Subtype.val hbb
    obtain ⟨k, hk⟩ := Quotient.exact (hf.injective h1)
    have hk' : k • ψ b'.1 = ψ b.1 := hk
    have h2 : ψ b'.1 = ψ b.1 := (hN k (hDN k _ hb' (hk' ▸ hb)) _).symm.trans hk'
    exact Subtype.ext (ψ.injective h2.symm)
  -- dimensions
  have hSe := isLocallyEuclidean_slice ψ
  have hAe : Cech.IsLocallyEuclidean (l + 1) A := hSe.subtype hAo
  have hZe : Cech.IsLocallyEuclidean (n - d) (principalOrbits G M) :=
    Cech.isLocallyEuclidean_iff.2 fun q => .of_map hPo.isOpenEmbedding_subtypeVal (hPe q q.2)
  have : Nonempty A := ⟨⟨_, hA0⟩⟩
  have hdim := hAe.eq (Cech.IsLocallyEuclidean.of_isOpenEmbedding_domRestrict hπloc hZe)
  obtain ⟨hZe', hZo⟩ := isOrientable_principalOrbits I hM hMn hK hd horb hT (k := l) (by omega)
  have := hZe'.locallyCompactSpace
  -- the action of `k`
  have hact : ∀ s : S, (sliceIsometry ψ (orthogonalIsometry ρ k) s : M) = (k : G) • (s : M) :=
    fun s => by
      rw [sliceIsometry_apply, orthogonalIsometry_apply, hψ, ψ.symm_apply_apply]
  have hAk : ∀ s : S, s ∈ A ↔ sliceIsometry ψ (orthogonalIsometry ρ k) s ∈ A := fun s => by
    rw [mem_ofPred_eq, mem_ofPred_eq, hact, isPrincipalOrbit_iff_stratumCodim_eq_zero I hM hMn,
      isPrincipalOrbit_iff_stratumCodim_eq_zero I hM hMn, stratumCodim, stratumCodim,
      stratumDim_smul]
  let σA : A ≃ₜ A := (sliceIsometry ψ (orthogonalIsometry ρ k)).subtype hAk
  have hσA : ∀ a, π (σA a) = π a := fun a => by
    refine Subtype.ext (Quotient.sound ?_)
    exact ⟨(k : G), (hact a.1).symm⟩
  have h1 : Cech.ActsTrivially (l + 1) σA :=
    Cech.cohomologyMap_onePointCongr_eq_self_of_isOrientable hAe hπloc hZo σA hσA
  have : PreconnectedSpace S := ψ.symm.surjective.denseRange.preconnectedSpace ψ.symm.continuous
  exact ((isometryLift_slice ψ).actsTrivially_iff hSe (isOrientable_slice ψ) _).1
    (h1.of_isOpen hSe _ hAo ⟨_, hA0⟩ σA fun a => rfl)

/-- **Orbits of maximal dimension are orientable** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary IV.4.5, p. 188): let a compact Lie group `G` act locally smoothly on `M`,
Hausdorff, second countable and locally Euclidean of dimension `n`, with `M/G` connected and all
orbits connected. If `M` has only trivial double covers, then every orbit `G(x)` that is principal
or exceptional is orientable. -/
theorem isOrientable_orbit_of_not_isSingularOrbit (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) (horb : ∀ y : M, IsPreconnected (orbit G y))
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) {x : M} (hx : ¬IsSingularOrbit G x) {b : ℕ}
    (hb : Cech.IsLocallyEuclidean b (orbit G x)) : Cech.IsOrientable ℤ b (orbit G x) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have := hMn.locallyCompactSpace
  have hMo := hT.isOrientable hMn
  obtain ⟨S, hS, m, ρ, ψ, hρ, hψ⟩ := hM x
  obtain ⟨N, hNo, hN, hNpr, ⟨v₀, hv₀⟩, -⟩ := exists_kernel_slice I hM hS hρ hψ hx
  -- `L = G_s` for a point `s` of the slice on a principal orbit
  let s : M := ψ.symm v₀
  let L : Subgroup G := stabilizer G s
  let K : Subgroup G := stabilizer G x
  have hLK : L ≤ K := fun g hg =>
    hS.mem_stabilizer (ψ.symm v₀).2 (by
      rw [show g • (ψ.symm v₀ : M) = _ from hg]
      exact (ψ.symm v₀).2)
  have hLN : ∀ k : K, (k : G) ∈ L ↔ k ∈ N := fun k => by
    have h1 : (k : G) ∈ L ↔ orthogonalOp ρ k v₀ = v₀ := by
      rw [← ψ.symm.injective.eq_iff, ← Subtype.val_injective.eq_iff, hψ]
      rfl
    rw [h1]
    exact ⟨hNpr v₀ hv₀ k, fun hk => hN k hk v₀⟩
  have hLo : IsOpen ((L.subgroupOf K : Subgroup K) : Set K) := by
    convert hNo using 1
    ext k
    exact hLN k
  have hLtriv : ∀ g ∈ L, ∀ s ∈ S, g • s = s := fun g hg s hs => by
    have h1 := hN ⟨g, hLK hg⟩ ((hLN ⟨g, hLK hg⟩).1 hg) (ψ ⟨s, hs⟩)
    have h2 := hψ ⟨g, hLK hg⟩ (ψ ⟨s, hs⟩)
    rw [h1, ψ.symm_apply_apply] at h2
    exact h2.symm
  -- the covering `G/L × S → M`
  let Y := (G ⧸ L) × S
  let Ψ : Y → M := sliceQuotientMap L S hLtriv
  have hΨc : Continuous Ψ := continuous_sliceQuotientMap hLtriv
  have hΨo : IsOpenMap Ψ := hS.isOpenMap_sliceQuotientMap hLtriv
  let pr : G ⧸ L → G ⧸ K := Subgroup.quotientMapOfLE hLK
  have hprloc := exists_isOpenEmbedding_quotientMapOfLE hLK hLo
  have hΨloc : ∀ p : Y, ∃ D : Set Y, IsOpen D ∧ p ∈ D ∧ IsOpenEmbedding (D.domRestrict Ψ) := by
    rintro ⟨q, t⟩
    obtain ⟨U, hUo, hqU, hU⟩ := hprloc q
    refine ⟨U ×ˢ univ, hUo.prod isOpen_univ, ⟨hqU, mem_univ _⟩,
      isOpenEmbedding_domRestrict_of_injOn hΨc hΨo (hUo.prod isOpen_univ) ?_⟩
    rintro ⟨q₁, t₁⟩ ⟨h₁, -⟩ ⟨q₂, t₂⟩ ⟨h₂, -⟩ h12
    induction q₁ using QuotientGroup.induction_on with | H g₁ => ?_
    induction q₂ using QuotientGroup.induction_on with | H g₂ => ?_
    obtain ⟨hk, hkt⟩ := hS.exists_of_sliceQuotientMap_eq hLtriv h12
    have h3 : (g₁ : G ⧸ L) = g₂ := by
      have h4 := hU.injective (a₁ := ⟨(g₁ : G ⧸ L), h₁⟩) (a₂ := ⟨(g₂ : G ⧸ L), h₂⟩)
        (QuotientGroup.eq.2 (by
          have := inv_mem hk
          rwa [mul_inv_rev, inv_inv] at this))
      exact congrArg Subtype.val h4
    refine Prod.ext h3 (Subtype.ext ?_)
    rw [← hkt, hLtriv _ (by simpa using inv_mem (QuotientGroup.eq.1 h3)) _ t₁.2]
  -- `G/L` and `Y` are connected orientable manifolds
  obtain ⟨b', hb'⟩ := exists_isLocallyEuclidean_orbit hG s
  have hLe : Cech.IsLocallyEuclidean b' (G ⧸ L) :=
    hb'.homeomorph (quotientStabilizerHomeomorphOrbit (G := G) s).symm
  have hLor : Cech.IsOrientable ℤ b' (G ⧸ L) :=
    (IsPrincipalOrbit.isOrientable_orbit hG hM hMn hMo hv₀ hb').of_homeomorph
      (quotientStabilizerHomeomorphOrbit (G := G) s)
  have := Subtype.preconnectedSpace (horb s)
  have : PreconnectedSpace (G ⧸ L) :=
    (quotientStabilizerHomeomorphOrbit (G := G) s).symm.surjective.denseRange.preconnectedSpace
      (quotientStabilizerHomeomorphOrbit (G := G) s).symm.continuous
  have : PreconnectedSpace S := ψ.symm.surjective.denseRange.preconnectedSpace ψ.symm.continuous
  have hYe : Cech.IsLocallyEuclidean (b' + m) Y :=
    (hLe.prod m).homeomorph ((Homeomorph.refl _).prodCongr ψ.symm)
  have hYo : Cech.IsOrientable ℤ (b' + m) Y :=
    ((Cech.isOrientable_prod_iff hLe m).2 hLor).of_homeomorph ((Homeomorph.refl _).prodCongr ψ)
  have : Nonempty Y := ⟨((1 : G) : G ⧸ L), ψ.symm v₀⟩
  have hn : b' + m = n := hYe.eq (Cech.IsLocallyEuclidean.of_isOpenEmbedding_domRestrict hΨloc hMn)
  -- the covering `G/L × S → G/K × S`
  set φ := quotientStabilizerHomeomorphOrbit (G := G) x
  have hKe : Cech.IsLocallyEuclidean b (G ⧸ K) := hb.homeomorph φ.symm
  let Z := (G ⧸ K) × S
  have hZe : Cech.IsLocallyEuclidean (b + m) Z :=
    (hKe.prod m).homeomorph ((Homeomorph.refl _).prodCongr ψ.symm)
  have := hZe.locallyCompactSpace
  have hπloc := exists_isOpenEmbedding_domRestrict_prodMap (W := S) hprloc
  have hbb : b' = b := by
    have := hYe.eq (Cech.IsLocallyEuclidean.of_isOpenEmbedding_domRestrict hπloc hZe)
    omega
  subst hbb
  suffices hZo : Cech.IsOrientable ℤ (b' + m) Z by
    refine ((Cech.isOrientable_prod_iff hKe m).1 ?_).of_homeomorph φ.symm
    exact hZo.of_homeomorph ((Homeomorph.refl _).prodCongr ψ.symm)
  have hprs : Function.Surjective pr := fun q => by
    induction q using QuotientGroup.induction_on with | H g => exact ⟨(g : G ⧸ L), rfl⟩
  refine Cech.isOrientable_of_deck hYe hYo hπloc (hprs.prodMap surjective_id) ?_
  rintro ⟨q, t⟩ ⟨q', t'⟩ hqq
  induction q using QuotientGroup.induction_on with | H g => ?_
  induction q' using QuotientGroup.induction_on with | H g' => ?_
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hqq
  obtain rfl : t = t' := h2
  have hk : g'⁻¹ * g ∈ K := by simpa using inv_mem (QuotientGroup.eq.1 h1)
  set k : K := ⟨g'⁻¹ * g, hk⟩ with hkdef
  -- the deck transformation `gL ↦ g k⁻¹ L`
  have hnorm : ∀ (k : K), ∀ a ∈ L, (k : G)⁻¹ * a * k ∈ L := fun k a ha => by
    change ((k : G)⁻¹ * a * k) • s = s
    have hks : (k : G) • s ∈ S := hS.smul_mem k.2 (ψ.symm v₀).2
    rw [mul_smul, mul_smul, hLtriv a ha _ hks, inv_smul_smul]
  let τ := quotientRightMulHomeomorph L (k : G)⁻¹
    (fun a ha => by simpa using hnorm k⁻¹ a ha) (fun a ha => by simpa using hnorm k a ha)
  have hτ : ∀ a : G, τ (a : G ⧸ L) = ((a * (k : G)⁻¹ : G) : G ⧸ L) := fun a => rfl
  let A : Y ≃ₜ Y := τ.prodCongr (Homeomorph.refl _)
  let B : Y ≃ₜ Y := (Homeomorph.refl _).prodCongr (sliceIsometry ψ (orthogonalIsometry ρ k))
  have hAB : Cech.ActsTrivially (b' + m) (A.trans B) := by
    refine Cech.cohomologyMap_onePointCongr_eq_self_of_isOrientable hYe hΨloc (hn ▸ hMo) _ ?_
    rintro ⟨q, t'⟩
    induction q using QuotientGroup.induction_on with | H a => ?_
    change (a * (k : G)⁻¹) • (sliceIsometry ψ (orthogonalIsometry ρ k) t' : M) = a • (t' : M)
    rw [sliceIsometry_apply, orthogonalIsometry_apply, hψ, ψ.symm_apply_apply, mul_smul,
      inv_smul_smul]
  have hB : Cech.ActsTrivially (b' + m) B :=
    ((isometryLift_prod_slice ψ (G ⧸ L)).actsTrivially_iff hYe hYo _).2
      (det_orthogonalIsometry_eq_one I hM hMn horb hT hS hρ hψ hx k)
  refine ⟨A, ?_, ?_, hAB.of_trans hB⟩
  · rintro ⟨q, t'⟩
    induction q using QuotientGroup.induction_on with | H a => ?_
    refine Prod.ext (QuotientGroup.eq.2 ?_) rfl
    simp [mul_assoc]
  · refine Prod.ext ?_ rfl
    change ((g * (g'⁻¹ * g)⁻¹ : G) : G ⧸ L) = g'
    congr 1
    group

end TopComb
