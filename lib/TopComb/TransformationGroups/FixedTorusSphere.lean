module

public import TopComb.TransformationGroups.FixedTorusDimension
public import TopComb.TransformationGroups.ToralFinitistic
public import TopComb.Cech.BorelFormula

/-!
# The fixed set of a maximal torus on a rational cohomology sphere

The second part of Theorem IV.5.3 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), p. 194: if a compact Lie group `G` acts locally smoothly on a
compact `n`-manifold `M` which is a rational Čech cohomology `n`-sphere, with `M/G` connected,
principal isotropy group `H` and `d = dim G/H`, and a maximal torus `T'` of `G` has no fixed
point, then `-1 ≤ n - d - r` with `r = rank G - rank H`, that is, `d + rank G ≤ n + 1 + rank H`.

* `coveringDim_eq_coveringDim_ker_add_one`: the kernel of a continuous surjective homomorphism
  of a compact Lie group onto the circle has codimension one;
* `exists_coveringDim_le_lieRank_stabilizer_add_one`: a torus `T` of `G` without fixed point on
  such a sphere has a subtorus of codimension one with a fixed point `x` (Borel's formula,
  Theorem III.10.12, `TopComb.Cech.borel_formula`, applied to `T ≅ Tᵏ`), so that
  `dim T ≤ rank G_x + 1`;
* `coveringDim_quotient_add_le_of_fixedPoints_eq_empty`: Theorem IV.5.3 for an empty fixed set.
  At the point `x`, the bound on the slice representation of `G_x`
  (`TopComb.finrank_orthogonalFixed_add_le`) gives `d + rank G_x ≤ n + rank H`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace

namespace TopComb

section Character

variable {A : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]

/-- **The kernel of a character onto the circle has codimension one.** Let `f : A → S¹` be a
continuous surjective homomorphism of a compact Lie group `A`. Then `dim A = dim ker f + 1`:
`A / ker f ≅ S¹`. -/
theorem coveringDim_eq_coveringDim_ker_add_one (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)
    {f : A →* Circle} (hf : Continuous f) (hs : Function.Surjective f) :
    coveringDim A = coveringDim f.ker + 1 := by
  have := hA.isTopologicalGroup
  have := hA.t2Space
  have hbot : IsClosed ((⊥ : Subgroup A) : Set A) := by
    rw [Subgroup.coe_bot]
    exact isClosed_singleton
  have hker : IsClosed (f.ker : Set A) := isClosed_singleton.preimage hf
  have h := coveringDim_quotient_eq_add hA hbot hker bot_le
  rw [coveringDim_quotient_bot, Subgroup.bot_subgroupOf, coveringDim_quotient_bot] at h
  rw [h, add_comm]
  congr 1
  let e : A ⧸ f.ker ≃* Circle := QuotientGroup.quotientKerEquivOfSurjective f hs
  have hc : Continuous e := continuous_quot_lift _ hf
  rw [(hc.homeoOfEquivCompactToT2 (f := e.toEquiv)).coveringDim_congr,
    coveringDim_eq_of_chartedSpace (E := EuclideanSpace ℝ (Fin 1)), finrank_euclideanSpace_fin]
  rfl

end Character

section Sphere

universe u

variable {G : Type*} {X : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **A subtorus of codimension one with a fixed point** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem IV.5.3, p. 195). Let a compact Lie group `G` act locally
smoothly on a compact Hausdorff space `X`, locally Euclidean of dimension `n`, which is a rational
Čech cohomology `n`-sphere. If a torus `T` of `G` has no fixed point, then some point `x` has
`dim T ≤ rank G_x + 1`: by Borel's formula (Theorem III.10.12) for `T ≅ Tᵏ`, a subtorus of `T`
of codimension one has a fixed point `x`. -/
theorem exists_coveringDim_le_lieRank_stabilizer_add_one [T2Space X] [CompactSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) {n : ℕ}
    (hn : ∀ x : X, IsLocallyEuclideanAt x n) (hS : Cech.IsRatCohomologySphere X n)
    {T : Subgroup G} (hT : TauCeti.Lie.IsTorus T) (hTX : fixedPoints T X = ∅) :
    ∃ x : X, coveringDim T ≤ ((lieRank (stabilizer G x) + 1 : ℕ) : WithBot ℕ∞) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨hXm, -⟩ :=
    metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt (X := X) fun x => ⟨n, hn x⟩
  have hTc : IsClosed (T : Set G) := hT.isCompact.isClosed
  have hTL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hTc
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isConnected
  have : IsMulCommutative T := hT.isMulCommutative
  obtain ⟨k, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hTL
  let _ := mulActionOfMulEquiv (M := X) e.toMulEquiv
  have := continuousSMul_mulActionOfMulEquiv (M := X) e
  have he : ∀ (g : T) (x : X), e g • x = g • x := mulActionOfMulEquiv_smul_apply e.toMulEquiv
  have hfinT : (range fun x : X => stabilizer T x).Finite := by
    have h := (hX.subgroup hG T hTc).finite_image_orbitTypeOf hTL isCompact_univ
    let _ : CommGroup T := { (inferInstance : Group T) with mul_comm := fun a b => mul_comm' a b }
    refine Set.Finite.of_finite_image ?_ orbitType_mk_injective_of_comm.injOn
    refine h.subset ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, mem_univ x, rfl⟩
  have hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite :=
    finite_range_stabilizer_of_mulEquiv e.toMulEquiv he hfinT
  have hdimX : HasCoveringDimLE X n :=
    coveringDim_le_iff.1 (coveringDim_le_of_forall_isLocallyEuclideanAt fun x => ⟨n, le_rfl, hn x⟩)
  have hTF : Cech.TorusFinitistic k X := fun S hSc _ => by
    have hS' : IsClosed (S.comap e.toMonoidHom : Set T) := hSc.preimage e.continuous
    have : CompactSpace (S.comap e.toMonoidHom) := isCompact_iff_compactSpace.mp hS'.isCompact
    obtain ⟨hmet, hdim⟩ := metrizableSpace_hasCoveringDimLE_orbitRel_quotient_of_mulEquiv
      e.toMulEquiv he S ⟨metrizableSpace_orbitRel_quotient_of_metrizableSpace,
        hasCoveringDimLE_orbitRel_quotient (isFiniteDimRealLieGroup_subgroup_of_isClosed hTL _ hS')
          (finite_range_orbitTypeOf_of_finite_range_stabilizer
            (finite_range_stabilizer_subgroup hfinT _)).countable hdimX⟩
    let _ := metrizableSpaceMetric (orbitRel.Quotient S X)
    exact Cech.finitistic_of_coveringDimLE (coveringDimLE_iff_hasCoveringDimLE.2 hdim)
  have hfree : fixedPoints (Fin k → Circle) X = ∅ := by
    rw [fixedPoints_eq_of_mulEquiv e.toMulEquiv he]
    exact hTX
  obtain ⟨𝓗, r, h𝓗, -, hsum⟩ := Cech.borel_formula hTF hfin hfree hS
  obtain ⟨L, hL⟩ : 𝓗.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  obtain ⟨⟨a, ha, rfl⟩, z, hz⟩ := (h𝓗 _).1 hL
  refine ⟨z, ?_⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    have h0 : Finset.univ.gcd (0 : Fin k → ℤ) = 0 := Finset.gcd_eq_zero_iff.2 fun _ _ => rfl
    rw [h0] at ha
    exact zero_ne_one ha
  let f : T →* Circle := (Cech.torusChar a).comp e.toMonoidHom
  have hf : Continuous f := (Cech.continuous_torusChar a).comp e.continuous
  have hfs : Function.Surjective f := (Cech.torusChar_surjective ha0).comp e.surjective
  have hker : IsClosed (f.ker : Set T) := isClosed_singleton.preimage hf
  have hclosed : IsClosed ((f.ker.map T.subtype : Subgroup G) : Set G) :=
    hTc.isClosedEmbedding_subtypeVal.isClosedMap _ hker
  have hle : f.ker.map T.subtype ≤ stabilizer G z := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 : e t • z = z := hz ⟨e t, ht⟩
    rw [he] at h1
    exact h1
  have h1 := coveringDim_le_lieRank_of_isMulCommutative hG hclosed
    (isMulCommutative_of_le hT.isMulCommutative (Subgroup.map_subtype_le _)) hle
  rw [coveringDim_map_subtype] at h1
  rw [coveringDim_eq_coveringDim_ker_add_one hTL hf hfs, Nat.cast_add, Nat.cast_one]
  gcongr

/-- **The dimension estimate on a rational cohomology sphere without torus fixed points**
(Bredon, *Introduction to Compact Transformation Groups*, Theorem IV.5.3, second part, p. 194).
Let a compact Lie group `G` act locally smoothly on a compact Hausdorff space `X`, locally
Euclidean of dimension `n`, which is a rational Čech cohomology `n`-sphere, with `X/G` connected
and principal isotropy group `H`. If a maximal torus `T` of `G` has no fixed point, then
`-1 ≤ n - d - r` with `d = dim G/H` and `r = rank G - rank H`, that is,
`dim G/H + rank G ≤ n + 1 + rank H`. -/
theorem coveringDim_quotient_add_le_of_fixedPoints_eq_empty [T2Space X] [CompactSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] {n : ℕ} (hn : ∀ x : X, IsLocallyEuclideanAt x n)
    (hS : Cech.IsRatCohomologySphere X n) {H : Subgroup G} (hH : IsPrincipalIsotropy G X H)
    {T : Subgroup G} (hT : TauCeti.Lie.IsMaximalTorus T) (hTX : fixedPoints T X = ∅) :
    coveringDim (G ⧸ H) + lieRank (⊤ : Subgroup G) ≤ n + 1 + lieRank H := by
  have := hG.isTopologicalGroup
  obtain ⟨hXm, -⟩ :=
    metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt (X := X) fun x => ⟨n, hn x⟩
  obtain ⟨z, hz⟩ := exists_coveringDim_le_lieRank_stabilizer_add_one hG hX hn hS hT.isTorus hTX
  rw [coveringDim_eq_lieRank_of_isMaximalTorus hG hT] at hz
  have hz' : lieRank (⊤ : Subgroup G) ≤ lieRank (stabilizer G z) + 1 := by exact_mod_cast hz
  obtain ⟨d, hd, -⟩ := exists_coveringDim_quotient_eq hG hH.isClosed
  have hKc : IsClosed (stabilizer G z : Set G) := isClosed_stabilizer_of_continuousSMul z
  obtain ⟨T₁, ⟨-, hT₁⟩, -⟩ := exists_isMaximalTorusOf_le_of_isTorus hG hKc
    TauCeti.Lie.isTorus_bot bot_le
  obtain ⟨S, hSlin⟩ := hX z
  obtain ⟨m, ρ, e, hρ, he, -⟩ := hSlin.exists_zero
  have hKy := isFiniteDimRealLieGroup_stabilizer hG z
  have : CompactSpace (stabilizer G z) := compactSpace_stabilizer _
  have hA := add_le_of_isLinearSlice hG hX hH hd (hn z) hSlin.1 hρ he (k := 0)
    (r := lieRank (stabilizer G z)) fun H' hH' d' hd' => by
      have h := finrank_orthogonalFixed_add_le m _ hKy ρ hρ _ hT₁ H' hH' d' hd'
      rw [← lieRank_map_subtype, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h
      omega
  rw [hd]
  have h2 : d + lieRank (⊤ : Subgroup G) ≤ n + 1 + lieRank H := by omega
  exact_mod_cast h2

end Sphere

end TopComb
