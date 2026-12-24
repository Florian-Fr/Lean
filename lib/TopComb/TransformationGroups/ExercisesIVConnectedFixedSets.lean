module

public import Mathlib.Topology.Separation.Connected
public import TopComb.Cech.FixedSetOrientation
public import TopComb.Cech.InfiniteSphere
public import TopComb.Cech.ToralSpheres
public import TopComb.Cech.ZeroConnected
public import TopComb.TransformationGroups.BrieskornRoundSphere
public import TopComb.TransformationGroups.ExercisesIVEvenSpheres
public import TopComb.TransformationGroups.FixedStratumCohomology
public import TopComb.TransformationGroups.ReductionPrincipal
public import TopComb.TransformationGroups.ToralAcyclic

/-!
# Connected fixed point sets of tori on orbits

Exercise IV.13 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 223: let `G` act locally smoothly on `Sⁿ` or `ℝⁿ`, let `H` be a principal isotropy group,
`T` a maximal torus of `H`, and suppose that `(G/H)^T` is connected. Then `Q^T` is connected for
every orbit `Q`.

* `isConnected_orbit_inter_fixedPoints`: if every component of `X^T` meets the principal orbits,
  then `Q^T` is an orbit of the normalizer `N(T)` by Theorem IV.5.2, and a continuous image of
  `(G/H)^T`;
* `preconnectedSpace_or_finite_fixedPoints`: the fixed set of a torus on an integral cohomology
  sphere is connected or finite;
* `isConnected_orbit_inter_fixedPoints_of_isIntCohomologySphere`,
  `isConnected_orbit_inter_fixedPoints_of_isAcyclic`: the general forms of the two cases of the
  exercise, and `isConnected_orbit_inter_fixedPoints_sphere`,
  `isConnected_orbit_inter_fixedPoints_euclideanSpace` the cases `Sⁿ` and `ℝⁿ`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace

namespace TopComb

section Reduction

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T2Space X]

/-- **The fixed set of `T` on `G/H` as a coset space of `N(T)`.** Let `H` be a closed subgroup of a
compact Lie group `G` and `T` a maximal torus of `H`. If `(G/H)^T` is connected, then so is
`N(T)/(N(T) ∩ H)`. -/
theorem preconnectedSpace_normalizer_quotient (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H T : Subgroup G} (hH : IsClosed (H : Set G)) (hT : IsMaximalTorusOf H T)
    (hconn : IsConnected (fixedPoints T (G ⧸ H))) :
    PreconnectedSpace (Subgroup.normalizer (T : Set G) ⧸
      H.subgroupOf (Subgroup.normalizer (T : Set G))) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : IsClosed (H : Set G) := hH
  have hTc := hT.isClosed hG
  have hNc : IsClosed (Subgroup.normalizer (T : Set G) : Set G) :=
    Subgroup.isClosed_normalizer hTc
  have : CompactSpace (Subgroup.normalizer (T : Set G)) :=
    isCompact_iff_compactSpace.1 hNc.isCompact
  set e₀ : G ⧸ H := ((1 : G) : G ⧸ H) with he₀
  have hst : stabilizer (Subgroup.normalizer (T : Set G)) e₀ =
      H.subgroupOf (Subgroup.normalizer (T : Set G)) := by
    ext n
    change (n : G) • e₀ = e₀ ↔ (n : G) ∈ H
    rw [he₀, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq, inv_one,
      one_mul]
  have horb : orbit (Subgroup.normalizer (T : Set G)) e₀ = fixedPoints T (G ⧸ H) := by
    ext y
    constructor
    · rintro ⟨n, rfl⟩ t
      change (t : G) • (n : G) • e₀ = (n : G) • e₀
      rw [he₀, MulAction.Quotient.smul_coe, MulAction.Quotient.smul_coe, eq_comm,
        QuotientGroup.eq, smul_eq_mul, smul_eq_mul, mul_one]
      exact hT.le (by
        simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.1 (inv_mem n.2) t).1 t.2)
    · intro hy
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨n, hn, hng⟩ := hT.exists_normalizer_smul hG hH fun t ht => hy ⟨t, ht⟩
      refine ⟨⟨n, hn⟩, ?_⟩
      change n • e₀ = _
      rw [he₀, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
      exact hng
  rw [← hst]
  have : PreconnectedSpace (orbit (Subgroup.normalizer (T : Set G)) e₀) := by
    rw [horb]
    exact isPreconnected_iff_preconnectedSpace.1 hconn.isPreconnected
  let φ := quotientStabilizerHomeomorphOrbit (G := Subgroup.normalizer (T : Set G)) e₀
  exact φ.symm.surjective.denseRange.preconnectedSpace φ.symm.continuous

/-- **Connected fixed sets on all orbits** (Bredon, *Introduction to Compact Transformation Groups*,
Exercise IV.13, p. 223, the general step). Let a compact Lie group `G` act locally smoothly on the
Hausdorff space `X` with `X/G` connected, let `H` be a principal isotropy group and `T` a maximal
torus of `H`, and suppose that every component of `X^T` contains a point of type `G/H`. If `(G/H)^T`
is connected, then `Q^T` is connected for every orbit `Q`. -/
theorem isConnected_orbit_inter_fixedPoints (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [PreconnectedSpace (orbitRel.Quotient G X)] {H T : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (hT : IsMaximalTorusOf H T)
    (hall : ∀ x ∈ fixedPoints T X, x ∈ principalFixedComponents G H T X)
    (hconn : IsConnected (fixedPoints T (G ⧸ H))) (x : X) :
    IsConnected (orbit G x ∩ fixedPoints T X) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hTc := hT.isClosed hG
  have hNc : IsClosed (Subgroup.normalizer (T : Set G) : Set G) :=
    Subgroup.isClosed_normalizer hTc
  have : CompactSpace (Subgroup.normalizer (T : Set G)) :=
    isCompact_iff_compactSpace.1 hNc.isCompact
  have hNq := preconnectedSpace_normalizer_quotient hG hH.isClosed hT hconn
  have hP := isPrincipalIsotropy_principalFixedComponents hG hX hH hT
  -- the orbit of `x` contains a point `y` of `X^T`
  obtain ⟨q, hq⟩ := fixedOrbitMap_surjective hG hX hH hT (Quotient.mk _ x)
  induction q using Quotient.inductionOn with | h y => ?_
  rw [fixedOrbitMap_mk] at hq
  have hyx : orbit G (y : X) = orbit G x := orbit_eq_iff.2 (Quotient.exact hq)
  have hyT : (y : X) ∈ fixedPoints T X := fun t => (mem_principalFixedComponents.1 y.2).1 t t.2
  -- `Q^T` is the orbit of `y` under the normalizer
  have hset : orbit G x ∩ fixedPoints T X =
      Subtype.val '' orbit (Subgroup.normalizer (T : Set G)) y := by
    rw [← hyx]
    ext w
    constructor
    · rintro ⟨hw, hwT⟩
      have h1 : fixedOrbitMap G X H T (Quotient.mk _ ⟨w, hall w hwT⟩) =
          fixedOrbitMap G X H T (Quotient.mk _ y) := by
        rw [fixedOrbitMap_mk, fixedOrbitMap_mk]
        exact Quotient.sound hw
      exact ⟨_, Quotient.exact (fixedOrbitMap_injective hG hX hH hT h1), rfl⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨⟨(n : G), rfl⟩, fun t => (mem_principalFixedComponents.1 (n • y).2).1 t t.2⟩
  rw [hset]
  refine ⟨(nonempty_orbit y).image _, IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn⟩
  -- the orbit of `y` is an image of a principal orbit of the normalizer
  obtain ⟨H', hH', hle⟩ := hP.exists_le y
  obtain ⟨z₁, hz₁⟩ := hP.1
  obtain ⟨z₂, rfl⟩ := hH'.1
  obtain ⟨e₁⟩ := nonempty_orbit_homeomorph (y := z₁) (z := z₂) (hz₁ ▸ hP.mk_eq hH')
  rw [← hz₁] at hNq
  let φ := ((quotientStabilizerHomeomorphOrbit z₁).trans e₁).trans
    (quotientStabilizerHomeomorphOrbit z₂).symm
  have h2 : PreconnectedSpace (Subgroup.normalizer (T : Set G) ⧸
      stabilizer (Subgroup.normalizer (T : Set G)) z₂) :=
    φ.surjective.denseRange.preconnectedSpace φ.continuous
  have h3 := (surjective_quotientMapOfLE hle).denseRange.preconnectedSpace
    (isOpenQuotientMap_quotientMapOfLE hle).continuous
  let ψ := quotientStabilizerHomeomorphOrbit (G := Subgroup.normalizer (T : Set G)) y
  have h4 := ψ.surjective.denseRange.preconnectedSpace ψ.continuous
  exact isPreconnected_iff_preconnectedSpace.2 h4

omit [CompactSpace G] [T2Space X] in
/-- If `X^T` is connected, then every point of `X^T` lies in the component of a point of type
`G/H`. -/
theorem mem_principalFixedComponents_of_isPreconnected {H T : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (hTH : T ≤ H) (h : IsPreconnected (fixedPoints T X)) {x : X}
    (hx : x ∈ fixedPoints T X) : x ∈ principalFixedComponents G H T X := by
  obtain ⟨z, hz⟩ := hH.1
  have hzT : z ∈ fixedPoints T X := fun t => (hz ▸ hTH t.2 : (t : G) ∈ stabilizer G z)
  have hE : (fixedSubMulAction T X : Set X) = fixedPoints T X := by
    ext y
    exact ⟨fun h t => h t t.2, fun h t ht => h ⟨t, ht⟩⟩
  refine mem_principalFixedComponents.2 ⟨fun t ht => hx ⟨t, ht⟩, z, ?_, ?_⟩
  · rw [hE]
    exact h.subset_connectedComponentIn hx Subset.rfl hzT
  · change OrbitType.mk (stabilizer G z) = OrbitType.mk H
    rw [hz]

/-- **Connected fixed sets in a transitive action**: if `X` is the orbit of `z`, `H = G_z` and
`(G/H)^T` is connected, then `X^T` is connected. -/
theorem isConnected_fixedPoints_of_orbit_eq_univ {H T : Subgroup G} {z : X}
    (hz : stabilizer G z = H) (hzu : orbit G z = univ)
    (hconn : IsConnected (fixedPoints T (G ⧸ H))) : IsConnected (fixedPoints T X) := by
  subst hz
  let φ := quotientStabilizerHomeomorphOrbit (G := G) z
  have hφ : ∀ (g : G) (q : G ⧸ stabilizer G z), ((φ (g • q) : orbit G z) : X) = g • (φ q : X) := by
    intro g q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    rw [MulAction.Quotient.smul_coe, quotientStabilizerHomeomorphOrbit_mk,
      quotientStabilizerHomeomorphOrbit_mk, smul_eq_mul, mul_smul]
  convert hconn.image (fun q => (φ q : X))
    (continuous_subtype_val.comp φ.continuous).continuousOn using 1
  ext y
  constructor
  · intro hy
    obtain ⟨q, hq⟩ := φ.surjective ⟨y, hzu ▸ mem_univ y⟩
    refine ⟨q, fun t => φ.injective (Subtype.ext ?_), congrArg Subtype.val hq⟩
    change (φ ((t : G) • q) : X) = _
    rw [hφ, hq]
    exact hy t
  · rintro ⟨q, hq, rfl⟩ t
    change (t : G) • (φ q : X) = φ q
    rw [← hφ]
    exact congrArg (fun q => (φ q : X)) (hq t)

end Reduction

section Fixed

universe u

variable {G : Type*} {X : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X] [CompactSpace X]

/-- **The fixed set of a torus on a mod `p` cohomology sphere** (Theorem III.10.2 for a torus of a
compact Lie group; Bredon, *Introduction to Compact Transformation Groups*, p. 159). Let a compact
Lie group `G` act locally smoothly on the compact Hausdorff space `X`, a mod `p` Čech cohomology
sphere. The fixed set of a torus of `G` is empty or a mod `p` Čech cohomology sphere. -/
theorem isEmpty_or_isModCohomologySphere_fixedPoints
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) {p : ℕ}
    [Fact p.Prime] {n : ℕ} (hS : Cech.IsModCohomologySphere p X n) {T : Subgroup G}
    (hT : TauCeti.Lie.IsTorus T) :
    IsEmpty (fixedPoints T X) ∨ ∃ r, Cech.IsModCohomologySphere p (fixedPoints T X) r := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hTc : IsClosed (T : Set G) := hT.isCompact.isClosed
  have hTL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hTc
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isConnected
  have : IsMulCommutative T := hT.isMulCommutative
  obtain ⟨k, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hTL
  let _ := mulActionOfMulEquiv (M := X) e.toMulEquiv
  have := continuousSMul_mulActionOfMulEquiv (M := X) e
  have he : ∀ (g : T) (x : X), e g • x = g • x := mulActionOfMulEquiv_smul_apply e.toMulEquiv
  have hfix := fixedPoints_eq_of_mulEquiv e.toMulEquiv he
  have hfinT : (range fun x : X => stabilizer T x).Finite := by
    have h := (hX.subgroup hG T hTc).finite_image_orbitTypeOf hTL isCompact_univ
    let _ : CommGroup T := { (inferInstance : Group T) with mul_comm := fun a b => mul_comm' a b }
    refine Set.Finite.of_finite_image ?_ orbitType_mk_injective_of_comm.injOn
    refine h.subset ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, mem_univ x, rfl⟩
  have hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite :=
    finite_range_stabilizer_of_mulEquiv e.toMulEquiv he hfinT
  let φ := Homeomorph.setCongr hfix
  rcases Cech.torus_fixed_isModCohomologySphere Cech.finitistic_of_compactSpace hfin hS with
    ⟨h, -⟩ | ⟨r, -, h, -⟩
  · exact Or.inl φ.symm.toEquiv.isEmpty
  · exact Or.inr ⟨r, h.of_homeomorph φ⟩

/-- **Fixed sets which are cohomology spheres are connected or finite.** Let a compact Lie group `G`
act locally smoothly on the compact, Hausdorff, second countable space `X`, and let `T` be a closed
subgroup for which `X^T` is empty or a mod `2` Čech cohomology sphere. If `X^T` is a mod `2`
cohomology `0`-sphere, then its components, being closed manifolds without cohomology in positive
degrees, are points. -/
theorem preconnectedSpace_or_finite_fixedPoints_of_isModCohomologySphere
    [SecondCountableTopology X] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) {T : Subgroup G} (hTc : IsClosed (T : Set G))
    (hT : IsEmpty (fixedPoints T X) ∨ ∃ r, Cech.IsModCohomologySphere 2 (fixedPoints T X) r) :
    PreconnectedSpace (fixedPoints T X) ∨ Finite (fixedPoints T X) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hF : IsClosed (fixedPoints T X) :=
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul (M := T) (X := X)
  have : CompactSpace (fixedPoints T X) := isCompact_iff_compactSpace.1 hF.isCompact
  rcases hT with h | ⟨r, hr⟩
  · exact Or.inr inferInstance
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  swap
  · left
    by_contra hcon
    have h2 := Cech.two_le_rankENat_cohomology_zero_of_not_preconnected 2 hcon
    rw [hr 0] at h2
    simp [hr0.ne] at h2
  right
  have hcells : ∀ z : fixedPoints T X, ∃ k V, Cech.IsOpenCell k V ∧ z ∈ V := fun z => by
    obtain ⟨k, hk⟩ :=
      (hX.subgroup hG T hTc).hasLinearFixedCells.exists_isLocallyEuclideanAt z
    obtain ⟨φ, hφ, hz⟩ := hk
    exact ⟨k, range φ, ⟨hφ.isOpen_range, ⟨hφ.isEmbedding.toHomeomorph.symm⟩⟩, hz⟩
  have hdisc : DiscreteTopology (fixedPoints T X) := by
    refine discreteTopology_iff_isOpen_singleton.2 fun z => ?_
    obtain ⟨k, V, hV, hzV⟩ := hcells z
    obtain ⟨hCo, hC⟩ := Cech.isLocallyEuclidean_connectedComponent hcells hV hzV
    set C := connectedComponent z
    have hCcl : IsClosed C := isClosed_connectedComponent
    have : CompactSpace C := isCompact_iff_compactSpace.1 hCcl.isCompact
    have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1
      isPreconnected_connectedComponent
    have : Nonempty C := ⟨⟨z, mem_connectedComponent⟩⟩
    obtain ⟨e⟩ := (Cech.isOrientable_zmod_two hC).nonempty_linearEquiv_of_compactSpace hC
    have h1 : rankENat (ZMod 2)
        (Cech.cohomology PUnit.{1} C ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) k) = 1 := by
      rw [rankENat_congr (e.trans ULift.moduleEquiv.symm)]
      simp [rankENat]
    have hsum := Cech.rankENat_cohomology_eq_sum (K := ZMod 2) (Finset.univ : Finset Bool)
      (Y := fixedPoints T X) (Smith.fieldCoeff.{0, u} (ZMod 2)) (fun b => bif b then C else Cᶜ)
      (A := ∅) isClosed_empty (by
        rintro (_ | _) -
        · exact hCo.isClosed_compl
        · exact hCcl) (by
        rintro (_ | _) - (_ | _) - h
        · exact absurd rfl h
        · exact disjoint_compl_left
        · exact disjoint_compl_right
        · exact absurd rfl h) (by ext w; simp [em']) k
    simp only [preimage_empty, Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at hsum
    rw [hr k, h1] at hsum
    have hk0 : k = 0 := by
      by_contra hk0
      simp only [hk0, ite_false, add_zero, Nat.cast_zero] at hsum
      exact one_ne_zero (le_antisymm (hsum ▸ le_self_add) zero_le_one)
    subst hk0
    have h2 : IsOpen ({⟨z, mem_connectedComponent⟩} : Set C) :=
      (Cech.isLocallyEuclidean_iff.1 hC _).isOpen_singleton
    have h3 := hCo.isOpenMap_subtype_val _ h2
    rwa [image_singleton] at h3
  exact finite_of_compact_of_discrete

/-- **The fixed set of a torus on a cohomology sphere is connected or finite.** Let a compact Lie
group `G` act locally smoothly on the compact, Hausdorff, second countable space `X`, a mod `2` Čech
cohomology sphere. Then the fixed set of a torus of `G` is connected or finite. -/
theorem preconnectedSpace_or_finite_fixedPoints [SecondCountableTopology X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) {n : ℕ}
    (hS : Cech.IsModCohomologySphere 2 X n) {T : Subgroup G} (hT : TauCeti.Lie.IsTorus T) :
    PreconnectedSpace (fixedPoints T X) ∨ Finite (fixedPoints T X) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  exact preconnectedSpace_or_finite_fixedPoints_of_isModCohomologySphere hG hX
    hT.isCompact.isClosed (isEmpty_or_isModCohomologySphere_fixedPoints hG hX hS hT)

end Fixed

section Main

universe u

variable {G : Type*} {X : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]

/-- **Connected fixed sets of tori on the orbits, cohomology spheres** (Bredon, *Introduction to
Compact Transformation Groups*, Exercise IV.13, p. 223). Let a compact Lie group `G` act locally
smoothly on the compact, Hausdorff, second countable space `X`, an integral Čech cohomology sphere,
with `X/G` connected, let `H` be a principal isotropy group and `T` a maximal torus of `H`. If
`(G/H)^T` is connected, then `Q^T` is connected for every orbit `Q`. -/
theorem isConnected_orbit_inter_fixedPoints_of_isIntCohomologySphere [CompactSpace X]
    [SecondCountableTopology X] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [PreconnectedSpace (orbitRel.Quotient G X)] {n : ℕ}
    (hS : Cech.IsIntCohomologySphere X n) {H T : Subgroup G} (hH : IsPrincipalIsotropy G X H)
    (hT : IsMaximalTorusOf H T) (hconn : IsConnected (fixedPoints T (G ⧸ H))) (x : X) :
    IsConnected (orbit G x ∩ fixedPoints T X) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases preconnectedSpace_or_finite_fixedPoints hG hX (hS.isModCohomologySphere 2) hT.isTorus
    with h | h
  · exact isConnected_orbit_inter_fixedPoints hG hX hH hT (fun y hy =>
      mem_principalFixedComponents_of_isPreconnected hH hT.le
        (isPreconnected_iff_preconnectedSpace.2 h) hy) hconn x
  · -- a finite fixed set: the action is transitive
    have h1 : Finite (principalFixedComponents G H T X) :=
      Finite.of_injective (fun y => (⟨y, fun t =>
        (mem_principalFixedComponents.1 y.2).1 t t.2⟩ : fixedPoints T X)) fun a b hab =>
          Subtype.ext (congrArg (fun y : fixedPoints T X => (y : X)) hab)
    have h2 : Finite (orbitRel.Quotient G X) :=
      Finite.of_surjective _ (fixedOrbitMap_surjective hG hX hH hT)
    have h3 : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient
    have h4 : Subsingleton (orbitRel.Quotient G X) := PreconnectedSpace.trivial_of_discrete
    have h5 : ∀ y : X, orbit G y = univ := fun y => eq_univ_of_forall fun w =>
      Quotient.exact (Subsingleton.elim (Quotient.mk (orbitRel G X) w) (Quotient.mk _ y))
    obtain ⟨z, hz⟩ := hH.1
    rw [h5 x, univ_inter]
    exact isConnected_fixedPoints_of_orbit_eq_univ hz (h5 z) hconn

/-- **Connected fixed sets of tori on the orbits, acyclic manifolds** (Bredon, *Introduction to
Compact Transformation Groups*, Exercise IV.13, p. 223). Let a compact Lie group `G` act locally
smoothly on the acyclic `n`-manifold `X` with `X/G` connected, let `H` be a principal isotropy group
and `T` a maximal torus of `H`. If `(G/H)^T` is connected, then `Q^T` is connected for every orbit
`Q`. -/
theorem isConnected_orbit_inter_fixedPoints_of_isAcyclic [ParacompactSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (hA : Cech.IsAcyclic X) {H T : Subgroup G} (hH : IsPrincipalIsotropy G X H)
    (hT : IsMaximalTorusOf H T) (hconn : IsConnected (fixedPoints T (G ⧸ H))) (x : X) :
    IsConnected (orbit G x ∩ fixedPoints T X) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hTc := hT.isClosed hG
  have hTL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hTc
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isTorus.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isTorus.isConnected
  have : IsMulCommutative T := hT.isTorus.isMulCommutative
  let _ : CommGroup T := { (inferInstance : Group T) with mul_comm := fun a b => mul_comm' a b }
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : Cech.IsAcyclic (fixedPoints T X) :=
    isAcyclic_fixedPoints_of_connectedSpace hTL (hX.subgroup hG T hTc) (n := n) hA
  have h1 := Cech.IsModCohomologyDisk.connectedSpace 2
    (h.forall_isModCohomologyDisk 2 Nat.prime_two)
  exact isConnected_orbit_inter_fixedPoints hG hX hH hT (fun y hy =>
    mem_principalFixedComponents_of_isPreconnected hH hT.le
      (isPreconnected_iff_preconnectedSpace.2 h1.toPreconnectedSpace) hy) hconn x

end Main

section Round

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {n : ℕ}

/-- **Exercise IV.13 on `ℝⁿ`** (Bredon, *Introduction to Compact Transformation Groups*, p. 223).
Let a compact Lie group `G` act locally smoothly on `ℝⁿ`, let `H` be a principal isotropy group and
`T` a maximal torus of `H`. If `(G/H)^T` is connected, then `Q^T` is connected for every orbit
`Q`. -/
theorem isConnected_orbit_inter_fixedPoints_euclideanSpace
    [MulAction G (EuclideanSpace ℝ (Fin n))] [ContinuousSMul G (EuclideanSpace ℝ (Fin n))]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G (EuclideanSpace ℝ (Fin n))) {H T : Subgroup G}
    (hH : IsPrincipalIsotropy G (EuclideanSpace ℝ (Fin n)) H) (hT : IsMaximalTorusOf H T)
    (hconn : IsConnected (fixedPoints T (G ⧸ H))) (x : EuclideanSpace ℝ (Fin n)) :
    IsConnected (orbit G x ∩ fixedPoints T (EuclideanSpace ℝ (Fin n))) := by
  have : PreconnectedSpace (orbitRel.Quotient G (EuclideanSpace ℝ (Fin n))) :=
    Quotient.mk_surjective.denseRange.preconnectedSpace continuous_quotient_mk'
  exact isConnected_orbit_inter_fixedPoints_of_isAcyclic hG hX (n := n)
    Cech.isAcyclic_of_contractibleSpace hH hT hconn x

/-- **Exercise IV.13 on `Sⁿ`** (Bredon, *Introduction to Compact Transformation Groups*, p. 223).
Let a compact Lie group `G` act locally smoothly on `Sⁿ`, let `H` be a principal isotropy group and
`T` a maximal torus of `H`. If `(G/H)^T` is connected, then `Q^T` is connected for every orbit
`Q`. -/
theorem isConnected_orbit_inter_fixedPoints_sphere
    [MulAction G (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    [ContinuousSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    {H T : Subgroup G}
    (hH : IsPrincipalIsotropy G (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) H)
    (hT : IsMaximalTorusOf H T) (hconn : IsConnected (fixedPoints T (G ⧸ H)))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    IsConnected (orbit G x ∩
      fixedPoints T (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `S⁰` consists of two points
    have h2 : ∀ a b c : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1,
        a = b ∨ a = c ∨ b = c := by
      have h3 : ∀ a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1,
          b = a ∨ (b : EuclideanSpace ℝ (Fin (0 + 1))) = -a := fun a b =>
        (eq_or_eq_neg_of_norm_eq_one (norm_eq_of_mem_sphere a)
          (norm_eq_of_mem_sphere b)).imp Subtype.ext id
      intro a b c
      rcases h3 a b with h | h
      · exact Or.inl h.symm
      rcases h3 a c with h' | h'
      · exact Or.inr (Or.inl h'.symm)
      · exact Or.inr (Or.inr (Subtype.ext (h.trans h'.symm)))
    by_cases hx : ∀ g : G, g • x = x
    · have h3 : orbit G x ∩ fixedPoints T _ = {x} := by
        refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨mem_orbit_self x, fun t => hx t⟩)
        rintro _ ⟨⟨g, rfl⟩, -⟩
        exact hx g
      rw [h3]
      exact isConnected_singleton
    · push Not at hx
      obtain ⟨g, hg⟩ := hx
      have h3 : orbit G x = univ := eq_univ_of_forall fun y => by
        rcases h2 (g • x) x y with h | h | h
        · exact absurd h hg
        · exact ⟨g, h⟩
        · exact h ▸ mem_orbit_self x
      obtain ⟨z, hz⟩ := hH.1
      have h4 : orbit G z = univ := by
        rw [orbit_eq_iff.2 (h3 ▸ mem_univ z : z ∈ orbit G x), h3]
      rw [h3, univ_inter]
      exact isConnected_fixedPoints_of_orbit_eq_univ hz h4 hconn
  · have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      Subtype.connectedSpace (isConnected_sphere (by
        rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis,
          Fintype.card_fin]
        exact_mod_cast Nat.lt_add_of_pos_left hn) 0 zero_le_one)
    have : PreconnectedSpace
        (orbitRel.Quotient G (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
      Quotient.mk_surjective.denseRange.preconnectedSpace continuous_quotient_mk'
    exact isConnected_orbit_inter_fixedPoints_of_isIntCohomologySphere hG hX
      (Cech.isIntCohomologySphere_sphere hn.ne' (by simp)) hH hT hconn x

end Round

end TopComb
