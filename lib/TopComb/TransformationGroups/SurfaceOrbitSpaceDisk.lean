module

public import TopComb.Cech.AbelianTorsorsCohomology
public import TopComb.TransformationGroups.CodimensionOne
public import TopComb.TransformationGroups.OrientableOrbitsPrincipal
public import TopComb.TransformationGroups.SurfaceOrbitSpaceThree
public import TopComb.TransformationGroups.SurfaceOrbitSpaceTorsor

@[expose] public section

/-!
# Actions with orbits of codimension two on compact manifolds without first homology

Theorem IV.8.6 (p. 211) of G. E. Bredon, *Introduction to Compact Transformation Groups*: an action
of a compact connected Lie group on a compact connected manifold `M` with `H₁(M; ℤ) = 0`, with
orbits of codimension two and with a singular orbit has no exceptional orbits, and `M/G` is a disk
with the singular orbits as boundary.

* `TopComb.Surface.mem_manifoldBoundary_iff_norm_eq_one`: the boundary of a closed disk.
* `TopComb.exists_prime_not_trivialTorsorsOn`: an exceptional orbit in the interior of `M/G` gives a
  nontrivial principal `ℤ_p`-bundle over `M`, for a prime divisor `p` of the order of the rotations
  of the slice.
* `TopComb.exists_homeomorph_disk_of_trivialTorsorsOn`: the theorem, for manifolds `M` whose
  principal `ℤ_p`-bundles are trivial.
-/

noncomputable section

open Set Filter Topology MulAction Function Module
open scoped ContDiff

namespace TopComb

open Surface

universe u

/-- The boundary points of a surface homeomorphic to the closed disk are those on the circle. -/
theorem Surface.mem_manifoldBoundary_iff_norm_eq_one {X : Type*} [TopologicalSpace X]
    (h : IsManifoldWithBoundaryOfDim X 1) (e : X ≃ₜ Disk) (x : X) :
    x ∈ manifoldBoundary X 1 ↔ ‖(e x : ℂ)‖ = 1 := by
  have hle : ‖(e x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (e x).2
  constructor
  · intro hx
    refine hle.eq_of_not_lt fun hlt => ?_
    let B : Set Disk := {z | ‖(z : ℂ)‖ < 1}
    have hB : IsOpen B := isOpen_lt (by fun_prop) continuous_const
    let j : Metric.ball (0 : ℂ) 1 → Disk := fun z => ⟨z, Metric.ball_subset_closedBall z.2⟩
    have hj : IsOpenEmbedding j := by
      refine ⟨.of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal, ?_⟩
      convert hB
      ext z
      exact ⟨fun ⟨y, hy⟩ => hy ▸ mem_ball_zero_iff.1 y.2,
        fun hz => ⟨⟨z, mem_ball_zero_iff.2 hz⟩, rfl⟩⟩
    have h1 : IsLocallyEuclideanAt (⟨e x, mem_ball_zero_iff.2 hlt⟩ : Metric.ball (0 : ℂ) 1) 2 := by
      refine .of_map Metric.isOpen_ball.isOpenEmbedding_subtypeVal ?_
      simpa using isLocallyEuclideanAt_finiteDimensional (e x : ℂ)
    have h2 := (h1.map hj).map e.symm.isOpenEmbedding
    rw [show e.symm (j _) = x from e.symm_apply_apply x] at h2
    exact h2.notMem_manifoldBoundary hx
  · intro hx
    by_contra hb
    obtain ⟨φ, h1, h2, -, -⟩ := exists_planeChart h hb isOpen_univ (mem_univ _)
    let f : ℂ → ℂ := fun y => e (φ y)
    have hf : Continuous f := continuous_subtype_val.comp (e.continuous.comp h1.continuous)
    have hfi : Injective f := Subtype.val_injective.comp (e.injective.comp h1.injective)
    have h3 := (hf.isOpenEmbedding_of_injective (E := ℂ) (F := ℂ) hfi rfl).isOpen_range
    have h4 : range f ∈ 𝓝 (e x : ℂ) := h3.mem_nhds ⟨0, by simp only [f, h2]⟩
    have h5 : Tendsto (fun s : ℝ => (s : ℂ) * (e x : ℂ)) (𝓝 1) (𝓝 (e x : ℂ)) := by
      have : Continuous fun s : ℝ => (s : ℂ) * (e x : ℂ) := by fun_prop
      simpa using this.tendsto 1
    obtain ⟨s, hs, hs1⟩ := (((h5.eventually h4).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
    obtain ⟨y, hy⟩ := hs
    have h6 : ‖f y‖ ≤ 1 := mem_closedBall_zero_iff.1 (e (φ y)).2
    rw [show f y = _ from hy, norm_mul, hx, mul_one, Complex.norm_real, Real.norm_eq_abs] at h6
    exact absurd ((le_abs_self s).trans h6) (not_le.2 hs1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {M : Type u} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]

include I

/-- **Exceptional orbits in the interior and principal bundles.** Let a compact connected Lie group
act locally smoothly on a manifold `M` with orbits of codimension two, and let `x` be a point on an
exceptional orbit in the interior of `M/G`, which is a singularity of index one of a function to the
circle (e.g., if `M/G` has nonempty boundary). Then for some prime number `p` there is a nontrivial
principal `ℤ_p`-bundle over `M`. -/
theorem exists_prime_not_trivialTorsorsOn [ConnectedSpace G] [ConnectedSpace M]
    (hM : IsLocallySmooth G M) {n : ℕ} (hMn : Cech.IsLocallyEuclidean n M) {K : Subgroup G}
    (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d) (hn : n = d + 2)
    {x : M} (hx : IsExceptionalOrbit G x)
    (hxb : Quotient.mk (orbitRel G M) x ∉ manifoldBoundary (orbitRel.Quotient G M) 1)
    (hw : ∃ w : orbitRel.Quotient G M → Circle, IsWindingAt w (Quotient.mk _ x)) :
    ∃ p : ℕ, p.Prime ∧ ¬Cech.TrivialTorsorsOn (ZMod p) (univ : Set M) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have : ConnectedSpace (orbitRel.Quotient G M) :=
    Quotient.mk_surjective.connectedSpace continuous_quotient_mk'
  have : Nonempty M := ⟨x⟩
  have := hM.metrizableSpace hG
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := M)
  have hD := dense_isLocallyEuclideanAt_orbitSpace hG hM (Cech.isLocallyEuclidean_iff.1 hMn) hK hd
  rw [show n - d = 2 by omega] at hD
  have hX := isManifoldWithBoundaryOfDim_orbitSpace_codimTwo hG hM hD
  have hns : ¬IsSingularOrbit G x := by
    rcases hK.trichotomy hG x with h | h | h
    exacts [h.2.2, h.2.2, absurd hx h.2.1]
  obtain ⟨k, r, η, h⟩ := exists_isRotationChart I hM hD hns hxb
  have hk1 : k ≠ 1 := by
    rintro rfl
    obtain ⟨K', hK', -, hKd, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hM
    refine hx.1 (h.isPrincipalOrbit (fun g => ?_)
      (hKd.mono fun y hy => (isPrincipalOrbit_iff_mem_pointsOfType hK').2 hy))
    obtain ⟨j, hj⟩ := h.exists_zpow g
    refine Circle.ext ?_
    rw [hj, Nat.cast_one, div_one, Circle.coe_one, Complex.exp_int_mul_two_pi_mul_I]
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
  refine ⟨p, hp, fun hT => ?_⟩
  have : LocallyConnectedSpace M := by
    have := hMn.locallyPathConnectedSpace
    infer_instance
  obtain ⟨w, hw⟩ := hw
  obtain ⟨t, ht, ⟨δ, hδ, h1⟩, h2⟩ := h.exists_isTorsorData hw (A := ZMod p) (a₀ := 1) (by
    rw [nsmul_one]
    exact (ZMod.natCast_eq_zero_iff _ _).2 hpk)
  obtain ⟨m, hm⟩ := hT t ht
  -- the section takes the same value at `η 1` and at its image under the rotation
  set c : ℂ := 2 * Real.pi * Complex.I / k with hc
  have h3 := h1 (fun _ => 1) continuous_const (fun s => m ((1 : G) • η (Complex.exp (s * c))))
    fun s _ => ((continuous_const.smul (h.continuous.comp (by fun_prop)) :
      Continuous fun s : ℝ => (1 : G) • η (Complex.exp (s * c))).continuousAt.eventually
        (hm _ (mem_univ _)))
  obtain ⟨h₀, hh₀⟩ := h.exists_eq
  have : LocallyPathConnectedSpace G := locallyPathConnectedSpace_of_isFiniteDimRealLieGroup hG
  have : PathConnectedSpace G := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let g := PathConnectedSpace.somePath (1 : G) h₀
  have hgc : Continuous fun s : ℝ => g.extend s • η 1 :=
    g.continuous_extend.smul continuous_const
  have h4 := h2 (fun s => g.extend s • η 1) hgc (fun s => (Quotient.sound ⟨g.extend s, rfl⟩ :
      Quotient.mk (orbitRel G M) (g.extend s • η 1) = Quotient.mk _ (η 1)).trans
        (Quotient.sound ⟨g.extend 0, rfl⟩ : Quotient.mk (orbitRel G M) (g.extend 0 • η 1) = _).symm)
    (fun h0 => one_ne_zero ((h.mk_eq_iff 1).1
      ((Quotient.sound ⟨g.extend 0, rfl⟩ :
        Quotient.mk (orbitRel G M) (g.extend 0 • η 1) = _).symm.trans h0)))
    (fun s => m (g.extend s • η 1)) fun s _ =>
      hgc.continuousAt.eventually (hm _ (mem_univ _))
  simp only [Path.extend_one, Path.extend_zero, one_smul] at h4
  simp only [one_smul, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero] at h3
  rw [← hh₀, ← mul_one (r h₀ : ℂ), h.smul, h4, eq_comm, sub_eq_self, zsmul_one] at h3
  have : Fact p.Prime := ⟨hp⟩
  rcases Int.natAbs_eq_iff.1 hδ with h5 | h5 <;> simp [h5] at h3

/-- **The orbit space of an action with orbits of codimension two is a disk** (Bredon,
*Introduction to Compact Transformation Groups*, Theorem IV.8.6, p. 211). Let a compact connected
Lie group act locally smoothly on a compact connected `n`-manifold `M` with principal orbits of
dimension `n - 2`, let all principal bundles over `M` with the groups `ℤ_p`, `p` prime, be trivial,
and let a singular orbit exist. Then there are no exceptional orbits, and `M/G` is a closed disk
whose boundary circle is the set of the singular orbits. -/
theorem exists_homeomorph_disk_of_trivialTorsorsOn [ConnectedSpace G] [CompactSpace M]
    [ConnectedSpace M] (hM : IsLocallySmooth G M) {n : ℕ} (hMn : Cech.IsLocallyEuclidean n M)
    {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d)
    (hn : n = d + 2) (hT : ∀ p : ℕ, p.Prime → Cech.TrivialTorsorsOn (ZMod p) (univ : Set M))
    (hs : ∃ x : M, IsSingularOrbit G x) :
    (∀ x : M, ¬IsExceptionalOrbit G x) ∧ ∃ e : orbitRel.Quotient G M ≃ₜ Disk,
      e '' (Quotient.mk (orbitRel G M) '' {x | IsSingularOrbit G x}) =
        {z : Disk | ‖(z : ℂ)‖ = 1} := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have : ConnectedSpace (orbitRel.Quotient G M) :=
    Quotient.mk_surjective.connectedSpace continuous_quotient_mk'
  have := hM.metrizableSpace hG
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := M)
  have hD := dense_isLocallyEuclideanAt_orbitSpace hG hM (Cech.isLocallyEuclidean_iff.1 hMn) hK hd
  rw [show n - d = 2 by omega] at hD
  have hX := isManifoldWithBoundaryOfDim_orbitSpace_codimTwo hG hM hD
  have horb : ∀ x : M, IsPreconnected (orbit G x) := fun x =>
    isPreconnected_range (continuous_id.smul continuous_const)
  have hT2 : Cech.TrivialDoubleCoversOn (univ : Set M) := hT 2 Nat.prime_two
  have hSE : {x : M | IsSpecialExceptionalOrbit G x} = ∅ :=
    eq_empty_of_forall_notMem
      (not_isSpecialExceptionalOrbit_of_trivialDoubleCovers I hM hMn horb hT2)
  have hB := manifoldBoundary_eq_codimTwo hG hM hD
  rw [hSE, image_empty, closure_empty, union_empty] at hB
  obtain ⟨x₀, hx₀⟩ := hs
  have hbne : (manifoldBoundary (orbitRel.Quotient G M) 1).Nonempty :=
    hB ▸ ⟨_, x₀, hx₀, rfl⟩
  refine ⟨fun x hx => ?_, ?_⟩
  · have hxb : Quotient.mk (orbitRel G M) x ∉ manifoldBoundary (orbitRel.Quotient G M) 1 := by
      intro h
      have h1 := mk_mem_closure_of_isExceptionalOrbit hG hM hD hx h
      rw [hSE, image_empty, closure_empty] at h1
      exact h1
    obtain ⟨p, hp, h⟩ := exists_prime_not_trivialTorsorsOn I hM hMn hK hd hn hx hxb
      (exists_isWindingAt hX hbne hxb)
    exact h (hT p hp)
  · have h1 := trivialDoubleCoversOn_compl_lowDimComponents I hM hMn hK hd horb hT2
    have h2 : lowDimComponents G M (d + 3) n = ∅ := by
      refine eq_empty_of_forall_notMem fun q hq => ?_
      induction q using Quotient.inductionOn with | h z => ?_
      obtain ⟨c, b, -, hb, -, -⟩ := exists_stratumDim_eq_add I hM hMn z
      rw [mk_mem_lowDimComponents_iff, hb] at hq
      have h3 : b + (d + 3) ≤ n := by exact_mod_cast hq
      omega
    have h3 : Cech.TrivialDoubleCoversOn (univ : Set (orbitRel.Quotient G M)) :=
      Cech.TrivialTorsorsOn.homeomorph (A := ZMod 2) h1 ((Homeomorph.setCongr
        (by rw [h2, compl_empty])).trans (Homeomorph.Set.univ _))
    rcases disk_or_sphere_of_trivialDoubleCovers hX h3 with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · refine ⟨e, ?_⟩
      rw [← hB]
      ext z
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact (mem_manifoldBoundary_iff_norm_eq_one hX e q).1 hq
      · intro hz
        exact ⟨e.symm z, (mem_manifoldBoundary_iff_norm_eq_one hX e _).2
          (by rwa [e.apply_symm_apply]), e.apply_symm_apply z⟩
    · rw [manifoldBoundary_eq_empty_of_sphere e] at hbne
      exact absurd hbne not_nonempty_empty

end TopComb
