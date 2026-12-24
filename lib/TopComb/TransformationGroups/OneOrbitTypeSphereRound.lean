module

public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TopComb.Cech.UnitSpheres
public import TopComb.EquivariantHomotopy.TorusRep.RationalSpheres
public import TopComb.TransformationGroups.FiniteOrbitSlice
public import TopComb.TransformationGroups.FixedTorusLocal
public import TopComb.TransformationGroups.FreeActionsSpheresLie
public import TopComb.TransformationGroups.LinearOrbitSpace
public import TopComb.TransformationGroups.OneOrbitTypeSphereGroups

/-!
# Actions with one orbit type on the unit sphere `Sⁿ`

* `TopComb.isTransitive_or_free_sphere`: a compact Lie group acting effectively and locally smoothly
  on `Sⁿ`, `n ≥ 0`, with precisely one orbit type is transitive or acts freely.
  This is Bredon, *Introduction to Compact Transformation Groups*, Theorem IV.6.2 (p. 198).
* `TopComb.finite_or_nonempty_continuousMulEquiv_of_free_sphere`: a compact Lie group acting freely
  on `Sⁿ` is finite or isomorphic to `S¹`, to `S³` or to the normalizer of `S¹` in `S³`
  (Theorem III.8.5).

For `n ≥ 2` the sphere is simply connected and this is the case of a simply connected manifold
(`TopComb.isTransitive_or_free_of_isOrbitOfType`). For `n = 1` an orbit is open, so that `G` is
transitive, or all orbits are finite, and then `G` is finite and acts freely
(`TopComb.isTransitive_or_free_of_one`).
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace MulAction TopComb.Cech TopComb.RankOne Metric Module

open scoped Pointwise Quaternion Manifold ContDiff

namespace TopComb

universe u

section OneManifold

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {M : Type u} [TopologicalSpace M] [T2Space M] [MulAction G M]
  [ContinuousSMul G M] {H : Subgroup G}

/-- **Finite orbits of one type.** Let a compact group `G` act on a connected Hausdorff space `M`
such that all orbits are finite and of the same type. Then all isotropy groups are equal, so an
effective action is free. -/
theorem eq_one_of_smul_eq_of_finite_orbit [IsTopologicalGroup G] [PreconnectedSpace M]
    [FaithfulSMul G M] (hfin : ∀ x : M, (orbit G x).Finite)
    (hH : ∀ x : M, IsOrbitOfType (orbit G x) H) (g : G) (x : M) (hg : g • x = x) : g = 1 := by
  have hloc : IsLocallyConstant fun x : M => stabilizer G x := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
    obtain ⟨S, hSo, hS⟩ := exists_isSlice_of_finite_orbit (hfin x)
    exact ⟨S, hSo, hS.mem, fun s hs => hS.stabilizer_eq_of_mem_pointsOfType hs
      ((orbitTypeOf_eq_mk_iff_isOrbitOfType.2 (hH s)).trans
        (orbitTypeOf_eq_mk_iff_isOrbitOfType.2 (hH x)).symm)⟩
  refine FaithfulSMul.eq_of_smul_eq_smul (α := M) fun y => ?_
  rw [one_smul]
  have h : g ∈ stabilizer G x := hg
  rwa [hloc.apply_eq_of_preconnectedSpace x y] at h

/-- **Actions with one orbit type on `1`-manifolds.** Let a compact Lie group act effectively and
locally smoothly on a connected `1`-manifold with precisely one orbit type. Then it is transitive or
acts freely. -/
theorem isTransitive_or_free_of_one [ConnectedSpace M] [MetrizableSpace M] [FaithfulSMul G M]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G M)
    (hn : ∀ x : M, IsLocallyEuclideanAt x 1) (hH : ∀ x : M, IsOrbitOfType (orbit G x) H) :
    (∀ x : M, orbit G x = univ) ∨ ∀ (g : G) (x : M), g • x = x → g = 1 := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  by_cases hfin : ∀ x : M, (orbit G x).Finite
  · exact Or.inr (eq_one_of_smul_eq_of_finite_orbit hfin hH)
  refine Or.inl ?_
  push Not at hfin
  obtain ⟨x, hx⟩ := hfin
  -- the slice at `x` is a point
  obtain ⟨S, hS, m, ρ, e, -, -⟩ := hX x
  have hdim := coveringDim_quotient_add_le_of_isSlice hG hS e (hn x)
  have hKc : IsClosed (stabilizer G x : Set G) := isClosed_stabilizer_of_continuousSMul x
  obtain ⟨d, hd, hdq⟩ := exists_coveringDim_quotient_eq hG hKc
  have hd0 : d ≠ 0 := by
    rintro rfl
    have : DiscreteTopology (G ⧸ stabilizer G x) :=
      discreteTopology_iff_isOpen_singleton.2 fun q => (hdq q).isOpen_singleton
    have : Finite (G ⧸ stabilizer G x) := finite_of_compact_of_discrete
    exact hx (Set.finite_coe_iff.1 (Finite.of_equiv _ (orbitEquivQuotientStabilizer G x).symm))
  rw [hd] at hdim
  have hdim : d + m ≤ 1 := by exact_mod_cast hdim
  obtain rfl : m = 0 := by omega
  have hSx : S = {x} := by
    refine Subset.antisymm (fun s hs => ?_) (singleton_subset_iff.2 hS.mem)
    exact congrArg Subtype.val (e.injective (Subsingleton.elim (e ⟨s, hs⟩) (e ⟨x, hS.mem⟩)))
  have ho : IsOpen (orbit G x) := by
    have h := hS.isOpen_smul isOpen_univ
    rw [hSx, smul_singleton, image_univ] at h
    exact h
  have hu : orbit G x = univ := IsClopen.eq_univ
    ⟨(isCompact_range (continuous_id.smul (continuous_const (y := x)) :
      Continuous fun g : G => g • x)).isClosed, ho⟩ (nonempty_orbit x)
  intro y
  rw [orbit_eq_iff.2 (hu ▸ mem_univ y : y ∈ orbit G x), hu]

end OneManifold

section Sphere

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MulAction G (sphere (0 : E) 1)] [ContinuousSMul G (sphere (0 : E) 1)]
  [FaithfulSMul G (sphere (0 : E) 1)] {H : Subgroup G}

omit [TopologicalSpace G] [CompactSpace G] [FiniteDimensional ℝ E]
  [ContinuousSMul G (sphere (0 : E) 1)] in
/-- An effective action on the sphere `S⁰`, a set of two points, is transitive or free. -/
theorem isTransitive_or_free_sphere_zero (hE : finrank ℝ E = 1) :
    (∀ x : sphere (0 : E) 1, orbit G x = univ) ∨
      ∀ (g : G) (x : sphere (0 : E) 1), g • x = x → g = 1 := by
  -- a point different from `x` is `-x`
  have hneg : ∀ x y : sphere (0 : E) 1, y ≠ x → (y : E) = -x := by
    intro x y hne
    have hx0 : (x : E) ≠ 0 := fun h => by
      have := norm_eq_of_mem_sphere x
      rw [h, norm_zero] at this
      exact zero_ne_one this
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (x : E) hx0).1 hE y
    have h1 : |c| = 1 := by
      have := norm_eq_of_mem_sphere y
      rwa [← hc, norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_eq_abs] at this
    rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl
    · exact absurd (Subtype.ext (by rw [← hc, one_smul])) hne
    · rw [← hc, neg_one_smul]
  by_cases h : ∀ (g : G) (x : sphere (0 : E) 1), g • x = x
  · exact Or.inr fun g _ _ => FaithfulSMul.eq_of_smul_eq_smul (α := sphere (0 : E) 1) fun y => by
      rw [h, one_smul]
  · push Not at h
    obtain ⟨g, x, hg⟩ := h
    have hu : orbit G x = univ := by
      refine eq_univ_of_forall fun y => ?_
      by_cases hy : y = x
      · exact hy ▸ mem_orbit_self _
      · exact ⟨g, Subtype.ext ((hneg x _ hg).trans (hneg x y hy).symm)⟩
    refine Or.inl fun y => ?_
    rw [orbit_eq_iff.2 (hu ▸ mem_univ y : y ∈ orbit G x), hu]

omit [FaithfulSMul G (sphere (0 : E) 1)] in
/-- **Compact Lie groups acting freely on `Sⁿ`** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem III.8.5 (p. 153)). A compact Lie group with a free action on the unit sphere `Sⁿ`
of a Euclidean space, `n ≥ 0`, is finite or isomorphic to `S¹`, to the normalizer of `S¹` in `S³` or
to `S³`. -/
theorem finite_or_nonempty_continuousMulEquiv_of_free_sphere
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {n : ℕ} (hE : finrank ℝ E = n + 1)
    (hfree : ∀ (g : G) (x : sphere (0 : E) 1), g • x = x → g = 1) :
    Finite G ∨ Nonempty (G ≃ₜ* circleSubgroup) ∨ Nonempty (G ≃ₜ* normalizerCircle) ∨
      Nonempty (G ≃ₜ* unitary ℍ[ℝ]) := by
  obtain ⟨_, d, _, hL⟩ := hG
  have : LieGroup (𝓡 d) ∞ G := hL
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : DiscreteTopology G := discreteTopology_iff_isOpen_singleton.2 fun g =>
      IsLocallyEuclideanAt.isOpen_singleton (by
        simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin 0)) g)
    exact Or.inl finite_of_compact_of_discrete
  rcases eq_or_ne n 0 with rfl | hn
  · -- the sphere is a set of two points
    have hfin : Finite (sphere (0 : E) 1) := by
      obtain ⟨v, hv, hv'⟩ := finrank_eq_one_iff'.1 hE
      refine Set.Finite.subset (Set.toFinite {‖v‖⁻¹ • v, -(‖v‖⁻¹ • v)}) fun y hy => ?_
      obtain ⟨c, rfl⟩ := hv' y
      have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs] at hy
      have hc : |c| = ‖v‖⁻¹ := eq_inv_of_mul_eq_one_left hy
      rcases abs_choice c with h | h
      · left
        rw [← hc, h]
      · right
        rw [mem_singleton_iff, ← hc, h, neg_smul, neg_neg]
    have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
    obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
    set x : sphere (0 : E) 1 := ⟨v, by simpa using hv⟩
    refine Or.inl (Finite.of_injective (fun g : G => g • x) fun g h hgh => ?_)
    exact (inv_mul_eq_one.1 (hfree (h⁻¹ * g) x (by
      rw [mul_smul, show g • x = h • x from hgh, inv_smul_smul]))).symm
  · refine Or.inr (nonempty_continuousMulEquiv_of_free (I := 𝓡 d) (by simpa using hd)
      finitistic_of_compactSpace (n := n) (fun p hp => ?_) hfree).2
    have : Fact p.Prime := ⟨hp⟩
    exact isModCohomologySphere_sphere p hE hn

/-- **Actions on `Sⁿ` with one orbit type** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem IV.6.2 (p. 198)). Let the compact Lie group `G`, possibly disconnected, act
effectively and locally smoothly on the unit sphere `Sⁿ` of a Euclidean space, `n ≥ 0`, and assume
that there is precisely one orbit type. Then either `G` is transitive on `Sⁿ` or `G` acts freely on
`Sⁿ`. -/
theorem isTransitive_or_free_sphere (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {n : ℕ}
    (hE : finrank ℝ E = n + 1) (hX : IsLocallySmooth G (sphere (0 : E) 1))
    (hH : ∀ x : sphere (0 : E) 1, IsOrbitOfType (orbit G x) H) :
    (∀ x : sphere (0 : E) 1, orbit G x = univ) ∨
      ∀ (g : G) (x : sphere (0 : E) 1), g • x = x → g = 1 := by
  have : Fact (finrank ℝ E = n + 1) := ⟨hE⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · exact isTransitive_or_free_sphere_zero hE
    · have hr : 1 < Module.rank ℝ E := by
        rw [← finrank_eq_rank, hE]
        exact_mod_cast one_lt_two
      have : ConnectedSpace (sphere (0 : E) 1) :=
        isConnected_iff_connectedSpace.1 (isConnected_sphere hr 0 zero_le_one)
      exact isTransitive_or_free_of_one hG hX (fun x => by
        simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin 1)) x) hH
  · have hr : 2 < Module.rank ℝ E := by
      rw [← finrank_eq_rank, hE]
      exact_mod_cast (by omega : 2 < n + 1)
    have : SimplyConnectedSpace (sphere (0 : E) 1) :=
      TauCeti.simplyConnectedSpace_sphere hr 0 zero_le_one
    exact (isTransitive_or_free_of_isOrbitOfType hG hX
      (TorusRep.isRatCohomologySphere_sphere hE) hH).imp_right And.left

end Sphere

end TopComb
