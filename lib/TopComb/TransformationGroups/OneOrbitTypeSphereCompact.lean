module

public import TopComb.Cech.DoubleCoverCohomology
public import TopComb.Cech.DoubleCoverOrientation
public import TopComb.Cech.OrientationSubspace
public import TopComb.TransformationGroups.ExercisesIVTorusExtensions
public import TopComb.TransformationGroups.OddOrderFixed

/-!
# Compact fixed sets on acyclic manifolds

A compact component of the set of nonprincipal orbits of an action on an acyclic manifold contains
fixed sets which are compact and acyclic. Such a fixed set is a point. This is used in the proof of
Theorem IV.7.3 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 203.

* `TopComb.subsingleton_of_isModCohomologyDisk_of_compactSpace`: a compact mod `p` acyclic manifold
  which is orientable over `ℤ_p` is a point;
* `TopComb.isOrientable_of_isModCohomologyDisk_two`: a mod `2` acyclic manifold is orientable;
* `TopComb.IsTorusByPGroup.fixedPoints_eq_singleton`: let `Q` be an extension of a `p`-group by a
  torus which acts locally smoothly on an acyclic manifold; if the fixed set of `Q` is compact, it
  is a point. For odd `p` the fixed set is orientable by Theorem IV.2.1.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti.Lie

open scoped Pointwise

namespace TopComb

universe u

section Manifold

variable {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {n : ℕ}

/-- **Compact acyclic manifolds are points.** A compact space that is locally Euclidean of dimension
`n`, orientable over `ℤ_p` and mod `p` acyclic consists of one point, because
`Ȟⁿ(X; ℤ_p) ≅ ℤ_p`. -/
theorem subsingleton_of_isModCohomologyDisk_of_compactSpace [CompactSpace X] {p : ℕ}
    [Fact p.Prime] (hX : Cech.IsLocallyEuclidean n X) (ho : Cech.IsOrientable (ZMod p) n X)
    (h : Cech.IsModCohomologyDisk p X ∅ 0) : Subsingleton X := by
  have : ConnectedSpace X := Cech.IsModCohomologyDisk.connectedSpace p h
  obtain ⟨e⟩ := ho.nonempty_linearEquiv_of_compactSpace hX
  obtain rfl : n = 0 := by
    by_contra hn
    have h1 := h n
    rw [ite_eq_right hn, Nat.cast_zero] at h1
    have := Smith.subsingleton_of_rankENat_eq_zero h1
    exact not_subsingleton (ZMod p) e.symm.injective.subsingleton
  have : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.2 fun x =>
    (Cech.isLocallyEuclidean_iff.1 hX x).isOpen_singleton
  exact ⟨fun x y => IsPreconnected.subsingleton isPreconnected_univ (mem_univ x) (mem_univ y)⟩

/-- **Mod `2` acyclic manifolds are orientable**: they have no nontrivial double covers. -/
theorem isOrientable_of_isModCohomologyDisk_two (hX : Cech.IsLocallyEuclidean n X)
    (h : Cech.IsModCohomologyDisk 2 X ∅ 0) : Cech.IsOrientable ℤ n X := by
  have := hX.locallyCompactSpace
  have h1 := h 1
  rw [ite_eq_right one_ne_zero, Nat.cast_zero] at h1
  exact (Cech.trivialDoubleCoversOn_of_subsingleton_cohomology_one
    (Smith.subsingleton_of_rankENat_eq_zero h1)).isOrientable hX

end Manifold

section Fixed

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {M : Type u} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
  {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
include hG hM n

/-- **Fixed sets are fixed sets of finite `p`-groups.** Let `Q` be an extension of a `p`-group by a
torus acting locally smoothly on a mod `p` acyclic manifold `M`. Then `M^Q = M^P` for a finite
`p`-group `P ⊆ Q`. -/
theorem IsTorusByPGroup.exists_finite_fixedPoints_eq {p : ℕ} [hp : Fact p.Prime]
    (h : Cech.IsModCohomologyDisk p M ∅ 0) {Q T : Subgroup G} (hQ : IsTorusByPGroup p Q T) :
    ∃ P : Subgroup G, Finite P ∧ IsPGroup p P ∧ fixedPoints P M = fixedPoints Q M := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨⟨x, hx⟩⟩ := Cech.nonempty_of_isModCohomologyDisk (hQ.isModCohomologyDisk hG hM (n := n) h)
  obtain ⟨hT, hTQ, hQN, -⟩ := id hQ
  have hTc := hT.isClosed
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isConnected
  have : IsMulCommutative T := hT.isMulCommutative
  let _ : CommGroup T := { (inferInstance : Group T) with mul_comm := fun a b => mul_comm' a b }
  have hxQ := mem_fixedPoints_subgroup_iff.1 hx
  have hxT : x ∈ fixedPoints T M := mem_fixedPoints_subgroup_iff.2 (hTQ.trans hxQ)
  obtain ⟨k, hk⟩ := exists_connectedComponentIn_fixedPoints_torsionByIn_eq
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hTc) (hM.subgroup hG T hTc) hp.out hxT
  obtain ⟨P, hPQ, hTP, hPfin, hPp⟩ := IsTorusByPGroup.exists_finite_isPGroup hG hp.out hQ
  have hPN : P ≤ Subgroup.normalizer (torusTorsion T (p ^ k) : Set G) :=
    le_normalizer_torusTorsion (hPQ.trans hQN) _
  have hfin : Finite ↥(torusTorsion T (p ^ k) ⊔ P) := by
    rw [sup_comm]
    refine Set.Finite.to_subtype ?_
    rw [Subgroup.coe_mul_of_left_le_normalizer_right P _ hPN]
    exact (Set.toFinite (P : Set G)).mul (finite_torusTorsion hG hT (pow_pos hp.out.pos k))
  have hR : IsPGroup p ↥(torusTorsion T (p ^ k) ⊔ P) :=
    IsPGroup.to_sup_of_normal_left' (isPGroup_torusTorsion p k) hPp hPN
  have hle : torusTorsion T (p ^ k) ⊔ P ≤ Q := sup_le ((torusTorsion_le _).trans hTQ) hPQ
  refine ⟨_, hfin, hR, Subset.antisymm (fun y hy => ?_) (fixedPoints_subgroup_antitone hle)⟩
  -- `M^{T_k P}` is connected, so that it lies in the component of `x` in `M^{T_k}`
  obtain ⟨j, hj⟩ := hR.exists_card_eq
  have hR' : IsTorusByPGroup p (torusTorsion T (p ^ k) ⊔ P) (⊥ : Subgroup G) :=
    ⟨isTorus_bot, bot_le, fun g _ => Subgroup.mem_normalizer_iff.2 fun a => by simp, j, by
      rw [Subgroup.relIndex_bot_left]
      exact hj⟩
  have hpre := isPreconnected_of_isModCohomologyDisk hp.out
    (hR'.isModCohomologyDisk hG hM (n := n) h)
  have hsub : fixedPoints ↥(torusTorsion T (p ^ k) ⊔ P) M ⊆
      fixedPoints (torsionByIn (⊤ : Subgroup T) (p ^ k)) M := fun z hz g =>
    hz ⟨g.1, Subgroup.mem_sup_left ⟨g.1.2, congrArg Subtype.val g.2.2⟩⟩
  have hyT : y ∈ fixedPoints T M := connectedComponentIn_subset _ x (hk ▸
    hpre.subset_connectedComponentIn (fixedPoints_subgroup_antitone hle hx) hsub hy)
  rw [mem_fixedPoints_subgroup_iff, ← hTP]
  exact sup_le (mem_fixedPoints_subgroup_iff.1 hyT)
    (le_sup_right.trans (mem_fixedPoints_subgroup_iff.1 hy))

/-- **Compact fixed sets are points** (Bredon, *Introduction to Compact Transformation Groups*,
proof of Theorem IV.7.3 (p. 203)). Let a compact Lie group `G` act locally smoothly on an
`n`-manifold `M` which is mod `p` acyclic for every prime `p`, and let `Q ⊆ G` be an extension of a
`p`-group by a torus. If `M^Q` is compact, it consists of one point. -/
theorem IsTorusByPGroup.fixedPoints_eq_singleton
    (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) {p : ℕ} (hp : p.Prime)
    {Q T : Subgroup G} (hQ : IsTorusByPGroup p Q T) (hc : IsCompact (fixedPoints Q M)) {x : M}
    (hx : x ∈ fixedPoints Q M) : fixedPoints Q M = {x} := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := Fact.mk hp
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hMe : Cech.IsLocallyEuclidean n M := Cech.isLocallyEuclidean_of_chartedSpace
  have : ConnectedSpace M := by
    have := Fact.mk Nat.prime_two
    exact Cech.IsModCohomologyDisk.connectedSpace 2 (hacyc 2 Nat.prime_two)
  obtain ⟨P, hPfin, hPp, hPQ⟩ := hQ.exists_finite_fixedPoints_eq hG hM (n := n) (hacyc p hp)
  have hdisk := hQ.isModCohomologyDisk hG hM (n := n) (hacyc p hp)
  rw [← hPQ] at hdisk hc hx ⊢
  have : CompactSpace (fixedPoints P M) := isCompact_iff_compactSpace.1 hc
  have hPc : IsClosed (P : Set G) := (Set.toFinite _).isClosed
  have hPL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG P hPc
  have hPM := hM.subgroup hG P hPc
  have hpre : IsPreconnected (fixedPoints P M) := isPreconnected_of_isModCohomologyDisk hp hdisk
  suffices h : Subsingleton (fixedPoints P M) from
    Subset.antisymm (fun y hy => congrArg Subtype.val (h.elim ⟨y, hy⟩ ⟨x, hx⟩))
      (singleton_subset_iff.2 hx)
  have hcomp : connectedComponentIn (fixedPoints P M) x = fixedPoints P M :=
    (connectedComponentIn_subset _ _).antisymm (hpre.subset_connectedComponentIn hx subset_rfl)
  rcases hp.eq_two_or_odd' with rfl | hodd
  · -- every manifold is orientable over `ℤ₂`
    have hcells : ∀ z : fixedPoints P M, ∃ k V, Cech.IsOpenCell k V ∧ z ∈ V := fun z => by
      obtain ⟨U, m, r, -, hzU, -, -, ho, ⟨f⟩, -⟩ := hPM.hasLinearFixedCells.exists_cell z.2
      exact ⟨r, _, ⟨ho, ⟨f⟩⟩, hzU⟩
    obtain ⟨r, V, hV, hxV⟩ := hcells ⟨x, hx⟩
    have : PreconnectedSpace (fixedPoints P M) := isPreconnected_iff_preconnectedSpace.1 hpre
    have he := (Cech.isLocallyEuclidean_connectedComponent hcells hV hxV).2
    rw [PreconnectedSpace.connectedComponent_eq_univ] at he
    have he' : Cech.IsLocallyEuclidean r (fixedPoints P M) :=
      he.homeomorph (Homeomorph.Set.univ _)
    exact subsingleton_of_isModCohomologyDisk_of_compactSpace he'
      (Cech.isOrientable_zmod_two he') hdisk
  · -- the fixed set of a group of odd order is orientable
    obtain ⟨j, hj⟩ := hPp.exists_card_eq
    have : Group.IsNilpotent P := hPp.isNilpotent
    have hu : Cech.IsLocallyEuclidean n (univ : Set M) :=
      hMe.homeomorph (Homeomorph.Set.univ M).symm
    have huo : Cech.IsOrientable ℤ n (univ : Set M) := by
      have : Nonempty (univ : Set M) := ⟨⟨x, mem_univ x⟩⟩
      exact Cech.IsOrientable.of_homeomorph (Homeomorph.Set.univ M)
        (isOrientable_of_isModCohomologyDisk_two hMe (hacyc 2 Nat.prime_two))
    obtain ⟨r, -, he, ho⟩ := exists_isOrientable_connectedComponentIn_fixedPoints_of_odd
      isClopen_univ isPreconnected_univ hu huo (G := P) (hj ▸ hodd.pow) hPL hPM hx (mem_univ x)
    rw [hcomp] at he ho
    exact subsingleton_of_isModCohomologyDisk_of_compactSpace he (ho.zmod p he) hdisk

end Fixed

end TopComb
