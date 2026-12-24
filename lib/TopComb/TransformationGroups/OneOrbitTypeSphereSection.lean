module

public import Mathlib.Topology.Homotopy.Lifting
public import TopComb.TransformationGroups.NonprincipalConnected
public import TopComb.TransformationGroups.OrbitFundamentalGroup
public import TopComb.TransformationGroups.OrbitTypeBundle

/-!
# Components of a principal bundle over a simply connected base

Let a compact Lie group `K` with identity component `K₀` act freely on a compact Hausdorff space
`Y`, and let `q : Y → B` be a map onto a simply connected and locally path connected Hausdorff space
whose fibres are the orbits of `K`.

* `TopComb.isCoveringMap_quotient_normal`: `Y/K₀ → B` is a covering map, with group `K/K₀`.
* `TopComb.exists_connected_reduction`: hence it has sections, and the preimage `P ⊆ Y` of the image
  of a section is a closed connected set, invariant under `K₀`, whose intersections with the orbits
  of `K` are the orbits of `K₀`.

The set `P` is the component of `M^H` in the proof of Bredon, *Introduction to Compact
Transformation Groups*, Theorem IV.6.1 (p. 197), where `Y = M^H`, `K = N(H)/H` and `B = M/G`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

section Reduction

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  {Y B : Type*}
  [TopologicalSpace Y] [TopologicalSpace B] [CompactSpace Y] [T2Space Y] [T2Space B]
  [MulAction K Y] [ContinuousSMul K Y] {q : Y → B}

/-- **The covering `Y/N → Y/K`** of a free action of a compact group `K` with a closed normal
subgroup `N` of finite index. The base `B = Y/K` is given by a map `q : Y → B` onto it whose fibres
are the orbits. -/
theorem isCoveringMap_quotient_normal (N : Subgroup K) [N.Normal] [Finite (K ⧸ N)]
    (hNc : IsClosed (N : Set K))
    (hfree : ∀ (g : K) (y : Y), g • y = y → g = 1) (hq : Continuous q)
    (hqs : Function.Surjective q) (hfib : ∀ y y', q y = q y' ↔ y ∈ orbit K y')
    {q₀ : orbitRel.Quotient N Y → B}
    (hq₀ : ∀ y : Y, q₀ (Quotient.mk (orbitRel N Y) y) = q y) : IsCoveringMap q₀ := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hNc.isCompact
  have : T2Space (orbitRel.Quotient N Y) := t2Space_orbitRel_quotient
  have hs : ∀ (g : K) (y : Y), (g : K ⧸ N) • (Quotient.mk _ y : orbitRel.Quotient N Y) =
      Quotient.mk _ (g • y) := fun _ _ => rfl
  have hmk : Continuous (Quotient.mk (orbitRel N Y)) := continuous_quotient_mk'
  have hc : Continuous q₀ := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact hq.congr fun y => (hq₀ y).symm
  have hcs : ContinuousConstSMul (K ⧸ N) (orbitRel.Quotient N Y) := by
    refine ⟨fun a => ?_⟩
    induction a using QuotientGroup.induction_on with | H g =>
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact hmk.comp (continuous_const_smul g)
  have hcan : IsCancelSMul (K ⧸ N) (orbitRel.Quotient N Y) := by
    refine isCancelSMul_iff_eq_one_of_smul_eq.2 fun a z h => ?_
    induction a using QuotientGroup.induction_on with | H g =>
    induction z using Quotient.inductionOn with | h y =>
    have h : (Quotient.mk _ (g • y) : orbitRel.Quotient N Y) = Quotient.mk _ y := h
    obtain ⟨n, hn⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h))
    have := hfree ((n : K)⁻¹ * g) y (by
      rw [mul_smul, inv_smul_eq_iff]
      exact hn.symm)
    rw [inv_mul_eq_one] at this
    exact (QuotientGroup.eq_one_iff g).2 (this ▸ n.2)
  have hqs₀ : Function.Surjective q₀ := fun b => by
    obtain ⟨y, rfl⟩ := hqs b
    exact ⟨_, hq₀ y⟩
  have hqm : IsQuotientMap q₀ := hc.isClosedMap.isQuotientMap hc hqs₀
  have hpd : ProperlyDiscontinuousSMul (K ⧸ N) (orbitRel.Quotient N Y) :=
    Finite.to_properlyDiscontinuousSMul
  refine (hqm.isQuotientCoveringMap_of_properlyDiscontinuousSMul (G := K ⧸ N)
    fun {z z'} => ?_).isCoveringMap
  induction z using Quotient.inductionOn with | h y =>
  induction z' using Quotient.inductionOn with | h y' =>
  rw [hq₀, hq₀, hfib, mem_orbit_iff, mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(g : K ⧸ N), rfl⟩
  · rintro ⟨a, ha⟩
    induction a using QuotientGroup.induction_on with | H g =>
    rw [hs] at ha
    obtain ⟨n, hn⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact ha.symm))
    exact ⟨(n : K) * g, by rw [mul_smul]; exact hn⟩

variable [IsTopologicalGroup K]

/-- **Reduction to the identity component over a simply connected base.** Let a compact Lie group
`K` act freely on `Y`, with orbit space `B` (by `q : Y → B`) simply connected and locally path
connected. Then through every point of `Y` there is a closed connected set `P ⊆ Y` which is
invariant under the identity component `K₀`, meets every orbit of `K`, and meets it in one orbit of
`K₀`. -/
theorem exists_connected_reduction (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    (hfree : ∀ (g : K) (y : Y), g • y = y → g = 1) (hq : Continuous q)
    (hqs : Function.Surjective q) (hfib : ∀ y y', q y = q y' ↔ y ∈ orbit K y') (y₀ : Y) :
    ∃ P : Set Y, IsClosed P ∧ IsConnected P ∧ y₀ ∈ P ∧
      (∀ k ∈ Subgroup.connectedComponentOfOne K, ∀ y ∈ P, k • y ∈ P) ∧
      (∀ b, ∃ y ∈ P, q y = b) ∧
      ∀ y ∈ P, ∀ y' ∈ P, q y = q y' → ∃ k ∈ Subgroup.connectedComponentOfOne K, k • y = y' := by
  have := hK.t2Space
  set N := Subgroup.connectedComponentOfOne K with hN
  have hNc : IsClosed (N : Set K) := isClosed_connectedComponent
  have : CompactSpace N := isCompact_iff_compactSpace.mp hNc.isCompact
  have : T2Space (orbitRel.Quotient N Y) := t2Space_orbitRel_quotient
  have : CompactSpace B := ⟨hqs.range_eq ▸ isCompact_range hq⟩
  let q₀ : orbitRel.Quotient N Y → B := Quotient.lift q fun y y' h => by
    obtain ⟨n, hn⟩ := mem_orbit_iff.1 (orbitRel_apply.1 h)
    exact (hfib y y').2 ⟨(n : K), hn⟩
  have := locallyPathConnectedSpace_of_isFiniteDimRealLieGroup hK
  have : Finite (K ⧸ N) := Subgroup.quotient_finite_of_isOpen N isOpen_connectedComponent
  have hcov : IsCoveringMap q₀ :=
    isCoveringMap_quotient_normal N hNc hfree hq hqs hfib fun _ => rfl
  obtain ⟨s, ⟨hs₀, hs⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id B) (q y₀)
    (Quotient.mk _ y₀) rfl
  have hs' : ∀ b, q₀ (s b) = b := fun b => congrFun hs b
  let π : Y → orbitRel.Quotient N Y := Quotient.mk _
  have hπ : Continuous π := continuous_quotient_mk'
  have hrange : IsClosed (range s) := (isCompact_range s.continuous).isClosed
  -- a point of `P` lies on the section over its image
  have hP : ∀ y ∈ π ⁻¹' range s, π y = s (q y) := by
    rintro y ⟨b, hb⟩
    have : q y = b := (congrArg q₀ hb).symm.trans (hs' b)
    rw [this, hb]
  refine ⟨π ⁻¹' range s, hrange.preimage hπ, ?_, ⟨q y₀, hs₀⟩, ?_, ?_, ?_⟩
  · refine IsCoinducing.isConnected_preimage_of_isClosed (fun z => ?_)
      isQuotientMap_quotient_mk'.isCoinducing hrange (isConnected_range s.continuous)
    induction z using Quotient.inductionOn with | h y =>
    have : π ⁻¹' {π y} = range fun n : N => n • y := by
      ext y'
      exact (Quotient.eq (r := orbitRel N Y)).trans orbitRel_apply
    have hNconn : ConnectedSpace N := Subtype.connectedSpace isConnected_connectedComponent
    change IsConnected (π ⁻¹' {π y})
    rw [this]
    exact isConnected_range (continuous_id.smul continuous_const)
  · rintro k hk y ⟨b, hb⟩
    exact ⟨b, hb.trans (Quotient.sound (orbitRel_apply.2 ⟨(⟨k, hk⟩ : N)⁻¹, inv_smul_smul _ y⟩))⟩
  · intro b
    obtain ⟨y, hy⟩ := Quotient.mk_surjective (s b)
    exact ⟨y, ⟨b, hy.symm⟩, (congrArg q₀ hy).trans (hs' b)⟩
  · intro y hy y' hy' h
    have h' : π y' = π y := by rw [hP y hy, hP y' hy', h]
    obtain ⟨n, hn⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h'))
    exact ⟨n, n.2, hn⟩

end Reduction

end TopComb
