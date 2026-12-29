module

public import TopComb.TopologicalPach.NoncompactPachCertificate
public import TopComb.TopologicalPach.CompactManifoldPach
public import TopComb.TopologicalPach.SignedManifoldCriterion
public import TopComb.TopologicalPach.ManifoldCoverDegree
public import TopComb.TopologicalPach.PachHomologySphere
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LocallyPathConnected
public import TauCeti.Geometry.Manifold.Topology
public import TauCeti.AlgebraicTopology.NotSimplyConnected

/-! # The sharp topological Pach bound on nonspherical manifolds

All noncompact manifolds, all compact manifolds with nontrivial fundamental
group, and all simply connected compact manifolds that are not homotopy
spheres satisfy the improved logarithmic exponent. The compact argument uses
mod-two coefficients for an infinite fundamental group and the least prime
divisor of the group order for a nontrivial finite fundamental group. A
simply connected compact non-homotopy-sphere has nonzero intermediate
cohomology over some prime field, so every top-degree pullback from the
colorful join vanishes over that field.

The resulting theorem on manifolds not homeomorphic to the sphere takes the
topological Poincaré implication as a hypothesis. The module
`TopologicalPach/PachSphereRecognition` proves this implication in dimension two and in
dimensions at least five.
The conclusion concerns the images of original faces for arbitrary
continuous maps, with the constant chosen independently of n and the map.
-/

@[expose] public section
noncomputable section

open CategoryTheory Module TauCeti TopologicalSpace Topology Metric Real Finset
open scoped ContinuousMap Manifold
open TopComb.Postnikov (H pull)

namespace TopComb.TopologicalPach

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The sharp logarithmic Pach lower bound for all maps of colorful joins.
The same positive constant applies to every part size and every map. -/
def SharpPach (d : ℕ) (M : Type) [TopologicalSpace M] : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n] (f : C((complex d n).Realization, M)),
    ∃ (p : M) (s : ℕ), c * (log n) ^ ((d-1:ℕ):ℝ)⁻¹ ≤ s ∧
      ∃ P : Fin (d+1) → Finset (Fin n), (∀ i, #(P i) = s) ∧
        ∀ a : Fin (d+1) → Fin n, (∀ i, a i ∈ P i) →
          ∃ x, x.val.support ⊆ transversal a ∧ f x = p

variable {M : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]

/-- The compact-manifold case with an infinite fundamental group. -/
theorem sharp_pach_of_infinite_fundamentalGroup [CompactSpace M] (hd : 2 ≤ d)
    (x : M) [Infinite (FundamentalGroup M x)] : SharpPach d M := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin d)) M
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := M)
  have := (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))).semilocallySimplyConnectedSpace M
  obtain ⟨c,hc,h⟩ := compactManifold_sharp_pach_of_top_pullback_zero hdim hd x
  refine ⟨c,hc,fun n _ f => h n f ?_⟩
  have := (TopComb.isConnBelow_two_iff_simplyConnectedSpace).1
    ((isConnBelow_complex d n).mono hd)
  exact pull_eq_zero_of_infinite_fundamentalGroup hdim x f _

/-- The compact-manifold case with a nontrivial finite fundamental group. -/
theorem sharp_pach_of_finite_fundamentalGroup_card [CompactSpace M] (hd : 2 ≤ d)
    (x : M) (hN : 1 < Nat.card (FundamentalGroup M x)) : SharpPach d M := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin d)) M
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := M)
  have := (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))).semilocallySimplyConnectedSpace M
  let p := (Nat.card (FundamentalGroup M x)).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let := Fact.mk hp
  obtain ⟨c,hc,h⟩ := compactManifold_sharp_pach_field (R := ZMod p) hdim hd
    (exists_nonzero_field_top_of_finite_fundamentalGroup_card p hdim x hN rfl)
  refine ⟨c,hc,fun n _ f => h n f (fun u => ?_)⟩
  have := (TopComb.isConnBelow_two_iff_simplyConnectedSpace).1
    ((isConnBelow_complex d n).mono hd)
  exact pull_eq_zero_of_finite_fundamentalGroup_card hdim x hN p rfl f u

/-- The compact simply connected case, excluding homotopy spheres. -/
theorem sharp_pach_of_simplyConnected_not_homotopy_sphere [CompactSpace M]
    [SimplyConnectedSpace M] (hd : 2 ≤ d)
    (hn : ¬Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1)) :
    SharpPach d M := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  obtain ⟨p,hp,i,hi,hid,a,ha⟩ := exists_intermediate_field_of_not_homotopy_sphere hd hn
  let := Fact.mk hp
  obtain ⟨c,hc,h⟩ := compactManifold_sharp_pach_field (R := ZMod p) hdim hd
    (exists_nonzero_field_top_simplyConnected (ZMod p) (M := M) hdim (by omega))
  refine ⟨c,hc,fun n _ f => h n f (fun u => ?_)⟩
  exact pull_top_eq_zero_of_intermediate_cohomology hdim (isConnBelow_complex d n)
    hi hid f a ha u

/-- **Sharp topological Pach bound for every manifold that is not a homotopy sphere.**
Compactness, orientability and a PL structure are not required. -/
theorem sharp_pach_of_not_homotopy_sphere (hd : 2 ≤ d)
    (hn : ¬Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1)) :
    SharpPach d M := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  by_cases hcompact : CompactSpace M
  · obtain ⟨x⟩ : Nonempty M := inferInstance
    rcases finite_or_infinite (FundamentalGroup M x) with hfin | hinf
    · by_cases hN : 1 < Nat.card (FundamentalGroup M x)
      · exact sharp_pach_of_finite_fundamentalGroup_card hd x hN
      · have hpos : 0 < Nat.card (FundamentalGroup M x) := Nat.card_pos
        have hcard : Nat.card (FundamentalGroup M x) = 1 := by omega
        have := (Nat.card_eq_one_iff_unique.mp hcard).1
        have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin d)) M
        have := PathConnectedSpace.of_locallyPathConnectedSpace (X := M)
        have : SimplyConnectedSpace M := simplyConnectedSpace_iff_forall_subsingleton_fundamentalGroup.2
          ⟨inferInstance, fun y =>
            (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y).symm.toEquiv.subsingleton⟩
        exact sharp_pach_of_simplyConnected_not_homotopy_sphere hd hn
    · exact sharp_pach_of_infinite_fundamentalGroup hd x
  · have : NoncompactSpace M := not_compactSpace_iff.1 hcompact
    exact sharp_pach_noncompact_manifold hd hdim

/-- The nonsphere version, taking the topological Poincaré implication as an explicit
input for the target under consideration. No geometric overlap is assumed. -/
theorem sharp_pach_of_not_sphere_of_poincare (hd : 2 ≤ d)
    (hPC : Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1) →
      Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1))
    (hn : ¬Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1)) :
    SharpPach d M :=
  sharp_pach_of_not_homotopy_sphere hd (fun hh => hn (hPC hh))

end TopComb.TopologicalPach
