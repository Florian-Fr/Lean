module

public import TopComb.Cech.NewmanManifold
public import TopComb.Dimension.EmptyInterior
public import TopComb.TransformationGroups.FinitePrincipal
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Principal orbits of finite group actions on connected manifolds

For topological actions the principal stabilizer is the kernel and the
nonprincipal locus has covering dimension strictly smaller than that of the
manifold. Apply Newman's theorem to cyclic subgroups of the effective quotient.
Their nontrivial fixed sets are closed with empty interior. The finite union
still has empty interior, so the dimension estimate in charts applies. This is
the bound used by Kushkuley and Balanov in Corollaries 2.5 and 2.6 (p. 37).
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction Module

namespace TopComb

variable {G M E : Type*} [Group G] [Finite G] [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

include E

omit [Finite G] in
/-- In a faithful action every nonidentity finite-order element has fixed set with empty
interior. This is Newman's theorem applied to the cyclic subgroup it generates. -/
theorem interior_fixedPoints_smul_eq_empty [FaithfulSMul G M] {g : G} (hg : g ≠ 1)
    (hfin : IsOfFinOrder g) :
    interior {x : M | g • x = x} = ∅ := by
  let V := EuclideanSpace ℝ (Fin (finrank ℝ E))
  let e : V ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [V])
  let _ : ChartedSpace V E := e.toHomeomorph.chartedSpace
  let _ : ChartedSpace V M := ChartedSpace.comp V E M
  let K := Subgroup.zpowers g
  have : Finite K := Nat.finite_of_card_ne_zero ((Nat.card_zpowers g).trans_ne hfin.orderOf_pos.ne')
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  have : CompactSpace K := Finite.compactSpace
  have : Nontrivial K := K.nontrivial_iff_ne_bot.mpr (Subgroup.zpowers_ne_bot.mpr hg)
  have : FaithfulSMul K M :=
    ⟨fun h => Subtype.ext (FaithfulSMul.eq_of_smul_eq_smul (M := G) (α := M) h)⟩
  have : ContinuousSMul K M :=
    ⟨continuous_prod_of_discrete_left.mpr fun k => continuous_const_smul k.val⟩
  have hs : {x : M | g • x = x} ⊆ fixedPoints K M := by
    intro x hx k
    have hle : K ≤ stabilizer G x := Subgroup.zpowers_le.mpr hx
    exact mem_stabilizer_iff.mp (hle k.2)
  exact eq_empty_of_subset_empty ((interior_mono hs).trans_eq
    (Cech.interior_fixedPoints_eq_empty (n := finrank ℝ E) (M := M)
      (TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology K)))

/-- The principal points of a finite action are dense, without any
local smoothness assumption. -/
theorem dense_stabilizer_eq_actionKernel :
    Dense {x : M | stabilizer G x = actionKernel G M} := by
  let Q := G ⧸ actionKernel G M
  let _ : MulAction Q M := quotientActionKernelMulAction G M
  have : FaithfulSMul Q M := faithfulSMul_quotientActionKernel
  have : ContinuousConstSMul Q M := ⟨fun q => QuotientGroup.induction_on q fun g =>
    continuous_const_smul g⟩
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let U (q : {q : Q // q ≠ 1}) := {x : M | q.val • x = x}ᶜ
  have ho (q) : IsOpen (U q) :=
    (isClosed_eq (continuous_const_smul q.val) continuous_id).isOpen_compl
  have hd (q) : Dense (U q) := interior_eq_empty_iff_dense_compl.mp
    (interior_fixedPoints_smul_eq_empty (E := E) q.property (isOfFinOrder_of_finite _))
  refine (dense_iInter_of_isOpen ho hd).mono ?_
  intro x hx
  refine le_antisymm (fun g hg => ?_) fun _ hg => mem_actionKernel_iff.mp hg x
  by_contra h
  exact mem_iInter.mp hx ⟨(g : Q), mt (QuotientGroup.eq_one_iff g).mp h⟩ hg

/-- The set of points with stabilizers larger than the kernel has empty interior. -/
theorem interior_ne_actionKernel_eq_empty :
    interior {x : M | stabilizer G x ≠ actionKernel G M} = ∅ := by
  rw [interior_eq_empty_iff_dense_compl]
  exact (dense_stabilizer_eq_actionKernel (E := E) (G := G) (M := M)).mono
    fun _ hx => not_not.mpr hx

/-- Existence of a principal stabilizer in the topological case. -/
theorem isPrincipalIsotropy_actionKernel_topological :
    IsPrincipalIsotropy G M (actionKernel G M) := by
  refine ⟨(dense_stabilizer_eq_actionKernel (E := E)).nonempty, fun x => ⟨1, ?_⟩⟩
  rw [map_conj_one]
  exact fun _ hg => mem_actionKernel_iff.mp hg x

/-- Every principal stabilizer equals the kernel, also for noneffective actions. -/
theorem IsPrincipalIsotropy.eq_actionKernel_topological {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) : H = actionKernel G M := by
  obtain ⟨x, hx⟩ := hH.1
  obtain ⟨y, hy⟩ := (isPrincipalIsotropy_actionKernel_topological (G := G) (M := M) (E := E)).1
  obtain ⟨g, hg⟩ := hH.2 y
  rw [hy] at hg
  refine le_antisymm (fun k hk => mem_actionKernel_iff.mpr fun z => ?_)
    (fun _ hk => hx ▸ (show _ ∈ stabilizer G x from mem_actionKernel_iff.mp hk x))
  have h := mem_actionKernel_iff.mp (hg ⟨k, hk, rfl⟩) (g • z)
  change (g * k * g⁻¹) • (g • z) = _ at h
  rw [mul_smul, inv_smul_smul, mul_smul] at h
  exact (MulAction.injective g) h

/-- Dimension estimate on the nonprincipal set for finite topological
actions, including those without linear slices. -/
theorem hasCoveringDimLE_ne_actionKernel_topological [MetrizableSpace M] {m : ℕ}
    (hE : finrank ℝ E = m + 1) :
    HasCoveringDimLE {x : M | stabilizer G x ≠ actionKernel G M} m := by
  apply hasCoveringDimLE_of_interior_eq_empty
    (fun x => hE ▸ isLocallyEuclideanAt_of_chartedSpace (E := E) x) isClosed_ne_actionKernel
  exact interior_ne_actionKernel_eq_empty (E := E)

end TopComb
