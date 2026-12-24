module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.Algebra.LeftInvariantDerivation
public import Mathlib.Topology.Algebra.Group.Basic
public import TopComb.CompactLie.LieBridge
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Semisimple.Basic
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Topology.Algebra.Group.Subgroup
import TopComb.CompactLie.Orthogonal
import TopComb.CompactLie.SemisimpleCoverLie
import TopComb.LieGroups.BoundedWeylGroups.MaximalRank
import TopComb.LieGroups.Finiteness.ConnectedSolvable
import TopComb.LieGroups.Finiteness.DerivedLength
import TopComb.LieGroups.Finiteness.QuotientLieGroup
import TopComb.LieGroups.SubgroupLimits.Characters
import TopComb.TransformationGroups.ClosedSubgroupInduction
import TopComb.TransformationGroups.ToralFixedSets
import TopComb.TransformationGroups.ToralSubgroups

/-!
# Semisimple compact connected Lie groups

A compact connected Lie group is semisimple if it has no nontrivial closed connected commutative
normal subgroup (`IsSemisimpleLieGroup`). For a compact connected Lie group `K` the following
statements are equivalent (`isSemisimpleLieGroup_tfae`):

1. `K` is semisimple;
2. the centre of `K` is finite;
3. every continuous homomorphism from `K` to the circle is trivial;
4. the commutator subgroup of `K` is dense in `K`;
5. the Lie algebra of `K` is semisimple;
6. the radical of the Lie algebra of `K` is trivial.

A closed connected commutative normal subgroup of `K` is central, because `K` has no small
subgroups; this gives the equivalence of 1 and 2. If the commutator subgroup is not dense, then the
quotient of `K` by its closure is a torus of positive dimension, and a coordinate of the torus is a
nontrivial homomorphism to the circle. If there is no such homomorphism, then determinants of
eigenspaces show that some power map `w ↦ w ^ m`, `m > 0`, is trivial on the centre
(`TopComb.LieGroups.SubgroupLimits.Characters`), so the identity component of the centre, which is
a torus, is trivial. The statements on the Lie algebra follow with an invariant inner product.
-/

@[expose] public section

open Set Topology TauCeti TauCeti.Lie
open scoped ContDiff Manifold commutatorElement IsMulCommutative

namespace TopComb

/-- **Semisimple groups.** A topological group is called semisimple if its only closed connected
commutative normal subgroup is the trivial one. The notion is meant for compact connected Lie
groups; the trivial group is semisimple. -/
def IsSemisimpleLieGroup (K : Type*) [Group K] [TopologicalSpace K] : Prop :=
  ∀ A : Subgroup K, A.Normal → IsClosed (A : Set K) → IsConnected (A : Set K) → ⁅A, A⁆ = ⊥ → A = ⊥

section Topological

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]

/-- If every continuous homomorphism from a compact connected Lie group to the circle is trivial,
then the commutator subgroup of the group is dense. -/
theorem topologicalClosure_commutator_eq_top_of_forall_eq_one [IsTopologicalGroup K]
    [ConnectedSpace K] (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    (h : ∀ φ : K →* Circle, Continuous φ → φ = 1) :
    (commutator K).topologicalClosure = ⊤ := by
  set L := (commutator K).topologicalClosure with hL
  have hLc : IsClosed (L : Set K) := Subgroup.isClosed_topologicalClosure _
  have hLn : L.Normal := Subgroup.is_normal_topologicalClosure _
  have hQ := isFiniteDimRealLieGroup_quotient hK hLc
  have hcomm : IsMulCommutative (K ⧸ L) := ⟨⟨fun a b => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    refine commutatorElement_eq_one_iff_mul_comm.1 ?_
    exact (QuotientGroup.eq_one_iff ⁅x, y⁆).2 (Subgroup.le_topologicalClosure _
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)))⟩⟩
  have : ConnectedSpace (K ⧸ L) :=
    QuotientGroup.mk_surjective.connectedSpace QuotientGroup.continuous_mk
  obtain ⟨d, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hQ
  refine (Subgroup.eq_top_iff' L).2 fun x => (QuotientGroup.eq_one_iff x).1 (e.injective ?_)
  rw [map_one]
  funext i
  let φ : K →* Circle := (Pi.evalMonoidHom (fun _ => Circle) i).comp
    (e.toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' L))
  have hφ : Continuous φ :=
    (continuous_apply i).comp (e.continuous.comp QuotientGroup.continuous_mk)
  exact DFunLike.congr_fun (h φ hφ) x

/-- If every continuous homomorphism from a compact Lie group to the circle is trivial, then the
centre of the group is finite. -/
theorem finite_center_of_forall_eq_one (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    (h : ∀ φ : K →* Circle, Continuous φ → φ = 1) : Finite (Subgroup.center K) := by
  have := hK.isTopologicalGroup
  have := hK.t2Space
  obtain ⟨C, hCZ, hC, hCc, -, hi⟩ :=
    exists_identity_component hK (H := Subgroup.center K) Subgroup.isClosed_center
  obtain ⟨n, ψ, hψ, hinj⟩ := exists_orthogonalHom_injective hK.hasNoSmallSubgroups
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 hCc
  have : IsMulCommutative C := ⟨⟨fun a b =>
    Subtype.ext (Subgroup.mem_center_iff.1 (hCZ b.2) a)⟩⟩
  have hCL := isFiniteDimRealLieGroup_subgroup_of_isClosed hK C hC
  have hbot : C = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall C).2 fun c hc => ?_
    obtain ⟨w, hw⟩ := (torus_pow_surjective_and_dense hCL).1 _ (Nat.factorial_pos n) ⟨c, hc⟩
    have h1 : (w : K) ^ n.factorial = c := congrArg Subtype.val hw
    apply hinj
    rw [← h1, map_pow_factorial_eq_one_of_mem_center h ψ hψ (hCZ w.2), map_one]
  rw [hbot, Subgroup.relIndex_bot_left] at hi
  exact Nat.finite_of_card_ne_zero hi

/-- A compact connected Lie group is semisimple if and only if its centre is finite. -/
theorem isSemisimpleLieGroup_iff_finite_center [ConnectedSpace K]
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) :
    IsSemisimpleLieGroup K ↔ Finite (Subgroup.center K) := by
  have := hK.isTopologicalGroup
  have := hK.t2Space
  constructor
  · intro h
    obtain ⟨C, hCZ, hC, hCc, -, hi⟩ :=
      exists_identity_component hK (H := Subgroup.center K) Subgroup.isClosed_center
    have hn : C.Normal := ⟨fun c hc g => by
      rwa [Subgroup.mem_center_iff.1 (hCZ hc) g, mul_inv_cancel_right]⟩
    have hcomm : ⁅C, C⁆ = ⊥ := by
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
      exact fun c hc => Subgroup.mem_centralizer_iff.2 fun x _ =>
        Subgroup.mem_center_iff.1 (hCZ hc) x
    rw [h C hn hC hCc hcomm, Subgroup.relIndex_bot_left] at hi
    exact Nat.finite_of_card_ne_zero hi
  · intro hfin A hAn _ hAc hAA
    have h1 : A ≤ Subgroup.center K := by
      refine le_center_of_forall_commute_commutator hK.hasNoSmallSubgroups fun x d hd d' hd' => ?_
      have h2 : ⁅x, d'⁆ ∈ A := by
        rw [commutatorElement_def]
        exact A.mul_mem (hAn.conj_mem _ hd' x) (A.inv_mem hd')
      refine commutatorElement_eq_one_iff_commute.1 ?_
      have := Subgroup.commutator_mem_commutator hd h2
      rwa [hAA, Subgroup.mem_bot] at this
    have h3 : Finite A := Finite.of_injective _ (Subgroup.inclusion_injective h1)
    have h4 := le_of_isConnected_of_relIndex_ne_zero (L := ⊥) hAc le_rfl
      (by simp) (by rw [Subgroup.relIndex_bot_left]; exact Nat.card_pos.ne')
    rwa [bot_inf_eq, eq_comm] at h4

end Topological

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {MK : Type*} [TopologicalSpace MK] (I : ModelWithCorners ℝ E MK)
  {K : Type*} [TopologicalSpace K] [ChartedSpace MK K] [Group K] [LieGroup I ∞ K]
  [CompactSpace K]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- The Lie algebra of a compact Lie group is semisimple if its centre is trivial. -/
theorem isSemisimple_leftInvariantDerivation_of_center_eq_bot
    (h : LieAlgebra.center ℝ (LeftInvariantDerivation I K) = ⊥) :
    LieAlgebra.IsSemisimple ℝ (LeftInvariantDerivation I K) := by
  have : T2Space K := I.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ (LeftInvariantDerivation I K) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  obtain ⟨B, hBs, hBpos, hBinv⟩ := exists_isSymm_bilinForm_Ad_invariant (I := I) (G := K)
  have hlie := lieInvariant_of_isInvariantForm hBinv
  have hzero : ∀ X, B X X = 0 → X = 0 := fun X hX => by
    by_contra hne
    exact (hBpos X hne).ne' hX
  refine LieAlgebra.InvariantForm.isSemisimple_of_nondegenerate B
    ⟨fun X hX => hzero X (hX X), fun X hX => hzero X (hX X)⟩ hlie hBs.isRefl fun J hJ hab => ?_
  -- an abelian ideal is central
  refine hJ.1 ((LieSubmodule.eq_bot_iff J).2 fun a ha => ?_)
  have h1 : a ∈ LieAlgebra.center ℝ (LeftInvariantDerivation I K) := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro X
    have h2 : ⁅a, X⁆ ∈ J := lie_mem_left ℝ _ J a X ha
    have h3 : ⁅a, ⁅a, X⁆⁆ = 0 :=
      congrArg Subtype.val (hab.trivial (⟨a, ha⟩ : J) (⟨⁅a, X⁆, h2⟩ : J))
    have h4 : ⁅a, X⁆ = 0 := hzero _ (by rw [hlie, h3, map_zero, neg_zero])
    rw [← lie_skew, h4, neg_zero]
  rwa [h, LieSubmodule.mem_bot] at h1

/-- The centre of a compact Lie group is finite if the centre of its Lie algebra is trivial. -/
theorem finite_center_of_lieAlgebra_center_eq_bot [IsTopologicalGroup K]
    (h : LieAlgebra.center ℝ (LeftInvariantDerivation I K) = ⊥) : Finite (Subgroup.center K) := by
  have : T2Space K := I.t2Space_of_lieGroup ∞
  have hcl : IsClosed (Subgroup.center K : Set K) := Subgroup.isClosed_center
  have : DiscreteTopology (Subgroup.center K) := by
    rw [discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot (I := I) hcl, eq_bot_iff]
    intro X hX
    have h1 : X ∈ LieAlgebra.center ℝ (LeftInvariantDerivation I K) := by
      rw [← Subgroup.centralizer_univ, ← Subgroup.coe_top] at hX
      rw [LieModule.mem_maxTrivSubmodule]
      intro Y
      rw [← lie_skew, lie_eq_zero_of_mem_lieSubalgebraOfSubgroup_centralizer hX (Y := Y)
        (by simp), neg_zero]
    rw [h, LieSubmodule.mem_bot] at h1
    rw [h1, LieSubalgebra.mem_bot]
  have : CompactSpace (Subgroup.center K) := isCompact_iff_compactSpace.1 hcl.isCompact
  exact finite_of_compact_of_discrete

/-- **Semisimple compact connected Lie groups.** For a compact connected Lie group `K` the following
are equivalent: `K` has no nontrivial closed connected commutative normal subgroup; the centre of
`K` is finite; every continuous homomorphism from `K` to the circle is trivial; the commutator
subgroup of `K` is dense in `K`; the Lie algebra of `K` is semisimple; the radical of the Lie
algebra of `K` is trivial. -/
theorem isSemisimpleLieGroup_tfae [IsTopologicalGroup K] [ConnectedSpace K] :
    List.TFAE [IsSemisimpleLieGroup K,
      Finite (Subgroup.center K),
      ∀ φ : K →* Circle, Continuous φ → φ = 1,
      (commutator K).topologicalClosure = ⊤,
      LieAlgebra.IsSemisimple ℝ (LeftInvariantDerivation I K),
      LieAlgebra.HasTrivialRadical ℝ (LeftInvariantDerivation I K)] := by
  have hK := isFiniteDimRealLieGroup_of_lieGroup I K
  have : T2Space K := I.t2Space_of_lieGroup ∞
  tfae_have 1 ↔ 2 := isSemisimpleLieGroup_iff_finite_center hK
  tfae_have 2 → 3 := fun _ φ hφ => MonoidHom.ext fun k =>
    DFunLike.congr_fun (SemisimpleCover.eq_one_of_finite_center I (⟨φ, hφ⟩ : K →ₜ* Circle)) k
  tfae_have 3 → 2 := finite_center_of_forall_eq_one hK
  tfae_have 3 → 4 := topologicalClosure_commutator_eq_top_of_forall_eq_one hK
  tfae_have 4 → 3 := fun h φ hφ => by
    have h1 : (commutator K).topologicalClosure ≤ φ.ker := by
      refine Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun a _ b _ => ?_)
        (isClosed_singleton.preimage hφ)
      rw [MonoidHom.mem_ker, map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
    exact MonoidHom.ext fun k => MonoidHom.mem_ker.1 (h1 (h ▸ Subgroup.mem_top k))
  tfae_have 2 → 5 := fun h =>
    isSemisimple_leftInvariantDerivation_of_center_eq_bot I ((LieSubmodule.eq_bot_iff _).2
      fun Y hY => SemisimpleCover.eq_zero_of_forall_lie_eq_zero I Y
        ((LieModule.mem_maxTrivSubmodule _ _ _ Y).1 hY))
  tfae_have 5 → 6 := fun _ => inferInstance
  tfae_have 6 → 2 := fun _ => finite_center_of_lieAlgebra_center_eq_bot I
    (LieAlgebra.center_eq_bot ℝ _)
  tfae_finish

end Lie

/-- A compact connected Lie group is semisimple if and only if its commutator subgroup is
dense. -/
theorem isSemisimpleLieGroup_iff_topologicalClosure_commutator {K : Type*} [Group K]
    [TopologicalSpace K] [CompactSpace K] [ConnectedSpace K] [IsTopologicalGroup K]
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) :
    IsSemisimpleLieGroup K ↔ (commutator K).topologicalClosure = ⊤ := by
  obtain ⟨-, d, cs, hd⟩ := hK
  let _ := cs
  have : LieGroup (𝓡 d) ∞ K := hd
  exact (isSemisimpleLieGroup_tfae (𝓡 d) (K := K)).out 1 4

end TopComb
