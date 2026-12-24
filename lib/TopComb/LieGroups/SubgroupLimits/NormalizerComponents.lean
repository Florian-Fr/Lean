module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import TopComb.LieGroups.SubgroupLimits.SemisimpleSubgroups
public import TopComb.TransformationGroups.OrthogonalAction
import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Geometry.Lie.Adjoint.Derivation
import TauCeti.Geometry.Lie.Adjoint.Representation.Basic
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TopComb.CompactLie.Orthogonal
import TopComb.LieGroups.BoundedWeylGroups.FiniteSubgroups
import TopComb.LieGroups.BoundedWeylGroups.MaximalRank
import TopComb.LieGroups.BoundedWeylGroups.WeylGroupComponents
import TopComb.LieGroups.Finiteness.ConjugacyClasses
import TopComb.LieGroups.Finiteness.ConnectedSolvable
import TopComb.LieGroups.Finiteness.DerivedLength
import TopComb.LieGroups.Finiteness.QuotientLieGroup
import TopComb.TransformationGroups.ClosedSubgroupInduction
import TopComb.TransformationGroups.HomogeneousRetract
import TopComb.TransformationGroups.MaximalRankOrbits
import TopComb.TransformationGroups.PrincipalOrbit

/-!
# The numbers of components of normalizers of connected subgroups

For all `d` and `c` there is a number `b` such that the normalizer `N(C)` of a closed connected
subgroup `C` of a compact Lie group `G` has at most `b` components, whenever `G` has dimension at
most `d` and at most `c` components (`exists_forall_relIndex_component_normalizer_le`). The bound
does not depend on `G`, and the classification of compact Lie groups is not used.

Let `G₀` be the identity component of `G` and `Ad : G → O(d)` the adjoint representation in
orthogonal coordinates of the Lie algebra.

* An element `g` lies in `N(C)` exactly when `Ad g` commutes with the orthogonal projection onto the
  Lie algebra of `C` (`exists_adjoint_orthogonalHom`). So `N(C) ∩ G₀` is the preimage in `G₀` of
  the subgroup of the elements of `K = Ad(G₀)` that commute with a certain operator.
* The centre of `K = G₀/Z(G₀)` is trivial (`center_quotient_eq_map`), so `K` is semisimple. The
  group `O(d)` has only finitely many conjugacy classes of closed connected semisimple subgroups,
  and for each of them the subgroups of elements that commute with a set of operators lie in
  finitely many conjugacy classes. This bounds the numbers of components in `K`
  (`exists_forall_relIndex_component_commutant_le`).
* The kernel of `Ad` on `G₀` is the centre `Z(G₀)`. The group of its components is a subgroup of the
  finite centre of the group `G₀/Z(G₀)₀`, whose order is bounded in terms of `d`
  (`relIndex_component_center_le`).
-/

@[expose] public section

open Set Topology Module TauCeti.Lie
open scoped ContDiff Manifold commutatorElement

namespace TopComb

/-! ### Uniform bounds in one group -/

section OneGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]

omit [CompactSpace G] in
/-- Let `𝒦` be a set of subgroups of a topological group with finitely many conjugacy
classes. Then the indices of the identity components of the subgroups `K ∈ 𝒦`, as far as they are
finite, are bounded. Here the identity component is given as a closed connected subgroup `C` of
finite index. -/
theorem exists_forall_relIndex_component_le {𝒦 : Set (Subgroup G)}
    (hfin : (OrbitType.mk '' 𝒦).Finite) :
    ∃ b : ℕ, ∀ K ∈ 𝒦, ∀ C : Subgroup G, IsClosed (C : Set G) → IsConnected (C : Set G) →
      C ≤ K → C.relIndex K ≠ 0 → C.relIndex K ≤ b := by
  refine exists_forall_of_finite_orbitType hfin
    (p := fun K b => ∀ C : Subgroup G, IsClosed (C : Set G) → IsConnected (C : Set G) →
      C ≤ K → C.relIndex K ≠ 0 → C.relIndex K ≤ b)
    (fun K b b' hbb' h C h1 h2 h3 h4 => (h C h1 h2 h3 h4).trans hbb')
    (fun K b g h C hC hCc hCK hi => ?_) fun K _ => ?_
  · let c := (MulAut.conj g⁻¹).toMonoidHom
    have hemb := isClosedEmbedding_conj (G := G) g⁻¹
    have hinj : Function.Injective c := hemb.injective
    have hKK : (K.map (MulAut.conj g).toMonoidHom).map c = K := by
      rw [map_conj_map_conj, inv_mul_cancel, map_conj_one]
    have hidx : (C.map c).relIndex K = C.relIndex (K.map (MulAut.conj g).toMonoidHom) := by
      conv_lhs => rw [← hKK]
      exact Subgroup.relIndex_map_map_of_injective _ _ hinj
    rw [← hidx]
    refine h (C.map c) (hemb.isClosedMap _ hC) (hCc.image _ hemb.continuous.continuousOn) ?_
      (by rwa [hidx])
    rw [← hKK]
    exact Subgroup.map_mono hCK
  · by_cases h : ∃ C : Subgroup G, IsClosed (C : Set G) ∧ IsConnected (C : Set G) ∧ C ≤ K ∧
      C.relIndex K ≠ 0
    · obtain ⟨C₀, hC₀, hC₀c, hC₀K, hi₀⟩ := h
      refine ⟨C₀.relIndex K, fun C hC hCc hCK hi => ?_⟩
      rw [eq_of_isConnected_of_relIndex_ne_zero hC hCc hCK hi hC₀ hC₀c hC₀K hi₀]
    · exact ⟨0, fun C hC hCc hCK hi => absurd ⟨C, hC, hCc, hCK, hi⟩ h⟩

/-- Let `ρ` be a continuous multiplicative map from a compact Lie group `G` to a finite-dimensional
algebra `M` and `K` a closed subgroup of `G`. The numbers of components of the subgroups
`{g ∈ K | ρ g x = x ρ g for all x ∈ X}` are bounded, for all subsets `X` of `M`. -/
theorem exists_forall_relIndex_component_commutant_inf_le
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {M : Type*} [NormedRing M]
    [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (ρ : G →* M) (hρ : Continuous ρ) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) :
    ∃ b : ℕ, ∀ (X : Set M) (S : Subgroup G), (∀ g, g ∈ S ↔ g ∈ K ∧ ∀ x ∈ X, Commute (ρ g) x) →
      ∀ C : Subgroup G, IsClosed (C : Set G) → IsConnected (C : Set G) → C ≤ S →
        C.relIndex S ≠ 0 → C.relIndex S ≤ b := by
  have := hG.t2Space
  have hKL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG K hK
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  obtain ⟨b, hb⟩ := exists_forall_relIndex_component_le
    (finite_orbitType_commutants hKL (ρ.comp K.subtype) (hρ.comp continuous_subtype_val))
  refine ⟨b, fun X S hS C hC hCc hCS hi => ?_⟩
  have hSK : S ≤ K := fun g hg => ((hS g).1 hg).1
  have h1 := hb (S.subgroupOf K) ⟨X, fun g => (hS g).trans ⟨fun h => h.2, fun h => ⟨g.2, h⟩⟩⟩
    (C.subgroupOf K) (hC.preimage continuous_subtype_val)
    (isConnected_subgroupOf (hCS.trans hSK) hCc) (Subgroup.comap_mono hCS)
  rw [Subgroup.relIndex_subgroupOf hSK] at h1
  exact h1 hi

end OneGroup

/-! ### Semisimple subgroups of the orthogonal group -/

/-- For every `d` there is a number `b` with the following property. Let `K` be a closed connected
semisimple subgroup of the orthogonal group `O(d)` and `S` the subgroup of the elements of `K` that
commute with all operators in a set `X`. Then the identity component `C` of `S` has index at most
`b` in `S`. -/
theorem exists_forall_relIndex_component_commutant_le (d : ℕ) :
    ∃ b : ℕ, ∀ K : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ),
      IsClosed (K : Set (Matrix.orthogonalGroup (Fin d) ℝ)) →
      IsConnected (K : Set (Matrix.orthogonalGroup (Fin d) ℝ)) → closedDerivedSeries K 1 = K →
      ∀ (X : Set (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
        (S : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)),
        (∀ g, g ∈ S ↔ g ∈ K ∧ ∀ x ∈ X, Commute (orthogonalOp (MonoidHom.id _) g) x) →
        ∀ C : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ),
          IsClosed (C : Set (Matrix.orthogonalGroup (Fin d) ℝ)) →
          IsConnected (C : Set (Matrix.orthogonalGroup (Fin d) ℝ)) → C ≤ S →
          C.relIndex S ≠ 0 → C.relIndex S ≤ b := by
  have hO := isFiniteDimRealLieGroup_orthogonalGroup d
  let ρ : Matrix.orthogonalGroup (Fin d) ℝ →*
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    { toFun := orthogonalOp (MonoidHom.id _)
      map_one' := orthogonalOp_one _
      map_mul' := orthogonalOp_mul _ }
  have hρ : Continuous ρ := continuous_orthogonalOp _ continuous_id
  obtain ⟨b, hb⟩ := exists_forall_of_finite_orbitType (finite_orbitType_semisimple hO)
    (p := fun K b => ∀ (X : Set (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
      (S : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)),
      (∀ g, g ∈ S ↔ g ∈ K ∧ ∀ x ∈ X, Commute (ρ g) x) →
      ∀ C : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ),
        IsClosed (C : Set (Matrix.orthogonalGroup (Fin d) ℝ)) →
        IsConnected (C : Set (Matrix.orthogonalGroup (Fin d) ℝ)) → C ≤ S →
        C.relIndex S ≠ 0 → C.relIndex S ≤ b)
    (fun K b b' hbb' h X S hS C h1 h2 h3 h4 => (h X S hS C h1 h2 h3 h4).trans hbb')
    (fun K b a h X S hS C hC hCc hCS hi => by
      -- conjugate by the inverse of `a`
      let c := (MulAut.conj a⁻¹).toMonoidHom
      have hemb := isClosedEmbedding_conj a⁻¹
      have hinj : Function.Injective c := hemb.injective
      have hidx : (C.map c).relIndex (S.map c) = C.relIndex S :=
        Subgroup.relIndex_map_map_of_injective _ _ hinj
      rw [← hidx]
      have h1 : ρ a⁻¹ * ρ a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      have h2 : ρ a * ρ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      refine h ((fun x => ρ a⁻¹ * x * ρ a) '' X) (S.map c) (fun g => ?_) (C.map c)
        (hemb.isClosedMap _ hC) (hCc.image _ hemb.continuous.continuousOn)
        (Subgroup.map_mono hCS) (by rwa [hidx])
      have h3 : g ∈ S.map c ↔ a * g * a⁻¹ ∈ S := by
        constructor
        · rintro ⟨s, hs, rfl⟩
          have : a * (a⁻¹ * s * a⁻¹⁻¹) * a⁻¹ = s := by group
          exact (this.symm ▸ hs : a * (a⁻¹ * s * a⁻¹⁻¹) * a⁻¹ ∈ S)
        · intro hg
          refine ⟨_, hg, ?_⟩
          change a⁻¹ * (a * g * a⁻¹) * a⁻¹⁻¹ = g
          group
      have h4 : a * g * a⁻¹ ∈ K.map (MulAut.conj a).toMonoidHom ↔ g ∈ K := by
        constructor
        · rintro ⟨k, hk, hkg⟩
          have h5 : a * k * a⁻¹ = a * g * a⁻¹ := hkg
          rw [mul_left_inj, mul_right_inj] at h5
          exact h5 ▸ hk
        · exact fun hg => ⟨g, hg, rfl⟩
      rw [h3, hS, h4, forall_mem_image]
      refine and_congr_right fun _ => forall₂_congr fun x _ => ?_
      rw [map_mul, map_mul]
      constructor
      · intro h5
        change ρ g * (ρ a⁻¹ * x * ρ a) = ρ a⁻¹ * x * ρ a * ρ g
        have h6 : ρ a * ρ g * ρ a⁻¹ * x = x * (ρ a * ρ g * ρ a⁻¹) := h5
        calc ρ g * (ρ a⁻¹ * x * ρ a) = (ρ a⁻¹ * ρ a) * ρ g * (ρ a⁻¹ * x * ρ a) := by
              rw [h1, one_mul]
          _ = ρ a⁻¹ * (ρ a * ρ g * ρ a⁻¹ * x) * ρ a := by simp only [mul_assoc]
          _ = ρ a⁻¹ * x * ρ a * ρ g * (ρ a⁻¹ * ρ a) := by rw [h6]; simp only [mul_assoc]
          _ = ρ a⁻¹ * x * ρ a * ρ g := by rw [h1, mul_one]
      · intro h5
        change ρ a * ρ g * ρ a⁻¹ * x = x * (ρ a * ρ g * ρ a⁻¹)
        have h6 : ρ g * (ρ a⁻¹ * x * ρ a) = ρ a⁻¹ * x * ρ a * ρ g := h5
        calc ρ a * ρ g * ρ a⁻¹ * x = ρ a * ρ g * ρ a⁻¹ * x * (ρ a * ρ a⁻¹) := by
              rw [h2, mul_one]
          _ = ρ a * (ρ g * (ρ a⁻¹ * x * ρ a)) * ρ a⁻¹ := by simp only [mul_assoc]
          _ = (ρ a * ρ a⁻¹) * x * (ρ a * ρ g * ρ a⁻¹) := by rw [h6]; simp only [mul_assoc]
          _ = x * (ρ a * ρ g * ρ a⁻¹) := by rw [h2, one_mul])
    (fun K hK => exists_forall_relIndex_component_commutant_inf_le hO ρ hρ hK.1)
  exact ⟨b, fun K hK hKc hKs => hb K ⟨hK, hKc, hKs⟩⟩

/-! ### Centres of connected groups -/

/-- Let `J` be a compact connected topological group without small subgroups and `Z` a subgroup of
its centre. The centre of `J/Z` is the image of the centre of `J`. -/
theorem center_quotient_eq_map {J : Type*} [Group J] [TopologicalSpace J] [CompactSpace J]
    [ConnectedSpace J] [IsTopologicalGroup J] (hJ : TopologicalGroup.HasNoSmallSubgroups J)
    {Z : Subgroup J} [Z.Normal] (hZ : Z ≤ Subgroup.center J) :
    Subgroup.center (J ⧸ Z) = (Subgroup.center J).map (QuotientGroup.mk' Z) := by
  refine le_antisymm (fun q hq => ?_) ?_
  · have h1 : ∀ x : J, ∀ d ∈ (Subgroup.center (J ⧸ Z)).comap (QuotientGroup.mk' Z),
        ⁅x, d⁆ ∈ Subgroup.center J := fun x d hd => by
      refine hZ ((QuotientGroup.eq_one_iff _).1 ?_)
      exact commutatorElement_eq_one_iff_mul_comm.2
        (Subgroup.mem_center_iff.1 (show (d : J ⧸ Z) ∈ Subgroup.center (J ⧸ Z) from hd) x)
    have h2 := le_center_of_forall_commute_commutator hJ
      (D := (Subgroup.center (J ⧸ Z)).comap (QuotientGroup.mk' Z))
      fun x d _ d' hd' => Subgroup.mem_center_iff.1 (h1 x d' hd') d
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z q
    exact ⟨x, h2 hq, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine Subgroup.mem_center_iff.2 fun q => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z q
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz x]

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [IsTopologicalGroup G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

include I in
/-- **Components of the centre.** Let `G` be a compact connected Lie group of dimension at most `d`
and `Z` the identity component of its centre. Then `Z` has index at most `((3 ^ d)!) ^ d` in the
centre. -/
theorem relIndex_component_center_le [I.Boundaryless] [ConnectedSpace G] {d : ℕ}
    (hd : finrank ℝ E ≤ d)
    {Z : Subgroup G} (hZ : IsClosed (Z : Set G)) (hZG : Z ≤ Subgroup.center G)
    (hi : Z.relIndex (Subgroup.center G) ≠ 0) :
    Z.relIndex (Subgroup.center G) ≤ (3 ^ d).factorial ^ d := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have hZn : Z.Normal := ⟨fun z hz g => by
    rwa [Subgroup.mem_center_iff.1 (hZG hz) g, mul_inv_cancel_right]⟩
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hZ
  have := lieGroup_quotientOfIsClosed I hZ
  have hdim : finrank ℝ (Subgroup.QuotientModelSpace I Z) ≤ d :=
    (finrank_quotientModelSpace_le I hZ).trans hd
  have : ConnectedSpace (G ⧸ Z) :=
    QuotientGroup.mk_surjective.connectedSpace QuotientGroup.continuous_mk
  have h1 : Z.relIndex (Subgroup.center G) = Nat.card (Subgroup.center (G ⧸ Z)) := by
    rw [center_quotient_eq_map hG.hasNoSmallSubgroups hZG, ← Subgroup.relIndex_ker,
      QuotientGroup.ker_mk']
  rw [h1] at hi ⊢
  have : Finite (Subgroup.center (G ⧸ Z)) := Nat.finite_of_card_ne_zero hi
  have h2 : Subgroup.connectedComponentOfOne (G ⧸ Z) = ⊤ :=
    SetLike.coe_injective (PreconnectedSpace.connectedComponent_eq_univ (1 : G ⧸ Z))
  have h3 := card_center_le 𝓘(ℝ, Subgroup.QuotientModelSpace I Z) (G := G ⧸ Z) (c := 1) hdim
    (by rw [h2, Subgroup.index_top])
  simpa only [one_mul] using h3

/-! ### The adjoint representation and normalizers -/

include I in
/-- **Normalizers and the adjoint representation.** For a compact Lie group `G` of dimension `n`
there is a continuous homomorphism `ψ : G → O(n)`, the adjoint representation in orthogonal
coordinates, such that its kernel is the centralizer of the identity component and such that the
normalizer of every closed connected subgroup consists of the elements `g` for which `ψ g` commutes
with a certain operator. -/
theorem exists_adjoint_orthogonalHom :
    ∃ n : ℕ, n = finrank ℝ E ∧ ∃ ψ : G →* Matrix.orthogonalGroup (Fin n) ℝ, Continuous ψ ∧
      (∀ g, ψ g = 1 ↔ g ∈ Subgroup.centralizer (Subgroup.connectedComponentOfOne G : Set G)) ∧
      ∀ K : Subgroup G, IsClosed (K : Set G) → IsConnected (K : Set G) →
        ∃ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
          ∀ g, g ∈ Subgroup.normalizer (K : Set G) ↔ Commute (orthogonalOp ψ g) P := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  refine ⟨_, (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
      (I := I) (G := G)).toLinearEquiv.finrank_eq, ?_⟩
  obtain ⟨e, ψ, hψ, heψ⟩ := exists_orthogonalHom_of_contRepresentation
    (continuousAdjointRepresentation (I := I) (G := G))
    (contMDiff_continuousAdjointRepresentation (I := I) (G := G)).continuous
  have hop : ∀ g X, orthogonalOp ψ g (e X) = e (Ad (I := I) g X) := fun g X => by
    rw [← continuousAdjointRepresentation_apply]
    exact heψ g X
  refine ⟨ψ, hψ, fun g => ?_, fun K hK hKc => ?_⟩
  · have h1 : ψ g = 1 ↔ ∀ X : LeftInvariantDerivation I G, Ad (I := I) g X = X := by
      constructor
      · intro h X
        apply e.injective
        rw [← hop, orthogonalOp, h, Submonoid.coe_one, map_one]
        rfl
      · intro h
        refine Subtype.ext ((Matrix.toEuclideanCLM (n := Fin _) (𝕜 := ℝ)).injective ?_)
        rw [Submonoid.coe_one, map_one]
        ext1 v
        obtain ⟨X, rfl⟩ := e.surjective v
        change orthogonalOp ψ g (e X) = e X
        rw [hop, h]
    rw [h1, mem_centralizer_iff_forall_Ad_apply_eq_self (I := I)
      Subgroup.isClosed_connectedComponentOfOne isPreconnected_connectedComponent]
    refine ⟨fun h X _ => h X, fun h X => h X ?_⟩
    exact mem_lieSubalgebraOfSubgroup_of_forall fun t =>
      TauCeti.lieExp_mem_connectedComponent_one _
  let A : G → EuclideanSpace ℝ (Fin _) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin _) := fun g =>
    Unitary.linearIsometryEquiv ⟨orthogonalOp ψ g, orthogonalOp_mem_unitary ψ g⟩
  have hA : ∀ g X, A g (e X) = e (Ad (I := I) g X) := hop
  let W := (lieSubalgebraOfSubgroup (I := I) K).toSubmodule.map e.toLinearMap
  refine ⟨W.starProjection, fun g => ?_⟩
  rw [mem_normalizer_iff_map_Ad I hK hKc.isPreconnected]
  -- the image of `W` under `ψ g`
  have hW : W.map ((A g).toLinearEquiv : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin _)) =
      ((lieSubalgebraOfSubgroup (I := I) K).map (Ad (I := I) g :
        LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation I G)).toSubmodule.map
          e.toLinearMap := by
    ext v
    constructor
    · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
      exact ⟨Ad (I := I) g X, ⟨X, hX, rfl⟩, (hA g X).symm⟩
    · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
      exact ⟨e X, ⟨X, hX, rfl⟩, hA g X⟩
  have h1 : Commute (orthogonalOp ψ g) W.starProjection ↔
      W.map ((A g).toLinearEquiv : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin _)) = W := by
    rw [← Submodule.starProjection_inj]
    constructor
    · intro h
      ext1 v
      rw [Submodule.starProjection_map_apply]
      have h2 := DFunLike.congr_fun h.eq ((A g).symm v)
      change A g (W.starProjection ((A g).symm v)) = W.starProjection (A g ((A g).symm v)) at h2
      rw [h2, (A g).apply_symm_apply]
    · intro h
      change orthogonalOp ψ g * W.starProjection = W.starProjection * orthogonalOp ψ g
      ext1 v
      have h2 := DFunLike.congr_fun h (A g v)
      rw [Submodule.starProjection_map_apply, (A g).symm_apply_apply] at h2
      exact h2
  rw [h1, hW]
  exact ⟨fun h => by rw [h], fun h => LieSubalgebra.toSubmodule_injective
    (Submodule.map_injective_of_injective e.injective h)⟩

end Lie

end TopComb
