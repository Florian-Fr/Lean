module

public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
import TopComb.CompactLie.LieBridge
import TopComb.CompactLie.Orthogonal
import TopComb.LieGroups.Finiteness.Jordan
import TopComb.TransformationGroups.OrthogonalOrbitTypes
import TauCeti.Geometry.Lie.Adjoint.Representation.Basic
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Image
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Finitely many conjugacy classes of centralizers and normalizers

For a compact Lie group `G`, finiteness of the number of orbit types of a linear representation
gives the following finiteness statements.

* `finite_orbitType_stabilizers`: a continuous representation of `G` on a finite-dimensional real
  vector space has only finitely many conjugacy classes of isotropy groups.
* `finite_orbitType_commutants`: for a continuous multiplicative map `ρ` from `G` to a
  finite-dimensional algebra `M`, only finitely many conjugacy classes of subgroups occur among the
  subgroups `{g | ρ g commutes with X}`, for arbitrary subsets `X ⊆ M`. Such a subgroup is the
  isotropy group of a family of `dim M` elements of `M` that spans the span of `X`.
* `finite_orbitType_centralizers`: only finitely many conjugacy classes of subgroups of `G` are
  centralizers of subsets of `G`.
* `finite_orbitType_normalizers`: only finitely many conjugacy classes of subgroups of `G` are
  normalizers of closed connected subgroups. The normalizer of such a subgroup `K` is the stabilizer
  of its Lie algebra under the adjoint action (`mem_normalizer_iff_map_Ad`), hence the commutant of
  an orthogonal projection.

Reference: T. tom Dieck, *Transformation Groups* (1987), IV(6.2), (6.3).
-/

@[expose] public section

open Set Topology Module

namespace TopComb

section Representations

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **Finitely many classes of isotropy groups of a representation.** A continuous representation of
a compact Lie group `G` on a finite-dimensional real normed space has only finitely many conjugacy
classes of isotropy groups. -/
theorem finite_orbitType_stabilizers (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (π : ContRepresentation ℝ G V) (hπ : Continuous π) :
    (OrbitType.mk '' {S : Subgroup G | ∃ v : V, ∀ g, g ∈ S ↔ π g v = v}).Finite := by
  have := hG.isTopologicalGroup
  obtain ⟨e, ψ, hψ, heψ⟩ := exists_orthogonalHom_of_contRepresentation π hπ
  refine (finite_range_orbitTypeOf_orthogonalMulAction ψ hG hψ).subset ?_
  rintro _ ⟨S, ⟨v, hv⟩, rfl⟩
  let _ := orthogonalMulAction ψ
  refine ⟨e v, congrArg OrbitType.mk ?_⟩
  ext g
  rw [MulAction.mem_stabilizer_iff, hv, ← e.injective.eq_iff, ← heψ]
  rfl

/-- **Finitely many classes of commutants.** Let `ρ` be a continuous multiplicative map from a
compact Lie group `G` to a finite-dimensional real normed algebra `M`. The subgroups
`{g | ρ g x = x ρ g for all x ∈ X}`, for the subsets `X` of `M`, lie in finitely many conjugacy
classes. -/
theorem finite_orbitType_commutants (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (ρ : G →* M)
    (hρ : Continuous ρ) :
    (OrbitType.mk '' {S : Subgroup G | ∃ X : Set M, ∀ g, g ∈ S ↔ ∀ x ∈ X, Commute (ρ g) x}).Finite
    := by
  have := hG.isTopologicalGroup
  -- `G` acts on the families of `dim M` elements of `M` by conjugation.
  let π : ContRepresentation ℝ G (Fin (finrank ℝ M) → M) := .ofMonoidHom
    { toFun := fun g => ContinuousLinearMap.pi fun i =>
        (ContinuousLinearMap.mulLeftRight ℝ M (ρ g) (ρ g⁻¹)).comp (ContinuousLinearMap.proj i)
      map_one' := by
        ext v i
        simp
      map_mul' := fun g h => by
        ext v i
        simp [mul_assoc] }
  have hπa : ∀ g v i, π g v i = ρ g * v i * ρ g⁻¹ := fun g v i => rfl
  have hπ : Continuous π := by
    refine continuous_clm_apply.2 fun v => continuous_pi fun i => ?_
    simp only [hπa]
    exact (hρ.mul continuous_const).mul (hρ.comp continuous_inv)
  refine (finite_orbitType_stabilizers hG π hπ).subset (image_mono ?_)
  rintro S ⟨X, hX⟩
  -- a family that spans the span of `X`
  obtain ⟨P, hP⟩ := (Submodule.span ℝ X).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  let b := finBasis ℝ M
  refine ⟨fun i => (P (b i) : M), fun g => ?_⟩
  have hconj : ∀ x : M, ρ g * x * ρ g⁻¹ = x ↔ Commute (ρ g) x := fun x => by
    constructor
    · intro h
      change ρ g * x = x * ρ g
      conv_rhs => rw [← h]
      rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    · intro h
      rw [h.eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  rw [hX, funext_iff]
  simp only [hπa, hconj]
  constructor
  · intro h i
    have h1 : ∀ x ∈ Submodule.span ℝ X, Commute (ρ g) x := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => exact h x hx
      | zero => exact Commute.zero_right _
      | add x y _ _ hx hy => exact hx.add_right hy
      | smul c x _ hx => exact hx.smul_right c
    exact h1 _ (P (b i)).2
  · intro h x hx
    have hxs : x ∈ Submodule.span ℝ X := Submodule.subset_span hx
    have h2 : (P x : M) = x := congrArg Subtype.val (LinearMap.congr_fun hP ⟨x, hxs⟩)
    rw [← h2, ← b.sum_repr x, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Commute.sum_right _ _ _ fun i _ => ?_
    rw [map_smul]
    exact (h i).smul_right _

/-- **Finitely many conjugacy classes of centralizers.** The centralizers of the subsets of a
compact Lie group `G`, in particular the centralizers of the closed subgroups, lie in finitely many
conjugacy classes. -/
theorem finite_orbitType_centralizers (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    (OrbitType.mk '' range fun X : Set G => Subgroup.centralizer X).Finite := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨N, ψ, hψ, hinj⟩ := exists_orthogonalHom_injective hG.hasNoSmallSubgroups
  let ρ : G →* (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    { toFun := orthogonalOp ψ
      map_one' := by simp [orthogonalOp]
      map_mul' := fun g h => by simp [orthogonalOp] }
  have hρ : Function.Injective ρ := fun g h hgh => by
    refine hinj (Subtype.val_injective ?_)
    exact (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)).injective hgh
  refine (finite_orbitType_commutants hG ρ (continuous_orthogonalOp ψ hψ)).subset (image_mono ?_)
  rintro _ ⟨X, rfl⟩
  refine ⟨ρ '' X, fun g => ?_⟩
  rw [Subgroup.mem_centralizer_iff, forall_mem_image]
  refine forall₂_congr fun x _ => ⟨fun h => ?_, fun h => hρ ?_⟩
  · change ρ g * ρ x = ρ x * ρ g
    rw [← map_mul, ← map_mul, h]
  · rw [map_mul, map_mul]
    exact h.eq.symm

end Representations

section Normalizers

open TauCeti.Lie Manifold
open scoped ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G] [T2Space G]

/-- **Connected subgroups and their Lie algebras.** A closed connected subgroup `K` of a Lie group
is contained in a closed subgroup `L` if its Lie algebra is contained in that of `L`. -/
theorem le_of_lieSubalgebraOfSubgroup_le {K L : Subgroup G} (hK : IsClosed (K : Set G))
    (hconn : IsPreconnected (K : Set G)) (hL : IsClosed (L : Set G))
    (h : lieSubalgebraOfSubgroup (I := I) K ≤ lieSubalgebraOfSubgroup (I := I) L) : K ≤ L := by
  obtain ⟨d⟩ := nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed (I := I) hK
  let _ : ChartedSpace (lieSubalgebraOfSubgroup (I := I) K).toSubmodule K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) K).toSubmodule) ∞ K := d.lieGroup
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hconn
  have hle : MonoidHom.range d.subtypeVal.toMonoidHom ≤ L := by
    apply (d.subtypeVal.range_le_iff_forall_lieExp_mem _).mpr
    intro X
    have hX : lieMap d.subtypeVal X ∈ lieSubalgebraOfSubgroup (I := I) K := by
      simpa only [d.lieMapSubtypeVal_apply] using
        d.lieMapSubtypeVal_mem_lieSubalgebraOfSubgroup X
    exact lieExp_mem_of_mem_lieSubalgebraOfSubgroup hL (h hX)
  exact fun k hk => hle ⟨⟨k, hk⟩, d.subtypeVal_apply _⟩

/-- **The normalizer of a connected subgroup** `K` of a Lie group consists of the elements `g` whose
adjoint operator maps the Lie algebra of `K` onto itself. -/
theorem mem_normalizer_iff_map_Ad {K : Subgroup G} (hK : IsClosed (K : Set G))
    (hconn : IsPreconnected (K : Set G)) (g : G) :
    g ∈ Subgroup.normalizer (K : Set G) ↔
      (lieSubalgebraOfSubgroup (I := I) K).map
        (Ad (I := I) g : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation I G) =
          lieSubalgebraOfSubgroup (I := I) K := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, ← lieSubalgebraOfSubgroup_map_conj]
  constructor
  · intro h
    exact congrArg _ h
  · intro h
    have hc : Continuous (MulAut.conj g) := IsTopologicalGroup.continuous_conj g
    have hcl : IsClosed (K.map (MulAut.conj g).toMonoidHom : Set G) :=
      (Homeomorph.isClosedMap ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹))) _ hK
    have hcn : IsPreconnected (K.map (MulAut.conj g).toMonoidHom : Set G) :=
      hconn.image _ hc.continuousOn
    exact le_antisymm (le_of_lieSubalgebraOfSubgroup_le I hcl hcn hK h.le)
      (le_of_lieSubalgebraOfSubgroup_le I hK hconn hcl h.ge)

include I in
/-- **Finitely many conjugacy classes of normalizers of connected subgroups.** In a compact Lie
group `G` the normalizers of the closed connected subgroups lie in finitely many conjugacy
classes. -/
theorem finite_orbitType_normalizers [CompactSpace G] :
    (OrbitType.mk '' {N : Subgroup G | ∃ K : Subgroup G, IsClosed (K : Set G) ∧
      IsConnected (K : Set G) ∧ N = Subgroup.normalizer (K : Set G)}).Finite := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  obtain ⟨e, he, -⟩ := exists_orthogonal_adjoint_coordinates I G (d := finrank ℝ E) rfl
  let A : G → EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    fun g => (e.symm.toLinearEquiv.trans ((Ad (I := I) g).toLinearEquiv.trans
      e.toLinearEquiv)).isometryOfInner fun v w => by
        change inner ℝ (e (Ad (I := I) g (e.symm v))) (e (Ad (I := I) g (e.symm w))) = _
        rw [he, e.apply_symm_apply, e.apply_symm_apply]
  have hA : ∀ g v, A g v = e (Ad (I := I) g (e.symm v)) := fun g v => rfl
  let ρ : G →* (EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    { toFun := fun g => (A g).toContinuousLinearEquiv.toContinuousLinearMap
      map_one' := by
        ext1 v
        change A 1 v = v
        rw [hA, Ad_one]
        exact e.apply_symm_apply v
      map_mul' := fun g h => by
        ext1 v
        change A (g * h) v = A g (A h v)
        rw [hA, hA, hA, Ad_mul, e.symm_apply_apply]
        rfl }
  have hρA : ∀ g v, ρ g v = A g v := fun g v => rfl
  have hρ : Continuous ρ := by
    refine continuous_clm_apply.2 fun v => ?_
    have h1 : ∀ g, ρ g v = e (continuousAdjointRepresentation (I := I) (G := G) g (e.symm v)) :=
      fun g => by rw [hρA, hA, continuousAdjointRepresentation_apply]
    simp only [h1]
    exact e.continuous.comp ((continuous_clm_apply.1
      (contMDiff_continuousAdjointRepresentation (I := I) (G := G)).continuous) _)
  refine (finite_orbitType_commutants (isFiniteDimRealLieGroup_of_lieGroup I G) ρ hρ).subset
    (image_mono ?_)
  rintro _ ⟨K, hK, hconn, rfl⟩
  let W := (lieSubalgebraOfSubgroup (I := I) K).toSubmodule.map e.toLinearMap
  refine ⟨{W.starProjection}, fun g => ?_⟩
  rw [mem_normalizer_iff_map_Ad I hK hconn.isPreconnected, forall_mem_singleton]
  -- the image of `W` under `ρ g`
  have hW : W.map ((A g).toLinearEquiv : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))) =
      ((lieSubalgebraOfSubgroup (I := I) K).map (Ad (I := I) g :
        LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation I G)).toSubmodule.map
          e.toLinearMap := by
    ext v
    constructor
    · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
      refine ⟨Ad (I := I) g X, ⟨X, hX, rfl⟩, ?_⟩
      change e (Ad (I := I) g X) = A g (e X)
      rw [hA, e.symm_apply_apply]
    · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
      refine ⟨e X, ⟨X, hX, rfl⟩, ?_⟩
      change A g (e X) = e (Ad (I := I) g X)
      rw [hA, e.symm_apply_apply]
  have h1 : Commute (ρ g) W.starProjection ↔
      W.map ((A g).toLinearEquiv : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))) = W := by
    rw [← Submodule.starProjection_inj]
    constructor
    · intro h
      ext1 v
      rw [Submodule.starProjection_map_apply]
      have h2 := DFunLike.congr_fun h.eq ((A g).symm v)
      change A g (W.starProjection ((A g).symm v)) = W.starProjection (A g ((A g).symm v)) at h2
      rw [h2, (A g).apply_symm_apply]
    · intro h
      change ρ g * W.starProjection = W.starProjection * ρ g
      ext1 v
      have h2 := DFunLike.congr_fun h (A g v)
      rw [Submodule.starProjection_map_apply, (A g).symm_apply_apply] at h2
      exact h2
  rw [h1, hW]
  constructor
  · intro h
    rw [h]
  · intro h
    exact LieSubalgebra.toSubmodule_injective
      (Submodule.map_injective_of_injective e.injective h)

end Normalizers

end TopComb
