module

public import TopComb.TransformationGroups.VectorBundle.Slices
public import TopComb.TransformationGroups.VectorBundleSum.InverseBundle
public import TauCeti.Topology.Grassmannian.Tautological

/-!
# The canonical bundle over the Grassmannian of a representation

Let `π` be a unitary representation of the compact group `G` on the finite-dimensional space `W`
over `𝕜 = ℝ, ℂ`.

* `RepresentationGrassmannian hπ hu` is the compact `G`-space of all linear subspaces of `W`, each
  encoded by the orthogonal projection onto it; `g ∈ G` acts by `P ↦ π(g) P π(g)⁻¹`, that is by
  `K ↦ π(g) K` on subspaces.
* `canonicalBundle hπ hu` is the `G`-vector bundle over it with total space `{(P, w) | P w = w}`,
  see `isEmbedding_canonicalBundle` and `range_canonicalBundle`.
* `RepresentationMap.IsFibrewiseInjective.classifyingMap` and `isoInducedCanonical`: a fibrewise
  injective map `T : E → W` defines the `G`-map `x ↦ T(E_x)` to the Grassmannian, and `E` is induced
  from the canonical bundle along this map.
* `exists_isInverse_iff_isNumerableFiniteType`: for a compact Lie group `G`, a `G`-vector bundle has
  an inverse bundle if and only if it is numerable of finite type (T. tom Dieck, *Transformation
  Groups*, Proposition I.(9.7)).
* `planes`, `planesHomeomorph`: the part of the Grassmannian which consists of the `k`-dimensional
  subspaces is the usual Grassmann manifold `G_k(𝕜ⁿ)`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Function
open Bundle (TotalSpace)
open TopComb.TwistedProduct (HasLocalSection)
open scoped Manifold ContDiff

namespace TopComb

universe u v t

/-! ### The Grassmannian of a representation -/

section Grassmannian

variable {𝕜 : Type*} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
  {π : ContRepresentation 𝕜 G W}

/-- **The Grassmannian of a unitary representation** `π` of `G` on `W`: the space of all linear
subspaces of `W`. A subspace is encoded by the orthogonal projection onto it. -/
def RepresentationGrassmannian (_hπ : Continuous π) (_hu : ContRepresentation.IsUnitary π) :
    Type _ :=
  {P : W →L[𝕜] W // letI := FiniteDimensional.completeSpace 𝕜 W; IsStarProjection P}

variable (hπ : Continuous π) (hu : ContRepresentation.IsUnitary π)

namespace RepresentationGrassmannian

instance : TopologicalSpace (RepresentationGrassmannian hπ hu) :=
  inferInstanceAs (TopologicalSpace {_P : W →L[𝕜] W // _})
instance : T2Space (RepresentationGrassmannian hπ hu) :=
  inferInstanceAs (T2Space {_P : W →L[𝕜] W // _})

instance : CompactSpace (RepresentationGrassmannian hπ hu) := by
  let _ := FiniteDimensional.completeSpace 𝕜 W
  have _ : ProperSpace (W →L[𝕜] W) := FiniteDimensional.proper 𝕜 _
  have hc : IsCompact {P : W →L[𝕜] W | IsStarProjection P} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h : {P : W →L[𝕜] W | IsStarProjection P} = {P | P * P = P} ∩ {P | star P = P} := by
        ext P
        exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
      rw [h]
      exact (isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter
        (isClosed_eq continuous_star continuous_id)
    · exact Metric.isBounded_closedBall.subset fun P (hP : IsStarProjection P) =>
        mem_closedBall_zero_iff.2 (IsStarProjection.norm_le P hP)
  exact isCompact_iff_compactSpace.1 hc

variable {hπ hu}

/-- The subspace of `W` given by a point of the Grassmannian. -/
def subspace (P : RepresentationGrassmannian hπ hu) : Submodule 𝕜 W :=
  LinearMap.range (P.1 : W →ₗ[𝕜] W)

theorem apply_apply (P : RepresentationGrassmannian hπ hu) (w : W) : P.1 (P.1 w) = P.1 w := by
  let _ := FiniteDimensional.completeSpace 𝕜 W
  exact congrArg (fun A : W →L[𝕜] W => A w) P.2.1

/-- A vector `w` lies in the subspace of `P` if and only if `P w = w`. -/
theorem mem_subspace {P : RepresentationGrassmannian hπ hu} {w : W} :
    w ∈ P.subspace ↔ P.1 w = w :=
  ⟨by rintro ⟨w, rfl⟩; exact P.apply_apply w, fun h => ⟨w, h⟩⟩

variable (hπ hu) in
/-- The point of the Grassmannian defined by a linear subspace. -/
def ofSubspace (K : Submodule 𝕜 W) : RepresentationGrassmannian hπ hu :=
  letI := FiniteDimensional.completeSpace 𝕜 W
  ⟨K.starProjection, isStarProjection_starProjection⟩

@[simp]
theorem subspace_ofSubspace (K : Submodule 𝕜 W) : (ofSubspace hπ hu K).subspace = K :=
  K.range_starProjection

@[simp]
theorem ofSubspace_subspace (P : RepresentationGrassmannian hπ hu) :
    ofSubspace hπ hu P.subspace = P := by
  let _ := FiniteDimensional.completeSpace 𝕜 W
  obtain ⟨_, h⟩ := isStarProjection_iff_eq_starProjection_range.1 P.2
  exact Subtype.ext h.symm

variable (hπ hu) in
/-- The points of the Grassmannian of `π` are the linear subspaces of `W`. -/
def equivSubspaces : RepresentationGrassmannian hπ hu ≃ Submodule 𝕜 W where
  toFun := subspace
  invFun := ofSubspace hπ hu
  left_inv := ofSubspace_subspace
  right_inv := subspace_ofSubspace

theorem ext_subspace {P Q : RepresentationGrassmannian hπ hu} (h : P.subspace = Q.subspace) :
    P = Q :=
  (equivSubspaces hπ hu).injective h

/-- The projection of `w` is characterized by the orthogonality relations. -/
theorem ofSubspace_apply_eq {K : Submodule 𝕜 W} {w w' : W} (h : w' ∈ K)
    (h' : ∀ y ∈ K, inner 𝕜 (w - w') y = 0) : (ofSubspace hπ hu K).1 w = w' :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero h h'

end RepresentationGrassmannian

omit [TopologicalSpace G] [FiniteDimensional 𝕜 W] in
theorem apply_inv_apply_apply (g : G) (w : W) : π g⁻¹ (π g w) = w := by
  simpa using ContRepresentation.apply_inv_apply _ _ π g⁻¹ w

omit [TopologicalSpace G] [FiniteDimensional 𝕜 W] in
include hu in
theorem inner_apply_inv_left (g : G) (v w : W) :
    inner 𝕜 (π g⁻¹ v) w = inner 𝕜 v (π g w) := by
  rw [← hu.inner_map_map g, ContRepresentation.apply_inv_apply]

namespace RepresentationGrassmannian

/-- The group `G` acts on the Grassmannian of a representation by `P ↦ π(g) P π(g)⁻¹`. -/
instance : MulAction G (RepresentationGrassmannian hπ hu) where
  smul g P := ⟨π g * P.1 * π g⁻¹, by
    let _ := FiniteDimensional.completeSpace 𝕜 W
    have hstar : π g⁻¹ = star (π g) :=
      (ContinuousLinearMap.eq_adjoint_iff _ _).2 (inner_apply_inv_left hu g)
    refine ⟨?_, ?_⟩
    · ext1 w
      change π g (P.1 (π g⁻¹ (π g (P.1 (π g⁻¹ w))))) = π g (P.1 (π g⁻¹ w))
      rw [apply_inv_apply_apply, P.apply_apply]
    · rw [hstar]
      exact P.2.2.conjugate (π g)⟩
  one_smul P := Subtype.ext (by
    change π 1 * P.1 * π 1⁻¹ = P.1
    rw [inv_one, map_one, one_mul, mul_one])
  mul_smul g h P := Subtype.ext (by
    change π (g * h) * P.1 * π (g * h)⁻¹ = π g * (π h * P.1 * π h⁻¹) * π g⁻¹
    simp only [mul_inv_rev, map_mul, mul_assoc])

variable {hπ hu}

theorem smul_apply (g : G) (P : RepresentationGrassmannian hπ hu) (w : W) :
    (g • P).1 w = π g (P.1 (π g⁻¹ w)) :=
  rfl

/-- The group element `g` maps the subspace `K` to `π(g) K`. -/
theorem subspace_smul (g : G) (P : RepresentationGrassmannian hπ hu) :
    (g • P).subspace = P.subspace.map (π g).toLinearMap := by
  ext w
  rw [mem_subspace, smul_apply]
  constructor
  · exact fun h => ⟨P.1 (π g⁻¹ w), ⟨_, rfl⟩, h⟩
  · rintro ⟨w, hw, rfl⟩
    exact congrArg (π g) (by
      change P.1 (π g⁻¹ (π g w)) = w
      rw [apply_inv_apply_apply, mem_subspace.1 hw])

theorem smul_ofSubspace (g : G) (K : Submodule 𝕜 W) :
    g • ofSubspace hπ hu K = ofSubspace hπ hu (K.map (π g).toLinearMap) :=
  ext_subspace (by rw [subspace_smul, subspace_ofSubspace, subspace_ofSubspace])

instance [ContinuousInv G] : ContinuousSMul G (RepresentationGrassmannian hπ hu) :=
  ⟨(((hπ.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul
    (hπ.comp continuous_fst.inv)).subtype_mk _⟩

end RepresentationGrassmannian

end Grassmannian

namespace EquivariantVectorBundle

/-! ### The canonical bundle -/

section Canonical

variable {𝕜 : Type} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G]
  [ContinuousInv G] {W : Type} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  [FiniteDimensional 𝕜 W] {π : ContRepresentation 𝕜 G W} (hπ : Continuous π)
  (hu : ContRepresentation.IsUnitary π)

/-- The endomorphism `(P, w) ↦ (P, P w)` of the trivial bundle with fibre `W` over the
Grassmannian. -/
def tautologicalProjection :
    trivial 𝕜 G (RepresentationGrassmannian hπ hu) (LiftedRepresentation.{v} hπ) ⟶
      trivial 𝕜 G (RepresentationGrassmannian hπ hu) (LiftedRepresentation.{v} hπ) :=
  toTrivial (E := trivial 𝕜 G (RepresentationGrassmannian hπ hu) (LiftedRepresentation.{v} hπ))
    (fun e => (LiftedRepresentation.equiv hπ).symm (e.proj.1 (LiftedRepresentation.equiv hπ
      (trivialHomeomorph 𝕜 (RepresentationGrassmannian hπ hu) (LiftedRepresentation.{v} hπ) e).2)))
    ((LiftedRepresentation.equiv hπ).symm.continuous.comp
      ((continuous_subtype_val.comp (continuous_fst.comp (trivialHomeomorph 𝕜
        (RepresentationGrassmannian hπ hu) (LiftedRepresentation.{v} hπ)).continuous)).clm_apply
          ((LiftedRepresentation.equiv hπ).continuous.comp (continuous_snd.comp (trivialHomeomorph 𝕜
            (RepresentationGrassmannian hπ hu) (LiftedRepresentation.{v} hπ)).continuous))))
    (fun P => ((LiftedRepresentation.equiv hπ).symm.toLinearEquiv.toLinearMap ∘ₗ
      (P.1 : W →ₗ[𝕜] W) ∘ₗ (LiftedRepresentation.equiv hπ).toLinearEquiv.toLinearMap).isLinear)
    fun g e => (LiftedRepresentation.equiv hπ).injective (by
      change (g • e.proj).1 (π g _) = π g _
      rw [RepresentationGrassmannian.smul_apply, apply_inv_apply_apply]
      rfl)

theorem fiberMap_tautologicalProjection (P : RepresentationGrassmannian hπ hu)
    (w : LiftedRepresentation.{v} hπ) : fiberMap (tautologicalProjection hπ hu) P w =
      (LiftedRepresentation.equiv hπ).symm (P.1 (LiftedRepresentation.equiv hπ w)) :=
  fiberMap_toTrivial (E := trivial 𝕜 G (RepresentationGrassmannian hπ hu) _) ..

theorem tautologicalProjection_idempotent :
    tautologicalProjection.{v} hπ hu ≫ tautologicalProjection hπ hu =
      tautologicalProjection hπ hu :=
  hom_ext_fiberMap fun P w => by
    rw [fiberMap_comp, fiberMap_tautologicalProjection hπ hu P w]
    refine (fiberMap_tautologicalProjection hπ hu P _).trans ?_
    rw [ContinuousLinearEquiv.apply_symm_apply, P.apply_apply]

/-- **The canonical bundle** over the Grassmannian of the unitary representation `π` on `W`: the
fibre over the subspace `K` of `W` is `K` (tom Dieck, *Transformation Groups*, Exercise
I.(9.10.3)). -/
def canonicalBundle : EquivariantVectorBundle.{_, v, 0, t} 𝕜 G (RepresentationGrassmannian hπ hu) :=
  rangeBundle (tautologicalProjection hπ hu) (tautologicalProjection_idempotent hπ hu)

/-- The inclusion of the canonical bundle in the trivial bundle with fibre `W`. -/
def canonicalIncl : canonicalBundle.{v} hπ hu ⟶
    trivial 𝕜 G (RepresentationGrassmannian hπ hu) (LiftedRepresentation.{v} hπ) :=
  rangeBundleIncl _ _

/-- The map `{(P, w) | P w = w} → W`, `(P, w) ↦ w`, on the canonical bundle. -/
def canonicalMap : (canonicalBundle.{v} hπ hu).RepresentationMap π :=
  (trivialProjection hπ).compMap (total (canonicalIncl hπ hu)) (continuous_total _) (f := id)
    (fun x => (Hom.toHom (canonicalIncl hπ hu)).linearAt x) (total_smul _)

theorem isFibrewiseInjective_canonicalMap : (canonicalMap.{v} hπ hu).IsFibrewiseInjective :=
  fun P _ _ h => injective_fiberMap_rangeBundleIncl _ _ P
    ((LiftedRepresentation.equiv.{v} hπ).injective h)

theorem range_app_canonicalMap (P : RepresentationGrassmannian hπ hu) :
    LinearMap.range ((canonicalMap.{v} hπ hu).app P) = P.subspace := by
  have h := range_fiberMap_rangeBundleIncl (tautologicalProjection.{v} hπ hu)
    (tautologicalProjection_idempotent hπ hu) P
  ext w
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb⟩ : fiberMap (canonicalIncl.{v} hπ hu) P a ∈ LinearMap.range
      (fiberMap (tautologicalProjection.{v} hπ hu) P) := h ▸ LinearMap.mem_range_self _ a
    exact ⟨_, congrArg (LiftedRepresentation.equiv.{v} hπ)
      ((fiberMap_tautologicalProjection hπ hu P b).symm.trans hb)⟩
  · intro hw
    obtain ⟨a, ha⟩ : (LiftedRepresentation.equiv.{v} hπ).symm w ∈
        LinearMap.range (fiberMap (canonicalIncl.{v} hπ hu) P) := by
      refine h ▸ ⟨(LiftedRepresentation.equiv.{v} hπ).symm w, ?_⟩
      refine (fiberMap_tautologicalProjection hπ hu P _).trans ?_
      rw [ContinuousLinearEquiv.apply_symm_apply, RepresentationGrassmannian.mem_subspace.1 hw]
    exact ⟨a, congrArg (LiftedRepresentation.equiv.{v} hπ) ha⟩

/-- The total space of the canonical bundle is a subspace of the product of the Grassmannian
with `W`. -/
theorem isEmbedding_canonicalBundle : IsEmbedding fun e : (canonicalBundle.{v} hπ hu).Total =>
    (e.proj, (canonicalMap hπ hu).toFun e) :=
  (((Homeomorph.refl _).prodCongr (LiftedRepresentation.equiv.{v} hπ).toHomeomorph).isEmbedding.comp
    (trivialHomeomorph 𝕜 _ _).isEmbedding).comp (isEmbedding_rangeBundleIncl _ _)

/-- The total space of the canonical bundle consists of the pairs `(K, w)` of a subspace `K` of `W`
and a vector `w ∈ K`. -/
theorem range_canonicalBundle : range (fun e : (canonicalBundle.{v} hπ hu).Total =>
    (e.proj, (canonicalMap hπ hu).toFun e)) = {p | p.2 ∈ p.1.subspace} := by
  ext ⟨P, w⟩
  constructor
  · rintro ⟨⟨P, a⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact (range_app_canonicalMap.{v} hπ hu P).le (LinearMap.mem_range_self _ a)
  · intro h
    obtain ⟨a, rfl⟩ := (range_app_canonicalMap.{v} hπ hu P).ge h
    exact ⟨⟨P, a⟩, rfl⟩

end Canonical

/-! ### Subspaces of a fixed dimension -/

section Planes

variable {𝕜 : Type} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  [FiniteDimensional 𝕜 W] {π : ContRepresentation 𝕜 G W} (hπ : Continuous π)
  (hu : ContRepresentation.IsUnitary π)

/-- The `G`-subspace `G_k(W)` of the Grassmannian which consists of the `k`-dimensional subspaces of
the representation `W`. -/
def planes (k : ℕ) : SubMulAction G (RepresentationGrassmannian hπ hu) where
  carrier := {P | Module.finrank 𝕜 P.subspace = k}
  smul_mem' g P hP := by
    change Module.finrank 𝕜 (g • P).subspace = k
    have h : Function.Injective (π g).toLinearMap :=
      LeftInverse.injective (g := π g⁻¹) (apply_inv_apply_apply g)
    rw [RepresentationGrassmannian.subspace_smul]
    exact (Submodule.equivMapOfInjective _ h P.subspace).finrank_eq.symm.trans hP

theorem mem_planes {k : ℕ} {P : RepresentationGrassmannian hπ hu} :
    P ∈ planes hπ hu k ↔ Module.finrank 𝕜 P.subspace = k :=
  Iff.rfl

variable [ContinuousInv G]

/-- The canonical bundle `E_k(W)` over the space `G_k(W)` of `k`-dimensional subspaces of the
representation `W` (tom Dieck, *Transformation Groups*, Exercise I.(9.10.3)). -/
abbrev canonicalPlanes (k : ℕ) : EquivariantVectorBundle.{_, v, 0, t} 𝕜 G (planes hπ hu k) :=
  (canonicalBundle.{v} hπ hu).restrict (planes hπ hu k)

/-- The map `E_k(W) → W`, `(K, w) ↦ w`. -/
def canonicalPlanesMap (k : ℕ) : (canonicalPlanes.{v} hπ hu k).RepresentationMap π :=
  (canonicalMap hπ hu).compMap (inducedTo _ _) (continuous_inducedTo _ _)
    (fun x => (linearEquivAt_inducedTo _ _ x).linearAt) (inducedTo_smul _ _)

theorem isFibrewiseInjective_canonicalPlanesMap (k : ℕ) :
    (canonicalPlanesMap.{v} hπ hu k).IsFibrewiseInjective :=
  (isFibrewiseInjective_canonicalMap hπ hu).compMap (continuous_inducedTo _ _)
    (linearEquivAt_inducedTo _ _) (inducedTo_smul _ _)

/-- The fibre of `E_k(W)` over `K` is `K`. -/
theorem range_app_canonicalPlanesMap {k : ℕ} (K : planes hπ hu k) :
    LinearMap.range ((canonicalPlanesMap.{v} hπ hu k).app K) = K.1.subspace := by
  rw [← range_app_canonicalMap.{v}]
  obtain ⟨L, hL⟩ := linearEquivAt_inducedTo (subspaceInclusion (planes hπ hu k))
    (canonicalBundle.{v} hπ hu) K
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨L v, (congrArg (canonicalMap hπ hu).toFun (hL v)).symm⟩
  · rintro ⟨v, rfl⟩
    refine ⟨L.symm v, (congrArg (canonicalMap hπ hu).toFun (hL _)).trans ?_⟩
    exact congrArg ((canonicalMap.{v} hπ hu).app K.1) (L.apply_symm_apply v)

/-- The bundle `E_k(W)` is `k`-dimensional. -/
theorem finrank_canonicalPlanes {k : ℕ} (K : planes hπ hu k) :
    Module.finrank 𝕜 ((canonicalPlanes.{v} hπ hu k).Fiber K) = k := by
  rw [← LinearMap.finrank_range_of_inj (isFibrewiseInjective_canonicalPlanesMap.{v} hπ hu k K),
    range_app_canonicalPlanesMap]
  exact K.2

/-- The total space of `E_k(W)` is a subspace of `G_k(W) × W`. -/
theorem isEmbedding_canonicalPlanes (k : ℕ) :
    IsEmbedding fun e : (canonicalPlanes.{v} hπ hu k).Total =>
      (e.proj, (canonicalPlanesMap hπ hu k).toFun e) := by
  have h1 : IsEmbedding fun e : (canonicalPlanes.{v} hπ hu k).Total =>
      (e.proj, inducedTo (subspaceInclusion (planes hπ hu k)) (canonicalBundle.{v} hπ hu) e) :=
    TopVectorBundle.isEmbedding_pullback (canonicalBundle.{v} hπ hu).toTopVectorBundle
      (subspaceInclusion (planes hπ hu k)).toContinuousMap
  have h2 := (IsEmbedding.id.prodMap (isEmbedding_canonicalBundle.{v} hπ hu)).comp h1
  have hc : Continuous fun e : (canonicalPlanes.{v} hπ hu k).Total =>
      (e.proj, (canonicalPlanesMap hπ hu k).toFun e) :=
    (canonicalPlanes.{v} hπ hu k).continuous_proj.prodMk
      (canonicalPlanesMap hπ hu k).continuous_toFun
  have hg : Continuous fun p : planes hπ hu k × W => (p.1, (p.1.1, p.2)) :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  exact IsEmbedding.of_comp hc hg h2

/-- The total space of `E_k(W)` consists of the pairs `(K, w)` of a `k`-dimensional subspace `K` of
`W` and a vector `w ∈ K`. -/
theorem range_canonicalPlanes (k : ℕ) :
    range (fun e : (canonicalPlanes.{v} hπ hu k).Total =>
      (e.proj, (canonicalPlanesMap hπ hu k).toFun e)) = {p | p.2 ∈ p.1.1.subspace} := by
  ext ⟨K, w⟩
  constructor
  · rintro ⟨⟨K, a⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact (range_app_canonicalPlanesMap.{v} hπ hu K).le (LinearMap.mem_range_self _ a)
  · intro h
    obtain ⟨a, rfl⟩ := (range_app_canonicalPlanesMap.{v} hπ hu K).ge h
    exact ⟨⟨K, a⟩, rfl⟩

omit [ContinuousInv G] in
/-- The point of `G_k(𝕜ⁿ)` defined by a `k`-dimensional subspace of `𝕜ⁿ`. -/
def toPlanes {n : ℕ} {π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n))} (hπ : Continuous π)
    (hu : ContRepresentation.IsUnitary π) (k : ℕ) (V : TauCeti.finiteGrassmannian 𝕜 k n) :
    planes hπ hu k :=
  ⟨.ofSubspace hπ hu V.toEuclidean, by
    rw [mem_planes, RepresentationGrassmannian.subspace_ofSubspace]
    exact TauCeti.finiteGrassmannian.finrank_toEuclidean V⟩

omit [ContinuousInv G] in
theorem subspace_toPlanes {n : ℕ} {π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n))}
    (hπ : Continuous π) (hu : ContRepresentation.IsUnitary π) (k : ℕ)
    (V : TauCeti.finiteGrassmannian 𝕜 k n) : (toPlanes hπ hu k V).1.subspace = V.toEuclidean :=
  RepresentationGrassmannian.subspace_ofSubspace _

omit [ContinuousInv G] in
theorem bijective_toPlanes {n : ℕ} {π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n))}
    (hπ : Continuous π) (hu : ContRepresentation.IsUnitary π) (k : ℕ) :
    Bijective (toPlanes hπ hu k) := by
  refine ⟨fun V V' h => TauCeti.finiteGrassmannian.toEuclidean_injective ?_, fun P => ?_⟩
  · rw [← subspace_toPlanes hπ hu, h, subspace_toPlanes]
  · let e := WithLp.linearEquiv 2 𝕜 (Fin n → 𝕜)
    refine ⟨⟨P.1.subspace.map e.toLinearMap, (LinearEquiv.finrank_map_eq e _).trans P.2⟩, ?_⟩
    refine Subtype.ext (RepresentationGrassmannian.ext_subspace ?_)
    rw [subspace_toPlanes]
    ext w
    rw [TauCeti.finiteGrassmannian.mem_toEuclidean]
    exact ⟨fun ⟨w', h, h'⟩ => e.injective h' ▸ h, fun h => ⟨w, h, rfl⟩⟩

omit [ContinuousInv G] in
/-- For `W = 𝕜ⁿ`, the space `G_k(W)` is the Grassmann manifold of `k`-dimensional subspaces of
`𝕜ⁿ`, with the quotient topology from the space of `k`-frames. -/
def planesHomeomorph {n : ℕ} {π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n))}
    (hπ : Continuous π) (hu : ContRepresentation.IsUnitary π) (k : ℕ) :
    TauCeti.finiteGrassmannian 𝕜 k n ≃ₜ planes hπ hu k :=
  Continuous.homeoOfEquivCompactToT2 (f := .ofBijective _ (bijective_toPlanes hπ hu k))
    ((TauCeti.finiteGrassmannian.continuous_starProjection_toEuclidean.subtype_mk _).subtype_mk _)

omit [ContinuousInv G] in
theorem subspace_planesHomeomorph {n : ℕ}
    {π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n))} (hπ : Continuous π)
    (hu : ContRepresentation.IsUnitary π) (k : ℕ) (V : TauCeti.finiteGrassmannian 𝕜 k n) :
    (planesHomeomorph hπ hu k V).1.subspace = V.toEuclidean :=
  subspace_toPlanes hπ hu k V

end Planes

/-! ### Classifying maps -/

section Classify

variable {𝕜 : Type} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G]
  [ContinuousInv G] {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {E : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G X} {W : Type}
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
  {π : ContRepresentation 𝕜 G W} {T : E.RepresentationMap π}

namespace RepresentationMap.IsFibrewiseInjective

omit [ContinuousInv G] in
/-- The orthogonal projection onto `T(E_x)`, computed in the trivial bundle `X × W`. -/
theorem fiberMap_orthogonalProjection (hT : T.IsFibrewiseInjective) (hπ : Continuous π)
    (hu : ContRepresentation.IsUnitary π) (x : X) (w : LiftedRepresentation.{v} hπ) :
    fiberMap ((trivialInnerProduct hπ hu).orthogonalProjection (T.toTrivial hπ)
      (hT.injective_fiberMap_toTrivial hπ)) x w = (LiftedRepresentation.equiv hπ).symm
        ((RepresentationGrassmannian.ofSubspace hπ hu (LinearMap.range (T.app x))).1
          (LiftedRepresentation.equiv hπ w)) := by
  have h1 := (trivialInnerProduct (X := X) hπ hu).inner_sub_orthogonalProjection (T.toTrivial hπ)
    (hT.injective_fiberMap_toTrivial hπ) x
  obtain ⟨a, ha⟩ := (trivialInnerProduct (X := X) hπ hu).orthogonalProjection_mem (T.toTrivial hπ)
    (hT.injective_fiberMap_toTrivial hπ) x w
  rw [T.fiberMap_toTrivial] at ha
  refine (LiftedRepresentation.equiv hπ).injective (Eq.trans ?_
    (ContinuousLinearEquiv.apply_symm_apply _ _).symm)
  refine (RepresentationGrassmannian.ofSubspace_apply_eq ?_ ?_).symm
  · rw [← ha, ContinuousLinearEquiv.apply_symm_apply]
    exact LinearMap.mem_range_self _ a
  · rintro _ ⟨b, rfl⟩
    have h2 := h1 b w
    rw [T.fiberMap_toTrivial] at h2
    have h3 := (trivialInnerProduct_inner (X := X) hπ hu x _ _).symm.trans h2
    rw [ContinuousLinearEquiv.apply_symm_apply] at h3
    exact inner_eq_zero_symm.1 h3

omit [ContinuousInv G] [ContinuousSMul G X] in
variable (T) in
theorem _root_.TopComb.EquivariantVectorBundle.RepresentationMap.ofSubspace_range_smul
    (hπ : Continuous π) (hu : ContRepresentation.IsUnitary π) (g : G) (x : X) :
    RepresentationGrassmannian.ofSubspace hπ hu (LinearMap.range (T.app (g • x))) =
      g • RepresentationGrassmannian.ofSubspace hπ hu (LinearMap.range (T.app x)) := by
  rw [RepresentationGrassmannian.smul_ofSubspace]
  congr 1
  obtain ⟨L, hL⟩ := E.linearEquivAt_smul g x
  have h1 : ∀ v, T.app (g • x) (L v) = π g (T.app x v) := fun v =>
    (congrArg T.toFun (hL v)).symm.trans (T.map_smul g _)
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨T.app x (L.symm v), LinearMap.mem_range_self _ _, ?_⟩
    exact (h1 _).symm.trans (congrArg _ (L.apply_symm_apply v))
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨L v, h1 v⟩

/-- **The classifying map** `x ↦ T(E_x)` from `X` to the Grassmannian of the representation `W`, for
a fibrewise injective map `T : E → W`. -/
def classifyingMap (hT : T.IsFibrewiseInjective) (hπ : Continuous π)
    (hu : ContRepresentation.IsUnitary π) :
    EquivariantMap G X (RepresentationGrassmannian hπ hu) where
  toFun x := .ofSubspace hπ hu (LinearMap.range (T.app x))
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_clm_apply.2 fun w => ?_) _
    let q := (trivialInnerProduct (X := X) hπ hu).orthogonalProjection (T.toTrivial hπ)
      (hT.injective_fiberMap_toTrivial hπ)
    have h1 : Continuous fun x : X => (trivialHomeomorph 𝕜 X (LiftedRepresentation.{v} hπ))
        (total q ((trivialHomeomorph 𝕜 X (LiftedRepresentation.{v} hπ)).symm
          (x, (LiftedRepresentation.equiv hπ).symm w))) :=
      (Homeomorph.continuous _).comp ((continuous_total q).comp ((Homeomorph.continuous _).comp
        (continuous_id.prodMk continuous_const)))
    refine ((LiftedRepresentation.equiv.{v} hπ).continuous.comp
      (continuous_snd.comp h1)).congr fun x => ?_
    refine (congrArg (LiftedRepresentation.equiv.{v} hπ)
      (hT.fiberMap_orthogonalProjection hπ hu x _)).trans ?_
    refine (ContinuousLinearEquiv.apply_symm_apply _ _).trans ?_
    exact congrArg (RepresentationGrassmannian.ofSubspace hπ hu (LinearMap.range (T.app x))).1
      (ContinuousLinearEquiv.apply_symm_apply _ w)
  map_smul' g x := ofSubspace_range_smul T hπ hu g x

omit [ContinuousInv G] in
theorem classifyingMap_apply (hT : T.IsFibrewiseInjective) (hπ : Continuous π)
    (hu : ContRepresentation.IsUnitary π) (x : X) :
    hT.classifyingMap hπ hu x = .ofSubspace hπ hu (LinearMap.range (T.app x)) :=
  rfl

/-- The bundle map `E → {(P, w) | P w = w}`, `v ↦ (T(E_x), T v)`, over the classifying map. -/
def toCanonical (hT : T.IsFibrewiseInjective) (hπ : Continuous π)
    (hu : ContRepresentation.IsUnitary π) (e : E.Total) : (canonicalBundle.{v} hπ hu).Total :=
  total (rangeBundleRestrict (tautologicalProjection hπ hu)
    (tautologicalProjection_idempotent hπ hu))
    ((trivialHomeomorph 𝕜 _ _).symm (hT.classifyingMap hπ hu e.proj,
      (LiftedRepresentation.equiv hπ).symm (T.toFun e)))

theorem canonicalMap_toCanonical (hT : T.IsFibrewiseInjective) (hπ : Continuous π)
    (hu : ContRepresentation.IsUnitary π) (e : E.Total) :
    (canonicalMap hπ hu).toFun (hT.toCanonical hπ hu e) = T.toFun e := by
  have h1 := fiberMap_tautologicalProjection.{v} hπ hu (hT.classifyingMap hπ hu e.proj)
    ((LiftedRepresentation.equiv hπ).symm (T.toFun e))
  refine (congrArg (LiftedRepresentation.equiv.{v} hπ) h1).trans ?_
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  refine RepresentationGrassmannian.mem_subspace.1 ?_
  rw [classifyingMap_apply, RepresentationGrassmannian.subspace_ofSubspace]
  exact LinearMap.mem_range_self (T.app e.proj) e.2

/-- **Bundles are induced from the canonical bundle**: if `T : E → W` is a fibrewise injective map
to a unitary representation of `G`, then `E` is isomorphic to the bundle induced from the canonical
bundle along the `G`-map `x ↦ T(E_x)` (tom Dieck, *Transformation Groups*, proof of
Proposition I.(9.7)). -/
def isoInducedCanonical (hT : T.IsFibrewiseInjective) (hπ : Continuous π)
    (hu : ContRepresentation.IsUnitary π) :
    E ≅ (canonicalBundle.{v} hπ hu).induced (hT.classifyingMap hπ hu) :=
  isoInduced (hT.classifyingMap hπ hu) (hT.toCanonical hπ hu)
    ((continuous_total _).comp ((Homeomorph.continuous _).comp
      (((hT.classifyingMap hπ hu).continuous.comp E.continuous_proj).prodMk
        ((LiftedRepresentation.equiv hπ).symm.continuous.comp T.continuous_toFun))))
    (fun x => by
      let L : E.Fiber x →ₗ[𝕜] (canonicalBundle.{v} hπ hu).Fiber (hT.classifyingMap hπ hu x) :=
        fiberMap (rangeBundleRestrict (tautologicalProjection hπ hu)
          (tautologicalProjection_idempotent hπ hu)) (hT.classifyingMap hπ hu x) ∘ₗ
            (LiftedRepresentation.equiv hπ).symm.toLinearEquiv.toLinearMap ∘ₗ T.app x
      have hL : ∀ v, hT.toCanonical hπ hu ⟨x, v⟩ = ⟨hT.classifyingMap hπ hu x, L v⟩ := fun _ => rfl
      have hC : ∀ v, (canonicalMap.{v} hπ hu).app _ (L v) = T.app x v := fun v =>
        hT.canonicalMap_toCanonical hπ hu ⟨x, v⟩
      refine ⟨.ofBijective L ⟨fun v v' h => hT x ?_, fun a => ?_⟩, hL⟩
      · rw [← hC, h, hC]
      · have h1 : (canonicalMap.{v} hπ hu).app _ a ∈ LinearMap.range (T.app x) := by
          have h2 := range_app_canonicalMap.{v} hπ hu (hT.classifyingMap hπ hu x)
          have h3 : (hT.classifyingMap hπ hu x).subspace = LinearMap.range (T.app x) :=
            RepresentationGrassmannian.subspace_ofSubspace _
          exact (h2.trans h3).le (LinearMap.mem_range_self _ a)
        obtain ⟨v, hv⟩ := h1
        exact ⟨v, isFibrewiseInjective_canonicalMap hπ hu _ ((hC v).trans hv)⟩)
    fun g e => by
      refine (isEmbedding_canonicalBundle.{v} hπ hu).injective (Prod.ext ?_ ?_)
      · change hT.classifyingMap hπ hu (g • e).proj = (g • hT.toCanonical hπ hu e).proj
        rw [E.proj_smul, EquivariantMap.map_smul, proj_smul]
        rfl
      · change (canonicalMap hπ hu).toFun _ = (canonicalMap hπ hu).toFun _
        rw [canonicalMap_toCanonical, RepresentationMap.map_smul, RepresentationMap.map_smul,
          canonicalMap_toCanonical]

end RepresentationMap.IsFibrewiseInjective

end Classify

/-! ### Bundles with an inverse bundle are numerable of finite type -/

section LieGroup

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) {G : Type t} [Group G]
  [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [I.Boundaryless] {𝕜 : Type} [RCLike 𝕜] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

include I in
/-- Every `G`-vector bundle over a compact Hausdorff `G`-space, `G` a compact Lie group, is
numerable of finite type. -/
theorem isNumerableFiniteType_of_compactSpace [CompactSpace X] [T2Space X]
    (E : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G X) : E.IsNumerableFiniteType :=
  (E.isLocallyTrivial_of_lieGroup I).isNumerableFiniteType

include I in
/-- Every `G`-vector bundle over a paracompact Hausdorff `G`-space, `G` a compact Lie group, is
numerable. -/
theorem isNumerable_of_paracompactSpace [ParacompactSpace X] [T2Space X]
    (E : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G X) : E.IsNumerable :=
  (E.isLocallyTrivial_of_lieGroup I).isNumerable

include I in
/-- A bundle with a fibrewise injective map to a unitary representation is numerable of finite
type. -/
theorem RepresentationMap.IsFibrewiseInjective.isNumerableFiniteType
    {E : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G X} {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W] {π : ContRepresentation 𝕜 G W}
    {T : E.RepresentationMap π} (hT : T.IsFibrewiseInjective) (hπ : Continuous π)
    (hu : ContRepresentation.IsUnitary π) : E.IsNumerableFiniteType :=
  (((canonicalBundle.{v} hπ hu).isNumerableFiniteType_of_compactSpace I).induced _).of_iso
    (hT.isoInducedCanonical hπ hu).symm

include I in
/-- **Proposition I.(9.7)** of tom Dieck, *Transformation Groups*: for a compact Lie group `G`, a
`G`-vector bundle has an inverse bundle if and only if it is numerable of finite type. -/
theorem exists_isInverse_iff_isNumerableFiniteType
    {E : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G X} :
    (∃ F, E.IsInverse F) ↔ E.IsNumerableFiniteType := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨n, π, T, hπ, hu, hT⟩ := hF.exists_representationMap
    exact hT.isNumerableFiniteType I hπ hu
  · exact fun h => h.exists_isInverse fun H hH => hasLocalSection_of_lieGroup I hH

include I in
/-- Every `G`-vector bundle over a compact Hausdorff `G`-space, `G` a compact Lie group, has an
inverse bundle. -/
theorem exists_isInverse_of_compactSpace [CompactSpace X] [T2Space X]
    (E : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G X) : ∃ F, E.IsInverse F :=
  (exists_isInverse_iff_isNumerableFiniteType I).2 (E.isNumerableFiniteType_of_compactSpace I)

end LieGroup

end EquivariantVectorBundle

end TopComb
