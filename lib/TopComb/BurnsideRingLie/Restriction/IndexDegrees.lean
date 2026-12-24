module

public import TopComb.BurnsideRingLie.FiniteGroups
public import TopComb.BurnsideRingLie.Functoriality
public import TopComb.EquivariantHomotopy.StableStemInduction.StemFixedPoints

/-!
# Self-maps of representation spheres and elements of the Burnside ring

Let `G` be a compact Lie group, `V` a complex representation of `G` and `f : S^V → S^V` a pointed
`G`-map. The isomorphism `I_G : A(G) → ω₀ᴳ` of T. tom Dieck, *Transformation Groups* (de Gruyter,
1987), II.8 and IV §2 (p. 244), is characterized by `d_H(I_G(x)) = φ_H(x)`, where `d_H[f]` is the
degree of `f^H`. The relation `HasMarkDegrees x f` says that the degrees of `f` are the numbers
`φ_H(x)`, for all closed subgroups `H` of `G`.

* `HasMarkDegrees.unique`: `f` determines `x`;
* `hasMarkDegrees_finiteEquiv_iff`: for finite `G` the relation is `I_G(x) = [f]`;
* `HasMarkDegrees.res`, `HasMarkDegrees.weylFixed`: the relation is compatible with the restriction
  `A(G) → A(K)` along `α : K → G` and with `A(G) → A(WH)`, `[X] ↦ [X^H]`;
* `hasMarkDegrees_one`, `HasMarkDegrees.mul`, `HasMarkDegrees.congr`: the unit, products and
  homotopies.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint

namespace TopComb

namespace LieBurnsideRing

attribute [local instance] realSMulCommClass_of_complex

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]

/-- **The degrees of `f` are the marks of `x`**: for a pointed `G`-map `f : S^V → S^V` and
`x ∈ A(G)`, `V^H ≠ 0` and `deg f^H = φ_H(x)` for all closed subgroups `H` of `G`. -/
def HasMarkDegrees (x : LieBurnsideRing G) (f : SphereSelfMap G V) : Prop :=
  ∀ H : SubgroupSpace G, 0 < finrank ℝ (repFixed V H.toSubgroup) ∧
    sphereFixedDegree f H.toSubgroup = mark H x

omit [FiniteDimensional ℂ V] in
/-- The element `x` is determined by a map `f` with the degrees `φ_H(x)`. -/
theorem HasMarkDegrees.unique {x y : LieBurnsideRing G} {f : SphereSelfMap G V}
    (hx : HasMarkDegrees x f) (hy : HasMarkDegrees y f) : x = y :=
  ext_mark fun H => (hx H).2.symm.trans (hy H).2

omit [FiniteDimensional ℂ V] in
/-- Homotopic maps have the same degrees. -/
theorem HasMarkDegrees.congr {x : LieBurnsideRing G} {f f' : SphereSelfMap G V}
    (hx : HasMarkDegrees x f) (h : PointedEquivariantHomotopic f f') : HasMarkDegrees x f' :=
  fun H => ⟨(hx H).1, (sphereFixedDegree_eq_of_homotopic h H.toSubgroup).symm.trans (hx H).2⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
/-- **The relation for a finite group**: the degrees of `f` are the marks of `x` if and only if
`I_G(x) = [f]` (tom Dieck, *Transformation Groups*, p. 244), if `V^G ≠ 0`. -/
theorem hasMarkDegrees_finiteEquiv_iff [Finite G] [DiscreteTopology G] (x : BurnsideRing G)
    (f : SphereSelfMap G V) (hV : ∀ H : Subgroup G, 0 < finrank ℝ (repFixed V H)) :
    HasMarkDegrees (finiteEquiv G x) f ↔ burnsideStemEquiv G x = stemClass f := by
  constructor
  · refine fun h => stableStem_ext fun H => ?_
    have := (h (.mk H (isClosed_discrete _))).2
    rw [mark_finiteEquiv] at this
    rw [stemDegree_burnsideStemEquiv, stemDegree_stemClass (hV H)]
    exact this.symm
  · refine fun h H => ⟨hV _, ?_⟩
    rw [mark_finiteEquiv, ← stemDegree_burnsideStemEquiv, h, stemDegree_stemClass (hV _)]

/-- The identity has the degrees `φ_H(1) = 1`. -/
theorem hasMarkDegrees_one (hV : ∀ H : SubgroupSpace G, 2 ≤ finrank ℝ (repFixed V H.toSubgroup)) :
    HasMarkDegrees (1 : LieBurnsideRing G) (.id G ∞ : SphereSelfMap G V) := fun H =>
  ⟨two_pos.trans_le (hV H), (sphereFixedDegree_id (hV H)).trans (map_one _).symm⟩

omit [FiniteDimensional ℂ V] in
/-- The composition of maps corresponds to the product in `A(G)`. -/
theorem HasMarkDegrees.mul {x y : LieBurnsideRing G} {f g : SphereSelfMap G V}
    (hx : HasMarkDegrees x f) (hy : HasMarkDegrees y g) :
    HasMarkDegrees (x * y) (f.comp g) := fun H =>
  ⟨(hx H).1, by rw [sphereFixedDegree_comp, (hx H).2, (hy H).2, map_mul]⟩

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space K] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup K)]

/-- **`I_G` and the restriction along a homomorphism** (tom Dieck, *Transformation Groups*, p. 244,
with (2.12)): if `f` has the degrees of `x ∈ A(G)`, then `f`, as a `K`-map of the sphere of `α^*V`,
has the degrees of `α^* x ∈ A(K)`. -/
theorem HasMarkDegrees.res {x : LieBurnsideRing G} {f : SphereSelfMap G V}
    (hx : HasMarkDegrees x f) (α : K →* G) (hα : Continuous α) :
    HasMarkDegrees (LieBurnsideRing.res α hα x) (SphereSelfMap.pullback α f) := fun L => by
  obtain ⟨h1, h2⟩ := hx (.mk (L.toSubgroup.map α) (L.isClosed.isCompact.image hα).isClosed)
  refine ⟨h1.trans_le ?_, by rw [sphereFixedDegree_pullback, mark_res]; exact h2⟩
  let i : repFixed V (L.toSubgroup.map α) →ₗ[ℝ] repFixed (Inflated α V) L.toSubgroup :=
    { toFun := fun v ↦ ⟨v.1, fun k hk ↦ v.2 _ ⟨k, hk, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact LinearMap.finrank_le_finrank_of_injective (f := i) fun v w h ↦
    Subtype.ext (congrArg (fun u : repFixed (Inflated α V) L.toSubgroup ↦ u.1) h)

/-- **`I_G` and the fixed points of a closed subgroup** (tom Dieck, *Transformation Groups*, p. 244,
with (2.13)): let the representation `U` of `WH = NH/H` be identified with `V^H` by `ι : U → V`, and
let `f₀ : S^U → S^U` be the restriction of `f` to `(S^V)^H`. If `f` has the degrees of `x ∈ A(G)`,
then `f₀` has the degrees of the image of `x` in `A(WH)`. -/
theorem HasMarkDegrees.weylFixed {x : LieBurnsideRing G} {f : SphereSelfMap G V}
    (hx : HasMarkDegrees x f) (H : SubgroupSpace G) {U : Type} [NormedAddCommGroup U]
    [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction (NormalizerQuotient H.toSubgroup) U]
    [SMulCommClass (NormalizerQuotient H.toSubgroup) ℂ U] {ι : U →ₗ[ℂ] V}
    (hι : IsFixedRep H.toSubgroup.normalizerQuotientMk ι)
    {f₀ : SphereSelfMap (NormalizerQuotient H.toSubgroup) U}
    (h : ∀ u, OnePoint.map ι (f₀.1 u) = f.1 (OnePoint.map ι u)) :
    HasMarkDegrees (LieBurnsideRing.weylFixed H x) f₀ := fun L => by
  have hφ := H.toSubgroup.normalizerQuotientMk_surjective
  obtain ⟨h1, h2⟩ := hι.sphereFixedDegree_sphereMap hφ
    (f.res (Subgroup.normalizer (H.toSubgroup : Set G))) L.toSubgroup
  rw [hι.sphereMap_eq hφ (f := f.res _) h, sphereFixedDegree_res] at h2
  obtain ⟨h3, h4⟩ := hx (weylPreimageSpace H L)
  refine ⟨?_, by rw [mark_weylFixed]; exact h2.trans h4⟩
  rw [h1]
  refine h3.trans_le (Submodule.finrank_mono (R := ℝ) (M := V) fun v hv k hk ↦ ?_)
  exact hv k ⟨k, hk, rfl⟩

end LieBurnsideRing

end TopComb
