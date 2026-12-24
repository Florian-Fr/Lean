module

public import TopComb.TransformationGroups.VectorBundle.LocalObject
public import TopComb.TransformationGroups.VectorBundleSum.RepresentationEmbedding
public import Mathlib.Topology.PartitionOfUnity

/-!
# Maps from equivariant vector bundles to representations

Let `E` be a `G`-vector bundle over `X` and `π` a representation of `G` on `W`. A
`RepresentationMap E π` is an equivariant map `E → W` which is linear on the fibres; if it is
injective on the fibres, this is a Gauss map of `E` (D. Husemoller, *Fibre Bundles*, Chapter 3, §5).

* `exists_representationMap_cosets`: a bundle over `G/H`, `H` a closed subgroup of a compact group
  `G` such that `G → G/H` has a local section, has a fibrewise injective map to a unitary
  representation of `G`.
* `IsTrivialOver.exists_representationMap`: the same for a bundle over `U` which is trivial over
  `U`.
* `RepresentationMap.cutoff`: a map `E_U → W` for an open `G`-set `U ⊆ X` and an invariant function
  `s : X → ℝ` whose closed support lies in `U` define a map `E → W`, `v ↦ s(x) T(v)`.
* `RepresentationMap.pi`: finitely many maps `E → W_j` define a map to the sum of the
  representations.

These are the steps of the construction of a fibrewise injective map from a numerable bundle of
finite type to a representation in T. tom Dieck, *Transformation Groups*, Proposition I.(9.7).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Function
open Bundle (TotalSpace)

namespace TopComb

universe u u' v w t

open LinearBundle TwistedProduct

namespace EquivariantVectorBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] {G : Type t} [Group G]
  [TopologicalSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-! ### Points of the restriction to a `G`-subset -/

section Restrict

variable [CompleteSpace 𝕜] [ContinuousSMul G X] (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)
  (U : SubMulAction G X)

variable {U} in
/-- A point `e` of `E` over a point of `U`, as a point of `E_U`. -/
def toRestrict (e : E.Total) (h : e.proj ∈ U) : (E.restrict U).Total :=
  E.toInduced (subspaceInclusion U) ⟨e.proj, h⟩ e rfl

theorem inducedTo_toRestrict (e : E.Total) (h : e.proj ∈ U) :
    E.inducedTo (subspaceInclusion U) (E.toRestrict e h) = e :=
  inducedTo_toInduced (subspaceInclusion U) E ⟨e.proj, h⟩ e rfl

theorem continuous_toRestrict :
    Continuous fun e : {e : E.Total | e.proj ∈ U} => E.toRestrict e.1 e.2 := by
  refine continuous_induced_iff.2 ⟨?_, ?_⟩
  · exact (E.continuous_proj.comp continuous_subtype_val).subtype_mk _
  · simp only [inducedTo_toRestrict]
    exact continuous_subtype_val

variable {U} in
theorem toRestrict_smul (g : G) (e : E.Total) (h : e.proj ∈ U) (h' : (g • e).proj ∈ U) :
    E.toRestrict (g • e) h' = g • E.toRestrict e h := by
  refine induced_ext ?_ ?_
  · refine Eq.trans ?_ (proj_smul _ _ _).symm
    exact Subtype.ext (E.proj_smul g e)
  · refine (E.inducedTo_toRestrict U _ h').trans ?_
    rw [inducedTo_smul, inducedTo_toRestrict]

variable {U} in
/-- The fibre of `E_U` over `x ∈ U` is `E_x`. -/
theorem exists_toRestrict_fiber {x : X} (hx : x ∈ U) :
    ∃ L : E.Fiber x ≃ₗ[𝕜] (E.restrict U).Fiber ⟨x, hx⟩,
      ∀ v, E.toRestrict ⟨x, v⟩ hx = ⟨⟨x, hx⟩, L v⟩ := by
  obtain ⟨L, hL⟩ := E.linearEquivAt_inducedTo (subspaceInclusion U) ⟨x, hx⟩
  refine ⟨L.symm, fun v => induced_ext rfl ?_⟩
  refine (E.inducedTo_toRestrict U _ hx).trans ((hL _).trans ?_).symm
  exact congrArg (TotalSpace.mk x) (L.apply_symm_apply v)

end Restrict

/-! ### Maps to representations -/

/-- **Maps to representations**: a `G`-equivariant map `E → W` from the total space of a `G`-vector
bundle to a representation `π` of `G` on `W` which is linear on the fibres of `E`. -/
structure RepresentationMap (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) {W : Type*}
    [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    (π : ContRepresentation 𝕜 G W) where
  /-- The map of the total space. -/
  toFun : E.Total → W
  continuous_toFun : Continuous toFun
  isLinearMap : ∀ x, IsLinearMap 𝕜 fun v : E.Fiber x => toFun ⟨x, v⟩
  map_smul : ∀ (g : G) (e : E.Total), toFun (g • e) = π g (toFun e)

namespace RepresentationMap

variable {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} {W : Type*}
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  {π : ContRepresentation 𝕜 G W}

/-- The linear map on the fibre over `x`. -/
def app (T : E.RepresentationMap π) (x : X) : E.Fiber x →ₗ[𝕜] W :=
  (T.isLinearMap x).mk' _

theorem app_apply (T : E.RepresentationMap π) (x : X) (v : E.Fiber x) :
    T.app x v = T.toFun ⟨x, v⟩ :=
  rfl

/-- A map to a representation is a **Gauss map** if it is injective on the fibres. -/
def IsFibrewiseInjective (T : E.RepresentationMap π) : Prop :=
  ∀ x, Injective (T.app x)

/-- The composition of a map to a representation with an equivariant map of bundles over
`f : Y → X`. -/
def compMap {Y : Type u'} [TopologicalSpace Y] [MulAction G Y]
    {F : EquivariantVectorBundle.{u', v, w, t} 𝕜 G Y} (T : E.RepresentationMap π)
    (Φ : F.Total → E.Total) (hΦ : Continuous Φ) {f : Y → X} (h : ∀ y, LinearAt 𝕜 Φ y (f y))
    (hG : ∀ (g : G) e, Φ (g • e) = g • Φ e) : F.RepresentationMap π where
  toFun e := T.toFun (Φ e)
  continuous_toFun := T.continuous_toFun.comp hΦ
  isLinearMap y := by
    obtain ⟨L, hL⟩ := h y
    simp only [hL]
    exact (T.app (f y) ∘ₗ L).isLinear
  map_smul g e := by rw [hG, T.map_smul]

theorem IsFibrewiseInjective.compMap {Y : Type u'} [TopologicalSpace Y] [MulAction G Y]
    {F : EquivariantVectorBundle.{u', v, w, t} 𝕜 G Y} {T : E.RepresentationMap π}
    (hT : T.IsFibrewiseInjective) {Φ : F.Total → E.Total} (hΦ : Continuous Φ) {f : Y → X}
    (h : ∀ y, LinearEquivAt 𝕜 Φ y (f y)) (hG : ∀ (g : G) e, Φ (g • e) = g • Φ e) :
    (T.compMap Φ hΦ (fun y => (h y).linearAt) hG).IsFibrewiseInjective := fun y v w hvw => by
  obtain ⟨L, hL⟩ := h y
  have h1 : T.toFun (Φ ⟨y, v⟩) = T.toFun (Φ ⟨y, w⟩) := hvw
  rw [hL, hL] at h1
  exact L.injective (hT (f y) h1)

/-- The composition of a map to a representation with an intertwining map. -/
def postcomp (T : E.RepresentationMap π) {W' : Type*} [AddCommGroup W'] [Module 𝕜 W']
    [TopologicalSpace W'] [IsTopologicalAddGroup W'] {π' : ContRepresentation 𝕜 G W'}
    (L : W →L[𝕜] W') (hL : ∀ g w, L (π g w) = π' g (L w)) : E.RepresentationMap π' where
  toFun e := L (T.toFun e)
  continuous_toFun := L.continuous.comp T.continuous_toFun
  isLinearMap x := ((L : W →ₗ[𝕜] W') ∘ₗ T.app x).isLinear
  map_smul g e := by rw [T.map_smul, hL]

theorem IsFibrewiseInjective.postcomp {T : E.RepresentationMap π} (hT : T.IsFibrewiseInjective)
    {W' : Type*} [AddCommGroup W'] [Module 𝕜 W'] [TopologicalSpace W'] [IsTopologicalAddGroup W']
    {π' : ContRepresentation 𝕜 G W'} {L : W →L[𝕜] W'} (hL : ∀ g w, L (π g w) = π' g (L w))
    (hi : Injective L) : (T.postcomp L hL).IsFibrewiseInjective :=
  fun x _ _ h => hT x (hi h)

section Pi

variable {ι : Type*} [Fintype ι] {n : ι → Type*} [∀ j, AddCommGroup (n j)] [∀ j, Module 𝕜 (n j)]
  [∀ j, TopologicalSpace (n j)] [∀ j, IsTopologicalAddGroup (n j)]

/-- The product of a family of representations. -/
def piRep (ρ : ∀ j, ContRepresentation 𝕜 G (n j)) : ContRepresentation 𝕜 G (∀ j, n j) :=
  .ofMonoidHom
    { toFun := fun g => .pi fun j => (ρ j g).comp (.proj j)
      map_one' := by ext; simp
      map_mul' := fun g h => by ext; simp }

omit [TopologicalSpace G] [Fintype ι] in
@[simp]
theorem piRep_apply (ρ : ∀ j, ContRepresentation 𝕜 G (n j)) (g : G) (v : ∀ j, n j) (j : ι) :
    piRep ρ g v j = ρ j g (v j) :=
  rfl

omit [Fintype ι] in
/-- A family of maps `E → W_j` to representations defines a map to the product. -/
def pi {ρ : ∀ j, ContRepresentation 𝕜 G (n j)} (T : ∀ j, E.RepresentationMap (ρ j)) :
    E.RepresentationMap (piRep ρ) where
  toFun e j := (T j).toFun e
  continuous_toFun := continuous_pi fun j => (T j).continuous_toFun
  isLinearMap x := (LinearMap.pi fun j => (T j).app x).isLinear
  map_smul g e := funext fun j => (T j).map_smul g e

end Pi

section Cutoff

variable [CompleteSpace 𝕜] [ContinuousSMul G X] [NormedAlgebra ℝ 𝕜] {U : SubMulAction G X}

open Classical in
/-- **Cutting off**: a map `T : E_U → W` to a representation, for an open `G`-set `U`, and a
continuous invariant function `s : X → ℝ` whose closed support lies in `U` define the map `E → W`
which is `v ↦ s(x) T(v)` for `v ∈ E_x`, `x ∈ U`, and `0` outside `U`. -/
def cutoff [ContinuousSMul 𝕜 W] (T : (E.restrict U).RepresentationMap π) (hU : IsOpen (U : Set X))
    (s : C(X, ℝ)) (hs : tsupport s ⊆ U) (hG : ∀ (g : G) x, s (g • x) = s x) :
    E.RepresentationMap π where
  toFun e := if h : e.proj ∈ U then algebraMap ℝ 𝕜 (s e.proj) • T.toFun (E.toRestrict e h) else 0
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun e => ?_
    by_cases he : e.proj ∈ U
    · have hV : IsOpen {e : E.Total | e.proj ∈ U} := hU.preimage E.continuous_proj
      refine (hV.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨e, he⟩)).1 ?_
      refine Continuous.continuousAt ?_
      have h1 : Continuous fun e : {e : E.Total | e.proj ∈ U} =>
          algebraMap ℝ 𝕜 (s e.1.proj) • T.toFun (E.toRestrict e.1 e.2) :=
        ((algebraMapCLM ℝ 𝕜).continuous.comp
          (s.continuous.comp (E.continuous_proj.comp continuous_subtype_val))).smul
            (T.continuous_toFun.comp (E.continuous_toRestrict U))
      refine h1.congr fun e => ?_
      have he : e.1.proj ∈ U := e.2
      simp only [Function.comp_apply, he, dite_true]
    · have h0 : ∀ᶠ e' in 𝓝 e, s e'.proj = 0 := by
        have h1 : e.proj ∉ tsupport s := fun h => he (hs h)
        have h2 : ∀ᶠ x in 𝓝 e.proj, s x = 0 := notMem_tsupport_iff_eventuallyEq.1 h1
        exact E.continuous_proj.continuousAt.eventually h2
      refine (continuousAt_const (y := (0 : W))).congr ?_
      filter_upwards [h0] with e' he'
      split_ifs
      · rw [he', map_zero, zero_smul]
      · rfl
  isLinearMap x := by
    by_cases hx : x ∈ U
    · obtain ⟨L, hL⟩ := E.exists_toRestrict_fiber hx
      simp only [hx, dite_true, hL]
      exact (algebraMap ℝ 𝕜 (s x) • (T.app ⟨x, hx⟩ ∘ₗ L.toLinearMap)).isLinear
    · simp only [hx, dite_false]
      exact (0 : E.Fiber x →ₗ[𝕜] W).isLinear
  map_smul g e := by
    by_cases he : e.proj ∈ U
    · have he' : (g • e).proj ∈ U := (E.proj_smul g e).symm ▸ U.smul_mem g he
      rw [dite_eq_left he, dite_eq_left he', E.toRestrict_smul g e he, T.map_smul,
        _root_.map_smul, E.proj_smul, hG]
    · have he' : (g • e).proj ∉ U := fun h => he (by
        have h1 := U.smul_mem g⁻¹ h
        rwa [E.proj_smul, inv_smul_smul] at h1)
      rw [dite_eq_right he, dite_eq_right he', map_zero]

variable [ContinuousSMul 𝕜 W]

/-- The value of the map `RepresentationMap.cutoff` over `U`. -/
theorem cutoff_apply (T : (E.restrict U).RepresentationMap π) (hU : IsOpen (U : Set X))
    (s : C(X, ℝ)) (hs : tsupport s ⊆ U) (hG : ∀ (g : G) x, s (g • x) = s x) (e : E.Total)
    (he : e.proj ∈ U) :
    (T.cutoff hU s hs hG).toFun e = algebraMap ℝ 𝕜 (s e.proj) • T.toFun (E.toRestrict e he) :=
  dite_eq_left he

/-- The map `RepresentationMap.cutoff` vanishes where `s` does. -/
theorem cutoff_eq_zero (T : (E.restrict U).RepresentationMap π) (hU : IsOpen (U : Set X))
    (s : C(X, ℝ)) (hs : tsupport s ⊆ U) (hG : ∀ (g : G) x, s (g • x) = s x) (e : E.Total)
    (he : s e.proj = 0) : (T.cutoff hU s hs hG).toFun e = 0 := by
  by_cases h : e.proj ∈ U
  · rw [cutoff_apply _ _ _ _ _ _ h, he, map_zero, zero_smul]
  · exact dite_eq_right h

/-- If `T` is injective on the fibres, then `RepresentationMap.cutoff` is injective on the fibres
over the points `x` with `s x ≠ 0`. -/
theorem IsFibrewiseInjective.cutoff_injective {T : (E.restrict U).RepresentationMap π}
    (hT : T.IsFibrewiseInjective) (hU : IsOpen (U : Set X)) (s : C(X, ℝ)) (hs : tsupport s ⊆ U)
    (hG : ∀ (g : G) x, s (g • x) = s x) {x : X} (hx : s x ≠ 0) :
    Injective ((T.cutoff hU s hs hG).app x) := by
  have hxU : x ∈ U := hs (subset_tsupport _ hx)
  obtain ⟨L, hL⟩ := E.exists_toRestrict_fiber hxU
  intro v v' h
  rw [app_apply, app_apply, cutoff_apply _ _ _ _ _ _ hxU, cutoff_apply _ _ _ _ _ _ hxU, hL,
    hL] at h
  have h2 : algebraMap ℝ 𝕜 (s x) ≠ 0 := (map_ne_zero_iff _ (algebraMap ℝ 𝕜).injective).2 hx
  exact L.injective (hT ⟨x, hxU⟩ (smul_right_injective W h2 h))

end Cutoff

end RepresentationMap

/-! ### Bundles over homogeneous spaces and trivial bundles -/

section Compact

variable {𝕜 : Type w} [RCLike 𝕜] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]

/-- A `G`-vector bundle over `G/H`, for a closed subgroup `H` of the compact group `G` such that
`G → G/H` has a local section, has a fibrewise injective map to a unitary representation of `G`:
if `J : V → W` is an `H`-equivariant embedding of the fibre `V` over `e H` in a representation of
`G`, then the map `G ×_H V → W` is `[g, v] ↦ g J(v)`. -/
theorem exists_representationMap_cosets {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hs : HasLocalSection H) (E : EquivariantVectorBundle.{t, v, w, t} 𝕜 G (G ⧸ H)) :
    ∃ (n : ℕ) (π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n)))
      (T : E.RepresentationMap π), Continuous π ∧ ContRepresentation.IsUnitary π ∧
        T.IsFibrewiseInjective := by
  obtain ⟨n, π, J, hπ, hu, hJ, hJH⟩ := exists_equivariant_embedding_unitary (𝕜 := 𝕜) H hH
    (E.fiberRep H.subtype ((1 : G) : G ⧸ H) smul_one_coset) fun ℓ v =>
      ℓ.continuous_of_finiteDimensional.comp
        ((E.continuous_fiberRep continuous_subtype_val _ _).comp (.prodMk_left v))
  let J' : E.CosetFiber →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    J ∘ₗ (RepresentationSpace.equiv _).toLinearMap
  have hJ' : ∀ (h : H) v, J' (h • v) = π h (J' v) := hJH
  let F : TwistedProduct H E.CosetFiber → EuclideanSpace 𝕜 (Fin n) :=
    lift (fun g v => π g (J' v)) fun g h v => by
      rw [hJ', map_mul]
      rfl
  have hF : ∀ g v, F (mk g v) = π g (J' v) := fun g v => lift_mk _ _ _ _
  have hFc : Continuous F := continuous_lift
    ((hπ.comp continuous_fst).clm_apply
      (J'.continuous_of_finiteDimensional.comp continuous_snd))
  let Ψ := (E.isHomeomorph_cosetMap hs).homeomorph
  have hΨ : ∀ g v, Ψ (mk g v) = g • E.cosetFiberMk v := fun g v => E.cosetMap_mk g v
  have hT : ∀ g v, F (Ψ.symm (g • E.cosetFiberMk v)) = π g (J' v) := fun g v => by
    rw [← hΨ, Ψ.symm_apply_apply, hF]
  -- the formula on the fibre over `g H`
  have hfib : ∀ q : G ⧸ H, ∃ (g : G) (M : E.CosetFiber ≃ₗ[𝕜] E.Fiber q),
      ∀ v, F (Ψ.symm ⟨q, v⟩) = π g (J' (M.symm v)) := fun q => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨M, hM⟩ := E.linearEquivAt_smul_of_eq (g := g) (x := ((1 : G) : G ⧸ H))
      (y := (g : G ⧸ H)) (by rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one])
    refine ⟨g, (RepresentationSpace.equiv _).trans M, fun v => ?_⟩
    rw [← hT]
    congr 2
    refine Eq.trans ?_ (hM _).symm
    exact congrArg (TotalSpace.mk _) (M.apply_symm_apply v).symm
  refine ⟨n, π, ⟨fun e => F (Ψ.symm e), hFc.comp Ψ.symm.continuous, fun q => ?_, fun g e => ?_⟩,
    hπ, hu, fun q v v' h => ?_⟩
  · obtain ⟨g, M, hM⟩ := hfib q
    simp only [hM]
    exact ((π g).toLinearMap ∘ₗ J' ∘ₗ M.symm.toLinearMap).isLinear
  · obtain ⟨z, rfl⟩ := Ψ.surjective e
    obtain ⟨g', v, rfl⟩ := mk_surjective z
    rw [hΨ, smul_smul, hT, hT, map_mul]
    rfl
  · obtain ⟨g, M, hM⟩ := hfib q
    have h1 : F (Ψ.symm ⟨q, v⟩) = F (Ψ.symm ⟨q, v'⟩) := h
    rw [hM, hM] at h1
    have h2 : Function.LeftInverse (π g⁻¹) (π g) := fun a => by
      simpa using ContRepresentation.apply_inv_apply _ _ π g⁻¹ a
    exact M.symm.injective (hJ (h2.injective h1))

variable [ContinuousSMul G X]

/-- If `E` is trivial over `U`, then `E_U` has a fibrewise injective map to a unitary representation
of `G`. Here `G` is a compact group such that the maps `G → G/H` have local sections, for example a
compact Lie group. -/
theorem IsTrivialOver.exists_representationMap {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X}
    {U : SubMulAction G X} (hE : E.IsTrivialOver U)
    (hG : ∀ H : Subgroup G, IsClosed (H : Set G) → HasLocalSection H) :
    ∃ (n : ℕ) (π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n)))
      (T : (E.restrict U).RepresentationMap π), Continuous π ∧ ContRepresentation.IsUnitary π ∧
        T.IsFibrewiseInjective := by
  obtain ⟨H, hH, _, E₀, f, ⟨i⟩⟩ := hE
  obtain ⟨n, π, T, hπ, hu, hT⟩ := exists_representationMap_cosets hH (hG H hH) E₀
  exact ⟨n, π, _, hπ, hu, (hT.compMap (E₀.continuous_inducedTo f) (E₀.linearEquivAt_inducedTo f)
    (E₀.inducedTo_smul f)).compMap (continuous_total i.hom) (linearEquivAt_iso i)
      (total_smul i.hom)⟩

end Compact

end EquivariantVectorBundle

end TopComb
