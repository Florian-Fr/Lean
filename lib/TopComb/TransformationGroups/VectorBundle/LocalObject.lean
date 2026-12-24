module

public import TopComb.TransformationGroups.VectorBundle.Induction
public import Mathlib.Topology.PartitionOfUnity

/-!
# Locally trivial equivariant vector bundles

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section I.9, pp. 67 and 70.

* `EquivariantVectorBundle.localObject`: for a subgroup `H` of `G` such that `G → G/H` has a local
  section and a representation `V` of `H`, the `G`-vector bundle `G ×_H V → G/H`. Its total space is
  `G ×_H V` (`localObjectHomeomorph`).
* `EquivariantVectorBundle.localObjectIso`: every `G`-vector bundle over `G/H` is isomorphic to
  `G ×_H V`, for the fibre `V` over `eH`.
* `EquivariantVectorBundle.IsTrivialOver`, `IsLocallyTrivial`, `IsFiniteType`, `IsNumerable`: the
  local triviality conditions of Definition I.(9.1).
* `EquivariantVectorBundle.IsLocalObjectIso`: isomorphisms `G ×_H V ≅ G ×_K W` of bundles;
  they are the maps `[g, v] ↦ [g a, L v]` with `a⁻¹ H a = K` and `L(h v) = (a⁻¹ h a) L(v)`
  (`IsLocalObjectIso.conj`, `exists_isLocalObjectIso`, display I.(9.8)).
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory Function MulAction

namespace TopComb

universe u u' v w t

open LinearBundle TwistedProduct

/-! ### Representations as spaces -/

section RepresentationSpace

variable {𝕜 K V : Type*} [Field 𝕜] [Group K] [AddCommGroup V] [Module 𝕜 V]

/-- The space `V` of a representation `ρ` of `K`, with the action of `K` given by `ρ`. -/
def RepresentationSpace (_ρ : Representation 𝕜 K V) : Type _ :=
  V

variable (ρ : Representation 𝕜 K V)

instance : AddCommGroup (RepresentationSpace ρ) := inferInstanceAs (AddCommGroup V)
instance : Module 𝕜 (RepresentationSpace ρ) := inferInstanceAs (Module 𝕜 V)
instance [TopologicalSpace V] : TopologicalSpace (RepresentationSpace ρ) :=
  inferInstanceAs (TopologicalSpace V)
instance [TopologicalSpace V] [IsTopologicalAddGroup V] :
    IsTopologicalAddGroup (RepresentationSpace ρ) := inferInstanceAs (IsTopologicalAddGroup V)
instance [TopologicalSpace V] [T2Space V] : T2Space (RepresentationSpace ρ) :=
  inferInstanceAs (T2Space V)
instance [FiniteDimensional 𝕜 V] : FiniteDimensional 𝕜 (RepresentationSpace ρ) :=
  inferInstanceAs (FiniteDimensional 𝕜 V)
instance [TopologicalSpace 𝕜] [TopologicalSpace V] [ContinuousSMul 𝕜 V] :
    ContinuousSMul 𝕜 (RepresentationSpace ρ) := inferInstanceAs (ContinuousSMul 𝕜 V)

/-- The linear identification of `RepresentationSpace ρ` with `V`. -/
def RepresentationSpace.equiv : RepresentationSpace ρ ≃ₗ[𝕜] V :=
  .refl 𝕜 V

instance : DistribMulAction K (RepresentationSpace ρ) where
  smul k v := (RepresentationSpace.equiv ρ).symm (ρ k (RepresentationSpace.equiv ρ v))
  one_smul v := by
    change ρ 1 v = v
    rw [map_one]
    rfl
  mul_smul k l v := by
    change ρ (k * l) v = ρ k (ρ l v)
    rw [map_mul]
    rfl
  smul_zero k := map_zero (ρ k)
  smul_add k := map_add (ρ k)

theorem RepresentationSpace.equiv_smul (k : K) (v : RepresentationSpace ρ) :
    RepresentationSpace.equiv ρ (k • v) = ρ k (RepresentationSpace.equiv ρ v) :=
  rfl

instance : SMulCommClass K 𝕜 (RepresentationSpace ρ) :=
  ⟨fun k c v => map_smul (ρ k) c v⟩

end RepresentationSpace

namespace EquivariantVectorBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G : Type t} [Group G]
  [TopologicalSpace G]

/-! ### Induced bundles along `G`-maps -/

section Induced

variable {X : Type u} [TopologicalSpace X] [MulAction G X] {Y : Type u'} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y]

/-- The `G`-vector bundle `f*E` over `Y` induced from the `G`-vector bundle `E` over `X` along a
`G`-map `f : Y → X`. -/
def induced (f : EquivariantMap G Y X) (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) :
    EquivariantVectorBundle.{u', v, w, t} 𝕜 G Y :=
  E.pullback (MonoidHom.id G) continuous_id f.toContinuousMap f.map_smul'

/-- The bundle map `f*E → E` over `f`. -/
def inducedTo (f : EquivariantMap G Y X) (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)
    (e : (E.induced f).Total) : E.Total :=
  E.pullbackTo (MonoidHom.id G) continuous_id f.toContinuousMap f.map_smul' e

variable (f : EquivariantMap G Y X) (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)

@[simp]
theorem proj_inducedTo (e : (E.induced f).Total) : (E.inducedTo f e).proj = f e.proj :=
  rfl

@[simp]
theorem inducedTo_smul (g : G) (e : (E.induced f).Total) :
    E.inducedTo f (g • e) = g • E.inducedTo f e :=
  E.pullbackTo_smul (MonoidHom.id G) continuous_id f.toContinuousMap f.map_smul' g e

theorem continuous_inducedTo : Continuous (E.inducedTo f) :=
  E.continuous_pullbackTo (MonoidHom.id G) continuous_id f.toContinuousMap f.map_smul'

theorem linearEquivAt_inducedTo (y : Y) : LinearEquivAt 𝕜 (E.inducedTo f) y (f y) :=
  E.linearEquivAt_pullbackTo (MonoidHom.id G) continuous_id f.toContinuousMap f.map_smul' y

/-- The point of `f*E` over `y` defined by a point of `E` over `f y`. -/
def toInduced (y : Y) (e : E.Total) (h : e.proj = f y) : (E.induced f).Total :=
  E.toPullback (MonoidHom.id G) continuous_id f.toContinuousMap f.map_smul' y e h

@[simp]
theorem proj_toInduced (y : Y) (e : E.Total) (h : e.proj = f y) :
    (E.toInduced f y e h).proj = y :=
  rfl

@[simp]
theorem inducedTo_toInduced (y : Y) (e : E.Total) (h : e.proj = f y) :
    E.inducedTo f (E.toInduced f y e h) = e :=
  E.pullbackTo_toPullback (MonoidHom.id G) continuous_id f.toContinuousMap f.map_smul' y e h

variable {f E}

theorem induced_ext {e e' : (E.induced f).Total} (h : e.proj = e'.proj)
    (h' : E.inducedTo f e = E.inducedTo f e') : e = e' :=
  pullback_ext continuous_id f.map_smul' h h'

theorem continuous_induced_iff {Z : Type*} [TopologicalSpace Z] {T : Z → (E.induced f).Total} :
    Continuous T ↔ Continuous (fun z => (T z).proj) ∧ Continuous fun z => E.inducedTo f (T z) :=
  continuous_pullback_iff continuous_id f.map_smul'

variable (f) in
/-- A `G`-equivariant bundle map `F → E` over the `G`-map `f : Y → X` which is an isomorphism on
each fibre exhibits `F` as `f*E`. -/
def isoInduced {F : EquivariantVectorBundle.{u', v, w, t} 𝕜 G Y} (T : F.Total → E.Total)
    (hT : Continuous T) (h : ∀ y, LinearEquivAt 𝕜 T y (f y))
    (hG : ∀ (g : G) (e : F.Total), T (g • e) = g • T e) : F ≅ E.induced f :=
  isoPullback (φ := MonoidHom.id G) (f := f.toContinuousMap) continuous_id f.map_smul' T hT h hG

@[simp]
theorem inducedTo_total_isoInduced {F : EquivariantVectorBundle.{u', v, w, t} 𝕜 G Y}
    (T : F.Total → E.Total) (hT : Continuous T) (h : ∀ y, LinearEquivAt 𝕜 T y (f y))
    (hG : ∀ (g : G) (e : F.Total), T (g • e) = g • T e) (e : F.Total) :
    E.inducedTo f (total (isoInduced f T hT h hG).hom e) = T e :=
  pullbackTo_total_isoPullback (φ := MonoidHom.id G) (f := f.toContinuousMap) continuous_id
    f.map_smul' T hT h hG e

/-- Isomorphic bundles have isomorphic induced bundles. -/
def inducedIso (f : EquivariantMap G Y X) {E E' : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X}
    (i : E ≅ E') : E.induced f ≅ E'.induced f :=
  (pullbackFunctor (MonoidHom.id G) continuous_id f.toContinuousMap f.map_smul').mapIso i

/-- `g*(f*E) = (f g)*E`. -/
def inducedInduced {Z : Type*} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    (f : EquivariantMap G Y X) (g : EquivariantMap G Z Y) (h : EquivariantMap G Z X)
    (hh : ∀ z, h z = f (g z)) (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) :
    (E.induced f).induced g ≅ E.induced h :=
  isoInduced h (fun e => E.inducedTo f ((E.induced f).inducedTo g e))
    ((E.continuous_inducedTo f).comp ((E.induced f).continuous_inducedTo g))
    (fun z => by
      rw [hh]
      exact (E.linearEquivAt_inducedTo f (g z)).comp ((E.induced f).linearEquivAt_inducedTo g z))
    fun a e => by rw [inducedTo_smul, inducedTo_smul]

variable [ContinuousSMul G X]

/-- The inclusion of a `G`-subspace. -/
def subspaceInclusion (U : SubMulAction G X) : EquivariantMap G U X :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ => rfl⟩

omit [TopologicalSpace G] [ContinuousSMul G X] in
@[simp]
theorem subspaceInclusion_apply (U : SubMulAction G X) (x : U) : subspaceInclusion U x = x :=
  rfl

/-- The restriction `E_U` of a `G`-vector bundle to a `G`-subspace `U`. -/
abbrev restrict (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) (U : SubMulAction G X) :
    EquivariantVectorBundle.{u, v, w, t} 𝕜 G U :=
  E.induced (subspaceInclusion U)

end Induced

/-! ### The local objects `G ×_H V` -/

section LocalObject

variable [IsTopologicalGroup G] {H : Subgroup G}

variable (H) in
/-- The `G`-map `G/H → G ×_H {*}`, `g H ↦ [g, *]`. -/
def cosetsToTwistedProduct : EquivariantMap G (G ⧸ H) (TwistedProduct H PUnit.{t + 1}) where
  toFun := Quotient.lift (fun g : G => (mk g PUnit.unit : TwistedProduct H PUnit.{t + 1}))
    fun a b hab => by
      have h : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.1 hab
      exact mk_eq_mk_iff.2 ⟨⟨_, h⟩, by simp, rfl⟩
  continuous_toFun := continuous_quot_lift _ (continuous_mk'.comp (.prodMk_left _))
  map_smul' g q := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    exact (smul_mk (H := H) g a PUnit.unit).symm

theorem cosetsToTwistedProduct_coe (g : G) :
    cosetsToTwistedProduct H (g : G ⧸ H) = mk g PUnit.unit :=
  rfl

variable (V : Type v) [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]
  [DistribMulAction H V] [SMulCommClass H 𝕜 V] [ContinuousSMul H V]

variable (𝕜 H) in
/-- The total space of the bundle `V → {*}` is `V`. -/
def pointHomeomorph : (trivial 𝕜 H PUnit.{t + 1} V).Total ≃ₜ V :=
  (trivialHomeomorph 𝕜 PUnit V).trans (Homeomorph.punitProd V)

omit [IsTopologicalGroup G] in
theorem pointHomeomorph_smul (h : H) (e : (trivial 𝕜 H PUnit.{t + 1} V).Total) :
    pointHomeomorph 𝕜 H V (h • e) = h • pointHomeomorph 𝕜 H V e :=
  rfl

variable (𝕜) in
/-- **The local object** `G ×_H V → G/H`, `[g, v] ↦ g H`, of a representation `V` of the
subgroup `H`, for `H` such that `G → G/H` has a local section (tom Dieck, *Transformation Groups*,
p. 67). -/
abbrev localObject (hs : HasLocalSection H) : EquivariantVectorBundle.{t, v, w, t} 𝕜 G (G ⧸ H) :=
  ((trivial 𝕜 H PUnit.{t + 1} V).induce hs).induced (cosetsToTwistedProduct H)

variable (hs : HasLocalSection H)

variable (𝕜) in
/-- The total space of `localObject 𝕜 V hs` is `G ×_H V`. -/
def localObjectHomeomorph : (localObject 𝕜 V hs).Total ≃ₜ TwistedProduct H V where
  toFun e := mapHomeomorph (pointHomeomorph 𝕜 H V) (pointHomeomorph_smul V)
    (induceHomeomorph _ hs (inducedTo _ _ e))
  invFun z := toInduced _ _ (TwistedProduct.twistedProj z) ((induceHomeomorph _ hs).symm
    ((mapHomeomorph (pointHomeomorph 𝕜 H V) (pointHomeomorph_smul V)).symm z)) (by
      rw [proj_induceHomeomorph_symm]
      obtain ⟨z, rfl⟩ :=
        (mapHomeomorph (pointHomeomorph 𝕜 H V) (pointHomeomorph_smul V)).surjective z
      rw [Homeomorph.symm_apply_apply]
      obtain ⟨g, e, rfl⟩ := mk_surjective z
      rw [induceProj_mk, mapHomeomorph_mk, TwistedProduct.twistedProj_mk]
      rfl)
  left_inv e := by
    refine induced_ext ?_ (by simp)
    rw [proj_toInduced]
    obtain ⟨z, hz⟩ : ∃ z, z = induceHomeomorph _ hs (inducedTo _ _ e) := ⟨_, rfl⟩
    have h1 := induceProj_induceHomeomorph _ hs (inducedTo _ _ e)
    rw [← hz, proj_inducedTo] at h1
    beta_reduce
    rw [← hz]
    obtain ⟨g, p, rfl⟩ := mk_surjective z
    obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective e.proj
    rw [← hg'] at h1 ⊢
    rw [induceProj_mk, cosetsToTwistedProduct_coe] at h1
    obtain ⟨h, hh, -⟩ := mk_eq_mk_iff.1 h1
    rw [mapHomeomorph_mk, TwistedProduct.twistedProj_mk, hh, QuotientGroup.eq]
    simp
  right_inv z := by simp
  continuous_toFun := (Homeomorph.continuous _).comp
    ((Homeomorph.continuous _).comp (continuous_inducedTo _ _))
  continuous_invFun := by
    refine continuous_induced_iff.2 ⟨TwistedProduct.continuous_twistedProj, ?_⟩
    simp only [inducedTo_toInduced]
    exact (Homeomorph.continuous _).comp (Homeomorph.continuous _)

theorem localObjectHomeomorph_smul (g : G) (e : (localObject 𝕜 V hs).Total) :
    localObjectHomeomorph 𝕜 V hs (g • e) = g • localObjectHomeomorph 𝕜 V hs e := by
  change mapHomeomorph _ _ (induceHomeomorph _ hs (inducedTo _ _ (g • e))) = _
  rw [inducedTo_smul, induceHomeomorph_smul]
  exact TwistedProduct.map_smul _ _ _ _

theorem localObjectHomeomorph_symm_smul (g : G) (z : TwistedProduct H V) :
    (localObjectHomeomorph 𝕜 V hs).symm (g • z) = g • (localObjectHomeomorph 𝕜 V hs).symm z := by
  rw [Homeomorph.symm_apply_eq, localObjectHomeomorph_smul, Homeomorph.apply_symm_apply]

/-- The homeomorphism `localObjectHomeomorph` lies over `G/H`. -/
theorem proj_localObjectHomeomorph_symm (z : TwistedProduct H V) :
    ((localObjectHomeomorph 𝕜 V hs).symm z).proj = TwistedProduct.twistedProj z :=
  rfl

theorem twistedProj_localObjectHomeomorph (e : (localObject 𝕜 V hs).Total) :
    TwistedProduct.twistedProj (localObjectHomeomorph 𝕜 V hs e) = e.proj := by
  rw [← proj_localObjectHomeomorph_symm (𝕜 := 𝕜) V hs, Homeomorph.symm_apply_apply]

/-- The linear structure of `G ×_H V`: the map `v ↦ [g, v]` is a linear isomorphism from `V` to the
fibre over `g H`. -/
theorem exists_localObject_fiber (g : G) :
    ∃ L : V ≃ₗ[𝕜] (localObject 𝕜 V hs).Fiber (g : G ⧸ H),
      ∀ v, (localObjectHomeomorph 𝕜 V hs).symm (mk g v) = ⟨(g : G ⧸ H), L v⟩ := by
  obtain ⟨L, hL⟩ := linearEquivAt_induce (trivial 𝕜 H PUnit.{t + 1} V) hs g PUnit.unit
  obtain ⟨M, hM⟩ := linearEquivAt_inducedTo (cosetsToTwistedProduct H)
    ((trivial 𝕜 H PUnit.{t + 1} V).induce hs) (g : G ⧸ H)
  let L' : V ≃ₗ[𝕜] ((trivial 𝕜 H PUnit.{t + 1} V).induce hs).Fiber (mk g PUnit.unit) := L
  refine ⟨L'.trans M.symm, fun v => induced_ext (TwistedProduct.twistedProj_mk g v) ?_⟩
  refine Eq.trans ?_ (hM _).symm
  refine Eq.trans ?_ (congrArg (TotalSpace.mk _) (M.apply_symm_apply (L' v)).symm)
  refine Eq.trans ?_ (hL v)
  refine (inducedTo_toInduced (cosetsToTwistedProduct H)
    ((trivial 𝕜 H PUnit.{t + 1} V).induce hs) _ _ _).trans
      (congrArg (induceHomeomorph _ hs).symm ?_)
  rw [Homeomorph.symm_apply_eq, mapHomeomorph_mk]
  rfl

end LocalObject

/-! ### Isomorphisms of local objects -/

section LocalObjectIso

variable [IsTopologicalGroup G] {H K : Subgroup G}
  {V : Type v} [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]
  [DistribMulAction H V] [SMulCommClass H 𝕜 V] [ContinuousSMul H V]
  {W : Type v} [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [ContinuousSMul 𝕜 W] [T2Space W] [FiniteDimensional 𝕜 W]
  [DistribMulAction K W] [SMulCommClass K 𝕜 W] [ContinuousSMul K W]
  (hH : HasLocalSection H) (hK : HasLocalSection K)

variable (𝕜) in
/-- An isomorphism of bundles `G ×_H V → G ×_K W`: a `G`-homeomorphism which maps the fibre over
each `x ∈ G/H` by a linear isomorphism onto the fibre over some point of `G/K`. -/
def IsLocalObjectIso (Φ : TwistedProduct H V ≃ₜ TwistedProduct K W) : Prop :=
  (∀ (g : G) z, Φ (g • z) = g • Φ z) ∧ ∀ x : G ⧸ H, ∃ y : G ⧸ K,
    LinearEquivAt 𝕜 (fun e : (localObject 𝕜 V hH).Total =>
      (localObjectHomeomorph 𝕜 W hK).symm (Φ (localObjectHomeomorph 𝕜 V hH e))) x y

/-- A `G`-homeomorphism `Φ : G ×_H V → G ×_K W` is an isomorphism of bundles if and only if
`Φ [e, v] = [a, L v]` for some `a ∈ G` and a linear isomorphism `L`. -/
theorem isLocalObjectIso_iff_exists (Φ : TwistedProduct H V ≃ₜ TwistedProduct K W) :
    IsLocalObjectIso 𝕜 hH hK Φ ↔ (∀ (g : G) z, Φ (g • z) = g • Φ z) ∧
      ∃ (a : G) (L : V ≃ₗ[𝕜] W), ∀ v, Φ (mk 1 v) = mk a (L v) := by
  refine and_congr_right fun hG => ⟨fun h => ?_, ?_⟩
  · obtain ⟨y, M, hM⟩ := h ((1 : G) : G ⧸ H)
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨L₁, hL₁⟩ := exists_localObject_fiber (𝕜 := 𝕜) V hH 1
    obtain ⟨L₂, hL₂⟩ := exists_localObject_fiber (𝕜 := 𝕜) W hK a
    refine ⟨a, (L₁.trans M).trans L₂.symm, fun v => ?_⟩
    have h1 := hM (L₁ v)
    rw [← hL₁] at h1
    beta_reduce at h1
    rw [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_eq] at h1
    rw [h1, ← Homeomorph.eq_symm_apply, hL₂]
    simp
  · rintro ⟨a, L, hL⟩ x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨L₁, hL₁⟩ := exists_localObject_fiber (𝕜 := 𝕜) V hH g
    obtain ⟨L₂, hL₂⟩ := exists_localObject_fiber (𝕜 := 𝕜) W hK (g * a)
    refine ⟨((g * a : G) : G ⧸ K), (L₁.symm.trans L).trans L₂, fun v => ?_⟩
    have h1 := hL₁ (L₁.symm v)
    rw [L₁.apply_symm_apply, Homeomorph.symm_apply_eq] at h1
    beta_reduce
    rw [← h1, Homeomorph.symm_apply_eq]
    have h2 : (mk g (L₁.symm v) : TwistedProduct H V) = g • mk 1 (L₁.symm v) := by
      rw [smul_mk, mul_one]
    rw [h2, hG, hL, smul_mk, ← Homeomorph.symm_apply_eq, hL₂]
    simp

/-- **Display I.(9.8)** of tom Dieck, *Transformation Groups*, first half: if the isomorphism
`Φ : G ×_H V → G ×_K W` of bundles satisfies `Φ [e, v] = [a, L v]` for all `v`, then `L` is linear,
`a⁻¹ H a = K`, and `L (h v) = (a⁻¹ h a) L v`. -/
theorem IsLocalObjectIso.conj {Φ : TwistedProduct H V ≃ₜ TwistedProduct K W}
    (hΦ : IsLocalObjectIso 𝕜 hH hK Φ) {a : G} {L : V → W} (hL : ∀ v, Φ (mk 1 v) = mk a (L v)) :
    IsLinearMap 𝕜 L ∧ Bijective L ∧ ∃ h : ∀ g : G, g ∈ H ↔ a⁻¹ * g * a ∈ K,
      ∀ (k : H) (v : V), L (k • v) = (⟨a⁻¹ * k * a, (h k).1 k.2⟩ : K) • L v := by
  obtain ⟨hG, b, M, hM⟩ := (isLocalObjectIso_iff_exists hH hK Φ).1 hΦ
  -- compare the two representations of `Φ [e, v]`
  obtain ⟨k, rfl, hk⟩ := mk_eq_mk_iff.1 ((hL 0).symm.trans (hM 0))
  have hLM : ∀ v, L v = k • M v := fun v => by
    refine mk_right_injective (H := K) a ?_
    change mk a (L v) = mk a (k • M v)
    rw [← hL, hM, mk_mul_smul]
  have hmem : ∀ g : G, g ∈ H → a⁻¹ * g * a ∈ K := fun g hg => by
    have h1 : (mk a (L ((⟨g, hg⟩ : H) • 0)) : TwistedProduct K W) = mk (g * a) (L 0) := by
      rw [← hL, mk_one_smul, hG, hL, smul_mk]
    obtain ⟨l, hl, -⟩ := mk_eq_mk_iff.1 h1
    rw [mul_assoc, hl, inv_mul_cancel_left]
    exact l.2
  refine ⟨⟨fun v w => by simp [hLM], fun c v => by
    rw [hLM, hLM, _root_.map_smul, smul_comm]⟩, ?_, ?_, ?_⟩
  · have : L = (MulAction.toPerm k : Equiv.Perm W) ∘ M := funext hLM
    rw [this]
    exact (MulAction.toPerm k : Equiv.Perm W).bijective.comp M.bijective
  · refine fun g => ⟨hmem g, fun hg => ?_⟩
    obtain ⟨v, hv⟩ := (MulAction.toPerm k : Equiv.Perm W).bijective.comp M.bijective |>.surjective
      ((⟨_, hg⟩ : K) • L 0)
    have hv' : L v = (⟨_, hg⟩ : K) • L 0 := (hLM v).trans hv
    have h1 : Φ (mk 1 v) = Φ (g • mk 1 0) := by
      rw [hL, hv', ← mk_mul_smul, hG, hL, smul_mk]
      congr 1
      simp [mul_assoc]
    have h2 := Φ.injective h1
    rw [smul_mk, mul_one] at h2
    obtain ⟨l, hl, -⟩ := mk_eq_mk_iff.1 h2
    rw [hl, one_mul]
    exact l.2
  · intro l v
    refine mk_right_injective (H := K) a ?_
    change mk a (L (l • v)) = mk a (_ • L v)
    rw [← hL, mk_one_smul, hG, hL, smul_mk, ← mk_mul_smul]
    congr 1
    simp [mul_assoc]

/-- **Display I.(9.8)** of tom Dieck, *Transformation Groups*, second half: a pair `(a, L)` with
`a⁻¹ H a = K` and `L (h v) = (a⁻¹ h a) L v`, for a linear isomorphism `L : V → W`, defines an
isomorphism of bundles `G ×_H V → G ×_K W`, `[g, v] ↦ [g a, L v]`. -/
theorem exists_isLocalObjectIso (a : G) (L : V ≃ₗ[𝕜] W) (h : ∀ g : G, g ∈ H ↔ a⁻¹ * g * a ∈ K)
    (hL : ∀ (k : H) (v : V), L (k • v) = (⟨a⁻¹ * k * a, (h k).1 k.2⟩ : K) • L v) :
    ∃ Φ : TwistedProduct H V ≃ₜ TwistedProduct K W,
      IsLocalObjectIso 𝕜 hH hK Φ ∧ ∀ g v, Φ (mk g v) = mk (g * a) (L v) := by
  have hLc : Continuous L := L.toLinearMap.continuous_of_finiteDimensional
  have hLc' : Continuous L.symm := L.symm.toLinearMap.continuous_of_finiteDimensional
  have h' : ∀ k : K, a * k * a⁻¹ ∈ H := fun k => by
    rw [h]
    simp [mul_assoc]
  let F : TwistedProduct H V → TwistedProduct K W :=
    lift (fun g v => mk (g * a) (L v)) fun g k v => by
      rw [hL, ← mk_mul_smul]
      congr 1
      simp [mul_assoc]
  let F' : TwistedProduct K W → TwistedProduct H V :=
    lift (fun g w => mk (g * a⁻¹) (L.symm w)) fun g k w => by
      have h1 : L.symm (k • w) = (⟨a * k * a⁻¹, h' k⟩ : H) • L.symm w := by
        rw [L.symm_apply_eq, hL, L.apply_symm_apply]
        congr 1
        apply Subtype.ext
        simp [mul_assoc]
      rw [h1, ← mk_mul_smul]
      congr 1
      simp [mul_assoc]
  have hF : ∀ g v, F (mk g v) = mk (g * a) (L v) := fun g v => lift_mk _ _ _ _
  have hF' : ∀ g w, F' (mk g w) = mk (g * a⁻¹) (L.symm w) := fun g w => lift_mk _ _ _ _
  let Φ : TwistedProduct H V ≃ₜ TwistedProduct K W :=
    { toFun := F
      invFun := F'
      left_inv := ind fun g v => by simp [hF, hF']
      right_inv := ind fun g w => by simp [hF, hF']
      continuous_toFun := continuous_lift (continuous_mk'.comp
        ((continuous_fst.mul continuous_const).prodMk (hLc.comp continuous_snd)))
      continuous_invFun := continuous_lift (continuous_mk'.comp
        ((continuous_fst.mul continuous_const).prodMk (hLc'.comp continuous_snd))) }
  have hΦ : ∀ g v, Φ (mk g v) = mk (g * a) (L v) := hF
  refine ⟨Φ, (isLocalObjectIso_iff_exists hH hK Φ).2 ⟨fun g z => ?_, a, L,
    fun v => ?_⟩, hF⟩
  · obtain ⟨g', v, rfl⟩ := mk_surjective z
    rw [smul_mk, hΦ, hΦ, smul_mk, mul_assoc]
  · rw [hΦ, one_mul]

end LocalObjectIso

/-! ### Bundles over `G/H` -/

section Cosets

variable [IsTopologicalGroup G] {H : Subgroup G}
  (E : EquivariantVectorBundle.{t, v, w, t} 𝕜 G (G ⧸ H))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem smul_one_coset (h : H) : H.subtype h • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq]
  simp

/-- The fibre over `e H` of a `G`-vector bundle over `G/H`, considered as a representation
of `H`. -/
abbrev CosetFiber : Type v :=
  RepresentationSpace (E.fiberRep H.subtype ((1 : G) : G ⧸ H) smul_one_coset)

instance : ContinuousSMul H E.CosetFiber :=
  ⟨E.continuous_fiberRep continuous_subtype_val _ _⟩

/-- The point of `E` over `e H` given by a vector of the fibre. -/
def cosetFiberMk (v : E.CosetFiber) : E.Total :=
  ⟨((1 : G) : G ⧸ H), RepresentationSpace.equiv _ v⟩

omit [CompleteSpace 𝕜] [IsTopologicalGroup G] in
theorem cosetFiberMk_smul (h : H) (v : E.CosetFiber) :
    E.cosetFiberMk (h • v) = (h : G) • E.cosetFiberMk v :=
  E.mk_fiberRep H.subtype _ smul_one_coset h _

omit [CompleteSpace 𝕜] [IsTopologicalGroup G] in
theorem continuous_cosetFiberMk : Continuous E.cosetFiberMk :=
  E.continuous_mk _

/-- The canonical map `G ×_H V → E`, `[g, v] ↦ g v`, for the fibre `V` of `E` over `e H`. -/
def cosetMap : TwistedProduct H E.CosetFiber → E.Total :=
  lift (fun g v => g • E.cosetFiberMk v) fun g h v => by rw [cosetFiberMk_smul, mul_smul]

omit [CompleteSpace 𝕜] [IsTopologicalGroup G] in
@[simp]
theorem cosetMap_mk (g : G) (v : E.CosetFiber) : E.cosetMap (mk g v) = g • E.cosetFiberMk v :=
  lift_mk _ _ _ _

omit [CompleteSpace 𝕜] in
theorem continuous_cosetMap : Continuous E.cosetMap :=
  continuous_lift (continuous_fst.smul (E.continuous_cosetFiberMk.comp continuous_snd))

/-- **`G`-vector bundles over `G/H` are local objects** (tom Dieck, *Transformation Groups*, pp. 67
and 70): for the fibre `V` of `E` over `e H`, the canonical map `G ×_H V → E`, `[g, v] ↦ g v`, is an
isomorphism of `G`-vector bundles. -/
def localObjectIso (hs : HasLocalSection H) : localObject 𝕜 E.CosetFiber hs ≅ E :=
  isoMk (fun e => E.cosetMap (localObjectHomeomorph 𝕜 _ hs e))
    (E.continuous_cosetMap.comp (Homeomorph.continuous _))
    (fun q => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨L, hL⟩ := exists_localObject_fiber (𝕜 := 𝕜) E.CosetFiber hs g
      obtain ⟨M, hM⟩ := E.linearEquivAt_smul_of_eq (g := g) (x := ((1 : G) : G ⧸ H))
        (y := (g : G ⧸ H)) (by rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one])
      refine ⟨L.symm.trans ((RepresentationSpace.equiv _).trans M), fun v => ?_⟩
      have h1 := hL (L.symm v)
      rw [L.apply_symm_apply, Homeomorph.symm_apply_eq] at h1
      change E.cosetMap (localObjectHomeomorph 𝕜 _ hs _) = _
      refine (congrArg E.cosetMap h1.symm).trans ?_
      rw [cosetMap_mk]
      exact hM _)
    fun g e => by
      rw [localObjectHomeomorph_smul]
      obtain ⟨g', v, h⟩ := mk_surjective (localObjectHomeomorph 𝕜 _ hs e)
      rw [← h, smul_mk, cosetMap_mk, cosetMap_mk, mul_smul]

theorem total_localObjectIso (hs : HasLocalSection H) (g : G) (v : E.CosetFiber) :
    total (E.localObjectIso hs).hom ((localObjectHomeomorph 𝕜 _ hs).symm (mk g v)) =
      g • E.cosetFiberMk v := by
  rw [localObjectIso, total_isoMk_hom, Homeomorph.apply_symm_apply, cosetMap_mk]

/-- The canonical map `G ×_H V → E` is a homeomorphism. -/
theorem isHomeomorph_cosetMap (hs : HasLocalSection H) : IsHomeomorph E.cosetMap := by
  have h : E.cosetMap = ((localObjectHomeomorph 𝕜 _ hs).symm.trans
      (totalHomeomorph (E.localObjectIso hs))) := by
    ext1 z
    obtain ⟨g, v, rfl⟩ := mk_surjective z
    rw [cosetMap_mk, Homeomorph.trans_apply, totalHomeomorph_apply, total_localObjectIso]
  rw [h]
  exact Homeomorph.isHomeomorph _

end Cosets

/-! ### Local triviality -/

section LocallyTrivial

variable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)

/-- The `G`-vector bundle `E` over `X` is **trivial over** the `G`-subset `U` if its restriction to
`U` is induced, along a `G`-map `U → G/H`, from a `G`-vector bundle over a homogeneous space `G/H`,
`H` a closed subgroup (tom Dieck, *Transformation Groups*, Definition I.(9.1)). The bundles over
`G/H` are the local objects `G ×_H V`, see `localObjectIso` and `isTrivialOver_iff_localObject`. -/
def IsTrivialOver (U : SubMulAction G X) : Prop :=
  ∃ (H : Subgroup G) (_ : IsClosed (H : Set G)) (_ : ContinuousSMul G (G ⧸ H))
    (E₀ : EquivariantVectorBundle.{t, v, w, t} 𝕜 G (G ⧸ H)) (f : EquivariantMap G U (G ⧸ H)),
      Nonempty (E.restrict U ≅ E₀.induced f)

/-- A `G`-vector bundle over `X` is **locally trivial** if every point has a `G`-invariant
neighbourhood over which the bundle is trivial (tom Dieck, *Transformation Groups*,
Definition I.(9.1)). -/
def IsLocallyTrivial : Prop :=
  ∀ x : X, ∃ U : SubMulAction G X, (U : Set X) ∈ 𝓝 x ∧ E.IsTrivialOver U

/-- A `G`-vector bundle over `X` is of **finite type** if it is trivial over the sets of a finite
open covering of `X` by `G`-subsets (tom Dieck, *Transformation Groups*, Definition I.(9.1)). -/
def IsFiniteType : Prop :=
  ∃ (n : ℕ) (U : Fin n → SubMulAction G X), (∀ j, IsOpen (U j : Set X)) ∧
    (⋃ j, (U j : Set X)) = univ ∧ ∀ j, E.IsTrivialOver (U j)

/-- A `G`-vector bundle over `X` is **numerable** if it is trivial over the sets of a `G`-numerable
covering of `X`: an open covering `(U_j)` by `G`-subsets with a locally finite partition of unity
`(t_j)` by `G`-invariant functions such that `t_j⁻¹ ]0, 1] ⊆ U_j` (tom Dieck, *Transformation
Groups*, Definition I.(9.1) and p. 47). -/
def IsNumerable : Prop :=
  ∃ (J : Type u) (U : J → SubMulAction G X) (t : PartitionOfUnity J X),
    (∀ j, IsOpen (U j : Set X)) ∧ (∀ j, support (t j) ⊆ U j) ∧
      (∀ j (g : G) (x : X), t j (g • x) = t j x) ∧ ∀ j, E.IsTrivialOver (U j)

variable {E}

/-- Triviality over `U` passes to the `G`-subsets of `U`. -/
theorem IsTrivialOver.mono {U V : SubMulAction G X} (hV : E.IsTrivialOver V) (h : U ≤ V) :
    E.IsTrivialOver U := by
  obtain ⟨H, hH, hc, E₀, f, ⟨i⟩⟩ := hV
  let j : EquivariantMap G U V :=
    ⟨⟨fun x => ⟨x, h x.2⟩, continuous_subtype_val.subtype_mk _⟩, fun _ _ => rfl⟩
  exact ⟨H, hH, hc, E₀, f.comp j, ⟨(inducedInduced (subspaceInclusion V) j _
    (fun _ => rfl) E).symm ≪≫ inducedIso j i ≪≫ inducedInduced f j _ (fun _ => rfl) E₀⟩⟩

/-- Triviality over `U` is invariant under isomorphisms. -/
theorem IsTrivialOver.of_iso {E' : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} (i : E ≅ E')
    {U : SubMulAction G X} (hU : E.IsTrivialOver U) : E'.IsTrivialOver U := by
  obtain ⟨H, hH, hc, E₀, f, ⟨j⟩⟩ := hU
  exact ⟨H, hH, hc, E₀, f, ⟨(inducedIso _ i).symm ≪≫ j⟩⟩

theorem IsFiniteType.isLocallyTrivial (h : E.IsFiniteType) : E.IsLocallyTrivial := fun x => by
  obtain ⟨n, U, hU, hcov, ht⟩ := h
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ x)
  exact ⟨U j, (hU j).mem_nhds hj, ht j⟩

theorem IsNumerable.isLocallyTrivial (h : E.IsNumerable) : E.IsLocallyTrivial := fun x => by
  obtain ⟨J, U, t, hU, hs, -, ht⟩ := h
  obtain ⟨j, hj⟩ := t.exists_pos (mem_univ x)
  exact ⟨U j, (hU j).mem_nhds (hs j hj.ne'), ht j⟩

/-- If `G → G/H` has a local section for every closed subgroup `H`, as for compact Lie groups, `E`
is trivial over `U` if and only if `E_U` is induced from a local object `G ×_H V → G/H`, `V` a
representation of a closed subgroup `H`. -/
theorem isTrivialOver_iff_localObject [IsTopologicalGroup G]
    (hG : ∀ H : Subgroup G, IsClosed (H : Set G) → HasLocalSection H) {U : SubMulAction G X} :
    E.IsTrivialOver U ↔ ∃ (H : Subgroup G) (hH : IsClosed (H : Set G)) (V : Type v)
      (_ : AddCommGroup V) (_ : Module 𝕜 V) (_ : TopologicalSpace V) (_ : IsTopologicalAddGroup V)
      (_ : ContinuousSMul 𝕜 V) (_ : T2Space V) (_ : FiniteDimensional 𝕜 V)
      (_ : DistribMulAction H V) (_ : SMulCommClass H 𝕜 V) (_ : ContinuousSMul H V)
      (f : EquivariantMap G U (G ⧸ H)),
        Nonempty (E.restrict U ≅ (localObject 𝕜 V (hG H hH)).induced f) := by
  constructor
  · rintro ⟨H, hH, -, E₀, f, ⟨i⟩⟩
    exact ⟨H, hH, E₀.CosetFiber, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, f,
      ⟨i ≪≫ inducedIso f (E₀.localObjectIso (hG H hH)).symm⟩⟩
  · rintro ⟨H, hH, V, _, _, _, _, _, _, _, _, _, _, f, ⟨i⟩⟩
    exact ⟨H, hH, inferInstance, _, f, ⟨i⟩⟩

end LocallyTrivial

end EquivariantVectorBundle

end TopComb
