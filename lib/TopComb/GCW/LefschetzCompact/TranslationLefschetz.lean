module

public import TopComb.GCW.LefschetzCompact.SingularLefschetz
public import TopComb.EulerCharacteristic.TorusAction
public import TopComb.TransformationGroups.OrbitFundamentalGroup
public import TopComb.TransformationGroups.ToralFixedSets
public import TopComb.TransformationGroups.ToralSubgroups
public import Mathlib.Algebra.Group.Shrink

@[expose] public section

/-!
# Lefschetz numbers of translations for compact Lie groups

Let the compact Lie group `G` act on a compact `G`-ENR `X`. For `g ∈ G` with the closed subgroup
`S = closure ⟨g⟩`, the Lefschetz number of the translation `l_g` in singular homology with
coefficients in a field of characteristic zero is
`L(l_g) = χ(X^g) = χ(X^S)` (`IsGENR.lefschetzNumber_smul_compactLie`,
`eulerChar_fixedSubMulAction_closure`).

The group `S` is compact and commutative, and `g = t s` with `t ∈ S` of finite order and `s` in the
identity component `S₀`, a torus. The translations by `g` and by `t` are homotopic, so that
`L(l_g) = L(l_t) = χ(X^t)` by the theorem for finite groups, and `χ(X^t) = χ((X^t)^{S₀}) = χ(X^g)`
since the Euler characteristic of the fixed point set of a torus action is that of the space.

See T. tom Dieck, *Transformation Groups*, IV (2.6).
-/

noncomputable section

open Set Topology MulAction TauCeti TopComb.Cech

universe u v

namespace TopComb

section Homotopy

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyPathConnectedSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X]

/-- **Translations by elements of one component are homotopic**: if `s` lies in the identity
component of the locally path connected group `G`, then the translations by `g` and by `g s` are
homotopic. -/
theorem smulMap_homotopic_mul (g : G) {s : G} (hs : s ∈ connectedComponent (1 : G)) :
    (smulMap g : C(X, X)).Homotopic (smulMap (g * s)) := by
  rw [← pathComponent_eq_connectedComponent] at hs
  obtain ⟨γ⟩ := hs
  exact ⟨{
    toFun := fun p => (g * γ p.1) • p.2
    continuous_toFun := (continuous_const.mul (γ.continuous.comp continuous_fst)).smul
      continuous_snd
    map_zero_left := fun x => by
      change (g * γ 0) • x = g • x
      rw [γ.source, mul_one]
    map_one_left := fun x => by
      change (g * γ 1) • x = (g * s) • x
      rw [γ.target] }⟩

/-- Elements of the identity component act on `X` by maps homotopic to the identity. -/
theorem smulMap_homotopic_id {s : G} (hs : s ∈ connectedComponent (1 : G)) :
    (smulMap s : C(X, X)).Homotopic (ContinuousMap.id X) := by
  have h := smulMap_homotopic_mul (X := X) 1 hs
  rw [one_mul] at h
  refine h.symm.trans ?_
  rw [show (smulMap (1 : G) : C(X, X)) = ContinuousMap.id X from
    ContinuousMap.ext fun x => one_smul G x]

end Homotopy

section Torus

variable {K : Type v} [Group K] [TopologicalSpace K] [IsMulCommutative K] [CompactSpace K]
  [ConnectedSpace K]

/-- **Fixed points of a compact connected commutative Lie group**: if `K` acts on the compact
Hausdorff space `Y` of finite type with finitely many isotropy groups, then `χ(Y^K) = χ(Y)`. -/
theorem eulerChar_fixedPoints_of_connected_comm
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) {Y : Type u} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [MulAction K Y] [ContinuousSMul K Y]
    (hfin : (range fun y : Y => stabilizer K y).Finite) (h : CohomologyFG Y ∅ intCoeff.{u}) :
    eulerChar (fixedPoints K Y) ∅ = eulerChar Y ∅ := by
  obtain ⟨d, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hK
  let _ : MulAction (Fin d → Circle) Y := MulAction.compHom Y e.symm.toMonoidHom
  have hs : ∀ (z : Fin d → Circle) (y : Y), z • y = e.symm z • y := fun _ _ => rfl
  have : ContinuousSMul (Fin d → Circle) Y :=
    ⟨(e.symm.continuous.comp continuous_fst).smul continuous_snd⟩
  have hfin' : (range fun y : Y => stabilizer (Fin d → Circle) y).Finite := by
    refine (hfin.image fun H => H.comap e.symm.toMonoidHom).subset ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨_, ⟨y, rfl⟩, rfl⟩
  have h₂ := (eulerChar_fixedPoints_torus hfin' isClosed_empty (fun g => by simp) h).2
  rw [preimage_empty] at h₂
  have heq : fixedPoints (Fin d → Circle) Y = fixedPoints K Y := by
    ext y
    refine ⟨fun hy k => ?_, fun hy z => hy (e.symm z)⟩
    have := hy (e k)
    rwa [hs, e.symm_apply_apply] at this
  rw [← h₂]
  exact (eulerChar_eq_of_homeomorph (Homeomorph.setCongr heq) rfl).symm

end Torus

section Decomposition

variable {A : Type v} [Group A] [TopologicalSpace A] [IsMulCommutative A] [CompactSpace A]

/-- **Elements of compact commutative Lie groups**: every element `a` is a product `t s` of an
element `t` of finite order and an element `s` of the identity component. -/
theorem exists_isOfFinOrder_mul_mem_component (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)
    (a : A) : ∃ t s : A, a = t * s ∧ IsOfFinOrder t ∧ s ∈ connectedComponent (1 : A) := by
  have := hA.isTopologicalGroup
  have hc : ∀ x y : A, x * y = y * x := fun x y => IsMulCommutative.is_comm.comm x y
  let K := Subgroup.connectedComponentOfOne A
  have hKc : IsClosed (K : Set A) := isClosed_connectedComponent
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  let _ : CommGroup K := { (inferInstance : Group K) with
    mul_comm := fun x y => Subtype.ext (hc x y) }
  obtain ⟨n, hn, hpow⟩ := exists_pow_mem_connectedComponent_one hA a
  obtain ⟨w, hw⟩ := (torus_pow_surjective_and_dense
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hA K hKc)).1 n hn ⟨a ^ n, hpow⟩
  have hw' : (w : A) ^ n = a ^ n := congrArg Subtype.val hw
  refine ⟨a * (w : A)⁻¹, w, (inv_mul_cancel_right a (w : A)).symm, ?_, w.2⟩
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
  rw [(show Commute a (w : A)⁻¹ from hc _ _).mul_pow, inv_pow, hw', mul_inv_cancel]

end Decomposition

section Closure

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type u}
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

/-- An element of `closure ⟨g⟩` fixes every point that is fixed by `g`. -/
theorem smul_eq_of_mem_closure_zpowers {g s : G}
    (hs : s ∈ (Subgroup.zpowers g).topologicalClosure) {x : X} (hx : g • x = x) : s • x = x := by
  have hle : (Subgroup.zpowers g).topologicalClosure ≤ stabilizer G x :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hx)
      (isClosed_eq (continuous_id.smul continuous_const) continuous_const)
  exact hle hs

/-- **`X^g = X^S`** for the closed subgroup `S` generated by `g`; hence `χ(X^g) = χ(X^S)`. -/
theorem eulerChar_fixedSubMulAction_closure (g : G) :
    eulerChar (fixedSubMulAction (Subgroup.zpowers g).topologicalClosure X) ∅ =
      eulerChar (fixedBy X g) ∅ := by
  have heq : (fixedSubMulAction (Subgroup.zpowers g).topologicalClosure X : Set X) =
      fixedBy X g := by
    ext x
    exact ⟨fun hx => hx g (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers g)),
      fun hx s hs => smul_eq_of_mem_closure_zpowers hs hx⟩
  exact eulerChar_eq_of_homeomorph (Homeomorph.setCongr heq) rfl

end Closure

section Main

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **Reduction to elements of finite order**: for `g` in a compact Lie group `G` and a compact
`G`-ENR `X` there is an element `t` of finite order such that the translations by `g` and `t` are
homotopic and `χ(X^t) = χ(X^g)`. -/
theorem IsGENR.exists_isOfFinOrder_homotopic (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [MulAction G X] (h : IsGENR G X)
    [ContinuousConstSMul G X] (g : G) :
    ∃ t : G, IsOfFinOrder t ∧ (smulMap g : C(X, X)).Homotopic (smulMap t) ∧
      eulerChar (fixedBy X t) ∅ = eulerChar (fixedBy X g) ∅ := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  let S := (Subgroup.zpowers g).topologicalClosure
  have hSc : IsClosed (S : Set G) := Subgroup.isClosed_topologicalClosure _
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc.isCompact
  have hS := isFiniteDimRealLieGroup_subgroup_of_isClosed hG S hSc
  have := locallyPathConnectedSpace_of_isFiniteDimRealLieGroup hS
  have hc : ∀ x y : S, x * y = y * x := fun x y => IsMulCommutative.is_comm.comm x y
  let a : S := ⟨g, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers g)⟩
  obtain ⟨t, s, hts, ht, hs⟩ := exists_isOfFinOrder_mul_mem_component hS a
  have hXS : IsGENR S X := h.of_monoidHom S.subtype continuous_subtype_val fun _ _ => rfl
  refine ⟨t, S.subtype.isOfFinOrder ht, ?_, ?_⟩
  · have hH := smulMap_homotopic_mul (X := X) t hs
    rw [← hts] at hH
    exact hH.symm
  -- the identity component `K` of `S` acts on `X^t`
  let K := Subgroup.connectedComponentOfOne S
  have hKc : IsClosed (K : Set S) := isClosed_connectedComponent
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : IsMulCommutative K := ⟨⟨fun x y => Subtype.ext (hc x y)⟩⟩
  let Y : SubMulAction K X :=
    { carrier := fixedBy X t
      smul_mem' := fun k x hx => by
        change t • (k : S) • x = (k : S) • x
        rw [smul_smul, hc, ← smul_smul]
        exact congrArg ((k : S) • ·) hx }
  have hYc : IsClosed (Y : Set X) := isClosed_eq (continuous_const_smul t) continuous_id
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hYc.isCompact
  have hYE : IsENR Y := by
    have heq : (fixedSubMulAction (Subgroup.zpowers t) X : Set X) = Y := by
      ext x
      refine ⟨fun hx => hx t (Subgroup.mem_zpowers t), fun hx => ?_⟩
      have hle : Subgroup.zpowers t ≤ stabilizer S x := Subgroup.zpowers_le.2 hx
      exact fun u hu => hle hu
    exact (hXS.fixedPoints (Subgroup.zpowers t)).isENR.of_homeomorph (Homeomorph.setCongr heq)
  have hfin : (range fun y : Y => stabilizer K y).Finite := by
    refine (hXS.finite_range_stabilizer hS hKc fun x y => Subtype.ext (hc x y)).subset ?_
    rintro _ ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    ext k
    exact ⟨fun hk => Subtype.ext hk, fun hk => congrArg Subtype.val hk⟩
  have key := eulerChar_fixedPoints_of_connected_comm
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hS K hKc) hfin hYE.cohomologyFG
  refine key.symm.trans ?_
  -- `(X^t)^K = X^g`
  have hmem : ∀ y : Y, y ∈ MulAction.fixedPoints K Y ↔ (y : X) ∈ fixedBy X g := by
    intro y
    constructor
    · intro hy
      have h1 : s • (y : X) = y := congrArg Subtype.val (hy ⟨s, hs⟩)
      change a • (y : X) = y
      rw [hts, mul_smul, h1]
      exact y.2
    · intro hy k
      exact Subtype.ext (smul_eq_of_mem_closure_zpowers (k : S).2 hy)
  have hgY : ∀ x ∈ fixedBy X g, x ∈ Y := fun x hx => smul_eq_of_mem_closure_zpowers t.2 hx
  let e : MulAction.fixedPoints K Y ≃ₜ fixedBy X g :=
    { toFun := fun y => ⟨y.1, (hmem y.1).1 y.2⟩
      invFun := fun x => ⟨⟨x, hgY x x.2⟩, (hmem _).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact eulerChar_eq_of_homeomorph e rfl

variable (k : Type) [Field k] [CharZero k]

omit [CompactSpace G] in
/-- **The Lefschetz number of an element of finite order**: `L(l_t) = χ(X^t)` for a compact `G`-ENR
`X` and `t ∈ G` of finite order. -/
theorem IsGENR.lefschetzNumber_smul_of_isOfFinOrder {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (h : IsGENR G X) {t : G} (ht : IsOfFinOrder t) :
    (smulMap t : C(X, X)).lefschetzNumber k = (eulerChar (fixedBy X t) ∅ : k) := by
  have : Finite (Subgroup.zpowers t) := Set.finite_coe_iff.2 (finite_zpowers.2 ht)
  -- a model of the finite group generated by `t` in the lowest universe
  let Z : Type := Shrink.{0} (Subgroup.zpowers t)
  have : Finite Z := Finite.of_equiv _ (equivShrink.{0} (Subgroup.zpowers t))
  let _ : TopologicalSpace Z := ⊥
  have : DiscreteTopology Z := ⟨rfl⟩
  let φ : Z →* G := (Subgroup.zpowers t).subtype.comp (Shrink.mulEquiv).toMonoidHom
  let _ : MulAction Z X := MulAction.compHom X φ
  have : ContinuousConstSMul Z X := ⟨fun z => continuous_const_smul (φ z)⟩
  have hZ : IsGENR Z X := h.of_monoidHom φ continuous_of_discreteTopology fun _ _ => rfl
  let z : Z := Shrink.mulEquiv.symm ⟨t, Subgroup.mem_zpowers t⟩
  have hz : φ z = t := congrArg Subtype.val (Shrink.mulEquiv.apply_symm_apply _)
  have key := hZ.lefschetzNumber_smul_singular k z
  have h1 : (smulMap z : C(X, X)) = smulMap t := ContinuousMap.ext fun x => congrArg (· • x) hz
  have h2 : fixedBy X z = fixedBy X t := by
    ext x
    change φ z • x = x ↔ _
    rw [hz]
    rfl
  rwa [h1, h2] at key

/-- **Lefschetz numbers of translations** (T. tom Dieck, *Transformation Groups*, IV (2.6)): for a
compact Lie group `G`, a compact `G`-ENR `X` and `g ∈ G`, the Lefschetz number
`∑ (-1)ⁱ Tr(g; Hᵢ(X; k))` of the translation by `g` is `χ(X^g)`. -/
theorem IsGENR.lefschetzNumber_smul_compactLie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (h : IsGENR G X) (g : G) :
    (smulMap g : C(X, X)).lefschetzNumber k = (eulerChar (fixedBy X g) ∅ : k) := by
  obtain ⟨t, ht, hH, hχ⟩ := h.exists_isOfFinOrder_homotopic hG g
  rw [ContinuousMap.lefschetzNumber_eq_of_homotopic hH,
    h.lefschetzNumber_smul_of_isOfFinOrder k ht, hχ]

end Main

end TopComb
