module

public import TopComb.KTheory.Basic
public import TopComb.TransformationGroups.BundleGrothendieckGroup.Tensor
public import TopComb.TransformationGroups.SuspensionKTheoryHomotopy
public import TopComb.TransformationGroups.SuspensionKTheorySpace

@[expose] public section

/-!
# `G`-vector bundles over a suspension

Let `G` be a compact Lie group and `X` a compact Hausdorff `G`-space with the unreduced suspension
`SX`. The vertices of `SX` are fixed points, with the inclusions `b₀, b₁ : pt → SX`. For the group
`K_G` of `G`-vector bundles over `𝕜 = ℝ` or `ℂ`, and `R(G) = K_G(pt)`, let
`β = b₁* - b₀* : K_G(SX) → R(G)` and `ε* : R(G) → K_G(X)` the map induced by `ε : X → pt`. Then the
sequence `K_G(SX) → R(G) → K_G(X)` is exact (G. E. Bredon, *Introduction to Compact Transformation
Groups*, Proposition VI.10.1, p. 354).

The composition vanishes by homotopy invariance. For the exactness, let `φ : X × V₀ ≅ X × V₁` be an
isomorphism of `G`-vector bundles over `X`, for representations `V₀`, `V₁`. The images of the
idempotent maps `(v, w) ↦ ((1 - t) v + r φ_x⁻¹ w, r φ_x v + t w)`, `r² = t (1 - t)`, form a
`G`-vector bundle over `SX` with the fibres `V₀` and `V₁` over the vertices.

* `TopComb.EquivariantVectorBundle.PointFiber E`: the fibre of a `G`-vector bundle over a point, as
  a representation, with `TopComb.EquivariantVectorBundle.pointIso`;
* `TopComb.EquivariantVectorBundle.clutchBundle`: the bundle over `SX` defined by an isomorphism
  `X × V₀ ≅ X × V₁`, whose restrictions to the vertices are
  given by `nonempty_clutchBundleBotIso` and `nonempty_clutchBundleTopIso`;
* `TopComb.EquivariantVectorBundle.suspensionBeta`,
  `TopComb.EquivariantVectorBundle.pointPullback`: the homomorphisms `β` and `ε*`;
* `TopComb.EquivariantVectorBundle.exact_suspensionBeta_pointPullback`: exactness.
-/

noncomputable section

open CategoryTheory Function Topology
open Bundle (TotalSpace)
open scoped unitInterval Manifold ContDiff

namespace TopComb

open LinearBundle Algebra

universe u v w t

namespace EquivariantVectorBundle

/-! ### Bundles over a point -/

section Point

variable {𝕜 : Type w} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G]

/-- The fibre of a `G`-vector bundle over a point, with the action of `G`. -/
def PointFiber (E : EquivariantVectorBundle.{0, v, w, t} 𝕜 G PUnit) : Type v :=
  E.Fiber PUnit.unit

variable (E : EquivariantVectorBundle.{0, v, w, t} 𝕜 G PUnit)

instance : AddCommGroup E.PointFiber := inferInstanceAs (AddCommGroup (E.Fiber _))
instance : Module 𝕜 E.PointFiber := inferInstanceAs (Module 𝕜 (E.Fiber _))
instance : TopologicalSpace E.PointFiber := inferInstanceAs (TopologicalSpace (E.Fiber _))
instance : IsTopologicalAddGroup E.PointFiber := inferInstanceAs (IsTopologicalAddGroup (E.Fiber _))
instance : ContinuousSMul 𝕜 E.PointFiber := inferInstanceAs (ContinuousSMul 𝕜 (E.Fiber _))
instance : T2Space E.PointFiber := inferInstanceAs (T2Space (E.Fiber _))
instance : FiniteDimensional 𝕜 E.PointFiber := inferInstanceAs (FiniteDimensional 𝕜 (E.Fiber _))

/-- The representation of `G` on the fibre of a `G`-vector bundle over a point. -/
def pointFiberRep : Representation 𝕜 G E.PointFiber :=
  show Representation 𝕜 G (E.Fiber PUnit.unit) from pointRep E

instance : DistribMulAction G E.PointFiber where
  smul g v := E.pointFiberRep g v
  one_smul v := by
    change E.pointFiberRep 1 v = v
    rw [map_one]
    rfl
  mul_smul g h v := by
    change E.pointFiberRep (g * h) v = E.pointFiberRep g (E.pointFiberRep h v)
    rw [map_mul]
    rfl
  smul_zero g := map_zero (E.pointFiberRep g)
  smul_add g := map_add (E.pointFiberRep g)

instance : SMulCommClass G 𝕜 E.PointFiber := ⟨fun g a v => map_smul (E.pointFiberRep g) a v⟩

/-- The point of the total space of a bundle over a point defined by a point of the fibre. -/
def pointMk (v : E.PointFiber) : E.Total := ⟨PUnit.unit, v⟩

theorem isEmbedding_pointMk : IsEmbedding E.pointMk := E.isEmbedding_mk PUnit.unit

theorem pointMk_smul (g : G) (v : E.PointFiber) : E.pointMk (g • v) = g • E.pointMk v :=
  mk_pointRep E g (show E.Fiber PUnit.unit from v)

instance : ContinuousSMul G E.PointFiber := ⟨by
  rw [E.isEmbedding_pointMk.continuous_iff]
  exact (continuous_fst.smul (E.isEmbedding_pointMk.continuous.comp continuous_snd)).congr
    fun p => (E.pointMk_smul p.1 p.2).symm⟩

/-- **A `G`-vector bundle over a point is a representation of `G`.** -/
def pointIso : trivial 𝕜 G PUnit.{1} E.PointFiber ≅ E :=
  isoMk (fun e => E.pointMk (trivialHomeomorph 𝕜 PUnit E.PointFiber e).2)
    (E.isEmbedding_pointMk.continuous.comp
      (continuous_snd.comp (trivialHomeomorph 𝕜 PUnit E.PointFiber).continuous))
    (fun _ => ⟨.refl 𝕜 E.PointFiber, fun _ => rfl⟩) fun g _ => E.pointMk_smul g _

omit [TopologicalSpace G] in
/-- The constant map to a fixed point is equivariant. -/
theorem const_smul_eq {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] [MulAction G Z]
    [MulAction G Y] {z : Y} (hz : ∀ g : G, g • z = z) (g : G) (y : Z) :
    ContinuousMap.const Z z (g • y) = g • ContinuousMap.const Z z y :=
  (hz g).symm

/-- The pull-back of a trivial bundle is a trivial bundle. -/
def trivialPullbackIso {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (V : Type v) [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V] [DistribMulAction G V]
    [SMulCommClass G 𝕜 V] [ContinuousSMul G V] (f : C(X, Y))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    trivial 𝕜 G X V ≅ (trivial 𝕜 G Y V).pullback (.id G) continuous_id f hf :=
  isoPullback continuous_id hf
    (fun e => (trivialHomeomorph 𝕜 Y V).symm (f e.proj, (trivialHomeomorph 𝕜 X V e).2))
    ((trivialHomeomorph 𝕜 Y V).symm.continuous.comp
      ((f.continuous.comp (trivial 𝕜 G X V).continuous_proj).prodMk
        (continuous_snd.comp (trivialHomeomorph 𝕜 X V).continuous)))
    (fun _ => ⟨.refl 𝕜 V, fun _ => rfl⟩)
    fun g e => (trivialHomeomorph 𝕜 Y V).injective (Prod.ext (hf g e.proj) rfl)

end Point

/-! ### The bundle defined by an isomorphism of trivial bundles -/

section Clutch

variable {𝕜 : Type w} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {V₀ V₁ : Type v}
  [AddCommGroup V₀] [Module 𝕜 V₀] [TopologicalSpace V₀] [IsTopologicalAddGroup V₀]
  [ContinuousSMul 𝕜 V₀] [T2Space V₀] [FiniteDimensional 𝕜 V₀] [DistribMulAction G V₀]
  [SMulCommClass G 𝕜 V₀] [ContinuousSMul G V₀]
  [AddCommGroup V₁] [Module 𝕜 V₁] [TopologicalSpace V₁] [IsTopologicalAddGroup V₁]
  [ContinuousSMul 𝕜 V₁] [T2Space V₁] [FiniteDimensional 𝕜 V₁] [DistribMulAction G V₁]
  [SMulCommClass G 𝕜 V₁] [ContinuousSMul G V₁]

/-- The linear map `V₀ → V₁` over the point `x` of a morphism `X × V₀ → X × V₁`. -/
def trivialHomAt (φ : trivial 𝕜 G X V₀ ⟶ trivial 𝕜 G X V₁) (x : X) : V₀ →ₗ[𝕜] V₁ :=
  fiberMap φ x

theorem trivialHomAt_eq (φ : trivial 𝕜 G X V₀ ⟶ trivial 𝕜 G X V₁) (x : X) (v : V₀) :
    trivialHomAt φ x v =
      (trivialHomeomorph 𝕜 X V₁ (total φ ((trivialHomeomorph 𝕜 X V₀).symm (x, v)))).2 :=
  rfl

theorem continuous_trivialHomAt (φ : trivial 𝕜 G X V₀ ⟶ trivial 𝕜 G X V₁) :
    Continuous fun p : X × V₀ => trivialHomAt φ p.1 p.2 :=
  continuous_snd.comp ((trivialHomeomorph 𝕜 X V₁).continuous.comp
    ((continuous_total φ).comp (trivialHomeomorph 𝕜 X V₀).symm.continuous))

theorem trivialHomAt_smul (φ : trivial 𝕜 G X V₀ ⟶ trivial 𝕜 G X V₁) (g : G) (x : X) (v : V₀) :
    trivialHomAt φ (g • x) (g • v) = g • trivialHomAt φ x v :=
  congrArg (fun e => (trivialHomeomorph 𝕜 X V₁ e).2)
    (total_smul φ g ((trivialHomeomorph 𝕜 X V₀).symm (x, v)))

variable (φ : trivial 𝕜 G X V₀ ≅ trivial 𝕜 G X V₁)

theorem trivialHomAt_inv_hom (x : X) (v : V₀) :
    trivialHomAt φ.inv x (trivialHomAt φ.hom x v) = v :=
  congrArg (fun e => (trivialHomeomorph 𝕜 X V₀ e).2)
    (total_inv_hom φ ((trivialHomeomorph 𝕜 X V₀).symm (x, v)))

theorem trivialHomAt_hom_inv (x : X) (w : V₁) :
    trivialHomAt φ.hom x (trivialHomAt φ.inv x w) = w :=
  congrArg (fun e => (trivialHomeomorph 𝕜 X V₁ e).2)
    (total_hom_inv φ ((trivialHomeomorph 𝕜 X V₁).symm (x, w)))

/-- The scalar `√(t (1 - t))`. -/
def clutchRoot (t : I) : 𝕜 := ((√((t : ℝ) * (1 - t)) : ℝ) : 𝕜)

theorem clutchRoot_mul_self (t : I) :
    (clutchRoot t : 𝕜) * clutchRoot t = ((t : ℝ) : 𝕜) * (1 - ((t : ℝ) : 𝕜)) := by
  rw [clutchRoot, ← RCLike.ofReal_mul,
    Real.mul_self_sqrt (mul_nonneg t.2.1 (sub_nonneg.2 t.2.2))]
  push_cast
  rfl

theorem clutchRoot_zero : (clutchRoot 0 : 𝕜) = 0 := by simp [clutchRoot]

theorem clutchRoot_one : (clutchRoot 1 : 𝕜) = 0 := by simp [clutchRoot]

theorem continuous_clutchRoot : Continuous (clutchRoot : I → 𝕜) :=
  RCLike.continuous_ofReal.comp (by fun_prop)

/-- The linear map `(v, w) ↦ ((1 - t) v + r φ_x⁻¹ w, r φ_x v + t w)` of `V₀ ⊕ V₁`,
`r² = t (1 - t)`. -/
def clutchLinear (x : X) (t : I) : V₀ × V₁ →ₗ[𝕜] V₀ × V₁ :=
  ((1 - ((t : ℝ) : 𝕜)) • LinearMap.fst 𝕜 V₀ V₁ +
      (clutchRoot t : 𝕜) • trivialHomAt φ.inv x ∘ₗ LinearMap.snd 𝕜 V₀ V₁).prod
    ((clutchRoot t : 𝕜) • trivialHomAt φ.hom x ∘ₗ LinearMap.fst 𝕜 V₀ V₁ +
      ((t : ℝ) : 𝕜) • LinearMap.snd 𝕜 V₀ V₁)

theorem clutchLinear_apply (x : X) (t : I) (p : V₀ × V₁) : clutchLinear φ x t p =
    ((1 - ((t : ℝ) : 𝕜)) • p.1 + (clutchRoot t : 𝕜) • trivialHomAt φ.inv x p.2,
      (clutchRoot t : 𝕜) • trivialHomAt φ.hom x p.1 + ((t : ℝ) : 𝕜) • p.2) :=
  rfl

/-- The maps of `V₀ ⊕ V₁` are idempotent. -/
theorem clutchLinear_clutchLinear (x : X) (t : I) (p : V₀ × V₁) :
    clutchLinear φ x t (clutchLinear φ x t p) = clutchLinear φ x t p := by
  have hr := clutchRoot_mul_self (𝕜 := 𝕜) t
  rw [clutchLinear_apply, clutchLinear_apply]
  simp only [map_add, map_smul, trivialHomAt_inv_hom, trivialHomAt_hom_inv, smul_add, smul_smul]
  refine Prod.ext ?_ ?_
  · change _ + _ + (_ + _) = _ + _
    rw [hr]
    module
  · change _ + _ + (_ + _) = _ + _
    rw [hr]
    module

/-- The family of idempotent maps of `V₀ ⊕ V₁`, parametrized by the suspension. -/
def clutchFamily : Suspension X → V₀ × V₁ →ₗ[𝕜] V₀ × V₁ :=
  Suspension.lift (LinearMap.inl 𝕜 V₀ V₁ ∘ₗ LinearMap.fst 𝕜 V₀ V₁)
    (LinearMap.inr 𝕜 V₀ V₁ ∘ₗ LinearMap.snd 𝕜 V₀ V₁) (clutchLinear φ)
    (fun x => LinearMap.ext fun p => by
      rw [clutchLinear_apply, clutchRoot_zero]
      simp)
    fun x => LinearMap.ext fun p => by
      rw [clutchLinear_apply, clutchRoot_one]
      simp

theorem clutchFamily_bot (p : V₀ × V₁) : clutchFamily φ .bot p = (p.1, 0) := rfl

theorem clutchFamily_top (p : V₀ × V₁) : clutchFamily φ .top p = (0, p.2) := rfl

theorem clutchFamily_mk (x : X) (t : I) (p : V₀ × V₁) :
    clutchFamily φ (.mk x t) p = clutchLinear φ x t p := rfl

theorem clutchFamily_clutchFamily (z : Suspension X) (p : V₀ × V₁) :
    clutchFamily φ z (clutchFamily φ z p) = clutchFamily φ z p := by
  induction z using Suspension.ind with
  | h0 => rfl
  | h1 => rfl
  | h x t => exact clutchLinear_clutchLinear φ x t p

theorem clutchFamily_smul (g : G) (z : Suspension X) (p : V₀ × V₁) :
    clutchFamily φ (g • z) (g • p) = g • clutchFamily φ z p := by
  induction z using Suspension.ind with
  | h0 => exact Prod.ext rfl (smul_zero g).symm
  | h1 => exact Prod.ext (smul_zero g).symm rfl
  | h x t =>
    rw [Suspension.smul_mk, clutchFamily_mk, clutchFamily_mk, clutchLinear_apply,
      clutchLinear_apply]
    refine Prod.ext ?_ ?_
    · change _ • g • p.1 + _ • trivialHomAt φ.inv (g • x) (g • p.2) = g • (_ + _)
      rw [trivialHomAt_smul, smul_add, smul_comm g, smul_comm g]
    · change _ • trivialHomAt φ.hom (g • x) (g • p.1) + _ • g • p.2 = g • (_ + _)
      rw [trivialHomAt_smul, smul_add, smul_comm g, smul_comm g]

variable [CompactSpace X] [T2Space X]

theorem continuous_clutchFamily :
    Continuous fun q : Suspension X × (V₀ × V₁) => clutchFamily φ q.1 q.2 := by
  refine Suspension.continuous_prod (continuous_fst.prodMk continuous_const)
    (continuous_const.prodMk continuous_snd) ?_
  have ht : Continuous fun q : (X × I) × (V₀ × V₁) => ((q.1.2 : ℝ) : 𝕜) :=
    RCLike.continuous_ofReal.comp (by fun_prop)
  have hr : Continuous fun q : (X × I) × (V₀ × V₁) => (clutchRoot q.1.2 : 𝕜) :=
    continuous_clutchRoot.comp (by fun_prop)
  have hx : Continuous fun q : (X × I) × (V₀ × V₁) => q.1.1 := by fun_prop
  have h1 : Continuous fun q : (X × I) × (V₀ × V₁) => q.2.1 := by fun_prop
  have h2 : Continuous fun q : (X × I) × (V₀ × V₁) => q.2.2 := by fun_prop
  exact (((continuous_const.sub ht).smul h1).add
    (hr.smul ((continuous_trivialHomAt φ.inv).comp (hx.prodMk h2)))).prodMk
    ((hr.smul ((continuous_trivialHomAt φ.hom).comp (hx.prodMk h1))).add (ht.smul h2))

/-- The idempotent endomorphism of the trivial bundle `SX × (V₀ ⊕ V₁)`. -/
def clutchIdempotent :
    trivial 𝕜 G (Suspension X) (V₀ × V₁) ⟶ trivial 𝕜 G (Suspension X) (V₀ × V₁) :=
  toTrivial (fun e => clutchFamily φ (trivialHomeomorph 𝕜 (Suspension X) (V₀ × V₁) e).1
      (trivialHomeomorph 𝕜 (Suspension X) (V₀ × V₁) e).2)
    ((continuous_clutchFamily φ).comp (trivialHomeomorph 𝕜 (Suspension X) (V₀ × V₁)).continuous)
    (fun z => (clutchFamily φ z).isLinear) fun g _ => clutchFamily_smul φ g _ _

theorem fiberMap_clutchIdempotent (z : Suspension X) (p : V₀ × V₁) :
    fiberMap (clutchIdempotent φ) z p = clutchFamily φ z p :=
  fiberMap_toTrivial ..

theorem clutchIdempotent_comp_self :
    clutchIdempotent φ ≫ clutchIdempotent φ = clutchIdempotent φ :=
  hom_ext_fiberMap fun z p => by
    rw [fiberMap_comp]
    refine (congrArg _ (fiberMap_clutchIdempotent φ z p)).trans ?_
    refine (fiberMap_clutchIdempotent φ z _).trans ?_
    exact (clutchFamily_clutchFamily φ z p).trans (fiberMap_clutchIdempotent φ z p).symm

/-- **The `G`-vector bundle over the suspension** `SX` which is defined by an isomorphism
`X × V₀ ≅ X × V₁` of `G`-vector bundles (Bredon, *Introduction to Compact Transformation Groups*,
proof of Proposition VI.10.1, p. 354). -/
def clutchBundle : EquivariantVectorBundle.{u, v, w, t} 𝕜 G (Suspension X) :=
  rangeBundle (clutchIdempotent φ) (clutchIdempotent_comp_self φ)

/-- A linear map from `V` onto the image of the idempotent map at a fixed point `z` defines an
isomorphism of the bundle over a point with the pull-back of `clutchBundle`. -/
def clutchBundleFixedIso (z : Suspension X) (hz : ∀ g : G, g • z = z) {V : Type v}
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V] [DistribMulAction G V]
    [SMulCommClass G 𝕜 V] [ContinuousSMul G V] (L : V →ₗ[𝕜] V₀ × V₁) (hL : Injective L)
    (hG : ∀ (g : G) v, L (g • v) = g • L v)
    (hr : LinearMap.range L = LinearMap.range (clutchFamily φ z)) :
    trivial 𝕜 G PUnit.{1} V ≅ (clutchBundle φ).pullback (.id G) continuous_id
      (.const PUnit z) (const_smul_eq hz) :=
  have hr' : LinearMap.range L = LinearMap.range (fiberMap (clutchIdempotent φ) z) :=
    hr.trans (congrArg LinearMap.range
      (LinearMap.ext fun p => (fiberMap_clutchIdempotent φ z p).symm))
  let e : V ≃ₗ[𝕜] LinearMap.range (fiberMap (clutchIdempotent φ) z) :=
    (LinearEquiv.ofInjective L hL).trans (LinearEquiv.ofEq _ _ hr')
  isoPullback continuous_id _
    (fun v => (⟨z, e (trivialHomeomorph 𝕜 PUnit V v).2⟩ : (clutchBundle φ).Total))
    ((isEmbedding_rangeBundleIncl (clutchIdempotent φ)
      (clutchIdempotent_comp_self φ)).continuous_iff.2
      ((trivialHomeomorph 𝕜 (Suspension X) (V₀ × V₁)).symm.continuous.comp
        (continuous_const.prodMk (L.continuous_of_finiteDimensional.comp
          (continuous_snd.comp (trivialHomeomorph 𝕜 PUnit V).continuous)))))
    (fun _ => ⟨e, fun _ => rfl⟩)
    fun g v => (isEmbedding_rangeBundleIncl (clutchIdempotent φ)
      (clutchIdempotent_comp_self φ)).injective (by
        refine Eq.trans ?_ (total_smul (rangeBundleIncl (clutchIdempotent φ)
          (clutchIdempotent_comp_self φ)) g _).symm
        exact (trivialHomeomorph 𝕜 (Suspension X) (V₀ × V₁)).injective
          (Prod.ext (hz g).symm (hG g _)))

/-- The restriction of `clutchBundle` to the vertex `w₀` is the representation `V₀`. -/
theorem nonempty_clutchBundleBotIso : Nonempty (trivial 𝕜 G PUnit.{1} V₀ ≅
    (clutchBundle φ).pullback (.id G) continuous_id (.const PUnit .bot)
      (const_smul_eq Suspension.smul_bot)) :=
  ⟨clutchBundleFixedIso φ .bot Suspension.smul_bot (LinearMap.inl 𝕜 V₀ V₁) LinearMap.inl_injective
    (fun g _ => Prod.ext rfl (smul_zero g).symm) (by
      ext p
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨(v, 0), rfl⟩
      · rintro ⟨q, rfl⟩
        exact ⟨q.1, rfl⟩)⟩

/-- The restriction of `clutchBundle` to the vertex `w₁` is the representation `V₁`. -/
theorem nonempty_clutchBundleTopIso : Nonempty (trivial 𝕜 G PUnit.{1} V₁ ≅
    (clutchBundle φ).pullback (.id G) continuous_id (.const PUnit .top)
      (const_smul_eq Suspension.smul_top)) :=
  ⟨clutchBundleFixedIso φ .top Suspension.smul_top (LinearMap.inr 𝕜 V₀ V₁) LinearMap.inr_injective
    (fun g _ => Prod.ext (smul_zero g).symm rfl) (by
      ext p
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨(0, v), rfl⟩
      · rintro ⟨q, rfl⟩
        exact ⟨q.2, rfl⟩)⟩

end Clutch

/-! ### The sequence of a suspension -/

section Sequence

variable (𝕜 : Type) [RCLike 𝕜] (G : Type t) [Group G] [TopologicalSpace G]
  (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **The homomorphism** `ε* : R(G) → K_G(X)`, `R(G) = K_G(pt)`, induced by the map of `X` to a
point. It assigns to a representation `V` the class of the trivial bundle `X × V`. -/
def pointPullback : KGroup.{0, v, 0, t} 𝕜 G PUnit →+ KGroup.{u, v, 0, t} 𝕜 G X :=
  mapGroup (pullbackClasses (.const X PUnit.unit) fun _ _ => rfl)

variable {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- The homomorphism `K_G(Y) → R(G)` induced by the inclusion of a fixed point `z` of `Y`. -/
def fixedPointPullback (z : Y) (hz : ∀ g : G, g • z = z) :
    KGroup.{u, v, 0, t} 𝕜 G Y →+ KGroup.{0, v, 0, t} 𝕜 G PUnit :=
  mapGroup (pullbackClasses (.const PUnit z) (const_smul_eq hz))

variable {𝕜 G}

theorem fixedPointPullback_of (z : Y) (hz : ∀ g : G, g • z = z)
    (E : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G Y) :
    fixedPointPullback 𝕜 G z hz (GrothendieckAddGroup.of E.cls) = GrothendieckAddGroup.of
      (E.pullback (.id G) continuous_id (.const PUnit.{1} z) (const_smul_eq hz)).cls :=
  mapGroup_of _ _

variable {X}

theorem pointPullback_of (E : EquivariantVectorBundle.{0, v, 0, t} 𝕜 G PUnit) :
    pointPullback 𝕜 G X (GrothendieckAddGroup.of E.cls) =
      GrothendieckAddGroup.of (trivial 𝕜 G X E.PointFiber).cls := by
  rw [← cls_eq_cls_iff.2 ⟨E.pointIso⟩, pointPullback, mapGroup_of, pullbackClasses_cls]
  exact congrArg _ (cls_eq_cls_iff.2 ⟨trivialPullbackIso E.PointFiber _ _⟩).symm

/-- The composition `R(G) → K_G(Y) → R(G)` for a fixed point of `Y` is the identity. -/
theorem fixedPointPullback_pointPullback (z : Y) (hz : ∀ g : G, g • z = z)
    (a : KGroup.{0, v, 0, t} 𝕜 G PUnit) :
    fixedPointPullback 𝕜 G z hz (pointPullback 𝕜 G Y a) = a := by
  have h : (fixedPointPullback 𝕜 G z hz).comp (pointPullback.{u, v, t} 𝕜 G Y) = .id _ :=
    groupHom_ext fun c => by
      obtain ⟨E, rfl⟩ := cls_surjective c
      rw [AddMonoidHom.comp_apply, pointPullback_of, fixedPointPullback_of]
      exact congrArg _ ((cls_eq_cls_iff.2 ⟨trivialPullbackIso E.PointFiber _ _⟩).symm.trans
        (cls_eq_cls_iff.2 ⟨E.pointIso⟩))
  exact DFunLike.congr_fun h a

/-- The composition `K_G(Y) → R(G) → K_G(X)` for a fixed point `z` of `Y` is induced by the
constant map of `X` to `z`. -/
theorem pointPullback_fixedPointPullback (z : Y) (hz : ∀ g : G, g • z = z)
    (a : KGroup.{u, v, 0, t} 𝕜 G Y) :
    pointPullback 𝕜 G X (fixedPointPullback 𝕜 G z hz a) =
      mapGroup (pullbackClasses (.const X z) (const_smul_eq hz)) a := by
  have h : (pointPullback.{u, v, t} 𝕜 G X).comp (fixedPointPullback 𝕜 G z hz) =
      mapGroup (pullbackClasses (.const X z) (const_smul_eq hz)) :=
    groupHom_ext fun c => by
      obtain ⟨E, rfl⟩ := cls_surjective c
      rw [AddMonoidHom.comp_apply, fixedPointPullback_of, pointPullback, mapGroup_of, mapGroup_of]
      refine congrArg _ (cls_eq_cls_iff.2 ⟨isoPullback (φ := .id G) continuous_id _
        (fun e => E.pullbackTo (.id G) continuous_id _ _ (pullbackTo (.id G) continuous_id _ _ _ e))
        ((continuous_pullbackTo ..).comp (continuous_pullbackTo ..))
        (fun x => (linearEquivAt_pullbackTo (E := E) ..).comp
          (linearEquivAt_pullbackTo (y := x) ..)) fun g e => ?_⟩)
      exact (congrArg _ (pullbackTo_smul (.id G) continuous_id (.const X PUnit.unit)
        (fun _ _ => rfl) _ g e)).trans (pullbackTo_smul (.id G) continuous_id _ _ E g _)
  exact DFunLike.congr_fun h a

variable [CompactSpace X] [T2Space X]

variable (𝕜 G X) in
/-- **The homomorphism** `β = b₁* - b₀* : K_G(SX) → R(G)`, for the inclusions `b₀, b₁` of the
vertices of the suspension (Bredon, *Introduction to Compact Transformation Groups*, p. 354). -/
def suspensionBeta : KGroup.{u, v, 0, t} 𝕜 G (Suspension X) →+ KGroup.{0, v, 0, t} 𝕜 G PUnit :=
  fixedPointPullback 𝕜 G .top Suspension.smul_top - fixedPointPullback 𝕜 G .bot Suspension.smul_bot

theorem suspensionBeta_apply (a : KGroup.{u, v, 0, t} 𝕜 G (Suspension X)) :
    suspensionBeta 𝕜 G X a = fixedPointPullback 𝕜 G .top Suspension.smul_top a -
      fixedPointPullback 𝕜 G .bot Suspension.smul_bot a :=
  rfl

/-- The composition of `β` with the homomorphism `R(G) → K_G(SX)` induced by the map of `SX` to a
point is zero (Bredon, *Introduction to Compact Transformation Groups*, p. 354). -/
theorem suspensionBeta_pointPullback (a : KGroup.{0, v, 0, t} 𝕜 G PUnit) :
    suspensionBeta 𝕜 G X (pointPullback 𝕜 G (Suspension X) a) = 0 := by
  rw [suspensionBeta_apply, fixedPointPullback_pointPullback, fixedPointPullback_pointPullback,
    sub_self]

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  [ChartedSpace HG G] [LieGroup J ∞ G] [CompactSpace G] [T2Space G]

include J in
/-- The composition `K_G(SX) → R(G) → K_G(X)` is zero (Bredon, *Introduction to Compact
Transformation Groups*, Proposition VI.10.1, p. 354). -/
theorem pointPullback_suspensionBeta (a : KGroup.{u, v, 0, t} 𝕜 G (Suspension X)) :
    pointPullback 𝕜 G X (suspensionBeta 𝕜 G X a) = 0 := by
  have h : (pullbackClasses (.const X .bot) (const_smul_eq Suspension.smul_bot) :
      IsoClasses.{u, v, 0, t} 𝕜 G (Suspension X) →+ _) =
        pullbackClasses (.const X .top) (const_smul_eq Suspension.smul_top) :=
    pullbackClasses_eq_of_homotopy J ⟨fun p => .mk p.1 p.2, Suspension.continuous_mk⟩
      (fun _ _ _ => rfl) _ _ _ _ Suspension.mk_zero Suspension.mk_one
  rw [suspensionBeta_apply, map_sub, pointPullback_fixedPointPullback,
    pointPullback_fixedPointPullback, h, sub_self]

include J in
/-- **The exact sequence of a suspension**: let `G` be a compact Lie group and `X` a compact
Hausdorff `G`-space. For `𝕜 = ℝ` or `ℂ` the sequence `K_G(SX) → R(G) → K_G(X)` of `β = b₁* - b₀*`
and `ε*` is exact (Bredon, *Introduction to Compact Transformation Groups*, Proposition VI.10.1,
p. 354). -/
theorem exact_suspensionBeta_pointPullback : Function.Exact
    (suspensionBeta.{u, v, t} 𝕜 G X) (pointPullback.{u, v, t} 𝕜 G X) := by
  intro a
  refine ⟨fun ha => ?_, fun ⟨b, hb⟩ => hb ▸ pointPullback_suspensionBeta J b⟩
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  obtain ⟨c₁, c₀, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of a
  rw [map_sub, pointPullback, mapGroup_of, mapGroup_of, sub_eq_zero] at ha
  obtain ⟨d, hd⟩ := KTheory.grothendieck_of_eq_of_iff.1 ha
  obtain ⟨N, rfl⟩ := cls_surjective d
  obtain ⟨N', V, _, _, _, _, _, _, _, _, _, _, ⟨i⟩⟩ := N.exists_isInverse_of_compactSpace J
  let D : EquivariantVectorBundle.{0, v, 0, t} 𝕜 G PUnit := trivial 𝕜 G PUnit V
  have hD : pullbackClasses (.const X PUnit.unit) (fun _ _ => rfl) D.cls = N.cls + N'.cls :=
    (cls_eq_cls_iff.2 ⟨trivialPullbackIso V _ _⟩).symm.trans (cls_eq_cls_iff.2 ⟨i⟩).symm
  obtain ⟨E₀, hE₀⟩ := cls_surjective (c₀ + D.cls)
  obtain ⟨E₁, hE₁⟩ := cls_surjective (c₁ + D.cls)
  have h : ∀ E : EquivariantVectorBundle.{0, v, 0, t} 𝕜 G PUnit,
      pullbackClasses (.const X PUnit.unit) (fun _ _ => rfl) E.cls =
        (trivial 𝕜 G X E.PointFiber).cls := fun E => by
    rw [← cls_eq_cls_iff.2 ⟨E.pointIso⟩, pullbackClasses_cls]
    exact (cls_eq_cls_iff.2 ⟨trivialPullbackIso E.PointFiber _ _⟩).symm
  obtain ⟨φ⟩ : Nonempty (trivial 𝕜 G X E₀.PointFiber ≅ trivial 𝕜 G X E₁.PointFiber) := by
    rw [← cls_eq_cls_iff, ← h, ← h, hE₀, hE₁, map_add, map_add, hD, ← add_assoc, ← add_assoc,
      add_comm _ N.cls, add_comm _ N.cls, hd]
  refine ⟨GrothendieckAddGroup.of (clutchBundle φ).cls, ?_⟩
  rw [suspensionBeta_apply, fixedPointPullback_of, fixedPointPullback_of,
    ← cls_eq_cls_iff.2 (nonempty_clutchBundleTopIso φ),
    ← cls_eq_cls_iff.2 (nonempty_clutchBundleBotIso φ), cls_eq_cls_iff.2 ⟨E₀.pointIso⟩,
    cls_eq_cls_iff.2 ⟨E₁.pointIso⟩, hE₀, hE₁, map_add, map_add, add_sub_add_right_eq_sub]

end Sequence

end EquivariantVectorBundle

end TopComb
