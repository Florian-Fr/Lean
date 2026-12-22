module

public import TopComb.TransformationGroups.DoldFamily
public import TopComb.TransformationGroups.TwistedProduct
public import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Basic

/-!
# Dold's theorem for associated bundles

T. tom Dieck, *Transformation Groups* (1987), I (8.16).

A numerable principal space and a map of fibres that is equivariant and an ordinary
homotopy equivalence induce a fibre homotopy equivalence of associated bundles. The
right action on the principal space is written as a left action by inversion, so
the balanced product is the orbit space for the diagonal left action.
-/

@[expose] public section

noncomputable section

open Set ContinuousMap TauCeti unitInterval Topology MulAction

namespace TopComb.Dold

variable (G : Type*) [Group G] {E X Y B : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace B] [MulAction G E] [MulAction G X] [MulAction G Y]

variable (X) in
/-- The bundle projection on the associated bundle, with the principal space first. -/
def projection (p : C(E, B)) (hp : ∀ (g : G) e, p (g • e) = p e) :
    C(BalancedProduct G E X, B) where
  toFun := Quotient.lift (fun z : E × X => p z.1) fun _ z ⟨g, h⟩ => by
    rw [← h]; exact hp g z.1
  continuous_toFun := (p.continuous.comp continuous_fst).quotient_lift _

@[simp]
theorem projection_mk (p : C(E, B)) (hp : ∀ (g : G) e, p (g • e) = p e) (e : E) (x : X) :
    projection G X p hp (BalancedProduct.mk G e x) = p e := rfl

/-- The map of associated bundles induced by an equivariant family of fibre maps. -/
def map (u : C(E × X, Y)) (hu : ∀ (g : G) e x, u (g • e, g • x) = g • u (e, x)) :
    C(BalancedProduct G E X, BalancedProduct G E Y) where
  toFun := Quotient.lift (fun z : E × X => BalancedProduct.mk G z.1 (u z)) fun _ z ⟨g, h⟩ => by
    rw [← h]
    exact BalancedProduct.mk_eq_mk_iff.mpr ⟨g, rfl, (hu g z.1 z.2).symm⟩
  continuous_toFun :=
    (continuous_quotient_mk'.comp (continuous_fst.prodMk u.continuous)).quotient_lift _

@[simp]
theorem map_mk (u : C(E × X, Y)) (hu : ∀ (g : G) e x, u (g • e, g • x) = g • u (e, x))
    (e : E) (x : X) :
    map G u hu (BalancedProduct.mk G e x) = BalancedProduct.mk G e (u (e, x)) := rfl

/-- A family map lies over the base. -/
theorem projection_comp_map (p : C(E, B)) (hp : ∀ (g : G) e, p (g • e) = p e)
    (u : C(E × X, Y)) (hu : ∀ (g : G) e x, u (g • e, g • x) = g • u (e, x)) :
    (projection G Y p hp).comp (map G u hu) = projection G X p hp :=
  ContinuousMap.ext fun z => Quotient.inductionOn z fun _ => rfl

/-- Descend a homotopy of families to a homotopy through maps over the base. -/
theorem homotopicWith (p : C(E, B)) (hp : ∀ (g : G) e, p (g • e) = p e)
    (u : C(BalancedProduct G E X, BalancedProduct G E X))
    (H : C(I × E × X, X)) (he : ∀ (g : G) t e x, H (t, g • e, g • x) = g • H (t, e, x))
    (h0 : ∀ e x, H (0, e, x) = x)
    (h1 : ∀ e x, BalancedProduct.mk G e (H (1, e, x)) = u (BalancedProduct.mk G e x)) :
    u.HomotopicWith (.id _) (fun f => (projection G X p hp).comp f = projection G X p hp) := by
  let D : I × BalancedProduct G E X → BalancedProduct G E X := fun z =>
    Quotient.lift (s := orbitRel G (E × X)) (fun w : E × X => BalancedProduct.mk G w.1 (H (z.1, w)))
      (fun _ w ⟨g, h⟩ => by
        rw [← h]
        exact BalancedProduct.mk_eq_mk_iff.mpr ⟨g, rfl, (he g z.1 w.1 w.2).symm⟩) z.2
  have hq : IsQuotientMap (Quotient.mk (orbitRel G (E × X))) := isQuotientMap_quot_mk
  have hc : Continuous D := hq.continuous_lift_prod_right
    (continuous_quotient_mk'.comp (continuous_snd.fst.prodMk H.continuous))
  apply HomotopicWith.symm
  exact ⟨{
    toFun := D
    continuous_toFun := hc
    map_zero_left z := Quotient.inductionOn z fun w => congrArg (BalancedProduct.mk G w.1) (h0 _ _)
    map_one_left z := Quotient.inductionOn z fun w => h1 w.1 w.2
    prop' _ := ContinuousMap.ext fun z => Quotient.inductionOn z fun _ => rfl }⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] [ContinuousSMul G Y]
    {ι : Type*}

/-- **Fibrewise homotopy theorem for associated bundles** (tom Dieck I (8.16)).
It suffices that a partition on the principal space be invariant and admit group
coordinates on its positive sets. Any invariant projection may serve as base map. -/
theorem fiberAssociated (p : C(E, B)) (hp : ∀ (g : G) e, p (g • e) = p e)
    (π : PartitionOfUnity ι E) (hi : ∀ i (g : G) e, π i (g • e) = π i e)
    (hsec : ∀ i, ∃ s : C({e : E // 0 < π i e}, G),
      ∀ (g : G) e (h : 0 < π i (g • e.val)), s ⟨g • e.val, h⟩ = g * s e)
    (f : X ≃ₕ Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    ∃ F : FiberHomotopyEquiv (projection G X p hp) (projection G Y p hp),
      ∀ e x, F.toFun (BalancedProduct.mk G e x) = BalancedProduct.mk G e (f x) := by
  obtain ⟨L, H, K, hL, hH, hK, h0, h1, k0, k1⟩ := family π hi hsec f hf
  let u : C(E × X, Y) := ⟨fun z => f z.2, f.toFun.continuous.comp continuous_snd⟩
  have hu (g : G) (e : E) (x : X) : u (g • e, g • x) = g • u (e, x) := hf g x
  refine ⟨{
    toFun := map G u hu
    invFun := map G L hL
    comp_toFun := projection_comp_map G p hp u hu
    comp_invFun := projection_comp_map G p hp L hL
    left_inv := homotopicWith G p hp _ H hH h0 ?_
    right_inv := homotopicWith G p hp _ K hK k0 ?_ }, fun _ _ => rfl⟩
  · exact fun e x => congrArg (BalancedProduct.mk G e) (h1 e x)
  · exact fun e y => congrArg (BalancedProduct.mk G e) (k1 e y)

/-- Forget the base to get the ordinary homotopy equivalence on balanced products. -/
theorem associated (π : PartitionOfUnity ι E) (hi : ∀ i (g : G) e, π i (g • e) = π i e)
    (hsec : ∀ i, ∃ s : C({e : E // 0 < π i e}, G),
      ∀ (g : G) e (h : 0 < π i (g • e.val)), s ⟨g • e.val, h⟩ = g * s e)
    (f : X ≃ₕ Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    ∃ F : BalancedProduct G E X ≃ₕ BalancedProduct G E Y,
      ∀ e x, F (BalancedProduct.mk G e x) = BalancedProduct.mk G e (f x) := by
  obtain ⟨F, hF⟩ := fiberAssociated G (ContinuousMap.const E ()) (fun _ _ => rfl)
    π hi hsec f hf
  exact ⟨F.toHomotopyEquiv, fun e x => (F.toHomotopyEquiv_apply _).trans (hF e x)⟩

end TopComb.Dold
