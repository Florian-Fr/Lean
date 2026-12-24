module

public import TopComb.BurnsideRing.Exercises.InducedBundles

/-!
# Transfers in equivariant K-theory and the action of the Burnside ring

T. tom Dieck, *Transformation Groups* (1987), IV (10.22), Exercise 6, p. 292, for a discrete
`G`-space `X`.

Let `S` be a finite `G`-set and let `p : S × X → X` be the projection. In a stable equivariant
theory the class of `S` in the Burnside ring acts as the composition of the restriction `p^*` with
the transfer `p_*`. In `K_G(X)` the transfer of a bundle `E` over `S × X` has the fibre
`⨁_{s ∈ S} E_{(s, x)}` over `x`.

* `pushProduct`, `transferK`: the transfer on bundles and on `K_G`.
* `transferK_pullK`: the composition `p_* p^*` is the multiplication by the image of `[S]` under
  `A(G) → R(G) → K_G(X)`.
* `eq_smul_of_transfer`: these compositions determine the action of `A(G)`, so that the two
  module structures agree.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti MulAction

namespace TopComb.BurnsideRing

universe v w

variable {G : Type v} [Group G] (S : Type) [MulAction G S] (X : Type w) [MulAction G X]

namespace PushProduct

variable {S X} (E : DiscreteBundle ℂ G (S × X))

/-- The fibre of the transfer: families of vectors in the fibres over the points `(s, x)`. -/
abbrev Fibre (x : ActionCategory G X) : Type :=
  ∀ s : S, E.obj (ActionCategory.objEquiv G (S × X) (s, x.back))

/-- The morphism from `(g⁻¹s, x)` to `(s, y)` over a morphism from `x` to `y` given by `g`. -/
def lift {x y : ActionCategory G X} (a : x ⟶ y) (s : S) :
    ActionCategory.objEquiv G (S × X) ((a.hom : G)⁻¹ • s, x.back) ⟶
      ActionCategory.objEquiv G (S × X) (s, y.back) :=
  Functor.Elements.homMk (a.hom : G) (Prod.ext (smul_inv_smul (a.hom : G) s) a.map_val)

/-- The transport of the fibres of the transfer along a morphism. -/
def transport {x y : ActionCategory G X} (a : x ⟶ y) : Fibre E x →ₗ[ℂ] Fibre E y where
  toFun f s := (E.map (lift a s)).hom.hom (f _)
  map_add' _ _ := funext fun s => map_add (E.map (lift a s)).hom.hom _ _
  map_smul' _ _ := funext fun s => map_smul (E.map (lift a s)).hom.hom _ _

lemma transport_apply {x y : ActionCategory G X} (a : x ⟶ y) (f : Fibre E x) {s s' : S}
    (b : ActionCategory.objEquiv G (S × X) (s', x.back) ⟶
      ActionCategory.objEquiv G (S × X) (s, y.back)) (hb : (b.hom : G) = a.hom) :
    transport E a f s = (E.map b).hom.hom (f s') := by
  have hs : (a.hom : G)⁻¹ • s = s' := by
    have h : (b.hom : G) • (s', x.back) = (s, y.back) := b.map_val
    rw [inv_smul_eq_iff, ← hb]
    exact (congrArg Prod.fst h).symm
  subst hs
  rw [show b = lift a s from Functor.Elements.Hom.ext hb]
  rfl

end PushProduct

variable [Finite S]

/-- The transfer of a bundle over `S × X` along the projection to `X`: the fibre over `x` is the
direct sum of the fibres over the points `(s, x)`. -/
def pushBundle (E : DiscreteBundle ℂ G (S × X)) : DiscreteBundle ℂ G X where
  obj x := FGModuleCat.of ℂ (PushProduct.Fibre E x)
  map a := FGModuleCat.ofHom (PushProduct.transport E a)
  map_id x := by
    apply FGModuleCat.hom_ext
    refine LinearMap.ext fun f => funext fun s => ?_
    refine (PushProduct.transport_apply E (𝟙 x) f (𝟙 _) rfl).trans ?_
    rw [E.map_id]
    rfl
  map_comp {x y z} a b := by
    apply FGModuleCat.hom_ext
    refine LinearMap.ext fun f => funext fun s => ?_
    let c : ActionCategory.objEquiv G (S × X)
        ((a.hom : G)⁻¹ • (b.hom : G)⁻¹ • s, x.back) ⟶
          ActionCategory.objEquiv G (S × X) (s, z.back) :=
      PushProduct.lift a ((b.hom : G)⁻¹ • s) ≫ PushProduct.lift b s
    refine (PushProduct.transport_apply E (a ≫ b) f c rfl).trans ?_
    change (E.map (PushProduct.lift a _ ≫ PushProduct.lift b s)).hom.hom _ = _
    rw [E.map_comp]
    rfl

/-- The transfer along the projection `S × X → X` on morphisms of bundles. -/
def pushMorphism {E F : DiscreteBundle ℂ G (S × X)} (φ : E ⟶ F) :
    pushBundle S X E ⟶ pushBundle S X F where
  app x := FGModuleCat.ofHom (LinearMap.pi fun s =>
    (φ.app (ActionCategory.objEquiv G (S × X) (s, x.back))).hom.hom.comp (LinearMap.proj s))
  naturality x y a := by
    apply FGModuleCat.hom_ext
    refine LinearMap.ext fun f => funext fun s => ?_
    exact congrArg (fun h => h.hom.hom (f _)) (φ.naturality (PushProduct.lift a s))

lemma pushMorphism_apply {E F : DiscreteBundle ℂ G (S × X)} (φ : E ⟶ F)
    (x : ActionCategory G X) (f : PushProduct.Fibre E x) (s : S) :
    ((pushMorphism S X φ).app x).hom.hom f s =
      (φ.app (ActionCategory.objEquiv G (S × X) (s, x.back))).hom.hom (f s) := rfl

/-- The transfer along the projection `S × X → X` for a finite `G`-set `S`, as a functor. -/
def pushProduct : DiscreteBundle ℂ G (S × X) ⥤ DiscreteBundle ℂ G X where
  obj E := pushBundle S X E
  map φ := pushMorphism S X φ
  map_id E := by
    refine NatTrans.ext (funext fun x => ?_)
    apply FGModuleCat.hom_ext
    exact LinearMap.ext fun f => rfl
  map_comp φ ψ := by
    refine NatTrans.ext (funext fun x => ?_)
    apply FGModuleCat.hom_ext
    exact LinearMap.ext fun f => rfl

instance : (pushProduct (G := G) S X).Additive where
  map_add {E F φ ψ} := by
    refine NatTrans.ext (funext fun x => ?_)
    apply FGModuleCat.hom_ext
    refine LinearMap.ext fun f => funext fun s => ?_
    change ((φ + ψ).app _).hom.hom (f s) = (φ.app _).hom.hom (f s) + (ψ.app _).hom.hom (f s)
    rw [NatTrans.app_add]
    rfl

/-- The transfer `K_G(S × X) → K_G(X)` along the projection for a finite `G`-set `S`. -/
def transferK : DiscreteK ℂ G (S × X) →+ DiscreteK ℂ G X :=
  SplitK0.map (pushProduct S X)

lemma transferK_bundleClass (E : DiscreteBundle ℂ G (S × X)) :
    transferK S X (bundleClass ℂ G _ E) = bundleClass ℂ G X ((pushProduct S X).obj E) :=
  SplitK0.map_of _ E

variable [Finite G]

/-- The projection `S × X → X` as a `G`-map. -/
def sndMap : S × X →[G] X := ⟨Prod.snd, fun _ _ => rfl⟩

/-- **IV(10.22), Exercise 6**, for discrete `X`. The composition of the restriction along
`p : S × X → X` with the transfer is the multiplication by the image of the class of `S` under the
homomorphism `A(G) → R(G)`. -/
theorem transferK_pullK (x : DiscreteK ℂ G X) :
    transferK S X (pullK ℂ (sndMap S X) x) = classOf (G := G) S • x := by
  classical
  have := Fintype.ofFinite S
  suffices h : (transferK S X).comp (pullK ℂ (sndMap S X)).toAddMonoidHom =
      (DistribSMul.toAddMonoidHom (DiscreteK ℂ G X) (classOf (G := G) S)) from
    DFunLike.congr_fun h x
  refine SplitK0.hom_ext fun B => ?_
  change transferK S X (pullK ℂ (sndMap S X) (bundleClass ℂ G X B)) =
    classOf (G := G) S • bundleClass ℂ G X B
  rw [pullK_bundleClass, transferK_bundleClass, ← sub_eq_zero, discreteK_eq_zero_iff]
  intro z g
  rw [map_sub, map_sub, Pi.sub_apply, sub_eq_zero, fibreK_bundleClass, repRingCharacter_of,
    Algebra.smul_def, map_mul, map_mul, Pi.mul_apply, fibreK_bundleClass, repRingCharacter_of]
  have h1 : repRingCharacter ℂ _ (fibreK ℂ G z (algebraMap (BurnsideRing G) (DiscreteK ℂ G X)
      (classOf S))) g = (Nat.card {s : S | (g : G) • s = s} : ℂ) := by
    change repRingCharacter ℂ _ (fibreK ℂ G z (fromPointK ℂ G X (linearization ℂ G _))) g = _
    rw [fibreK_fromPointK, repRingCharacter_repRingRes_apply, character_linearization, mark_classOf,
      Int.cast_natCast, Subgroup.coe_subtype, fixedPointsSet_zpowers]
  rw [h1]
  let φ : Module.End ℂ (B.obj (ActionCategory.objEquiv G X z)) :=
    ((fibreBundle ℂ G z).obj B).ρ g
  let Φ : (S → B.obj (ActionCategory.objEquiv G X z)) →ₗ[ℂ]
      (S → B.obj (ActionCategory.objEquiv G X z)) :=
    LinearMap.pi fun s => φ.comp (LinearMap.proj ((g : G)⁻¹ • s))
  change LinearMap.trace ℂ _ Φ = _ * LinearMap.trace ℂ _ φ
  rw [trace_functions]
  have h2 : ∀ s : S, (LinearMap.proj s).comp (Φ.comp (LinearMap.single ℂ (fun _ => _) s)) =
      if (g : G) • s = s then φ else 0 := fun s => by
    refine LinearMap.ext fun u => ?_
    change φ (Pi.single (M := fun _ => _) s u ((g : G)⁻¹ • s)) = _
    split_ifs with hs
    · rw [inv_smul_eq_iff.mpr hs.symm, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne fun h => hs (inv_smul_eq_iff.mp h).symm, map_zero,
        LinearMap.zero_apply]
  rw [Finset.sum_congr rfl fun s _ => congrArg _ (h2 s)]
  simp only [apply_ite, map_zero]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  rfl

/-- **IV(10.22), Exercise 6**, for discrete `X`. If an additive action of the Burnside ring on
`K_G(X)` is given on the classes of finite `G`-sets `S` by the compositions of the restrictions
along `S × X → X` with the transfers, then it is the action which comes from `A(G) → R(G)`. -/
theorem eq_smul_of_transfer (α : BurnsideRing G →+ (DiscreteK ℂ G X →+ DiscreteK ℂ G X))
    (hα : ∀ (S : Type) [MulAction G S] [Finite S] (x : DiscreteK ℂ G X),
      α (classOf S) x = transferK S X (pullK ℂ (sndMap S X) x))
    (a : BurnsideRing G) (x : DiscreteK ℂ G X) : α a x = a • x := by
  have h : (AddMonoidHom.eval x).comp α = (smulAddHom (BurnsideRing G) (DiscreteK ℂ G X)).flip x :=
    addHom_ext fun o => by
      have : Finite (Shrink.{0} (G ⧸ o.out)) :=
        Finite.of_surjective _ (equivShrink.{0} (G ⧸ o.out)).surjective
      have h1 : orbitClass o = classOf (G := G) (Shrink.{0} (G ⧸ o.out)) := by
        refine ((congrArg orbitClass (OrbitType.mk_out o)).symm.trans
          (classOf_quotient o.out).symm).trans ?_
        exact classOf_congr ⟨equivShrink.{0} (G ⧸ o.out), fun g s => equivShrink_smul.{0} g s⟩
      change α (orbitClass o) x = orbitClass o • x
      rw [h1, hα, transferK_pullK]
  exact DFunLike.congr_fun h a

end TopComb.BurnsideRing
