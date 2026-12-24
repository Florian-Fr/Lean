module

public import TopComb.KTheory.EquivariantPairs.ZeroSets

/-!
# Change of the group and the space in equivariant K-theory

Let `φ : H → G` be a homomorphism of groups and let `f : Y → X` be a continuous map from an
`H`-space to a `G`-space with `f(hy) = φ(h)f(y)`. The pullback of a `G`-bundle on `X` is an
`H`-bundle on `Y`. This defines a functor `TopComb.BurnsideRing.resPull` and a ring homomorphism
`TopComb.BurnsideRing.resK : K_G(X) → K_H(Y)`. For the identity of `G` it is the pullback along a
`G`-map, for `f = id` the restriction of the group, and for a trivial group `H` it forgets the
action of `G`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology
open scoped MonoidalCategory Classical

namespace TopComb.BurnsideRing

universe u v u' v' u'' v''

variable {G : Type u} [Group G] {X : Type v} [MulAction G X] {H : Type u'} [Group H]
  {Y : Type v'} [MulAction H Y] {φ : H →* G}

/-- The functor between action groupoids induced by a map which is equivariant along `φ`. -/
def actionMapHom (f : Y →ₑ[φ] X) : ActionCategory H Y ⥤ ActionCategory G X where
  obj y := f y.back
  map {y z} a := Functor.Elements.homMk (φ a.hom) (by
    change φ (a.hom : H) • f y.back = f z.back
    rw [← map_smulₛₗ]
    exact congrArg f a.map_val)
  map_id _ := Functor.Elements.Hom.ext (map_one φ)
  map_comp a b := Functor.Elements.Hom.ext (map_mul φ b.hom a.hom)

/-- The pullback of equivariant families of vector spaces. -/
abbrev resFamily (f : Y →ₑ[φ] X) : DiscreteBundle ℂ G X ⥤ DiscreteBundle ℂ H Y :=
  (Functor.whiskeringLeft _ _ (FGModuleCat.{0} ℂ)).obj (actionMapHom f)

variable [TopologicalSpace X] [TopologicalSpace Y] (f : Y →ₑ[φ] X) (hf : Continuous f)

/-- The pullback of `G`-bundles on `X` to `H`-bundles on `Y`. -/
def resPull : ContinuousBundle G X ⥤ ContinuousBundle H Y where
  obj E := {
    family := (resFamily f).obj E.family
    ambient := (Action.res _ φ).obj E.ambient
    incl := (resFamily f).map E.incl
    proj := (resFamily f).map E.proj
    retract := ((resFamily f).map_comp _ _).symm.trans
      ((congrArg (resFamily f).map E.retract).trans ((resFamily f).map_id _))
    regular := by
      have h := E.regular
      unfold Regular at h
      exact h.pull hf }
  map {E F} u := ⟨(resFamily f).map u.val, by
    have hu : Regular (E.proj ≫ u.val ≫ F.incl) := u.property
    unfold Regular at hu
    exact hu.pull hf⟩
  map_id E := Subtype.ext ((resFamily f).map_id E.family)
  map_comp u v := Subtype.ext ((resFamily f).map_comp u.val v.val)

instance : (resPull f hf).Additive where
  map_add := Subtype.ext ((resFamily f).map_add)

/-- The class of the pullback, as an additive invariant. -/
def resInvariant : SplitK0.AdditiveInvariant (ContinuousBundle G X) (ContinuousK H Y) where
  obj E := SplitK0.of ((resPull f hf).obj E)
  map_iso _ _ e := SplitK0.of_congr ((resPull f hf).mapIso e)
  map_biprod E F := by
    have := preservesBinaryBiproducts_of_preservesBiproducts (resPull f hf)
    rw [SplitK0.of_congr ((resPull f hf).mapBiprod E F), SplitK0.of_biprod]

theorem resInvariant_tensor (E F : ContinuousBundle G X) :
    (resInvariant f hf).obj (E ⊗ F) = (resInvariant f hf).obj E * (resInvariant f hf).obj F := by
  change SplitK0.of _ = SplitK0.of _ * SplitK0.of _
  rw [SplitK0.of_mul_of]
  rfl

theorem resInvariant_one : (resInvariant f hf).obj (𝟙_ (ContinuousBundle G X)) = 1 := by
  rw [SplitK0.one_def]
  rfl

/-- **The homomorphism `K_G(X) → K_H(Y)`** for a homomorphism `φ : H → G` and an equivariant map
`f : Y → X` along `φ`. -/
def resK : ContinuousK G X →+* ContinuousK H Y :=
  SplitK0.liftRingHom (resInvariant f hf) (resInvariant_one f hf) (resInvariant_tensor f hf)

theorem resK_of (E : ContinuousBundle G X) :
    resK f hf (SplitK0.of E) = SplitK0.of ((resPull f hf).obj E) :=
  SplitK0.liftRingHom_of (resInvariant f hf) (resInvariant_one f hf) (resInvariant_tensor f hf) E

theorem resK_productBundleK (r : repRing ℂ G) :
    resK f hf (productBundleK G X r) = productBundleK H Y (repRingRes ℂ φ r) := by
  suffices h : (resK f hf).comp (productBundleK G X) =
      (productBundleK H Y).comp (repRingRes ℂ φ) from DFunLike.congr_fun h r
  refine SplitK0.ringHom_ext fun V ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, repRingRes_of, productBundleK_of, resK_of,
    productBundleK_of]
  rfl

theorem resK_smul (r : repRing ℂ G) (x : ContinuousK G X) :
    resK f hf (r • x) = repRingRes ℂ φ r • resK f hf x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  exact congrArg (· * _) (resK_productBundleK f hf r)

/-- The homomorphisms `resK` are functorial. The composition is stated for any map `k` which agrees
with it. -/
theorem resK_resK {K : Type u''} [Group K] {Z : Type v''} [TopologicalSpace Z] [MulAction K Z]
    {ψ : K →* H} (g : Z →ₑ[ψ] Y) (hg : Continuous g) {χ : K →* G} (k : Z →ₑ[χ] X)
    (hk : Continuous k) (h1 : ∀ a, χ a = φ (ψ a)) (h2 : ∀ z, k z = f (g z)) (x : ContinuousK G X) :
    resK g hg (resK f hf x) = resK k hk x := by
  obtain rfl : χ = φ.comp ψ := MonoidHom.ext h1
  suffices h : (resK g hg).comp (resK f hf) = resK k hk from DFunLike.congr_fun h x
  refine SplitK0.ringHom_ext fun E ↦ ?_
  rw [RingHom.comp_apply, resK_of, resK_of, resK_of]
  obtain rfl : k = ⟨f ∘ g, fun a z ↦ by
      rw [Function.comp_apply, Function.comp_apply, map_smulₛₗ, map_smulₛₗ]; rfl⟩ :=
    MulActionHom.ext h2
  rfl

/-- For the identity of `G` the homomorphism `resK` is the pullback. -/
theorem resK_id {X' : Type v'} [TopologicalSpace X'] [MulAction G X'] (g : X' →[G] X)
    (hg : Continuous g) (k : X' →ₑ[MonoidHom.id G] X) (hk : Continuous k) (h : ∀ x, k x = g x)
    (x : ContinuousK G X) : resK k hk x = pullContinuousK g hg x := by
  suffices h : resK k hk = pullContinuousK g hg from DFunLike.congr_fun h x
  refine SplitK0.ringHom_ext fun E ↦ ?_
  rw [resK_of, pullContinuousK_of]
  obtain rfl : k = ⟨g, g.map_smul'⟩ := MulActionHom.ext h
  rfl

theorem resK_eq_self (k : X →ₑ[MonoidHom.id G] X) (hk : Continuous k) (h : ∀ x, k x = x)
    (x : ContinuousK G X) : resK k hk x = x :=
  (resK_id (MulActionHom.id G) continuous_id k hk h x).trans (pullContinuousK_id x)

/-- An element of the group which acts through a conjugation: if `φ(h) = g h g⁻¹` on `G` and
`f(x) = gx`, then `resK` is the identity of `K_G(X)`. -/
theorem resK_conj {φ : G →* G} (g : G) (hφ : ∀ h, φ h = g * h * g⁻¹) (f : X →ₑ[φ] X)
    (hf : Continuous f) (h : ∀ x, f x = g • x) (x : ContinuousK G X) : resK f hf x = x := by
  have key (E : ContinuousBundle G X) : Nonempty ((resPull f hf).obj E ≅ E) := by
    let t (y : ActionCategory G X) : (y ⟶ (actionMapHom f).obj y) :=
      Functor.Elements.homMk g (h y.back).symm
    let t' (y : ActionCategory G X) : ((actionMapHom f).obj y ⟶ y) :=
      Functor.Elements.homMk g⁻¹ (by
        change g⁻¹ • f y.back = y.back
        rw [h, inv_smul_smul])
    have h1 (y) : t y ≫ t' y = 𝟙 y := Functor.Elements.Hom.ext (inv_mul_cancel g)
    have h2 (y) : t' y ≫ t y = 𝟙 _ := Functor.Elements.Hom.ext (mul_inv_cancel g)
    have h3 {y z : ActionCategory G X} (a : y ⟶ z) :
        t y ≫ (actionMapHom f).map a = a ≫ t z := Functor.Elements.Hom.ext (by
      change φ (a.hom : G) * g = g * (a.hom : G)
      rw [hφ, inv_mul_cancel_right])
    have h4 {y z : ActionCategory G X} (a : y ⟶ z) :
        t' y ≫ a = (actionMapHom f).map a ≫ t' z := Functor.Elements.Hom.ext (by
      change (a.hom : G) * g⁻¹ = g⁻¹ * φ (a.hom : G)
      rw [hφ, mul_assoc g, inv_mul_cancel_left])
    refine ⟨⟨⟨⟨fun y ↦ E.family.map (t' y), fun y z a ↦ ?_⟩, ?_⟩,
      ⟨⟨fun y ↦ E.family.map (t y), fun y z a ↦ ?_⟩, ?_⟩, ?_, ?_⟩⟩
    · change E.family.map _ ≫ _ = _ ≫ E.family.map _
      rw [← E.family.map_comp, ← E.family.map_comp, h4]
    · have h5 : MatrixContinuous fun x : X ↦ fibreMap (E.proj ≫ E.incl) (f x) ≫
          actionHom E.ambient g⁻¹ := (MatrixContinuous.pull E.regular hf).comp (.const _)
      refine fun l ↦ (h5 l).congr fun y ↦ congrArg l ?_
      exact (Category.assoc _ _ _).trans
        (congrArg (E.proj.app (f y) ≫ ·) (E.incl.naturality (t' y)).symm)
    · change E.family.map _ ≫ _ = _ ≫ E.family.map _
      rw [← E.family.map_comp, ← E.family.map_comp, h3]
    · have h5 : MatrixContinuous fun x : X ↦ fibreMap (E.proj ≫ E.incl) x ≫
          actionHom E.ambient g := MatrixContinuous.comp E.regular (.const _)
      refine fun l ↦ (h5 l).congr fun y ↦ congrArg l ?_
      exact (Category.assoc _ _ _).trans
        (congrArg (E.proj.app y ≫ ·) (E.incl.naturality (t y)).symm)
    · refine Subtype.ext (NatTrans.ext (funext fun y ↦ ?_))
      change E.family.map (t' y) ≫ E.family.map (t y) = 𝟙 _
      rw [← E.family.map_comp, h2, E.family.map_id]
    · refine Subtype.ext (NatTrans.ext (funext fun y ↦ ?_))
      change E.family.map (t y) ≫ E.family.map (t' y) = 𝟙 _
      rw [← E.family.map_comp, h1, E.family.map_id]
  obtain ⟨E, F, rfl⟩ := SplitK0.exists_eq_sub x
  rw [map_sub, resK_of, resK_of, SplitK0.of_congr (key E).some, SplitK0.of_congr (key F).some]

end TopComb.BurnsideRing
