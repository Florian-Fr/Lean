module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TopComb.BurnsideRing.Exercises.BundleTransfers
public import TopComb.KTheory.EquivariantPairs.InvariantBundles

/-!
# The transfer along `S × X → X` for equivariant vector bundles

Let `S` be a finite discrete `G`-set and let `X` be a `G`-space. The transfer
`K_G(S × X) → K_G(X)` along the projection sends the class of a bundle `E` to the class of the
bundle with the fibre `⨁_{s ∈ S} E_{(s, x)}` over `x`.

* `TopComb.BurnsideRing.isoOfIdempotent`: bundles whose ambient representations are isomorphic such
  that the idempotents correspond are isomorphic.
* `TopComb.BurnsideRing.pushK`: the transfer.
* `TopComb.BurnsideRing.pushK_mul`: the projection formula.
* `TopComb.BurnsideRing.resK_pushK`: the transfer commutes with changes of the group and pullbacks.

Compare G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology MulAction
open scoped MonoidalCategory TensorProduct Classical

namespace TopComb.BurnsideRing

universe u v w u' v'

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]

/-! ### Isomorphisms given by the ambient representations -/

/-- The value at a point of the idempotent which defines a bundle. -/
def idemAt (E : ContinuousBundle G X) (x : X) : E.ambient.V ⟶ E.ambient.V :=
  fibreMap (E.proj ≫ E.incl) x

theorem conj_retract_eq_id {C : Type*} [Category* C] {A B V W : C} {i : A ⟶ V} {p : V ⟶ A}
    {j : B ⟶ W} {q : W ⟶ B} {τ : V ⟶ W} {σ : W ⟶ V} (h1 : τ ≫ σ = 𝟙 V) (h2 : i ≫ p = 𝟙 A)
    (h : (p ≫ i) ≫ τ = τ ≫ q ≫ j) : (i ≫ τ ≫ q) ≫ j ≫ σ ≫ p = 𝟙 A := by
  have h3 : (i ≫ τ ≫ q) ≫ j ≫ σ ≫ p = i ≫ (τ ≫ q ≫ j) ≫ σ ≫ p := by simp only [Category.assoc]
  rw [h3, ← h]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, h2]

/-- Two bundles are isomorphic if there is an isomorphism of the ambient representations which
commutes with the idempotents. -/
def isoOfIdempotent {E F : ContinuousBundle G X} (τ : E.ambient ≅ F.ambient)
    (h : ∀ x, idemAt E x ≫ τ.hom.hom = τ.hom.hom ≫ idemAt F x) : E ≅ F where
  hom := liftHom E F ((fromPointBundle ℂ G X).map τ.hom) (.constant _)
  inv := liftHom F E ((fromPointBundle ℂ G X).map τ.inv) (.constant _)
  hom_inv_id := by
    refine hom_ext_fibre fun x ↦ ?_
    exact conj_retract_eq_id (congrArg Action.Hom.hom τ.hom_inv_id)
      (congrArg (fun m ↦ m.app (ActionCategory.objEquiv G X x)) E.retract) (h x)
  inv_hom_id := by
    refine hom_ext_fibre fun x ↦ ?_
    have h1 : τ.hom.hom ≫ τ.inv.hom = 𝟙 _ := congrArg Action.Hom.hom τ.hom_inv_id
    have h2 : τ.inv.hom ≫ τ.hom.hom = 𝟙 _ := congrArg Action.Hom.hom τ.inv_hom_id
    refine conj_retract_eq_id h2
      (congrArg (fun m ↦ m.app (ActionCategory.objEquiv G X x)) F.retract) ?_
    change idemAt F x ≫ τ.inv.hom = τ.inv.hom ≫ idemAt E x
    have h3 : idemAt F x = τ.inv.hom ≫ idemAt E x ≫ τ.hom.hom := by
      rw [h x, ← Category.assoc, h2, Category.id_comp]
    rw [h3, Category.assoc, Category.assoc, h1, Category.comp_id]

/-! ### Functions on a finite set with values in a representation -/

section Push

variable (S : Type) [MulAction G S] [Finite S]

/-- The representation of `G` on the functions `S → V` for a finite `G`-set `S` and a representation
`V`. -/
def pushRep (V : FDRep ℂ G) : FDRep ℂ G where
  V := FGModuleCat.of ℂ (S → V.V)
  ρ := {
    toFun := fun g ↦ .of (FGModuleCat.ofHom (LinearMap.pi fun s ↦
      (actionHom V g).hom.hom.comp (LinearMap.proj (g⁻¹ • s))))
    map_one' := by
      refine congrArg End.of (FGModuleCat.hom_ext (LinearMap.ext fun f ↦ funext fun s ↦ ?_))
      change (actionHom V 1).hom.hom (f ((1 : G)⁻¹ • s)) = f s
      rw [actionHom_one, inv_one, one_smul]
      rfl
    map_mul' := fun g h ↦ by
      refine congrArg End.of (FGModuleCat.hom_ext (LinearMap.ext fun f ↦ funext fun s ↦ ?_))
      change (actionHom V (g * h)).hom.hom (f ((g * h)⁻¹ • s)) =
        (actionHom V g).hom.hom ((actionHom V h).hom.hom (f (h⁻¹ • g⁻¹ • s)))
      rw [actionHom_mul, mul_inv_rev, mul_smul]
      rfl }

theorem pushRep_actionHom_apply (V : FDRep ℂ G) (g : G) (f : S → V.V) (s : S) :
    (actionHom (pushRep S V) g).hom.hom f s = (actionHom V g).hom.hom (f (g⁻¹ • s)) := rfl

/-- The linear map `(S → V) → (S → W)` given by a family of linear maps `V → W`. -/
def blockHom {V W : FGModuleCat.{0} ℂ} (a : S → (V ⟶ W)) :
    FGModuleCat.of ℂ (S → V) ⟶ FGModuleCat.of ℂ (S → W) :=
  FGModuleCat.ofHom (LinearMap.pi fun s ↦ (a s).hom.hom.comp (LinearMap.proj s))

theorem blockHom_apply {V W : FGModuleCat.{0} ℂ} (a : S → (V ⟶ W)) (f : S → V) (s : S) :
    (blockHom S a).hom.hom f s = (a s).hom.hom (f s) := rfl

omit [MulAction G X] in
theorem matrixContinuous_blockHom {V W : FGModuleCat.{0} ℂ} {a : X → S → (V ⟶ W)}
    (ha : ∀ s, MatrixContinuous fun x ↦ a x s) : MatrixContinuous fun x ↦ blockHom S (a x) := by
  have := Fintype.ofFinite S
  let π (s : S) : FGModuleCat.of ℂ (S → V) ⟶ V := FGModuleCat.ofHom (LinearMap.proj s)
  let ι (s : S) : W ⟶ FGModuleCat.of ℂ (S → W) :=
    FGModuleCat.ofHom (LinearMap.single ℂ (fun _ : S ↦ W) s)
  have h1 : MatrixContinuous fun x ↦ ∑ s, π s ≫ a x s ≫ ι s := by
    refine matrixContinuous_finsetSum (Finset.univ : Finset S)
      (f := fun s x ↦ π s ≫ a x s ≫ ι s) fun s _ ↦ ?_
    exact MatrixContinuous.comp (.const (π s)) (MatrixContinuous.comp (ha s) (.const (ι s)))
  refine fun l ↦ (h1 l).congr fun x ↦ congrArg l ?_
  refine FGModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_)
  have h2 : (∑ s, π s ≫ a x s ≫ ι s).hom.hom f = ∑ s, Pi.single s ((a x s).hom.hom (f s)) := by
    let ev : (FGModuleCat.of ℂ (S → V) ⟶ FGModuleCat.of ℂ (S → W)) →+ (S → W) :=
      { toFun := fun m ↦ m.hom.hom f
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    exact map_sum ev _ _
  rw [h2]
  exact Finset.univ_sum_single _

/-! ### The transfer of bundles -/

variable [TopologicalSpace S]

/-- The transfer of a morphism of product bundles on `S × X`. -/
def pushProductHom {V W : FDRep ℂ G} (a : (fromPointBundle ℂ G (S × X)).obj V ⟶
    (fromPointBundle ℂ G (S × X)).obj W) :
    (fromPointBundle ℂ G X).obj (pushRep S V) ⟶ (fromPointBundle ℂ G X).obj (pushRep S W) where
  app := ((pushProduct S X).map a).app
  naturality _ _ b := ((pushProduct S X).map a).naturality b

variable (X) in
/-- **The transfer** of bundles along the projection `S × X → X`, as a functor. -/
def pushFunctor : ContinuousBundle G (S × X) ⥤ ContinuousBundle G X where
  obj E := {
    family := (pushProduct S X).obj E.family
    ambient := pushRep S E.ambient
    incl := ⟨((pushProduct S X).map E.incl).app, fun _ _ b ↦
      ((pushProduct S X).map E.incl).naturality b⟩
    proj := ⟨((pushProduct S X).map E.proj).app, fun _ _ b ↦
      ((pushProduct S X).map E.proj).naturality b⟩
    retract := ((pushProduct S X).map_comp _ _).symm.trans
      ((congrArg (pushProduct S X).map E.retract).trans ((pushProduct S X).map_id _))
    regular := matrixContinuous_blockHom S (a := fun x s ↦ fibreMap (E.proj ≫ E.incl) (s, x))
      fun s ↦ MatrixContinuous.pull E.regular (Continuous.prodMk_right s) }
  map {E F} u := ⟨(pushProduct S X).map u.val, matrixContinuous_blockHom S
      (a := fun x s ↦ fibreMap (E.proj ≫ u.val ≫ F.incl) (s, x))
      fun s ↦ MatrixContinuous.pull u.property (Continuous.prodMk_right s)⟩
  map_id _ := Subtype.ext ((pushProduct S X).map_id _)
  map_comp _ _ := Subtype.ext ((pushProduct S X).map_comp _ _)

instance : (pushFunctor X S (G := G)).Additive where
  map_add := Subtype.ext ((pushProduct S X).map_add)

variable (X) in
/-- **The transfer** `K_G(S × X) → K_G(X)` along the projection. -/
def pushK : ContinuousK G (S × X) →+ ContinuousK G X := SplitK0.map (pushFunctor X S)

theorem pushK_of (E : ContinuousBundle G (S × X)) :
    pushK X S (SplitK0.of E) = SplitK0.of ((pushFunctor X S).obj E) := SplitK0.map_of _ E

theorem idemAt_pushFunctor (E : ContinuousBundle G (S × X)) (x : X) :
    idemAt ((pushFunctor X S).obj E) x = blockHom S fun s ↦ idemAt E (s, x) := rfl

/-- The projection `S × X → X` induces `K_G(X) → K_G(S × X)`. -/
abbrev sndK : ContinuousK G X →+* ContinuousK G (S × X) :=
  pullContinuousK (sndMap S X) continuous_snd

/-- The isomorphism `V ⊗ (S → W) ≅ (S → V ⊗ W)` of representations. -/
def pushRepTensorIso (V W : FDRep ℂ G) : V ⊗ pushRep S W ≅ pushRep S (V ⊗ W) :=
  have := Fintype.ofFinite S
  Action.mkIso (LinearEquiv.toFGModuleCatIso
    (TensorProduct.piRight ℂ ℂ V.V fun _ : S ↦ W.V)) fun g ↦ by
      refine FGModuleCat.hom_ext (TensorProduct.ext' fun v f ↦ funext fun s ↦ ?_)
      change ((actionHom V g).hom.hom v) ⊗ₜ[ℂ] ((actionHom W g).hom.hom (f (g⁻¹ • s))) = _
      rfl

/-- **The projection formula** for the transfer. -/
theorem pushK_mul (a : ContinuousK G X) (z : ContinuousK G (S × X)) :
    pushK X S (sndK S a * z) = a * pushK X S z := by
  have key (E : ContinuousBundle G X) (F : ContinuousBundle G (S × X)) :
      pushK X S (sndK S (SplitK0.of E) * SplitK0.of F) =
        SplitK0.of E * pushK X S (SplitK0.of F) := by
    have h1 : sndK S (SplitK0.of E) =
      SplitK0.of ((ContinuousBundle.pull (sndMap S X) continuous_snd).obj E) :=
      pullContinuousK_of _ _ E
    rw [h1, SplitK0.of_mul_of, pushK_of, pushK_of, SplitK0.of_mul_of]
    refine (SplitK0.of_congr (isoOfIdempotent (pushRepTensorIso S E.ambient F.ambient)
      fun x ↦ ?_)).symm
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun v f ↦ funext fun s ↦ ?_)
    change ((idemAt E x).hom.hom v) ⊗ₜ[ℂ] ((idemAt F (s, x)).hom.hom (f s)) = _
    rfl
  obtain ⟨E, E', rfl⟩ := SplitK0.exists_eq_sub a
  obtain ⟨F, F', rfl⟩ := SplitK0.exists_eq_sub z
  simp only [map_sub, sub_mul, mul_sub, key]

/-- The transfer commutes with changes of the group and pullbacks. -/
theorem resK_pushK {H : Type u'} [Group H] {Y : Type v'} [TopologicalSpace Y] [MulAction H Y]
    [MulAction H S] {φ : H →* G} (f : Y →ₑ[φ] X) (hf : Continuous f)
    (k : S × Y →ₑ[φ] S × X) (hk : Continuous k) (h : ∀ s y, k (s, y) = (s, f y))
    (hS : ∀ (b : H) (s : S), b • s = φ b • s) (z : ContinuousK G (S × X)) :
    resK f hf (pushK X S z) = pushK Y S (resK k hk z) := by
  have key (E : ContinuousBundle G (S × X)) :
      resK f hf (pushK X S (SplitK0.of E)) = pushK Y S (resK k hk (SplitK0.of E)) := by
    rw [pushK_of, resK_of, resK_of, pushK_of]
    let τ : (Action.res _ φ).obj (pushRep S E.ambient) ≅
        pushRep S ((Action.res _ φ).obj E.ambient) := Action.mkIso (Iso.refl _) fun b ↦ by
      refine FGModuleCat.hom_ext (LinearMap.ext fun u ↦ funext fun s ↦ ?_)
      change (actionHom E.ambient (φ b)).hom.hom (u ((φ b)⁻¹ • s)) =
        (actionHom E.ambient (φ b)).hom.hom (u (b⁻¹ • s))
      rw [hS, map_inv]
    refine SplitK0.of_congr (isoOfIdempotent τ fun y ↦ ?_)
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (blockHom S fun s ↦ idemAt E (s, f y)) = blockHom S fun s ↦ idemAt E (k (s, y))
    simp only [h]
  obtain ⟨E, F, rfl⟩ := SplitK0.exists_eq_sub z
  simp only [map_sub, key]

/-- The transfer of a product bundle. -/
theorem pushK_productBundleK (V : FDRep ℂ G) :
    pushK X S (productBundleK G (S × X) (SplitK0.of V)) =
      productBundleK G X (SplitK0.of (pushRep S V)) := by
  rw [productBundleK_of, productBundleK_of, pushK_of]
  refine SplitK0.of_congr (isoOfIdempotent (Iso.refl _) fun x ↦ ?_)
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  refine Eq.trans ?_ (Category.id_comp _).symm
  exact congrArg (blockHom S) (funext fun s ↦ Category.id_comp _)

/-- The transfer of the unit element is the class of the permutation representation. -/
theorem pushK_one : pushK X S (1 : ContinuousK G (S × X)) =
    productBundleK G X (SplitK0.of (pushRep S (𝟙_ (FDRep ℂ G)))) := by
  refine Eq.trans (congrArg _ ?_) (pushK_productBundleK S (𝟙_ (FDRep ℂ G)))
  rw [← SplitK0.one_def, map_one]

end Push

end TopComb.BurnsideRing
