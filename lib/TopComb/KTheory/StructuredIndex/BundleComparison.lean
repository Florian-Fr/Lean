module

public import TopComb.KTheory.EquivariantPairs.GroupChange
public import TopComb.KTheory.StructuredIndex.HopfBundle
public import TopComb.KTheory.StructuredIndex.SymmetricFamilies

/-!
# Comparison of the bundles of idempotent operators

Let `e(x)` be a continuous equivariant family of idempotent operators on a representation. The
classes of the bundles `im e(x)` are compared for different representations.

* `TopComb.BurnsideRing.of_opBundle_congr`: equivariant linear maps which are inverse to each other
  on the images give an isomorphism.
* `TopComb.BurnsideRing.resK_opBundle`: the pullback along a homomorphism of groups.
* `TopComb.BurnsideRing.of_opBundle_twist`: a twist of the representation by a character `χ` is the
  multiplication by `χ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Module
open scoped MonoidalCategory

namespace TopComb.BurnsideRing

open ContinuousBundle

universe u v u' v'

section Congr

variable {G : Type} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
  {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'}

/-- Equivariant linear maps `a` and `b` that intertwine two families of idempotents and are inverse
to each other on the images give an isomorphism of the bundles of the images. -/
theorem of_opBundle_congr {e : X → V →L[ℂ] V} {hc : Continuous e}
    {hi : ∀ x v, e x (e x v) = e x v} {hg : ∀ g x v, e (g • x) (ρ g v) = ρ g (e x v)}
    {e' : X → V' →L[ℂ] V'} {hc' : Continuous e'} {hi' : ∀ x v, e' x (e' x v) = e' x v}
    {hg' : ∀ g x v, e' (g • x) (ρ' g v) = ρ' g (e' x v)} (a : V →ₗ[ℂ] V') (b : V' →ₗ[ℂ] V)
    (ha : ∀ g v, a (ρ g v) = ρ' g (a v)) (hb : ∀ g v, b (ρ' g v) = ρ g (b v))
    (hae : ∀ x v, a (e x v) = e' x (a v)) (hbe : ∀ x v, b (e' x v) = e x (b v))
    (hab : ∀ x v, b (a (e x v)) = e x v) (hba : ∀ x v, a (b (e' x v)) = e' x v) :
    (SplitK0.of (opBundle ρ e hc hi hg) : ContinuousK G X) =
      SplitK0.of (opBundle ρ' e' hc' hi' hg') := by
  have h1 : MatrixContinuous fun x ↦ ofOp (e x) ≫ FGModuleCat.ofHom a :=
    (matrixContinuous_ofOp hc).comp (.const _)
  have h2 : MatrixContinuous fun x ↦ ofOp (e' x) ≫ FGModuleCat.ofHom b :=
    (matrixContinuous_ofOp hc').comp (.const _)
  have h3 (x : X) (v : V) : b (e' x (a (e x v))) = e x v := by rw [← hae, hi, hab]
  have h4 (x : X) (v : V') : a (e x (b (e' x v))) = e' x v := by rw [← hbe, hi', hba]
  obtain ⟨i⟩ := nonempty_iso_of_ambientFun (E := opBundle ρ e hc hi hg)
    (F := opBundle ρ' e' hc' hi' hg') (fun x ↦ ofOp (e x) ≫ FGModuleCat.ofHom a)
    (fun x ↦ ofOp (e' x) ≫ FGModuleCat.ofHom b)
    (fun g x ↦ FGModuleCat.hom_ext (LinearMap.ext fun v ↦
      (congrArg a (hg g x v)).trans (ha g (e x v))))
    (fun g x ↦ FGModuleCat.hom_ext (LinearMap.ext fun v ↦
      (congrArg b (hg' g x v)).trans (hb g (e' x v)))) h1 h2
    (fun x ↦ (FGModuleCat.hom_ext (LinearMap.ext (h3 x))).trans
      (idemFun_opBundle ρ e hc hi hg x).symm)
    fun x ↦ (FGModuleCat.hom_ext (LinearMap.ext (h4 x))).trans
      (idemFun_opBundle ρ' e' hc' hi' hg' x).symm
  exact SplitK0.of_congr i

/-- The one-dimensional representation of a character. -/
def charRep (χ : G →* ℂ) : Representation ℂ G ℂ where
  toFun g := χ g • LinearMap.id
  map_one' := by rw [map_one, one_smul]; rfl
  map_mul' g h := by
    rw [map_mul, mul_smul]
    exact LinearMap.ext fun z ↦ rfl

/-- The twist of a representation by a character. -/
def charTwist (χ : G →* ℂ) (ρ : Representation ℂ G V) : Representation ℂ G V where
  toFun g := χ g • ρ g
  map_one' := by rw [map_one, map_one, one_smul]
  map_mul' g h := by
    rw [map_mul, map_mul]
    exact LinearMap.ext fun v ↦ by
      change (χ g * χ h) • ρ g (ρ h v) = χ g • ρ g (χ h • ρ h v)
      rw [map_smul, smul_smul]

/-- **The twist by a character** of the group is the multiplication by the class of the
character. -/
theorem of_opBundle_twist (χ : G →* ℂ) {σ : Representation ℂ G V} (hσ : ∀ g v, σ g v = χ g • ρ g v)
    {e : X → V →L[ℂ] V}
    {hc : Continuous e} {hi : ∀ x v, e x (e x v) = e x v}
    {hg : ∀ g x v, e (g • x) (ρ g v) = ρ g (e x v)}
    {hg' : ∀ g x v, e (g • x) (σ g v) = σ g (e x v)} :
    (SplitK0.of (opBundle σ e hc hi hg') : ContinuousK G X) =
      (SplitK0.of (FDRep.of (charRep χ)) : repRing ℂ G) •
        (SplitK0.of (opBundle ρ e hc hi hg) : ContinuousK G X) := by
  let L : FDRep ℂ G := FDRep.of (charRep χ)
  let M : FDRep ℂ G := FDRep.of ρ
  let l : (L ⊗ M).V ⟶ FGModuleCat.of ℂ V := (λ_ (FGModuleCat.of ℂ V)).hom
  let l' : FGModuleCat.of ℂ V ⟶ (L ⊗ M).V := (λ_ (FGModuleCat.of ℂ V)).inv
  have hl : l ≫ l' = 𝟙 _ := (λ_ (FGModuleCat.of ℂ V)).hom_inv_id
  have hl' : l' ≫ l = 𝟙 _ := (λ_ (FGModuleCat.of ℂ V)).inv_hom_id
  have h1 (g : G) : actionHom (L ⊗ M) g ≫ l = l ≫ ofOp (LinearMap.toContinuousLinearMap (σ g)) :=
    FGModuleCat.hom_ext (TensorProduct.ext' fun z v ↦ by
      change (χ g * z) • ρ g v = σ g (z • v)
      rw [map_smul, hσ, smul_smul, mul_comm])
  have h2 (x : X) : tensorFun (V₁ := L) (V₂ := L) (W₁ := M) (W₂ := M) (𝟙 _) (ofOp (e x)) ≫ l =
      l ≫ ofOp (e x) := FGModuleCat.hom_ext (TensorProduct.ext' fun z v ↦ by
        change z • e x v = e x (z • v)
        rw [map_smul])
  have h3 (x : X) : ofOp (e x) ≫ ofOp (e x) = ofOp (e x) :=
    FGModuleCat.hom_ext (LinearMap.ext (hi x))
  have h4 (g : G) (x : X) : ofOp (LinearMap.toContinuousLinearMap (σ g)) ≫ ofOp (e (g • x)) =
      ofOp (e x) ≫ ofOp (LinearMap.toContinuousLinearMap (σ g)) :=
    FGModuleCat.hom_ext (LinearMap.ext (hg' g x))
  have h5 (g : G) : l' ≫ actionHom (L ⊗ M) g =
      ofOp (LinearMap.toContinuousLinearMap (σ g)) ≫ l' := by
    rw [← cancel_mono l, Category.assoc, h1, ← Category.assoc, hl', Category.assoc, hl']
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  have hE (x : X) : idemFun ((trivial G X).obj L ⊗ opBundle ρ e hc hi hg) x =
      l ≫ ofOp (e x) ≫ l' := by
    rw [idemFun_tensor, idemFun_trivial, idemFun_opBundle, ← Category.assoc, ← h2 x,
      Category.assoc, hl, Category.comp_id]
    rfl
  have h6 (x : X) : (l ≫ ofOp (e x)) ≫ ofOp (e x) ≫ l' = l ≫ ofOp (e x) ≫ l' := by
    rw [Category.assoc, ← Category.assoc (ofOp (e x)), h3]
  have h7 (x : X) : (ofOp (e x) ≫ l') ≫ l ≫ ofOp (e x) = ofOp (e x) := by
    rw [Category.assoc, ← Category.assoc l', hl', Category.id_comp, h3]
  have hm : MatrixContinuous fun x ↦ ofOp (e x) := matrixContinuous_ofOp hc
  obtain ⟨i⟩ := nonempty_iso_of_ambientFun (E := (trivial G X).obj L ⊗ opBundle ρ e hc hi hg)
    (F := opBundle σ e hc hi hg') (fun x ↦ l ≫ ofOp (e x)) (fun x ↦ ofOp (e x) ≫ l')
    (fun g x ↦ (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ofOp (e (g • x))) (h1 g)).trans
      ((Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (h4 g x)).trans
        (Category.assoc _ _ _).symm))))
    (fun g x ↦ (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ l') (h4 g x)).trans
      ((Category.assoc _ _ _).trans ((congrArg (ofOp (e x) ≫ ·) (h5 g).symm).trans
        (Category.assoc _ _ _).symm)))) ((MatrixContinuous.const l).comp hm) (hm.comp (.const l'))
    (fun x ↦ (h6 x).trans (hE x).symm)
    fun x ↦ (h7 x).trans (idemFun_opBundle σ e hc hi hg' x).symm
  rw [Algebra.smul_def]
  refine Eq.trans ?_ (congrArg (· * _) (productBundleK_of G X L).symm)
  exact (SplitK0.of_congr i).symm.trans (SplitK0.of_mul_of _ _).symm

end Congr

section Restriction

variable {G : Type} [Group G] {H : Type} [Group H] {φ : H →* G} {X : Type v} [TopologicalSpace X]
  [MulAction G X] {Y : Type v'} [TopologicalSpace Y] [MulAction H Y]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ G V} {σ : Representation ℂ H V}

/-- **The pullback along a homomorphism of groups** of a bundle of images. -/
theorem resK_opBundle (hσ : ∀ h v, σ h v = ρ (φ h) v) (f : Y →ₑ[φ] X) (hf : Continuous f)
    {e : X → V →L[ℂ] V} {hc : Continuous e} {hi : ∀ x v, e x (e x v) = e x v}
    {hg : ∀ g x v, e (g • x) (ρ g v) = ρ g (e x v)}
    {hg' : ∀ h y v, e (f (h • y)) (σ h v) = σ h (e (f y) v)} :
    resK f hf (SplitK0.of (opBundle ρ e hc hi hg)) =
      SplitK0.of (opBundle σ (fun y ↦ e (f y)) (hc.comp hf) (fun y ↦ hi (f y)) hg') := by
  rw [resK_of]
  have h1 (y : Y) : ofOp (e (f y)) ≫ ofOp (e (f y)) = ofOp (e (f y)) :=
    FGModuleCat.hom_ext (LinearMap.ext fun v ↦ hi (f y) v)
  have h2 : MatrixContinuous fun y ↦ ofOp (e (f y)) := matrixContinuous_ofOp (hc.comp hf)
  have h3 (h : H) (y : Y) (v : V) : e (f (h • y)) (ρ (φ h) v) = σ h (e (f y) v) := by
    rw [← hσ]
    exact hg' h y v
  have h4 (h : H) (y : Y) (v : V) : e (f (h • y)) (σ h v) = ρ (φ h) (e (f y) v) := by
    rw [← hσ]
    exact hg' h y v
  obtain ⟨i⟩ := nonempty_iso_of_ambientFun (E := (resPull f hf).obj (opBundle ρ e hc hi hg))
    (F := opBundle σ (fun y ↦ e (f y)) (hc.comp hf) (fun y ↦ hi (f y)) hg')
    (fun y ↦ ofOp (e (f y))) (fun y ↦ ofOp (e (f y)))
    (fun h y ↦ FGModuleCat.hom_ext (LinearMap.ext (h3 h y)))
    (fun h y ↦ FGModuleCat.hom_ext (LinearMap.ext (h4 h y))) h2 h2
    (fun y ↦ (h1 y).trans (idemFun_opBundle ρ e hc hi hg (f y)).symm)
    fun y ↦ (h1 y).trans (idemFun_opBundle σ (fun y ↦ e (f y)) _ _ _ y).symm
  exact SplitK0.of_congr i

end Restriction

end TopComb.BurnsideRing
