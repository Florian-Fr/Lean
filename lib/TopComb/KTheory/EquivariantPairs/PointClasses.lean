module

public import TopComb.KTheory.EquivariantPairs.ProductTransfer

/-!
# Classes of open and closed subspaces and the transfer

Let `χ` be the characteristic function of an open and closed `G`-subspace of `X`. The bundle which
is the trivial line bundle on this subspace and zero outside of it defines an idempotent element
`TopComb.BurnsideRing.cutClass χ` of `K_G(X)`. Its restriction along a map into the subspace is `1`,
and its restriction along a map into the complement is `0`.

For a fixed point `s` of a finite discrete `G`-set `S` the subspace `{s} × X` of `S × X` gives the
class `TopComb.BurnsideRing.pointClass s`. Its transfer to `X` is `1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology MulAction
open scoped MonoidalCategory TensorProduct Classical

namespace TauCeti.SplitK0

universe w₁ v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] [EssentiallySmall.{w₁} C] [Preadditive C]
  [HasBinaryBiproducts C]

theorem of_eq_of_split {X Y Y' : C} {e : X ⟶ X} {i : Y ⟶ X} {p : X ⟶ Y} {i' : Y' ⟶ X} {p' : X ⟶ Y'}
    (h1 : i ≫ p = 𝟙 Y) (h2 : p ≫ i = e) (h1' : i' ≫ p' = 𝟙 Y') (h2' : p' ≫ i' = e) :
    (of Y : SplitK0.{w₁} C) = of Y' := by
  refine of_congr ⟨i ≫ p', i' ≫ p, ?_, ?_⟩
  · rw [Category.assoc, reassoc_of% h2', ← h2, Category.assoc, h1, Category.comp_id, h1]
  · rw [Category.assoc, reassoc_of% h2, ← h2', Category.assoc, h1', Category.comp_id, h1']

end TauCeti.SplitK0

namespace TopComb.BurnsideRing

universe u v w u' v'

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]

open ContinuousBundle

/-- A characteristic function of an open and closed invariant subspace. -/
structure CutFunction (G : Type u) [Group G] (X : Type v) [TopologicalSpace X]
    [MulAction G X] where
  /-- The function. -/
  toFun : X → ℂ
  continuous_toFun : Continuous toFun
  map_smul : ∀ (g : G) x, toFun (g • x) = toFun x
  mul_self : ∀ x, toFun x * toFun x = toFun x

namespace CutFunction

variable (χ : CutFunction G X)

/-- The multiplication by the characteristic function on the trivial line bundle. -/
def endo : (trivial G X).obj (𝟙_ (FDRep ℂ G)) ⟶ (trivial G X).obj (𝟙_ (FDRep ℂ G)) :=
  liftHom _ _ (homOfFun (fun x ↦ χ.toFun x • 𝟙 (𝟙_ (FGModuleCat ℂ))) fun g x ↦ by
    rw [χ.map_smul]
    rfl) (MatrixContinuous.smul_fun χ.continuous_toFun (.const _))

theorem onFibre_endo (x : X) : onFibre χ.endo x = χ.toFun x • 𝟙 (𝟙_ (FGModuleCat ℂ)) :=
  (Category.id_comp _).trans (Category.comp_id _)

theorem endo_idem : χ.endo ≫ χ.endo = χ.endo := by
  refine hom_ext_onFibre fun x ↦ ?_
  rw [onFibre_comp, onFibre_endo]
  exact (smul_id_comp_smul_id _ _ _).trans (congrArg (· • _) (χ.mul_self x))

/-- The class of the line bundle on the subspace. -/
def cutClass : ContinuousK G X := SplitK0.of (SplitK0.idemImage χ.endo χ.endo_idem)

theorem of_trivial_unit :
    (SplitK0.of ((trivial G X).obj (𝟙_ (FDRep ℂ G))) : ContinuousK G X) = 1 := by
  rw [← productBundleK_of, ← SplitK0.one_def, map_one]

variable {H : Type u'} [Group H] {Y : Type v'} [TopologicalSpace Y] [MulAction H Y] {φ : H →* G}

theorem resK_cutClass_of_one (f : Y →ₑ[φ] X) (hf : Continuous f) (h : ∀ y, χ.toFun (f y) = 1) :
    resK f hf χ.cutClass = 1 := by
  obtain ⟨i, p, h1, h2⟩ := SplitK0.exists_idemImage χ.endo χ.endo_idem
  let R := resPull f hf
  have h3 : R.map i ≫ R.map p = 𝟙 _ :=
    (R.map_comp _ _).symm.trans ((congrArg R.map h1).trans (R.map_id _))
  have h4 : R.map p ≫ R.map i = 𝟙 _ := by
    refine (R.map_comp _ _).symm.trans ((congrArg R.map h2).trans (hom_ext_onFibre fun y ↦ ?_))
    exact (χ.onFibre_endo (f y)).trans ((congrArg (· • _) (h y)).trans (one_smul _ _))
  refine (resK_of f hf _).trans (((SplitK0.of_congr ⟨R.map i, R.map p, h3, h4⟩)).trans ?_)
  refine (resK_of f hf _).symm.trans ?_
  rw [of_trivial_unit, map_one]

theorem resK_cutClass_of_zero (f : Y →ₑ[φ] X) (hf : Continuous f) (h : ∀ y, χ.toFun (f y) = 0) :
    resK f hf χ.cutClass = 0 := by
  obtain ⟨i, p, h1, h2⟩ := SplitK0.exists_idemImage χ.endo χ.endo_idem
  let R := resPull f hf
  have h3 : R.map i ≫ R.map p = 𝟙 _ :=
    (R.map_comp _ _).symm.trans ((congrArg R.map h1).trans (R.map_id _))
  have h4 : R.map p ≫ R.map i = 0 := by
    refine (R.map_comp _ _).symm.trans ((congrArg R.map h2).trans (hom_ext_onFibre fun y ↦ ?_))
    exact (χ.onFibre_endo (f y)).trans ((congrArg (· • _) (h y)).trans (zero_smul _ _))
  refine (resK_of f hf _).trans (SplitK0.of_eq_zero_of_isZero ((IsZero.iff_id_eq_zero _).2 ?_))
  calc 𝟙 (R.obj (SplitK0.idemImage χ.endo χ.endo_idem))
      = (R.map i ≫ R.map p) ≫ R.map i ≫ R.map p := by rw [h3, Category.comp_id]
    _ = 0 := by rw [Category.assoc, reassoc_of% h4, zero_comp, comp_zero]

end CutFunction

section Points

variable (S : Type) [MulAction G S] [Finite S] [TopologicalSpace S] [DiscreteTopology S]

/-- The characteristic function of `{s} × X`. -/
def pointFunction (s : S) (hs : ∀ g : G, g • s = s) : CutFunction G (S × X) where
  toFun z := if z.1 = s then 1 else 0
  continuous_toFun := (continuous_of_discreteTopology (f := fun t : S ↦
    (if t = s then 1 else 0 : ℂ))).comp continuous_fst
  map_smul g z := by
    have h : g • z.1 = s ↔ z.1 = s := by
      conv_lhs => rw [← hs g]
      exact smul_left_cancel_iff g
    simp only [Prod.smul_fst, h]
  mul_self z := by split_ifs <;> simp

/-- The transfer of the class of `{s} × X` is the unit element. -/
theorem pushK_pointClass (s : S) (hs : ∀ g : G, g • s = s) :
    pushK X S (pointFunction S s hs).cutClass = 1 := by
  let χ := pointFunction (X := X) S s hs
  let T := trivial G (S × X)
  let ι : 𝟙_ (FDRep ℂ G) ⟶ pushRep S (𝟙_ (FDRep ℂ G)) :=
    ⟨FGModuleCat.ofHom (LinearMap.single ℂ (fun _ : S ↦ ℂ) s), fun g ↦ by
      refine FGModuleCat.hom_ext (LinearMap.ext_ring (funext fun t ↦ ?_))
      change (Pi.single s 1 : S → ℂ) t = (Pi.single s 1 : S → ℂ) (g⁻¹ • t)
      have h : g⁻¹ • t = s ↔ t = s := by
        conv_lhs => rw [← hs g⁻¹]
        exact smul_left_cancel_iff g⁻¹
      simp only [Pi.single_apply, h]⟩
  let π : pushRep S (𝟙_ (FDRep ℂ G)) ⟶ 𝟙_ (FDRep ℂ G) :=
    ⟨FGModuleCat.ofHom (LinearMap.proj s), fun g ↦ by
      refine FGModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_)
      change f (g⁻¹ • s) = f s
      rw [hs]⟩
  let A := (pushFunctor X S).obj (T.obj (𝟙_ (FDRep ℂ G)))
  let j : (trivial G X).obj (𝟙_ (FDRep ℂ G)) ⟶ A :=
    liftHom _ _ ((fromPointBundle ℂ G X).map ι) (.constant _)
  let q : A ⟶ (trivial G X).obj (𝟙_ (FDRep ℂ G)) :=
    liftHom _ _ ((fromPointBundle ℂ G X).map π) (.constant _)
  obtain ⟨i, p, h1, h2⟩ := SplitK0.exists_idemImage χ.endo χ.endo_idem
  let R := pushFunctor (G := G) X S
  have h3 : R.map i ≫ R.map p = 𝟙 _ :=
    (R.map_comp _ _).symm.trans ((congrArg R.map h1).trans (R.map_id _))
  have h4 : R.map p ≫ R.map i = R.map χ.endo := (R.map_comp _ _).symm.trans (congrArg R.map h2)
  refine (pushK_of S _).trans ((SplitK0.of_eq_of_split h3 h4 (i' := j) (p' := q) ?_ ?_).trans
    CutFunction.of_trivial_unit)
  · refine hom_ext_onFibre fun x ↦ FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
    exact Pi.single_eq_same (M := fun _ : S ↦ ℂ) s 1
  · refine hom_ext_onFibre fun x ↦ FGModuleCat.hom_ext (LinearMap.ext fun f ↦ funext fun t ↦ ?_)
    let f' : S → ℂ := f
    change (Pi.single s (f' s) : S → ℂ) t = (if t = s then 1 else 0 : ℂ) * f' t
    split_ifs with h
    · rw [h, Pi.single_eq_same, one_mul]
    · rw [Pi.single_eq_of_ne h, zero_mul]

end Points

end TopComb.BurnsideRing
