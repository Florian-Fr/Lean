module

public import TopComb.AlgebraicHelly.ShatterLinearBicomplex
public import TopComb.AlgebraicHelly.ShatterBicomplexNaturality
public import TopComb.Leray.ShatterVandermondeBasis

/-!
# The basis-change isomorphism of the fixed-degree Koszul total complexes

Apply the already proved exterior-basis change to each exterior and coefficient
degree, then to each bicomplex group and diagonal. Both differentials
commute with this change, so the total cochain complexes are isomorphic.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module HomologicalComplex
open TopComb.Leray.ShatterKoszul

namespace TopComb.AlgebraicHelly.ShatterRestrictionCochains

universe u v w z

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
    {F : Type v} [Field F] [CharP F 2]
    (C : ShatterRestrictionCochains.{u,v,w} ι F)
    {U : Type u} [AddCommGroup U] [Module F U]
    {J : Type z} [Fintype J] [LinearOrder J] {L : Type z} [Fintype L] [LinearOrder L]
    (b : Basis J F U) (c : Basis L F U) (f : U ≃ₗ[F] U)

/-- The invertible change on every polynomial/exterior degree of the arrays. -/
def basisChangeArrayEquiv (q : ℤ) : C.Array (J:=J) q ≃ₗ[F] C.Array (J:=L) q where
  toFun x e k := (C.D q).basisChangeGroupEquiv b c f e k (x e k)
  map_add' x y := by funext e k; exact map_add _ _ _
  map_smul' a x := by funext e k; exact map_smul ((C.D q).basisChangeGroupEquiv b c f e k) a (x e k)
  invFun x e k := ((C.D q).basisChangeGroupEquiv b c f e k).symm (x e k)
  left_inv x := by funext e k; exact LinearEquiv.symm_apply_apply _ _
  right_inv x := by funext e k; exact LinearEquiv.apply_symm_apply _ _

omit [Fintype ι] [DecidableEq ι] [CharP F 2] in
theorem basisChangeArrayEquiv_apply (q : ℤ) (x : C.Array (J:=J) q) (e k : ℕ) :
    C.basisChangeArrayEquiv b c f q x e k =
      (C.D q).basisChangeGroupEquiv b c f e k (x e k) := rfl

omit [Fintype ι] [DecidableEq ι] [CharP F 2] in
theorem basisChangeArrayEquiv_symm_apply (q : ℤ) (x : C.Array (J:=L) q) (e k : ℕ) :
    (C.basisChangeArrayEquiv b c f q).symm x e k =
      ((C.D q).basisChangeGroupEquiv b c f e k).symm (x e k) := rfl

/-- Horizontal naturality on degree arrays. -/
theorem basisChangeArrayEquiv_h (forms : L → ι → F) (q : ℤ) (x : C.Array (J:=J) q) :
    C.basisChangeArrayEquiv b c f q
      (C.arrayH (RestrictionDiagram.transformedForms b c f.toLinearMap forms) q x) =
    C.arrayH forms q (C.basisChangeArrayEquiv b c f q x) := by
  funext e k
  cases k with
  | zero => rw [basisChangeArrayEquiv_apply,arrayH_zero,arrayH_zero,map_zero]
  | succ k => rw [basisChangeArrayEquiv_apply,arrayH_succ,arrayH_succ,basisChangeArrayEquiv_apply]
              exact (C.D q).basisChangeGroupEquiv_D b c f forms e k (x (e+1) k)

omit [Fintype ι] [DecidableEq ι] [CharP F 2] in
/-- Vertical naturality on cochain coefficient arrays. -/
theorem basisChangeArrayEquiv_v (q : ℤ) (x : C.Array (J:=J) (q-1)) :
    C.basisChangeArrayEquiv b c f q (C.arrayV q x) =
      C.arrayV q (C.basisChangeArrayEquiv b c f (q-1) x) := by
  funext e k
  rw [basisChangeArrayEquiv_apply,arrayV_apply,arrayV_apply,basisChangeArrayEquiv_apply]
  exact ((C.D (q-1)).basisChangeGroupEquiv_natural b c (C.d q) f e k (x e k)).symm

/-- The change preserves the fixed-degree submodules, in both directions. -/
def basisChangeFixedEquiv (N : ℕ) (p q : ℤ) :
    C.FixedGroup J N p q ≃ₗ[F] C.FixedGroup L N p q where
  toFun x := ⟨C.basisChangeArrayEquiv b c f q x.val, by
    intro e k h
    rw [basisChangeArrayEquiv_apply,x.property e k h,map_zero]⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext (map_smul _ _ _)
  invFun y := ⟨(C.basisChangeArrayEquiv b c f q).symm y.val, by
    intro e k h
    rw [basisChangeArrayEquiv_symm_apply,y.property e k h,map_zero]⟩
  left_inv x := Subtype.ext (LinearEquiv.symm_apply_apply (C.basisChangeArrayEquiv b c f q) x.val)
  right_inv y := Subtype.ext (LinearEquiv.apply_symm_apply (C.basisChangeArrayEquiv b c f q) y.val)

/-- The change-of-basis bicomplex morphism. -/
def basisChangeBicomplexHom (forms : L → ι → F) (N : ℕ) :
    ShatterDoubleComplex.Hom
      (C.linearKoszulBicomplex (RestrictionDiagram.transformedForms b c f.toLinearMap forms) N)
      (C.linearKoszulBicomplex forms N) where
  app p q := (C.basisChangeFixedEquiv b c f N p q).toLinearMap
  comm_v p q := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact C.basisChangeArrayEquiv_v b c f q x.val
  comm_h p q := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact C.basisChangeArrayEquiv_h b c f forms q x.val

/-- The induced change-of-basis map on one total diagonal has an inverse. -/
def basisChangeDiagEquiv (forms : L → ι → F) (N : ℕ) (n : ℤ) :
    (C.linearKoszulBicomplex (RestrictionDiagram.transformedForms b c f.toLinearMap forms) N).Diag n
      ≃ₗ[F] (C.linearKoszulBicomplex forms N).Diag n where
  toFun x := ⟨fun p q => C.basisChangeFixedEquiv b c f N p q (x.val p q), by
    intro p q h
    change C.basisChangeFixedEquiv b c f N p q (x.val p q) = 0
    have h0 : (x.val p q : C.FixedGroup J N p q) = 0 := x.property p q h
    rw [h0]
    exact (C.basisChangeFixedEquiv b c f N p q).map_zero⟩
  map_add' x y := by apply Subtype.ext; funext p q; exact map_add _ _ _
  map_smul' a x := by apply Subtype.ext; funext p q; exact map_smul (C.basisChangeFixedEquiv b c f N p q) a (x.val p q)
  invFun y := ⟨fun p q => (C.basisChangeFixedEquiv b c f N p q).symm (y.val p q), by
    intro p q h
    change (C.basisChangeFixedEquiv b c f N p q).symm (y.val p q) = 0
    have h0 : (y.val p q : C.FixedGroup L N p q) = 0 := y.property p q h
    rw [h0]
    exact (C.basisChangeFixedEquiv b c f N p q).symm.map_zero⟩
  left_inv x := by apply Subtype.ext; funext p q; exact LinearEquiv.symm_apply_apply _ _
  right_inv y := by apply Subtype.ext; funext p q; exact LinearEquiv.apply_symm_apply _ _

/-- An isomorphism of the fixed-degree total complexes, not just their ranks. -/
def basisChangeTotalIso (forms : L → ι → F) (N : ℕ) :
    (C.linearKoszulBicomplex (RestrictionDiagram.transformedForms b c f.toLinearMap forms) N).total
      ≅ (C.linearKoszulBicomplex forms N).total :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (C.basisChangeDiagEquiv b c f forms N n).toModuleIso)
    (fun n m h => by
      let H := (C.basisChangeBicomplexHom b c f forms N).totalMap
      change H.f n ≫ _ = _ ≫ H.f m
      exact H.comm' n m h)

theorem basisChangeTotalIso_hom (forms : L → ι → F) (N : ℕ) :
    (C.basisChangeTotalIso b c f forms N).hom =
      (C.basisChangeBicomplexHom b c f forms N).totalMap := rfl

/-- In particular cohomology of the total complexes is isomorphic in each degree. -/
def basisChangeTotalHomologyIso (forms : L → ι → F) (N : ℕ) (q : ℤ) :
    (C.linearKoszulBicomplex (RestrictionDiagram.transformedForms b c f.toLinearMap forms) N).total.homology q
      ≅ (C.linearKoszulBicomplex forms N).total.homology q :=
  (homologyFunctor _ _ q).mapIso (C.basisChangeTotalIso b c f forms N)


/-- Equal coefficient families give the same fixed-degree total complex. -/
def totalIsoOfEqForms (a a' : J → ι → F) (h : a=a') (N : ℕ) :
    (C.linearKoszulBicomplex a N).total ≅ (C.linearKoszulBicomplex a' N).total := by
  subst a'
  exact Iso.refl _

end TopComb.AlgebraicHelly.ShatterRestrictionCochains
