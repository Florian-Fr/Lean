module

public import TopComb.Algebra.CategoryModuleProducts.FreeRank
public import TopComb.Algebra.CategoryModuleProducts.TensorGenerators

/-!
# Pairings of the K-groups of modules over categories

Let `R` be a commutative ring and let `Γ` and `Λ` be small categories. For a finitely generated free
`RΓ`-module `M` and an automorphism `b` of a finitely generated projective `RΛ`-module `N` there is
the automorphism `1 ⊗ b` of the `R(Γ × Λ)`-module `M ⊗_R N`. We show that this defines a pairing

`K₀(RΓ, free) × K(RΛ) → K(R(Γ × Λ))`

for each of the groups `K` of (11.23)–(11.28) of Chapter I of T. tom Dieck, *Transformation Groups*
(de Gruyter, 1987), see (11.44), Exercise 7:

* `EIKGenerator.tensorLeft`: the automorphism `1 ⊗ b`;
* `EIKGroup.tensorPairing`: the pairing, with `EIKGroup.tensorPairing_cls`;
* `EIKGroup.tensorPairing_yoneda`: its value on the classes of the modules `R Hom(?, x)`;
* `EIKGroup.compare_tensorPairing`: it is compatible with the comparison homomorphisms.

The groups `K₁` and `Wh` are the reduced groups, as in
`TopComb.Algebra.CategoryModules.EIKTheory`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits
open scoped TensorProduct

universe u

namespace TopComb

variable {k l : EIKKind} {R : Type u} [CommRing R] {Γ Λ : Type u} [SmallCategory Γ]
  [SmallCategory Λ]

open EIExternal

/-- Conjugate endomorphisms, up to sign, remain conjugate up to the same sign under an additive
functor. -/
private theorem map_conjugate {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (T : C ⥤ D) [T.Additive] {X Y : C} {Z : D} {b : X ⟶ X} {f : Y ⟶ Y} (e : X ≅ Y)
    (d : T.obj Y ≅ Z) {g : Z ⟶ Z} (hd : T.map f ≫ d.hom = d.hom ≫ g)
    (h : b ≫ e.hom = e.hom ≫ f ∨ b ≫ e.hom = -(e.hom ≫ f)) :
    T.map b ≫ (T.mapIso e ≪≫ d).hom = (T.mapIso e ≪≫ d).hom ≫ g ∨
      T.map b ≫ (T.mapIso e ≪≫ d).hom = -((T.mapIso e ≪≫ d).hom ≫ g) := by
  rw [Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, ← T.map_comp, Category.assoc, ← hd,
    ← Category.assoc, ← T.map_comp]
  refine h.imp (fun h => by rw [h]) fun h => by rw [h, T.map_neg, Preadditive.neg_comp]

namespace EIKGenerator

/-- For a finitely generated free `RΓ`-module `M` and an automorphism `b` of the `RΛ`-module `N`,
the automorphism `1 ⊗ b` of `M ⊗_R N`. -/
def tensorLeft (A : EIKGenerator .free R Γ) (B : EIKGenerator k R Λ) :
    EIKGenerator k R (Γ × Λ) where
  obj := tensor A.obj B.obj
  finite := A.finite.tensor B.finite
  projective := projective_tensor A.projective B.projective
  free h := (A.free (Or.inl rfl)).tensor (B.free h)
  aut := (EIExternal.tensorLeft Γ Λ A.obj).mapIso B.aut
  trivial h := (congrArg (EIExternal.tensorLeft Γ Λ A.obj).map (B.trivial h)).trans
    ((EIExternal.tensorLeft Γ Λ A.obj).map_id _)

/-- If `b` is a signed automorphism of `R Hom(?, y)`, then `1 ⊗ b` is a signed automorphism of
`R Hom(?, x) ⊗_R R Hom(?, y) ≅ R Hom(?, (x, y))`. -/
theorem signed_tensorLeft (x : Γ) {B : EIKGenerator k R Λ} (hB : B.signed) :
    (tensorLeft (EIKGroup.yonedaGen .free R x) B).signed := by
  obtain ⟨y, a, e, he⟩ := hB
  let T := EIExternal.tensorLeft Γ Λ (freeYoneda R x)
  let d := freeYonedaTensorIso R x y
  have hn : T.map ((freeYonedaFunctor R Λ).map a.hom) ≫ d.hom =
      d.hom ≫ (freeYonedaFunctor R (Γ × Λ)).map (CategoryTheory.Prod.mkHom (𝟙 x) a.hom) := by
    refine Eq.trans ?_ (freeYonedaTensorIso_natural (𝟙 x) a.hom)
    exact congrArg (fun q => EIExternal.map q ((freeYonedaFunctor R Λ).map a.hom) ≫ d.hom)
      ((freeYonedaFunctor R Γ).map_id x).symm
  exact ⟨(x, y), Iso.prod (Iso.refl x) a, T.mapIso e ≪≫ d, map_conjugate T e d hn he⟩

end EIKGenerator

namespace EIKGroup

open EIKGenerator

/-- For a fixed automorphism `b` of `N`, the homomorphism `[M] ↦ [1 ⊗ b]` on `K₀(RΓ, free)`. -/
def tensorGenerator (Γ : Type u) [SmallCategory Γ] (B : EIKGenerator k R Λ) :
    categoryFreeKZero R Γ →+ EIKGroup k R (Γ × Λ) :=
  lift (fun A => cls (A.tensorLeft B)) (by
    have hb {M N : Γᵒᵖ ⥤ ModuleCat.{u} R} (f : M ⟶ N) :
        EIExternal.map (𝟙 M) B.aut.hom ≫ EIExternal.map f (𝟙 B.obj) =
          EIExternal.map f (𝟙 B.obj) ≫ EIExternal.map (𝟙 N) B.aut.hom := by
      have h1 := (tensorFunctor R Γ Λ).map_comp (CategoryTheory.Prod.mkHom (𝟙 M) B.aut.hom)
        (CategoryTheory.Prod.mkHom f (𝟙 B.obj))
      have h2 := (tensorFunctor R Γ Λ).map_comp (CategoryTheory.Prod.mkHom f (𝟙 B.obj))
        (CategoryTheory.Prod.mkHom (𝟙 N) B.aut.hom)
      refine h1.symm.trans (Eq.trans ?_ h2)
      exact congrArg₂ EIExternal.map ((Category.id_comp f).trans (Category.comp_id f).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    let T := EIExternal.tensorRight Λ Γ B.obj
    intro r hr
    cases hr with
    | iso A A' e he =>
      rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      exact cls_iso (A := A.tensorLeft B) (B := A'.tensorLeft B) (T.mapIso e) (hb e.hom)
    | zero A hz =>
      rw [FreeAbelianGroup.lift_apply_of]
      exact cls_zero (A := A.tensorLeft B) (isZero_tensor_left hz _)
    | split A A' C i p hip hs hi hp =>
      rw [map_sub, map_add, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      exact cls_split (A := A.tensorLeft B) (B := A'.tensorLeft B) (C := C.tensorLeft B)
        (i := T.map i) (p := T.map p)
        (hip := (T.map_comp i p).symm.trans ((congrArg T.map hip).trans (T.map_zero _ _)))
        (hs.map T) (hb i) (hb p)
    | reduced A hk hf => exact absurd hk (by simp)
    | compose A hk a => exact hk.elim
    | signed A hk ha => exact absurd hk (by simp [EIKKind.isWhitehead])
    | identity A hk he => exact absurd hk (by simp [EIKKind.killsIdentity]))

/-- The value of `tensorGenerator` on the class of a module. -/
@[simp]
theorem tensorGenerator_cls (B : EIKGenerator k R Λ) (A : EIKGenerator .free R Γ) :
    tensorGenerator Γ B (cls A) = cls (A.tensorLeft B) :=
  lift_cls _ _ _

/-- A homomorphism from `K₀(RΓ, free)` to a group `K(RΛ)` is zero if it is zero on the classes of
the modules `R Hom(?, x)`. -/
theorem eq_zero_of_yoneda {f : categoryFreeKZero R Γ →+ EIKGroup k R Λ}
    (h : ∀ x : Γ, f (cls (yonedaGen .free R x)) = 0) : f = 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · refine hom_ext fun A => ?_
    have hz : IsZero A.obj := (Functor.isZero_iff _).2 fun a =>
      ModuleCat.isZero_iff_subsingleton.2 (Module.subsingleton R _)
    rw [cls_zero hz, map_zero, map_zero]
  · refine AddMonoidHom.ext fun a => ?_
    refine AddMonoidHom.eqOn_closure (f := f) (g := 0) ?_ (mem_closure_yoneda a)
    rintro _ ⟨x, rfl⟩
    exact h x

variable (k R Γ Λ) in
/-- **The pairing `K₀(RΓ, free) × K(RΛ) → K(R(Γ × Λ))`** (tom Dieck, *Transformation Groups*,
(11.44), Exercise 7), `([M], [N, b]) ↦ [M ⊗_R N, 1 ⊗ b]`, for each of the groups `K` of
(11.23)–(11.28). -/
def tensorPairing : categoryFreeKZero R Γ →+ EIKGroup k R Λ →+ EIKGroup k R (Γ × Λ) :=
  AddMonoidHom.flip (lift (tensorGenerator Γ) (by
    intro r hr
    cases hr with
    | iso A B e he =>
      rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      refine hom_ext fun M => ?_
      rw [tensorGenerator_cls, tensorGenerator_cls]
      let T := EIExternal.tensorLeft Γ Λ M.obj
      exact cls_iso (A := M.tensorLeft A) (B := M.tensorLeft B) (T.mapIso e)
        ((T.map_comp _ _).symm.trans ((congrArg T.map he).trans (T.map_comp _ _)))
    | zero A hz =>
      rw [FreeAbelianGroup.lift_apply_of]
      refine hom_ext fun M => ?_
      rw [tensorGenerator_cls]
      exact cls_zero (A := M.tensorLeft A) (isZero_tensor_right _ hz)
    | split A B C i p hip hs hi hp =>
      rw [map_sub, map_add, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      refine hom_ext fun M => ?_
      rw [AddMonoidHom.add_apply, tensorGenerator_cls, tensorGenerator_cls, tensorGenerator_cls]
      let T := EIExternal.tensorLeft Γ Λ M.obj
      exact cls_split (A := M.tensorLeft A) (B := M.tensorLeft B) (C := M.tensorLeft C)
        (i := T.map i) (p := T.map p)
        (hip := (T.map_comp i p).symm.trans ((congrArg T.map hip).trans (T.map_zero _ _)))
        (hs.map T) ((T.map_comp _ _).symm.trans ((congrArg T.map hi).trans (T.map_comp _ _)))
        ((T.map_comp _ _).symm.trans ((congrArg T.map hp).trans (T.map_comp _ _)))
    | reduced A hk hf =>
      rw [FreeAbelianGroup.lift_apply_of]
      refine hom_ext fun M => ?_
      rw [tensorGenerator_cls]
      exact relation (.reduced (M.tensorLeft A) hk ((M.free (Or.inl rfl)).tensor hf))
    | compose A hk a =>
      rw [map_sub, map_add, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      refine hom_ext fun M => ?_
      rw [AddMonoidHom.add_apply, tensorGenerator_cls, tensorGenerator_cls, tensorGenerator_cls]
      let T := EIExternal.tensorLeft Γ Λ M.obj
      refine Eq.trans ?_ (cls_compose (M.tensorLeft A) hk (T.mapIso a))
      refine cls_iso (A := M.tensorLeft (A.withAut hk (A.aut ≪≫ a)))
        (B := (M.tensorLeft A).withAut hk ((M.tensorLeft A).aut ≪≫ T.mapIso a)) (Iso.refl _) ?_
      change T.map (A.aut.hom ≫ a.hom) ≫ 𝟙 _ = 𝟙 _ ≫ T.map A.aut.hom ≫ T.map a.hom
      rw [Category.comp_id, Category.id_comp, T.map_comp]
    | signed A hk ha =>
      rw [FreeAbelianGroup.lift_apply_of]
      refine eq_zero_of_yoneda fun x => ?_
      rw [tensorGenerator_cls]
      exact relation (.signed _ hk (signed_tensorLeft x ha))
    | identity A hk he =>
      rw [FreeAbelianGroup.lift_apply_of]
      refine hom_ext fun M => ?_
      rw [tensorGenerator_cls]
      exact relation (.identity (M.tensorLeft A) hk
        ((congrArg (EIExternal.tensorLeft Γ Λ M.obj).map he).trans
          (CategoryTheory.Functor.map_id _ _)))))

/-- The value of the pairing on the classes of `M` and of `(N, b)` is the class of `1 ⊗ b`. -/
@[simp]
theorem tensorPairing_cls (A : EIKGenerator .free R Γ) (B : EIKGenerator k R Λ) :
    tensorPairing k R Γ Λ (cls A) (cls B) = cls (A.tensorLeft B) := by
  unfold tensorPairing
  rw [AddMonoidHom.flip_apply, lift_cls, tensorGenerator_cls]

/-- Two pairings `K₀(RΓ, free) × K(RΛ) → G` are equal if they agree on the classes of modules. -/
theorem pairing_ext {G : Type*} [AddCommGroup G]
    {f g : categoryFreeKZero R Γ →+ EIKGroup k R Λ →+ G}
    (h : ∀ A B, f (cls A) (cls B) = g (cls A) (cls B)) : f = g :=
  hom_ext fun A => hom_ext fun B => h A B

/-- The product of the classes of `R Hom(?, x)` and `R Hom(?, y)` is the class of
`R Hom(?, (x, y))`. -/
theorem tensorPairing_yoneda (x : Γ) (y : Λ) :
    tensorPairing k R Γ Λ (cls (yonedaGen .free R x)) (cls (yonedaGen k R y)) =
      cls (yonedaGen k R (x, y)) := by
  rw [tensorPairing_cls]
  refine cls_iso (A := (yonedaGen .free R x).tensorLeft (yonedaGen k R y))
    (B := yonedaGen k R (x, y)) (freeYonedaTensorIso R x y) ?_
  refine Eq.trans ?_ (Category.comp_id _).symm
  refine Eq.trans ?_ (Category.id_comp _)
  exact congrArg (· ≫ _) ((EIExternal.tensorLeft Γ Λ (freeYoneda R x)).map_id _)

/-- The pairings are compatible with the comparison homomorphisms, for instance with
`K₀(RΛ) → K̃₀(RΛ)` and with the projection from `K₁` to the Whitehead group. -/
theorem compare_tensorPairing (h : EIKKind.Comparison k l) (a : categoryFreeKZero R Γ)
    (b : EIKGroup k R Λ) :
    compare R (Γ × Λ) h (tensorPairing k R Γ Λ a b) =
      tensorPairing l R Γ Λ a (compare R Λ h b) := by
  have key : (AddMonoidHom.compHom (compare R (Γ × Λ) h)).comp (tensorPairing k R Γ Λ) =
      (AddMonoidHom.compHom' (compare R Λ h)).comp (tensorPairing l R Γ Λ) :=
    pairing_ext fun A B => by
      change compare R (Γ × Λ) h (tensorPairing k R Γ Λ (cls A) (cls B)) =
        tensorPairing l R Γ Λ (cls A) (compare R Λ h (cls B))
      rw [tensorPairing_cls, compare_cls, compare_cls, tensorPairing_cls]
      rfl
  exact DFunLike.congr_fun (DFunLike.congr_fun key a) b

end EIKGroup

end TopComb
