module

public import TopComb.Algebra.CategoryModuleProducts.KPairing

/-!
# Pairings of K-groups and the splitting of K-groups over EI-categories

Let `Γ` and `Λ` be EI-categories. The splitting (11.29) of Chapter I of T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987), describes the K-groups of `RΓ` by the K-groups of the
endomorphism rings `R[x]` of the objects. The isomorphisms (11.30) and (11.31) show that the
pairing `K₀(RΓ, free) × K(RΛ) → K(R(Γ × Λ))` of (11.44), Exercise 7, is compatible with this
splitting.

* `restrictionYonedaIso`, `restriction_preservesFreeGenerators`,
  `restriction_preservesRepresentableAutos`: restriction along an equivalence of categories;
* `EIKGroup.pointPairing`: the pairing `K₀(R[x], free) × K(R[y]) → K(R[(x, y)])`;
* `EIKGroup.splitAt_tensorPairing`: the splitting functors map products to products;
* `EIKGroup.tensorPairing_extension`: the same for the extension functors;
* `EIKGroup.extensionEquiv_symm_tensorPairing`: the pairing in the coordinates of the splitting.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {k : EIKKind} {R : Type u} [CommRing R] {Γ Λ : Type u} [SmallCategory Γ]
  [SmallCategory Λ]

section Restriction

variable (R) (F : Γ ⥤ Λ) [F.Full] [F.Faithful]

/-- For a full and faithful functor `F` the restriction of `R Hom(?, F z)` along `F` is
`R Hom(?, z)`. -/
def restrictionYonedaIso (z : Γ) :
    freeYoneda R z ≅ (restrictionFunctor R F).obj (freeYoneda R (F.obj z)) :=
  NatIso.ofComponents (fun a => (Finsupp.domLCongr (M := R) (R := R)
      ((Functor.FullyFaithful.ofFullyFaithful F).homEquiv (X := a.unop) (Y := z))).toModuleIso) (by
    intro a b f
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_)
    change Finsupp.domLCongr (M := R) (R := R) _ (Finsupp.mapDomain _ (Finsupp.single p 1)) =
      Finsupp.mapDomain _ (Finsupp.domLCongr (M := R) (R := R) _ (Finsupp.single p 1))
    rw [Finsupp.mapDomain_single, Finsupp.domLCongr_single, Finsupp.domLCongr_single,
      Finsupp.mapDomain_single]
    exact congrArg (Finsupp.single · 1) (F.map_comp f.unop p))

/-- The isomorphism `restrictionYonedaIso` is natural in the object `z`. -/
theorem restrictionYonedaIso_natural {z z' : Γ} (g : z ⟶ z') :
    (freeYonedaFunctor R Γ).map g ≫ (restrictionYonedaIso R F z').hom =
      (restrictionYonedaIso R F z).hom ≫
        (restrictionFunctor R F).map ((freeYonedaFunctor R Λ).map (F.map g)) := by
  refine NatTrans.ext (funext fun a => ModuleCat.hom_ext
    (Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_))
  change Finsupp.domLCongr (M := R) (R := R) _ (Finsupp.mapDomain _ (Finsupp.single p 1)) =
    Finsupp.mapDomain _ (Finsupp.domLCongr (M := R) (R := R) _ (Finsupp.single p 1))
  rw [Finsupp.mapDomain_single, Finsupp.domLCongr_single, Finsupp.domLCongr_single,
    Finsupp.mapDomain_single]
  exact congrArg (Finsupp.single · 1) (F.map_comp p g)

variable [F.EssSurj]

/-- Restriction along an equivalence of categories preserves free, finitely generated and projective
modules. -/
theorem restriction_preservesFreeGenerators :
    PreservesFreeGenerators (restrictionFunctor R F) where
  generator y := Or.inr ⟨F.objPreimage y, trivial,
    ⟨(restrictionFunctor R F).mapIso ((freeYonedaFunctor R Λ).mapIso (F.objObjPreimageIso y).symm)
      ≪≫ (restrictionYonedaIso R F _).symm⟩⟩
  sums _ := inferInstance
  zero h := Functor.map_isZero _ h
  epi := inferInstance

/-- Restriction along an equivalence of categories maps the automorphisms of the modules
`R Hom(?, y)` which are given by automorphisms of `y` to automorphisms of the same kind. -/
theorem restriction_preservesRepresentableAutos :
    PreservesRepresentableAutos (restrictionFunctor R F) := by
  intro y a
  let z := F.objPreimage y
  let e : F.obj z ≅ y := F.objObjPreimageIso y
  let b : z ≅ z := F.preimageIso (e ≪≫ a ≪≫ e.symm)
  let T := restrictionFunctor R F
  let d := restrictionYonedaIso R F z
  have hb : F.map b.hom = e.hom ≫ a.hom ≫ e.inv := by
    simp [b]
  have hd := restrictionYonedaIso_natural R F b.hom
  refine Or.inr ⟨z, b, T.mapIso ((freeYonedaFunctor R Λ).mapIso e.symm) ≪≫ d.symm, ?_⟩
  have h1 : T.map ((freeYonedaFunctor R Λ).map (F.map b.hom)) ≫ d.inv =
      d.inv ≫ (freeYonedaFunctor R Γ).map b.hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact hd.symm
  have h2 : (freeYonedaFunctor R Λ).map a.hom ≫ (freeYonedaFunctor R Λ).map e.inv =
      (freeYonedaFunctor R Λ).map e.inv ≫ (freeYonedaFunctor R Λ).map (F.map b.hom) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hb, e.inv_hom_id_assoc]
  change T.map ((freeYonedaFunctor R Λ).map a.hom) ≫
      T.map ((freeYonedaFunctor R Λ).map e.inv) ≫ d.inv =
    (T.map ((freeYonedaFunctor R Λ).map e.inv) ≫ d.inv) ≫ (freeYonedaFunctor R Γ).map b.hom
  rw [← Category.assoc, ← T.map_comp, h2, T.map_comp, Category.assoc, Category.assoc, h1]

end Restriction

namespace EIExternal

variable (x : Γ) (y : Λ)

instance full_pointFactors : (pointFactors x y).Full where
  map_surjective f := ⟨InducedCategory.homMk (CategoryTheory.Prod.mkHom f.1.hom f.2.hom), rfl⟩

instance faithful_pointFactors : (pointFactors x y).Faithful where
  map_injective h := InducedCategory.hom_ext
    (CategoryTheory.Prod.hom_ext (congrArg (fun q => q.1.hom) h) (congrArg (fun q => q.2.hom) h))

instance essSurj_pointFactors : (pointFactors x y).EssSurj where
  mem_essImage _ := ⟨pointObj (x, y), ⟨Iso.refl _⟩⟩

end EIExternal

namespace EIKGroup

open EIExternal EIKGenerator

variable (k R) in
/-- The pairing `K₀(R[x], free) × K(R[y]) → K(R[(x, y)])`, which is given by the tensor product over
`R` and the identification of the endomorphisms of `(x, y)` with the pairs of endomorphisms of `x`
and `y`. -/
def pointPairing (x : Γ) (y : Λ) :
    categoryFreeKZero R (PointCat x) →+ EIKGroup k R (PointCat y) →+
      EIKGroup k R (PointCat (x, y)) :=
  (AddMonoidHom.compHom (map (restriction_preservesFreeGenerators R (pointFactors x y))
    (restriction_preservesRepresentableAutos R (pointFactors x y)))).comp
      (tensorPairing k R (PointCat x) (PointCat y))

/-- The value of `pointPairing` on classes of modules. -/
theorem pointPairing_cls {x : Γ} {y : Λ} (A : EIKGenerator .free R (PointCat x))
    (B : EIKGenerator k R (PointCat y)) :
    pointPairing k R x y (cls A) (cls B) = cls ((A.tensorLeft B).map
      (restriction_preservesFreeGenerators R (pointFactors x y))) := by
  change map _ (restriction_preservesRepresentableAutos R (pointFactors x y))
    (tensorPairing k R _ _ (cls A) (cls B)) = _
  rw [tensorPairing_cls, map_cls]

/-- **The pairing is compatible with the splitting functors**: `S_{(x, y)}(a b) = S_x(a) S_y(b)`,
by the isomorphism (11.31). -/
theorem splitAt_tensorPairing [IsEICategory Γ] [IsEICategory Λ] (x : Γ) (y : Λ)
    (a : categoryFreeKZero R Γ) (b : EIKGroup k R Λ) :
    splitAt k R (x, y) (tensorPairing k R Γ Λ a b) =
      pointPairing k R x y (splitAt .free R x a) (splitAt k R y b) := by
  have key : (AddMonoidHom.compHom (splitAt k R (x, y))).comp (tensorPairing k R Γ Λ) =
      ((AddMonoidHom.compHom' (splitAt k R y)).comp (pointPairing k R x y)).comp
        (splitAt .free R x) :=
    pairing_ext fun A B => by
      change splitAt k R (x, y) (tensorPairing k R Γ Λ (cls A) (cls B)) =
        pointPairing k R x y (splitAt .free R x (cls A)) (splitAt k R y (cls B))
      unfold splitAt
      rw [tensorPairing_cls, map_cls, map_cls, map_cls, pointPairing_cls]
      refine (cls_iso (A := ((A.map (splitting_preservesFreeGenerators R x)).tensorLeft
          (B.map (splitting_preservesFreeGenerators R y))).map
            (restriction_preservesFreeGenerators R (pointFactors x y)))
        (B := (A.tensorLeft B).map (splitting_preservesFreeGenerators R (x, y)))
        (splittingIso A.obj B.obj x y) ?_).symm
      have h := (splittingNatIso R x y).hom.naturality
        (CategoryTheory.Prod.mkHom (𝟙 A.obj) B.aut.hom)
      refine Eq.trans ?_ h
      refine congrArg (fun q => (restrictionFunctor R (pointFactors x y)).map
        (EIExternal.map q ((splitting R y).map B.aut.hom)) ≫ _) ?_
      exact ((splitting R x).map_id A.obj).symm
  exact DFunLike.congr_fun (DFunLike.congr_fun key a) b

/-- **The pairing is compatible with the extension functors**: `E_x(a) E_y(b) = E_{(x, y)}(a b)`, by
the isomorphism (11.30). -/
theorem tensorPairing_extension (x : Γ) (y : Λ) (a : categoryFreeKZero R (PointCat x))
    (b : EIKGroup k R (PointCat y)) :
    tensorPairing k R Γ Λ (extension .free R x a) (extension k R y b) =
      extension k R (x, y) (pointPairing k R x y a b) := by
  have key : ((AddMonoidHom.compHom' (extension k R y)).comp (tensorPairing k R Γ Λ)).comp
        (extension .free R x) =
      (AddMonoidHom.compHom (extension k R (x, y))).comp (pointPairing k R x y) :=
    pairing_ext fun A B => by
      change tensorPairing k R Γ Λ (extension .free R x (cls A)) (extension k R y (cls B)) =
        extension k R (x, y) (pointPairing k R x y (cls A) (cls B))
      unfold extension
      rw [pointPairing_cls, map_cls, map_cls, map_cls, tensorPairing_cls]
      refine cls_iso
        (A := (A.map (induction_preservesFreeGenerators R (pointInclusion x))).tensorLeft
          (B.map (induction_preservesFreeGenerators R (pointInclusion y))))
        (B := ((A.tensorLeft B).map (restriction_preservesFreeGenerators R (pointFactors x y))).map
          (induction_preservesFreeGenerators R (pointInclusion (x, y))))
        ((extensionNatIso R x y).app (A.obj, B.obj)) ?_
      have h := (extensionNatIso R x y).hom.naturality
        (CategoryTheory.Prod.mkHom (𝟙 A.obj) B.aut.hom)
      refine Eq.trans ?_ h
      refine congrArg (fun q => EIExternal.map q
        ((inductionFunctor R (pointInclusion y)).map B.aut.hom) ≫ _) ?_
      exact ((inductionFunctor R (pointInclusion x)).map_id A.obj).symm
  exact DFunLike.congr_fun (DFunLike.congr_fun key a) b

/-- **The pairing in the coordinates of the splitting (11.29).** Let `v` and `w` be systems of
representatives for the isomorphism classes of objects of `Γ` and `Λ`. Then the pairs `(v i, w j)`
are representatives for `Γ × Λ`, and the coordinate of `a b` at `(i, j)` is the product of the
coordinates of `a` at `i` and of `b` at `j`. -/
theorem extensionEquiv_symm_tensorPairing [IsEICategory Γ] [IsEICategory Λ] {ι κ : Type u}
    [DecidableEq ι] [DecidableEq κ] (v : ι → Γ) (w : κ → Λ)
    (hv : ∀ i j, Nonempty (v i ≅ v j) → i = j) (sv : ∀ z : Γ, ∃ i, Nonempty (v i ≅ z))
    (hw : ∀ i j, Nonempty (w i ≅ w j) → i = j) (sw : ∀ z : Λ, ∃ i, Nonempty (w i ≅ z)) :
    ∃ (hvw : ∀ p q : ι × κ, Nonempty ((v p.1, w p.2) ≅ (v q.1, w q.2)) → p = q)
      (svw : ∀ z : Γ × Λ, ∃ p : ι × κ, Nonempty ((v p.1, w p.2) ≅ z)),
      ∀ (a : categoryFreeKZero R Γ) (b : EIKGroup k R Λ) (p : ι × κ),
        (extensionEquiv k R (fun p : ι × κ => (v p.1, w p.2)) hvw svw).symm
            (tensorPairing k R Γ Λ a b) p =
          pointPairing k R (v p.1) (w p.2) ((extensionEquiv .free R v hv sv).symm a p.1)
            ((extensionEquiv k R w hw sw).symm b p.2) := by
  refine ⟨fun p q ⟨e⟩ => Prod.ext (hv _ _ ⟨(CategoryTheory.Prod.fst Γ Λ).mapIso e⟩)
    (hw _ _ ⟨(CategoryTheory.Prod.snd Γ Λ).mapIso e⟩), fun z => ?_, fun a b p => ?_⟩
  · obtain ⟨i, ⟨e⟩⟩ := sv z.1
    obtain ⟨j, ⟨d⟩⟩ := sw z.2
    exact ⟨(i, j), ⟨Iso.prod e d⟩⟩
  · rw [extensionEquiv_symm_apply, extensionEquiv_symm_apply, extensionEquiv_symm_apply,
      splitAt_tensorPairing]

end EIKGroup

end TopComb
