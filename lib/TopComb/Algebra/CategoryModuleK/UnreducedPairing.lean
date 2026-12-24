module

public import TopComb.Algebra.CategoryModuleK.UnreducedFunctor
public import TopComb.Algebra.CategoryModuleProducts.KPairingSplitting
public import TopComb.Algebra.CategoryModuleProducts.Additivity

/-!
# Pairings of the unreduced groups `K₁` and `Wh`

Let `K` be one of the groups `K₁` and `Wh` of (11.26) and (11.27) of Chapter I of T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987), with the relations printed there. For automorphisms
`f : M → M` and `g : N → N` of finitely generated free modules over `RΓ` and `RΛ` there is the
automorphism `f ⊗ g` of the `R(Γ × Λ)`-module `M ⊗_R N`. We show that `[f] ⊗ [g] ↦ [f ⊗ g]` defines
a pairing `K(RΓ) × K(RΛ) → K(R(Γ × Λ))`, as in (11.44), Exercise 7.

The relation `[g f] = [f] + [g] - [id]` gives `[f ⊗ g] = [f ⊗ 1] + [1 ⊗ g] - [1 ⊗ 1]`. In the
coordinates `(a, m)` of the splitting `K ≅ K̃ ⊕ K₀(free)` the pairing is therefore
`(a, m)(b, n) = (a n + m b, m n)`, with the pairings of `K₀(free)` and `K̃`. In particular
`[f] ⊗ [g] ↦ [f ⊗ g]` is compatible with the relations of `K`, whereas in `K̃` the element
`[f ⊗ g]` depends on `M` and `N`.

* `UnreducedKGroup.pairing`, `UnreducedKGroup.pairing_cls`: the pairing;
* `UnreducedKGroup.freePairing`: the pairing `K₀(RΓ, free) × K(RΛ) → K(R(Γ × Λ))`;
* `UnreducedKGroup.splitAt_pairing`, `UnreducedKGroup.pairing_extension`,
  `UnreducedKGroup.extensionEquiv_symm_pairing`: the compatibility with the splitting (11.29).
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {w : UnreducedKind} {k : EIKKind} {R : Type u} [CommRing R] {Γ Λ : Type u}
  [SmallCategory Γ] [SmallCategory Λ]

open EIExternal EIKGenerator

namespace EIKGenerator

/-- The automorphism `f ⊗ g` of `M ⊗_R N`. -/
def tensorAut (hk : k.degreeOne) (A : EIKGenerator k R Γ) (B : EIKGenerator k R Λ) :
    EIKGenerator k R (Γ × Λ) where
  obj := tensor A.obj B.obj
  finite := A.finite.tensor B.finite
  projective := projective_tensor A.projective B.projective
  free h := (A.free h).tensor (B.free h)
  aut := (tensorFunctor R Γ Λ).mapIso (Iso.prod A.aut B.aut)
  trivial h := (h hk).elim

end EIKGenerator

namespace EIKGroup

variable (k R Γ Λ) in
/-- The pairing `K(RΓ) × K₀(RΛ, free) → K(R(Γ × Λ))`, `([M, f], [N]) ↦ [M ⊗_R N, f ⊗ 1]`, for the
groups `K` of (11.23)–(11.28). It is obtained from `tensorPairing` by exchanging the factors. -/
def tensorPairingRight : EIKGroup k R Γ →+ categoryFreeKZero R Λ →+ EIKGroup k R (Γ × Λ) :=
  (AddMonoidHom.compHom (map (restriction_preservesFreeGenerators R (CategoryTheory.Prod.swap Γ Λ))
    (restriction_preservesRepresentableAutos R (CategoryTheory.Prod.swap Γ Λ)))).comp
      (tensorPairing k R Λ Γ).flip

/-- The value of `tensorPairingRight` on classes. -/
theorem tensorPairingRight_cls (A : EIKGenerator k R Γ) (N : EIKGenerator .free R Λ)
    {B : EIKGenerator k R (Γ × Λ)} (e : B.obj ≅ tensor A.obj N.obj)
    (he : B.aut.hom ≫ e.hom = e.hom ≫ EIExternal.map A.aut.hom (𝟙 N.obj)) :
    tensorPairingRight k R Γ Λ (cls A) (cls N) = cls B := by
  change map _ (restriction_preservesRepresentableAutos R (CategoryTheory.Prod.swap Γ Λ))
    (tensorPairing k R Λ Γ (cls N) (cls A)) = _
  rw [tensorPairing_cls, map_cls]
  refine (cls_iso (A := B) (B := (N.tensorLeft A).map
    (restriction_preservesFreeGenerators R (CategoryTheory.Prod.swap Γ Λ)))
    (e ≪≫ (tensorCommIso R Γ Λ).app (A.obj, N.obj)) ?_).symm
  have h := (tensorCommIso R Γ Λ).hom.naturality (CategoryTheory.Prod.mkHom A.aut.hom (𝟙 N.obj))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he).trans
    ((Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) h).trans (Category.assoc _ _ _).symm)))

end EIKGroup

namespace UnreducedKGroup

variable (w R Γ Λ) in
/-- **The pairing `K(RΓ) × K(RΛ) → K(R(Γ × Λ))`, `[f] ⊗ [g] ↦ [f ⊗ g]`** (tom Dieck, *Transformation
Groups*, (11.44), Exercise 7), for `K = K₁` and `K = Wh`. In the coordinates of the splitting
`prodReduced` it is given by `(a, m)(b, n) = (a n + m b, m n)`. -/
def pairing : UnreducedKGroup w R Γ →+ UnreducedKGroup w R Λ →+ UnreducedKGroup w R (Γ × Λ) :=
  AddMonoidHom.mk' (fun a => (prodReduced w R (Γ × Λ)).symm.toAddMonoidHom.comp
    (AddMonoidHom.prod
      ((EIKGroup.tensorPairingRight w.toKind R Γ Λ (toReduced w R Γ a)).comp (toFree w R Λ) +
        (EIKGroup.tensorPairing w.toKind R Γ Λ (toFree w R Γ a)).comp (toReduced w R Λ))
      ((EIKGroup.tensorPairing .free R Γ Λ (toFree w R Γ a)).comp (toFree w R Λ)))) fun a b => by
    refine AddMonoidHom.ext fun c => ?_
    refine Eq.trans ?_ (map_add (prodReduced w R (Γ × Λ)).symm _ _)
    refine congrArg (prodReduced w R (Γ × Λ)).symm (Prod.ext ?_ ?_)
    · change EIKGroup.tensorPairingRight w.toKind R Γ Λ (toReduced w R Γ (a + b)) (toFree w R Λ c) +
          EIKGroup.tensorPairing w.toKind R Γ Λ (toFree w R Γ (a + b)) (toReduced w R Λ c) =
        (EIKGroup.tensorPairingRight w.toKind R Γ Λ (toReduced w R Γ a) (toFree w R Λ c) +
          EIKGroup.tensorPairing w.toKind R Γ Λ (toFree w R Γ a) (toReduced w R Λ c)) +
        (EIKGroup.tensorPairingRight w.toKind R Γ Λ (toReduced w R Γ b) (toFree w R Λ c) +
          EIKGroup.tensorPairing w.toKind R Γ Λ (toFree w R Γ b) (toReduced w R Λ c))
      rw [map_add, map_add, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply]
      exact add_add_add_comm _ _ _ _
    · change EIKGroup.tensorPairing .free R Γ Λ (toFree w R Γ (a + b)) (toFree w R Λ c) =
        EIKGroup.tensorPairing .free R Γ Λ (toFree w R Γ a) (toFree w R Λ c) +
          EIKGroup.tensorPairing .free R Γ Λ (toFree w R Γ b) (toFree w R Λ c)
      rw [map_add, map_add, AddMonoidHom.add_apply]

/-- The component of `a b` in the reduced group. -/
theorem toReduced_pairing (a : UnreducedKGroup w R Γ) (b : UnreducedKGroup w R Λ) :
    toReduced w R (Γ × Λ) (pairing w R Γ Λ a b) =
      EIKGroup.tensorPairingRight w.toKind R Γ Λ (toReduced w R Γ a) (toFree w R Λ b) +
        EIKGroup.tensorPairing w.toKind R Γ Λ (toFree w R Γ a) (toReduced w R Λ b) :=
  congrArg Prod.fst ((prodReduced w R (Γ × Λ)).apply_symm_apply _)

/-- The component of `a b` in `K₀(R(Γ × Λ), free)`. -/
theorem toFree_pairing (a : UnreducedKGroup w R Γ) (b : UnreducedKGroup w R Λ) :
    toFree w R (Γ × Λ) (pairing w R Γ Λ a b) =
      EIKGroup.tensorPairing .free R Γ Λ (toFree w R Γ a) (toFree w R Λ b) :=
  congrArg Prod.snd ((prodReduced w R (Γ × Λ)).apply_symm_apply _)

/-- **The pairing maps `[f] ⊗ [g]` to `[f ⊗ g]`.** -/
@[simp]
theorem pairing_cls (A : EIKGenerator w.toKind R Γ) (B : EIKGenerator w.toKind R Λ) :
    pairing w R Γ Λ (cls A) (cls B) = cls (A.tensorAut w.degreeOne_toKind B) := by
  have hk := w.degreeOne_toKind
  refine ext_prodReduced ?_ ?_
  · rw [toReduced_pairing, toReduced_cls, toReduced_cls, toReduced_cls, toFree_cls, toFree_cls]
    let C := A.tensorAut hk (B.withAut hk (Iso.refl _))
    let b : C.obj ≅ C.obj := (EIExternal.tensorLeft Γ Λ A.obj).mapIso B.aut
    have h1 : EIKGroup.tensorPairingRight w.toKind R Γ Λ (EIKGroup.cls A)
        (EIKGroup.cls (B.baseGen w.requiresFree_toKind)) = EIKGroup.cls C :=
      EIKGroup.tensorPairingRight_cls A _ (Iso.refl _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    have h2 : EIKGroup.tensorPairing w.toKind R Γ Λ
        (EIKGroup.cls (A.baseGen w.requiresFree_toKind)) (EIKGroup.cls B) =
          EIKGroup.cls (C.withAut hk b) := EIKGroup.tensorPairing_cls _ _
    rw [h1, h2, ← EIKGroup.cls_compose C hk b]
    refine EIKGroup.cls_iso (A := C.withAut hk (C.aut ≪≫ b)) (B := A.tensorAut hk B) (Iso.refl _) ?_
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine ((tensorFunctor R Γ Λ).map_comp (CategoryTheory.Prod.mkHom A.aut.hom (𝟙 B.obj))
      (CategoryTheory.Prod.mkHom (𝟙 A.obj) B.aut.hom)).symm.trans ?_
    exact congrArg₂ EIExternal.map (Category.comp_id _) (Category.id_comp _)
  · rw [toFree_pairing, toFree_cls, toFree_cls, toFree_cls, EIKGroup.tensorPairing_cls]
    refine EIKGroup.cls_iso (A := (A.baseGen w.requiresFree_toKind).tensorLeft
      (B.baseGen w.requiresFree_toKind)) (B := (A.tensorAut hk B).baseGen w.requiresFree_toKind)
      (Iso.refl _) ?_
    exact (Category.comp_id _).trans
      (((EIExternal.tensorLeft Γ Λ A.obj).map_id _).trans (Category.comp_id _).symm)

/-- Two pairings of `K(RΓ)` and `K(RΛ)` are equal if they agree on classes. -/
theorem pairing_ext {G : Type*} [AddCommGroup G]
    {f g : UnreducedKGroup w R Γ →+ UnreducedKGroup w R Λ →+ G}
    (h : ∀ A B, f (cls A) (cls B) = g (cls A) (cls B)) : f = g :=
  hom_ext fun A => hom_ext fun B => h A B

/-- An identity `S(a b) = f(a) g(b)` for pairings can be checked on classes. -/
theorem map_pairing_of_cls {G G₀ G₁ G₂ : Type*} [AddCommGroup G] [AddCommGroup G₀] [AddCommGroup G₁]
    [AddCommGroup G₂] (S : G₀ →+ G) (φ : UnreducedKGroup w R Γ →+ UnreducedKGroup w R Λ →+ G₀)
    (ψ : G₁ →+ G₂ →+ G) (f : UnreducedKGroup w R Γ →+ G₁) (g : UnreducedKGroup w R Λ →+ G₂)
    (h : ∀ A B, S (φ (cls A) (cls B)) = ψ (f (cls A)) (g (cls B)))
    (a : UnreducedKGroup w R Γ) (b : UnreducedKGroup w R Λ) : S (φ a b) = ψ (f a) (g b) := by
  induction a using induction with
  | hz => simp only [map_zero, AddMonoidHom.zero_apply]
  | hn a ha => simp only [map_neg, AddMonoidHom.neg_apply, ha]
  | ha a a' h h' => simp only [map_add, AddMonoidHom.add_apply, h, h']
  | hg A =>
    induction b using induction with
    | hz => simp only [map_zero]
    | hn b hb => simp only [map_neg, hb]
    | ha b b' h h' => simp only [map_add, h, h']
    | hg B => exact h A B

/-- The pairings are compatible with the projections `K₁ → Wh`. -/
theorem toWhitehead_pairing (a : categoryUnreducedKOne R Γ) (b : categoryUnreducedKOne R Λ) :
    toWhitehead R (Γ × Λ) (pairing .one R Γ Λ a b) =
      pairing .whitehead R Γ Λ (toWhitehead R Γ a) (toWhitehead R Λ b) := by
  refine map_pairing_of_cls _ _ _ _ _ (fun A B => ?_) a b
  rw [pairing_cls, toWhitehead_cls, toWhitehead_cls, toWhitehead_cls, pairing_cls]
  rfl

variable (w R Γ Λ) in
/-- **The pairing `K₀(RΓ, free) × K(RΛ) → K(R(Γ × Λ))`, `[M] ⊗ [g] ↦ [1 ⊗ g]`** (tom Dieck,
*Transformation Groups*, (11.44), Exercise 7), for `K = K₁` and `K = Wh`. It is the restriction of
`pairing` along `[M] ↦ [id M]`. -/
def freePairing :
    categoryFreeKZero R Γ →+ UnreducedKGroup w R Λ →+ UnreducedKGroup w R (Γ × Λ) :=
  (pairing w R Γ Λ).comp (ofFree w R Γ)

@[simp]
theorem freePairing_cls (A : EIKGenerator .free R Γ) (B : EIKGenerator w.toKind R Λ) :
    freePairing w R Γ Λ (EIKGroup.cls A) (cls B) = cls (A.tensorLeft B) := by
  change pairing w R Γ Λ (ofFree w R Γ (EIKGroup.cls A)) (cls B) = _
  rw [ofFree_cls, pairing_cls]
  exact cls_iso (A := (A.identityGen w.toKind).tensorAut w.degreeOne_toKind B)
    (B := A.tensorLeft B) (Iso.refl _) ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The pairing with `K₀(RΓ, free)` corresponds to the pairings of `K₀(RΓ, free)` with the reduced
group and with `K₀(RΛ, free)`. -/
theorem freePairing_components (a : categoryFreeKZero R Γ) (b : UnreducedKGroup w R Λ) :
    toReduced w R (Γ × Λ) (freePairing w R Γ Λ a b) =
        EIKGroup.tensorPairing w.toKind R Γ Λ a (toReduced w R Λ b) ∧
      toFree w R (Γ × Λ) (freePairing w R Γ Λ a b) =
        EIKGroup.tensorPairing .free R Γ Λ a (toFree w R Λ b) := by
  constructor
  · refine (toReduced_pairing _ _).trans ?_
    rw [toReduced_ofFree, toFree_ofFree, map_zero, AddMonoidHom.zero_apply, zero_add]
  · refine (toFree_pairing _ _).trans ?_
    rw [toFree_ofFree]

/-! ### Compatibility with the splitting -/

variable (w R) in
/-- The pairing `K(R[x]) × K(R[y]) → K(R[(x, y)])` which is given by the tensor product over `R`. -/
def pointPairing (x : Γ) (y : Λ) : UnreducedKGroup w R (PointCat x) →+
    UnreducedKGroup w R (PointCat y) →+ UnreducedKGroup w R (PointCat (x, y)) :=
  (AddMonoidHom.compHom (map (restriction_preservesFreeGenerators R (pointFactors x y))
    (restriction_preservesRepresentableAutos R (pointFactors x y)))).comp
      (pairing w R (PointCat x) (PointCat y))

theorem pointPairing_cls {x : Γ} {y : Λ} (A : EIKGenerator w.toKind R (PointCat x))
    (B : EIKGenerator w.toKind R (PointCat y)) :
    pointPairing w R x y (cls A) (cls B) = cls ((A.tensorAut w.degreeOne_toKind B).map
      (restriction_preservesFreeGenerators R (pointFactors x y))) := by
  change map _ (restriction_preservesRepresentableAutos R (pointFactors x y))
    (pairing w R _ _ (cls A) (cls B)) = _
  rw [pairing_cls, map_cls]

/-- **The pairing is compatible with the splitting functors**: `S_{(x, y)}(a b) = S_x(a) S_y(b)`,
by the isomorphism (11.31). -/
theorem splitAt_pairing [IsEICategory Γ] [IsEICategory Λ] (x : Γ) (y : Λ)
    (a : UnreducedKGroup w R Γ) (b : UnreducedKGroup w R Λ) :
    splitAt w R (x, y) (pairing w R Γ Λ a b) =
      pointPairing w R x y (splitAt w R x a) (splitAt w R y b) := by
  refine map_pairing_of_cls _ _ _ _ _ (fun A B => ?_) a b
  unfold splitAt
  rw [pairing_cls, map_cls, map_cls, map_cls, pointPairing_cls]
  exact (cls_iso (A := ((A.map (splitting_preservesFreeGenerators R x)).tensorAut
      w.degreeOne_toKind (B.map (splitting_preservesFreeGenerators R y))).map
        (restriction_preservesFreeGenerators R (pointFactors x y)))
    (B := (A.tensorAut w.degreeOne_toKind B).map (splitting_preservesFreeGenerators R (x, y)))
    (splittingIso A.obj B.obj x y) ((splittingNatIso R x y).hom.naturality
      (CategoryTheory.Prod.mkHom A.aut.hom B.aut.hom))).symm

/-- **The pairing is compatible with the extension functors**: `E_x(a) E_y(b) = E_{(x, y)}(a b)`, by
the isomorphism (11.30). -/
theorem pairing_extension (x : Γ) (y : Λ) (a : UnreducedKGroup w R (PointCat x))
    (b : UnreducedKGroup w R (PointCat y)) :
    pairing w R Γ Λ (extension w R x a) (extension w R y b) =
      extension w R (x, y) (pointPairing w R x y a b) := by
  refine (map_pairing_of_cls (extension w R (x, y)) _ _ _ _ (fun A B => ?_) a b).symm
  unfold extension
  rw [pointPairing_cls, map_cls, map_cls, map_cls, pairing_cls]
  exact (cls_iso
    (A := (A.map (induction_preservesFreeGenerators R (pointInclusion x))).tensorAut
      w.degreeOne_toKind (B.map (induction_preservesFreeGenerators R (pointInclusion y))))
    (B := ((A.tensorAut w.degreeOne_toKind B).map
      (restriction_preservesFreeGenerators R (pointFactors x y))).map
        (induction_preservesFreeGenerators R (pointInclusion (x, y))))
    ((extensionNatIso R x y).app (A.obj, B.obj)) ((extensionNatIso R x y).hom.naturality
      (CategoryTheory.Prod.mkHom A.aut.hom B.aut.hom))).symm

/-- The map `[M] ↦ [id M]` is compatible with the splitting functors. -/
theorem splitAt_ofFree [IsEICategory Γ] (x : Γ) (a : categoryFreeKZero R Γ) :
    splitAt w R x (ofFree w R Γ a) = ofFree w R (PointCat x) (EIKGroup.splitAt .free R x a) :=
  prodMap_ofFree _ _ a

/-- The map `[M] ↦ [id M]` is compatible with the extension functors. -/
theorem extension_ofFree (x : Γ) (a : categoryFreeKZero R (PointCat x)) :
    extension w R x (ofFree w R (PointCat x) a) = ofFree w R Γ (EIKGroup.extension .free R x a) :=
  prodMap_ofFree _ _ a

/-- **The pairing in the coordinates of the splitting (11.29).** Let `v` and `z` be systems of
representatives for the isomorphism classes of objects of `Γ` and `Λ`. Then the pairs `(v i, z j)`
are representatives for `Γ × Λ`, and the coordinate of `a b` at `(i, j)` is the product of the
coordinates of `a` at `i` and of `b` at `j`. -/
theorem extensionEquiv_symm_pairing [IsEICategory Γ] [IsEICategory Λ] {ι κ : Type u}
    [DecidableEq ι] [DecidableEq κ] (v : ι → Γ) (z : κ → Λ)
    (hv : ∀ i j, Nonempty (v i ≅ v j) → i = j) (sv : ∀ x : Γ, ∃ i, Nonempty (v i ≅ x))
    (hz : ∀ i j, Nonempty (z i ≅ z j) → i = j) (sz : ∀ y : Λ, ∃ i, Nonempty (z i ≅ y)) :
    ∃ (hvz : ∀ p q : ι × κ, Nonempty ((v p.1, z p.2) ≅ (v q.1, z q.2)) → p = q)
      (svz : ∀ x : Γ × Λ, ∃ p : ι × κ, Nonempty ((v p.1, z p.2) ≅ x)),
      ∀ (a : UnreducedKGroup w R Γ) (b : UnreducedKGroup w R Λ) (p : ι × κ),
        (extensionEquiv w R (fun p : ι × κ => (v p.1, z p.2)) hvz svz).symm
            (pairing w R Γ Λ a b) p =
          pointPairing w R (v p.1) (z p.2) ((extensionEquiv w R v hv sv).symm a p.1)
            ((extensionEquiv w R z hz sz).symm b p.2) := by
  refine ⟨fun p q ⟨e⟩ => Prod.ext (hv _ _ ⟨(CategoryTheory.Prod.fst Γ Λ).mapIso e⟩)
    (hz _ _ ⟨(CategoryTheory.Prod.snd Γ Λ).mapIso e⟩), fun x => ?_, fun a b p => ?_⟩
  · obtain ⟨i, ⟨e⟩⟩ := sv x.1
    obtain ⟨j, ⟨d⟩⟩ := sz x.2
    exact ⟨(i, j), ⟨Iso.prod e d⟩⟩
  · rw [extensionEquiv_symm_apply, extensionEquiv_symm_apply, extensionEquiv_symm_apply,
      splitAt_pairing]

end UnreducedKGroup

end TopComb
