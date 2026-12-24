module

public import TopComb.Mackey.OrdinaryTheoryLie.Classification
public import TopComb.Mackey.OrdinaryTheoryLie.CohomologyTheories

/-!
# Ordinary cohomology theories of finite `G`-complexes are determined by their coefficients

Let `G` be a topological group, for example a compact Lie group, and let `E` and `F` be ordinary
equivariant cohomology theories. Their coefficient systems are the contravariant functors
`H ↦ E^0(G/H)`, `F^0(G/H)` on the orbit category of `G`.

* `GCohomologyTheory.TransformationOn E F C`: natural transformations `E → F` on a class `C` of
  pairs of `G`-spaces, compatible with the connecting homomorphisms;
* `GCohomologyTheory.TransformationOn.eq_of_orbit`: two transformations on the finite `G`-complexes
  with a subcomplex which agree on the homogeneous spaces are equal;
* `GCohomologyTheory.existsUnique_transformationOn`: every homomorphism of the coefficient systems
  extends uniquely to a transformation;
* `GCohomologyTheory.existsUnique_equiv`: isomorphisms extend to isomorphisms.

The statements are deduced from those for homology theories: for an injective abelian group `I` the
groups `Hom(E^q(X, A), I)` form an ordinary homology theory, and a family of homomorphisms
`Hom(F^q(X, A), I) → Hom(E^q(X, A), I)` which is natural in `I` comes from a homomorphism
`E^q(X, A) → F^q(X, A)`. The theories are not assumed to be additive.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Function

namespace TopComb

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]

open GTopPair

namespace GCohomologyTheory

/-- A **natural transformation** of cohomology theories `E → F` on the pairs of `G`-spaces in the
class `C`: homomorphisms `E^q(X, A) → F^q(X, A)` for `(X, A)` in `C`, natural for the `G`-maps
between pairs in `C`, which commute with the connecting homomorphism of `(X, A)` whenever `(X, A)`
and `(A, ∅)` belong to `C`. -/
@[ext]
structure TransformationOn (E F : GCohomologyTheory.{u, v} G) (C : GTopPair G → Prop) where
  /-- The homomorphisms `E^q(X, A) → F^q(X, A)`. -/
  app : ∀ (q : ℤ) (P : GTopPair G), C P → ((E.h q).obj (op P) →+ (F.h q).obj (op P))
  naturality : ∀ (q : ℤ) {P Q : GTopPair G} (f : P ⟶ Q) (hP : C P) (hQ : C Q)
    (x : (E.h q).obj (op Q)), app q P hP (E.map q f x) = F.map q f (app q Q hQ x)
  app_d : ∀ (q : ℤ) (P : GTopPair G) (hP : C P) (hA : C (ofSpace P.sub))
    (x : (E.h q).obj (op (ofSpace P.sub))),
    app (q + 1) P hP (E.d q P x) = F.d q P (app q (ofSpace P.sub) hA x)

namespace TransformationOn

variable {E F L : GCohomologyTheory.{u, v} G} {C : GTopPair G → Prop}

/-- The identity transformation. -/
def id (E : GCohomologyTheory.{u, v} G) (C : GTopPair G → Prop) : TransformationOn E E C where
  app _ _ _ := AddMonoidHom.id _
  naturality _ _ _ _ _ _ _ := rfl
  app_d _ _ _ _ _ := rfl

/-- The composition of transformations. -/
def comp (t : TransformationOn F L C) (s : TransformationOn E F C) : TransformationOn E L C where
  app q P hP := (t.app q P hP).comp (s.app q P hP)
  naturality q _ _ f hP hQ x :=
    (congrArg _ (s.naturality q f hP hQ x)).trans (t.naturality q f hP hQ _)
  app_d q P hP hA x := (congrArg _ (s.app_d q P hP hA x)).trans (t.app_d q P hP hA _)

/-- The transformation `Hom(F^*, I) → Hom(E^*, I)` of the dual homology theories. -/
def dual (t : TransformationOn E F C) (I : AddCommGrpCat.{v}) [Injective I] :
    GHomologyTheory.TransformationOn (F.dual I) (E.dual I) C where
  app q P hP := AddMonoidHom.compHom' (t.app q P hP)
  naturality q _ _ f hP hQ x := AddMonoidHom.ext fun y =>
    congrArg (F.dualHom I x) (t.naturality q f hP hQ y).symm
  app_d q P hP hA x := AddMonoidHom.ext fun y =>
    congrArg (F.dualHom I x) (t.app_d q P hP hA y).symm

end TransformationOn

/-- A homomorphism `I → J` of injective abelian groups induces a transformation
`Hom(E^*, I) → Hom(E^*, J)` of homology theories. -/
def dualPush (E : GCohomologyTheory.{u, v} G) {I J : AddCommGrpCat.{v}} [Injective I] [Injective J]
    (α : I →+ J) (C : GTopPair G → Prop) :
    GHomologyTheory.TransformationOn (E.dual I) (E.dual J) C where
  app q P _ := AddMonoidHom.compHom (M := (E.h q).obj (op P)) α
  naturality _ _ _ _ _ _ _ := rfl
  app_d _ _ _ _ _ := rfl

/-! ### Coefficient systems -/

variable [IsTopologicalGroup G]

/-- **The coefficient system** `G/H ↦ E^0(G/H)` of an equivariant cohomology theory, a contravariant
functor on the orbit category. -/
def coefficients (E : GCohomologyTheory.{u, v} G) : (OrbitCat G)ᵒᵖ ⥤ AddCommGrpCat.{v} :=
  (orbitSpaces G).op ⋙ E.h 0

variable {E F : GCohomologyTheory.{u, v} G}

/-- The homomorphism `E^0(G/H) → F^0(G/H)` of a homomorphism of coefficient systems. -/
def coefficientMap (φ : E.coefficients ⟶ F.coefficients) (H : OrbitCat G) :
    (E.h 0).obj (op (ofSpace (G ⧸ H.sub))) →+ (F.h 0).obj (op (ofSpace (G ⧸ H.sub))) :=
  (φ.app (op H)).hom

/-- The homomorphism of the coefficient systems of the dual homology theories. -/
def dualCoefficients (φ : E.coefficients ⟶ F.coefficients) (I : AddCommGrpCat.{v}) [Injective I] :
    (F.dual I).coefficients ⟶ (E.dual I).coefficients where
  app H := AddCommGrpCat.ofHom (AddMonoidHom.compHom' (coefficientMap φ H))
  naturality H K f := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => ?_)
    exact congrArg (F.dualHom I x) (ConcreteCategory.congr_hom (φ.naturality f.op) y).symm

variable {C : GTopPair G → Prop} (hC : IsCellularClass False C) (hE : E.IsOrdinary)
  (hF : F.IsOrdinary)

include hE hF

/-! ### Uniqueness -/

/-- **Uniqueness.** Two transformations of ordinary cohomology theories on the finite `G`-complexes
with a subcomplex, or on the finite relative `G`-complexes, are equal if they agree on `E^0(G/H)`
for all closed subgroups `H`. -/
theorem TransformationOn.eq_of_orbit {t t' : TransformationOn E F C}
    (H : ∀ (H : OrbitCat G) (x : (E.h 0).obj (op (ofSpace (G ⧸ H.sub)))),
      t.app 0 _ (hC.orbit H) x = t'.app 0 _ (hC.orbit H) x) : t = t' := by
  refine TransformationOn.ext (funext fun q => funext fun P => funext fun hP =>
    AddMonoidHom.ext fun x => eq_of_forall_injective fun I _ f => ?_)
  have h1 : t.dual I = t'.dual I := GHomologyTheory.TransformationOn.eq_of_orbit hC
    (isOrdinary_dual I hF) (isOrdinary_dual I hE) False.elim False.elim fun K y =>
      AddMonoidHom.ext fun z => congrArg (F.dualHom I y) (H K z)
  have h2 := congrArg (fun s : GHomologyTheory.TransformationOn (F.dual I) (E.dual I) C =>
    E.dualHom I (s.app q P hP f)) h1
  exact DFunLike.congr_fun h2 x

/-! ### Existence -/

/-- **Ordinary cohomology theories are determined by their coefficients** (tom Dieck II §9 for a
topological group). Every homomorphism `φ` from the coefficient system `G/H ↦ E^0(G/H)` to the
coefficient system `G/H ↦ F^0(G/H)` extends uniquely to a natural transformation `E → F` on the
pairs of finite `G`-complexes and subcomplexes (`isCellularClass_isSubcomplexPair`), and on the
finite relative `G`-complexes (`isCellularClass_isComplexPair`). -/
theorem existsUnique_transformationOn (φ : E.coefficients ⟶ F.coefficients) :
    ∃! t : TransformationOn E F C,
      ∀ (H : OrbitCat G) (x : (E.h 0).obj (op (ofSpace (G ⧸ H.sub)))),
        t.app 0 _ (hC.orbit H) x = coefficientMap φ H x := by
  choose s hs _ using fun (I : AddCommGrpCat.{v}) (hI : Injective I) =>
    GHomologyTheory.existsUnique_transformationOn hC (dualCoefficients φ I)
      (isOrdinary_dual I hF) (isOrdinary_dual I hE) False.elim False.elim
  have hnat : ∀ (I J : AddCommGrpCat.{v}) (hI : Injective I) (hJ : Injective J) (α : I →+ J),
      (s J hJ).comp (F.dualPush α C) = (E.dualPush α C).comp (s I hI) := fun I J hI hJ α =>
    GHomologyTheory.TransformationOn.eq_of_orbit hC (isOrdinary_dual I hF) (isOrdinary_dual J hE)
      False.elim False.elim fun H x =>
        (hs J hJ H _).trans (congrArg ((E.dualPush α C).app 0 _ (hC.orbit H)) (hs I hI H x)).symm
  choose T hT using fun (q : ℤ) (P : GTopPair G) (hP : C P) =>
    exists_hom_of_dual (A := (E.h q).obj (op P)) (B := (F.h q).obj (op P))
      (fun I hI f => E.dualHom I ((s I hI).app q P hP f))
      (fun I J hI hJ α f => congrArg (fun r : GHomologyTheory.TransformationOn (F.dual I)
        (E.dual J) C => E.dualHom J (r.app q P hP f)) (hnat I J hI hJ α))
      fun I hI => map_zero ((s I hI).app q P hP)
  have hT' : ∀ (I : AddCommGrpCat.{v}) (hI : Injective I) q P hP (f : (F.h q).obj (op P) →+ I) x,
      E.dualHom I ((s I hI).app q P hP f) x = f (T q P hP x) := fun I hI q P hP f x =>
    DFunLike.congr_fun (hT q P hP I f) x
  refine ⟨⟨T, fun q P Q f hP hQ x => ?_, fun q P hP hA x => ?_⟩, fun H x => ?_, fun t ht => ?_⟩
  · refine eq_of_forall_injective fun I hI g => ?_
    refine (hT' I hI q P hP g _).symm.trans (Eq.trans ?_ (hT' I hI q Q hQ (g.comp (F.map q f)) x))
    exact (DFunLike.congr_fun (show E.dualHom I _ = E.dualHom I _ from
      (s I hI).naturality q f hP hQ g) x).symm
  · refine eq_of_forall_injective fun I hI g => ?_
    refine (hT' I hI (q + 1) P hP g _).symm.trans
      (Eq.trans ?_ (hT' I hI q _ hA (g.comp (F.d q P)) x))
    exact (DFunLike.congr_fun (show E.dualHom I _ = E.dualHom I _ from
      (s I hI).app_d q P hP hA g) x).symm
  · refine eq_of_forall_injective fun I hI g => ?_
    refine (hT' I hI 0 _ (hC.orbit H) g x).symm.trans ?_
    exact DFunLike.congr_fun (show E.dualHom I _ = E.dualHom I _ from hs I hI H g) x
  · refine TransformationOn.eq_of_orbit hC hE hF fun H x => (ht H x).trans ?_
    refine eq_of_forall_injective fun I hI g => Eq.trans ?_ (hT' I hI 0 _ (hC.orbit H) g x)
    exact (DFunLike.congr_fun (show E.dualHom I _ = E.dualHom I _ from hs I hI H g) x).symm

omit hE hF in
/-- The homomorphism of coefficient systems given by a transformation on a cellular class. -/
def TransformationOn.coefficientHom (t : TransformationOn E F C) :
    E.coefficients ⟶ F.coefficients where
  app H := AddCommGrpCat.ofHom (t.app 0 _ (hC.orbit H.unop))
  naturality _ _ f := by
    ext x
    exact t.naturality 0 _ _ _ x

/-- The transformations `E → F` on the finite `G`-complexes correspond bijectively to the
homomorphisms of the coefficient systems. -/
def transformationOnEquiv : TransformationOn E F C ≃ (E.coefficients ⟶ F.coefficients) where
  toFun t := t.coefficientHom hC
  invFun φ := (existsUnique_transformationOn hC hE hF φ).choose
  left_inv t := ((existsUnique_transformationOn hC hE hF (t.coefficientHom hC)).choose_spec.2
    t fun _ _ => rfl).symm
  right_inv φ := by
    ext H x
    exact (existsUnique_transformationOn hC hE hF φ).choose_spec.1 H.unop x

/-- **Isomorphisms of coefficient systems extend to isomorphisms of cohomology theories.** If `φ` is
an isomorphism, a transformation which extends `φ` is an isomorphism on all pairs in the class, and
its inverse is the extension of the inverse of `φ`. -/
theorem existsUnique_equiv (φ : E.coefficients ≅ F.coefficients) :
    ∃! t : TransformationOn E F C × TransformationOn F E C,
      (∀ (H : OrbitCat G) x, t.1.app 0 _ (hC.orbit H) x = coefficientMap φ.hom H x) ∧
        (∀ q P hP x, t.2.app q P hP (t.1.app q P hP x) = x) ∧
          ∀ q P hP x, t.1.app q P hP (t.2.app q P hP x) = x := by
  obtain ⟨t, ht, hut⟩ := existsUnique_transformationOn hC hE hF φ.hom
  obtain ⟨s, hs, -⟩ := existsUnique_transformationOn hC hF hE φ.inv
  have h1 : s.comp t = .id E C := TransformationOn.eq_of_orbit hC hE hE fun H x => by
    refine (congrArg _ (ht H x)).trans ((hs H _).trans ?_)
    exact ConcreteCategory.congr_hom (φ.hom_inv_id_app (op H)) x
  have h2 : t.comp s = .id F C := TransformationOn.eq_of_orbit hC hF hF fun H x => by
    refine (congrArg _ (hs H x)).trans ((ht H _).trans ?_)
    exact ConcreteCategory.congr_hom (φ.inv_hom_id_app (op H)) x
  have h1' : ∀ q P hP x, s.app q P hP (t.app q P hP x) = x := fun q P hP x =>
    congrArg (fun r : TransformationOn E E C => r.app q P hP x) h1
  have h2' : ∀ q P hP x, t.app q P hP (s.app q P hP x) = x := fun q P hP x =>
    congrArg (fun r : TransformationOn F F C => r.app q P hP x) h2
  refine ⟨(t, s), ⟨ht, h1', h2'⟩, ?_⟩
  rintro ⟨t', s'⟩ ⟨ht', h3, h4⟩
  obtain rfl : t' = t := hut t' ht'
  refine Prod.ext rfl (TransformationOn.ext (funext fun q => funext fun P => funext fun hP =>
    AddMonoidHom.ext fun x => ?_))
  have h5 := h3 q P hP (s.app q P hP x)
  rwa [h2'] at h5

/-- A transformation which extends an isomorphism of coefficient systems is bijective. -/
theorem TransformationOn.bijective_of_orbit (t : TransformationOn E F C)
    (ht : ∀ H : OrbitCat G, Bijective (t.app 0 _ (hC.orbit H))) (q : ℤ) (P : GTopPair G)
    (hP : C P) : Bijective (t.app q P hP) := by
  let φ : E.coefficients ≅ F.coefficients := NatIso.ofComponents
    (fun H => (AddEquiv.ofBijective _ (ht H.unop)).toAddCommGrpIso) fun f => by
      ext x
      exact t.naturality 0 _ _ _ x
  obtain ⟨⟨t', s⟩, ⟨h1, h2, h3⟩, -⟩ := existsUnique_equiv hC hE hF φ
  obtain rfl : t = t' := TransformationOn.eq_of_orbit hC hE hF fun H x => (h1 H x).symm
  exact bijective_iff_has_inverse.2 ⟨s.app q P hP, h2 q P hP, h3 q P hP⟩

end GCohomologyTheory

end TopComb
