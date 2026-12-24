module

public import TopComb.Mackey.OrdinaryTheoryLie.BoundaryFormula
public import TopComb.Mackey.OrdinaryTheoryLie.NaturalFamilies
public import TopComb.Mackey.OrdinaryTheoryLie.Skeletal

/-!
# Ordinary homology theories of `G`-complexes are determined by their coefficients

Let `G` be a topological group, for example a compact Lie group, and let `h` and `k` be ordinary
equivariant homology theories: `h_q(G/H) = 0 = k_q(G/H)` for `q ≠ 0` and closed subgroups `H`. Their
coefficient systems are the functors `H ↦ h_0(G/H)`, `k_0(G/H)` on the orbit category of `G`
(closed subgroups and `G`-maps `G/H → G/K`).

* `GHomologyTheory.TransformationOn h k C`: natural transformations `h → k` on a class `C` of pairs
  of `G`-spaces, compatible with the connecting homomorphisms;
* `GHomologyTheory.extend φ`: every homomorphism `φ` of the coefficient systems extends to such a
  transformation on the finite relative `G`-complexes, which is `φ` on the homogeneous spaces
  (`extend_orbit`);
* `GHomologyTheory.TransformationOn.eq_of_orbit`: two transformations on the finite `G`-complexes
  with a subcomplex which agree on the homogeneous spaces are equal;
* `GHomologyTheory.existsUnique_transformationOn`: hence `φ` extends uniquely;
* `GHomologyTheory.transformationOnEquiv`: the transformations correspond bijectively to the
  homomorphisms of coefficient systems;
* `GHomologyTheory.existsUnique_equiv`: if `φ` is an isomorphism, the extension is an isomorphism.

If `h` and `k` are additive, the same holds for the relative `G`-complexes of finite dimension with
arbitrary sets of cells. All statements are proved for the cellular classes of pairs of
`GTopPair.IsCellularClass`.

This is the uniqueness theorem of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987),
II (9.1), for topological groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function

namespace TopComb

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]

open GTopPair

namespace GHomologyTheory

/-! ### Transformations on a class of pairs -/

/-- A **natural transformation** of homology theories `h → k` on the pairs of `G`-spaces in the
class `C`: homomorphisms `h_q(X, A) → k_q(X, A)` for `(X, A)` in `C`, natural for the `G`-maps
between pairs in `C`, which commute with the connecting homomorphism of `(X, A)` whenever `(X, A)`
and `(A, ∅)` belong to `C`. -/
@[ext]
structure TransformationOn (h k : GHomologyTheory.{v} G) (C : GTopPair G → Prop) where
  /-- The homomorphisms `h_q(X, A) → k_q(X, A)`. -/
  app : ∀ (q : ℤ) (P : GTopPair G), C P → ((h.h q).obj P →+ (k.h q).obj P)
  naturality : ∀ (q : ℤ) {P Q : GTopPair G} (f : P ⟶ Q) (hP : C P) (hQ : C Q) (x : (h.h q).obj P),
    app q Q hQ (h.map q f x) = k.map q f (app q P hP x)
  app_d : ∀ (q : ℤ) (P : GTopPair G) (hP : C P) (hA : C (ofSpace P.sub))
    (x : (h.h (q + 1)).obj P),
    app q (ofSpace P.sub) hA (h.d q P x) = k.d q P (app (q + 1) P hP x)

namespace TransformationOn

variable {h k l : GHomologyTheory.{v} G} {C C' : GTopPair G → Prop}

/-- The identity transformation. -/
def id (h : GHomologyTheory.{v} G) (C : GTopPair G → Prop) : TransformationOn h h C where
  app _ _ _ := AddMonoidHom.id _
  naturality _ _ _ _ _ _ _ := rfl
  app_d _ _ _ _ _ := rfl

/-- The composition of transformations. -/
def comp (t : TransformationOn k l C) (s : TransformationOn h k C) : TransformationOn h l C where
  app q P hP := (t.app q P hP).comp (s.app q P hP)
  naturality q _ _ f hP hQ x :=
    (congrArg _ (s.naturality q f hP hQ x)).trans (t.naturality q f hP hQ _)
  app_d q P hP hA x := (congrArg _ (s.app_d q P hP hA x)).trans (t.app_d q P hP hA _)

/-- The restriction of a transformation to a smaller class of pairs. -/
def restrict (t : TransformationOn h k C) (hC : ∀ P, C' P → C P) : TransformationOn h k C' where
  app q P hP := t.app q P (hC P hP)
  naturality q _ _ f hP hQ x := t.naturality q f (hC _ hP) (hC _ hQ) x
  app_d q P hP hA x := t.app_d q P (hC _ hP) (hC _ hA) x

/-- The restriction of a transformation which is defined on all pairs. -/
def ofTransformation (t : h.Transformation k) (C : GTopPair G → Prop) :
    TransformationOn h k C where
  app q P _ := t.app q P
  naturality q _ _ f _ _ x := t.naturality q f x
  app_d q P _ _ x := t.app_d q P x

/-! ### Uniqueness -/

variable [IsTopologicalGroup G] {a : Prop}

/-- **Uniqueness.** Two transformations of ordinary homology theories on a cellular class of pairs,
for example on the finite `G`-complexes with a subcomplex, are equal if they agree on `h_0(G/H)`
for all closed subgroups `H`. -/
theorem eq_of_orbit (hC : IsCellularClass a C) (hh : h.IsOrdinary) (hk : k.IsOrdinary)
    (ha : a → h.IsAdditive) (ha' : a → k.IsAdditive) {t t' : TransformationOn h k C}
    (H : ∀ (H : OrbitCat G) (x : (h.h 0).obj (ofSpace (G ⧸ H.sub))),
      t.app 0 _ (hC.orbit H) x = t'.app 0 _ (hC.orbit H) x) : t = t' := by
  have key : ∀ (n : ℕ) (P : GTopPair G) (hP : C P) (x : (h.h n).obj P),
      t.app n P hP x = t'.app n P hP x := by
    intro n
    induction n with
    | zero =>
      refine hh.eq_of_diskPair hk ha ha' hC _ _ (t.naturality 0) (t'.naturality 0) fun L hL x => ?_
      let e := diskPairZeroIso (G := G) (G ⧸ L.sub)
      obtain ⟨x, rfl⟩ := (h.bijective_map_iso 0 e).2 x
      exact (t.naturality 0 e.hom (hC.orbit L) hL x).trans
        ((congrArg _ (H L x)).trans (t'.naturality 0 e.hom (hC.orbit L) hL x).symm)
    | succ n ih =>
      refine hh.eq_of_diskPair_unit hk ha ha' hC _ _ (t.naturality _) (t'.naturality _)
        fun L hD x => ?_
      let D : GTopPair G := diskPair (n + 1) (OrbitSum L)
      have hS : C (ofSpace D.sub) := hC.sphere _ _
      -- the boundary homomorphism of `(D^{n+1}, Sⁿ) × G/L` is injective
      have hinj : Injective (k.d n D) := by
        have h2 : Subsingleton ((k.h ((n : ℤ) + 1)).obj
            (ofSpace (OrbitSum L) : GTopPair G)) :=
          hk.subsingleton_orbitSum _ (by omega) (k.hasSum_of_finite _ _)
        have h1 : Subsingleton ((k.h ((n : ℤ) + 1)).obj (ofSpace D.carrier)) :=
          k.subsingleton_diskProd (n + 1) _ _
        refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
        obtain ⟨y, rfl⟩ := (k.exact_map_d n D x).1 hx
        rw [Subsingleton.elim y 0, map_zero]
      exact hinj ((t.app_d n D hD hS x).symm.trans ((ih _ hS _).trans (t'.app_d n D hD hS x)))
  refine TransformationOn.ext (funext fun q => funext fun P => funext fun hP =>
    AddMonoidHom.ext fun x => ?_)
  cases q with
  | ofNat n => exact key n P hP x
  | negSucc n =>
    obtain ⟨K, hK⟩ := hC.isComplexPair hP
    have := hk.subsingleton_of_neg hK ha' (Int.negSucc_lt_zero n)
    exact Subsingleton.elim _ _

end TransformationOn

/-! ### Existence -/

variable [IsTopologicalGroup G] {h k : GHomologyTheory.{v} G} {a : Prop}

section Extend

variable (φ : h.coefficients ⟶ k.coefficients) (hh : h.IsOrdinary) (hk : k.IsOrdinary)
  (ha : a → h.IsAdditive) (ha' : a → k.IsAdditive)

include ha ha' in
theorem isAdditiveGraph_cellularRelation_coefficientSpan {P : GTopPair G}
    {K : RelGCWComplex.{u, u} G (univ : Set P.carrier) (P.sub : Set P.carrier)}
    (hK : K.IsFiniteOr a) (n : ℕ) :
    IsAdditiveGraph (K.cellularRelation (coefficientSpan φ hh hk) n) :=
  RelGCWComplex.isAdditiveGraph_cellularRelation hK ha ha' hh hk (fun m =>
    (K.layerCells m).isAdditiveGraph_relation hh hk φ (K.isClosed_layer_sub m)
      (h.hasSum_of_or ha (hK.finite_cell m) 0 fun j => G ⧸ K.isotropy m j)) n

/-- The homomorphism `h_n(X, A) → k_n(X, A)` of a homomorphism `φ` of coefficient systems, for a
relative `G`-complex `(X, A)`. -/
def extendHom (n : ℕ) (P : GTopPair G) (hP : P.IsComplexPair a) :
    (h.h n).obj P →+ (k.h n).obj P :=
  (isAdditiveGraph_cellularRelation_coefficientSpan φ hh hk ha ha' hP.choose_spec n).hom

/-- The graph of `extendHom` is the cellular relation of every cell structure. -/
theorem mem_cellularRelation_extendHom {n : ℕ} {P : GTopPair G} (hP : P.IsComplexPair a)
    (K : RelGCWComplex.{u, u} G (univ : Set P.carrier) (P.sub : Set P.carrier))
    (x : (h.h n).obj P) :
    (x, extendHom φ hh hk ha ha' n P hP x) ∈ K.cellularRelation (coefficientSpan φ hh hk) n := by
  have h1 := RelGCWComplex.cellularRelation_map K (𝟙 P)
    ((isAdditiveGraph_cellularRelation_coefficientSpan φ hh hk ha ha' hP.choose_spec n).mem_hom x)
  rwa [h.map_id, k.map_id] at h1

theorem extendHom_eq {n : ℕ} {P : GTopPair G} (hP : P.IsComplexPair a)
    {K : RelGCWComplex.{u, u} G (univ : Set P.carrier) (P.sub : Set P.carrier)}
    (hK : K.IsFiniteOr a) {x y}
    (hxy : (x, y) ∈ K.cellularRelation (coefficientSpan φ hh hk) n) :
    extendHom φ hh hk ha ha' n P hP x = y :=
  (isAdditiveGraph_cellularRelation_coefficientSpan φ hh hk ha ha' hK n).unique
    (mem_cellularRelation_extendHom φ hh hk ha ha' hP K x) hxy

theorem extendHom_map {n : ℕ} {P Q : GTopPair G} (f : P ⟶ Q) (hP : P.IsComplexPair a)
    (hQ : Q.IsComplexPair a) (x : (h.h n).obj P) :
    extendHom φ hh hk ha ha' n Q hQ (h.map n f x) =
      k.map n f (extendHom φ hh hk ha ha' n P hP x) := by
  obtain ⟨K, _⟩ := id hP
  obtain ⟨K', hK'⟩ := id hQ
  exact extendHom_eq φ hh hk ha ha' hQ hK'
    (K.cellularRelation_map K' f (mem_cellularRelation_extendHom φ hh hk ha ha' hP K x))

/-- On pairs without cells of dimension less than `n` the homomorphism in degree `n` is given by
the correspondence `Γ_n` of `φ`. -/
theorem mem_relation_extendHom {n : ℕ} {P : GTopPair G} (hP : P.IsComplexPair a)
    {K : RelGCWComplex.{u, u} G (univ : Set P.carrier) (P.sub : Set P.carrier)}
    (hn : K.skel n ≤ P.sub) (x : (h.h n).obj P) :
    (x, extendHom φ hh hk ha ha' n P hP x) ∈ (coefficientSpan φ hh hk).relation n P :=
  RelGCWComplex.cellularRelation_le hn (mem_cellularRelation_extendHom φ hh hk ha ha' hP K x)

/-- The homomorphisms `extendHom` commute with the suspension isomorphisms. -/
theorem extendHom_suspension {n : ℕ} (P : GTopPair G) (hP : P.IsComplexPair a)
    (hP' : (suspend P).IsComplexPair a) (x : (h.h ((n : ℤ) + 1)).obj (suspend P)) :
    extendHom φ hh hk ha ha' n P hP (h.suspension P n x) =
      k.suspension P n (extendHom φ hh hk ha ha' (n + 1) (suspend P) hP' x) := by
  let T : ∀ P : GTopPair G, P.IsComplexPair a → ((h.h n).obj P →+ (k.h n).obj P) := fun P hP =>
    ((k.suspension P n).toAddMonoidHom.comp
      (extendHom φ hh hk ha ha' (n + 1) (suspend P) hP.suspend)).comp
        (h.suspension P n).symm.toAddMonoidHom
  suffices H : ∀ y, extendHom φ hh hk ha ha' n P hP y = T P hP y by
    refine (H _).trans ?_
    change k.suspension P n (extendHom φ hh hk ha ha' (n + 1) (suspend P) hP.suspend
      ((h.suspension P n).symm (h.suspension P n x))) = _
    rw [AddEquiv.symm_apply_apply]
  refine hh.eq_of_diskPair_unit hk ha ha' isCellularClass_isComplexPair _ T
    (fun f hP hQ x => extendHom_map φ hh hk ha ha' f hP hQ x) (fun {P Q} f hP hQ x => ?_)
    (fun L hL x => ?_) P hP
  · obtain ⟨y, rfl⟩ := (h.suspension P n).surjective x
    rw [← h.suspension_map]
    change k.suspension Q n (extendHom φ hh hk ha ha' (n + 1) (suspend Q) hQ.suspend
      ((h.suspension Q n).symm (h.suspension Q n (h.map _ (GTopPair.suspendMap f) y)))) =
        k.map n f (k.suspension P n (extendHom φ hh hk ha ha' (n + 1) (suspend P) hP.suspend
          ((h.suspension P n).symm (h.suspension P n y))))
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, ← k.suspension_map]
    exact congrArg _ (extendHom_map φ hh hk ha ha' (GTopPair.suspendMap f) hP.suspend hQ.suspend y)
  · let c := GCellAttachment.ofOrbits L n
    have hA := GCellAttachment.isClosed_diskPair_sub (G := G) n (OrbitSum L)
    let K := c.toComplex hA
    have hn : K.skeletonLT n = (diskPair n (OrbitSum L) : GTopPair G).sub := ite_eq_left le_rfl
    have h1 := mem_relation_extendHom φ hh hk ha ha' hL (K := K) hn.le x
    refine IsAdditiveGraph.unique ?_ h1 ?_
    · have : Finite c.ι := inferInstanceAs (Finite PUnit)
      exact c.isAdditiveGraph_relation hh hk φ hA (h.hasSum_of_finite 0 _)
    obtain ⟨y, rfl⟩ := (h.suspension _ n).surjective x
    change (_, k.suspension _ n (extendHom φ hh hk ha ha' (n + 1) _ hL.suspend
      ((h.suspension _ n).symm (h.suspension _ n y)))) ∈ _
    rw [AddEquiv.symm_apply_apply]
    let K' : RelGCWComplex.{u, u} G (univ : Set (GCyl (DiskProd n (OrbitSum L))))
        ((suspend (diskPair n (OrbitSum L)) : GTopPair G).sub : Set _) :=
      K.cylinder.copy (eq_univ_of_forall fun _ => trivial).symm
        (Set.ext fun p => or_congr (and_iff_left trivial).symm Iff.rfl)
    refine TheorySpan.relation_suspension (mem_relation_extendHom φ hh hk ha ha' hL.suspend
      (K := K') ?_ y)
    rintro p (hp | hp)
    · exact hp.imp (·.1) id
    · exact .inr (hn.le hp)

/-- The homomorphisms `extendHom` commute with the connecting homomorphisms. -/
theorem extendHom_d {n : ℕ} (P : GTopPair G) (hP : P.IsComplexPair a)
    (hA : (ofSpace P.sub : GTopPair G).IsComplexPair a) (x : (h.h ((n : ℤ) + 1)).obj P) :
    extendHom φ hh hk ha ha' n (ofSpace P.sub) hA (h.d n P x) =
      k.d n P (extendHom φ hh hk ha ha' (n + 1) P hP x) := by
  obtain ⟨K, -⟩ := id hP
  obtain ⟨r, hr⟩ := exists_collarMap K.isGCofibration
  have hW : P.collar.IsComplexPair a := .collar K.isClosed_base hA
  obtain ⟨L, -⟩ := hA.suspend
  have hb := h.bijective_map_collarIncl (P := P) K.isClosed_base L.isGCofibration (n + 1)
  obtain ⟨w, hw⟩ := hb.2 (h.map ((n : ℤ) + 1) r x)
  rw [← h.suspension_eq_d hr hw, extendHom_suspension φ hh hk ha ha' _ hA hA.suspend]
  refine k.suspension_eq_d hr ?_
  have h1 := extendHom_map φ hh hk ha ha' (n := n + 1) P.collarIncl hA.suspend hW w
  have h2 := extendHom_map φ hh hk ha ha' (n := n + 1) r hP hW x
  exact h1.symm.trans ((congrArg _ hw).trans h2)

/-- **Extension of homomorphisms of coefficient systems.** Every homomorphism `φ` from the
coefficient system of an ordinary homology theory `h` to the coefficient system of an ordinary
homology theory `k` extends to a natural transformation `h → k` on the finite relative
`G`-complexes, and for additive theories to the relative `G`-complexes of finite dimension
(`a = True`). -/
def extend : TransformationOn h k (IsComplexPair a) where
  app q P hP := match q with
    | .ofNat n => extendHom φ hh hk ha ha' n P hP
    | .negSucc _ => 0
  naturality q _ _ f hP hQ x := by
    cases q with
    | ofNat n => exact extendHom_map φ hh hk ha ha' f hP hQ x
    | negSucc n => exact (map_zero _).symm
  app_d q P hP hA x := by
    cases q with
    | ofNat n => exact extendHom_d φ hh hk ha ha' P hP hA x
    | negSucc n =>
      obtain ⟨K, hK⟩ := id hA
      have := hk.subsingleton_of_neg hK ha' (Int.negSucc_lt_zero n)
      exact Subsingleton.elim _ _

/-- The extension of `φ` is `φ` on the homogeneous spaces. -/
theorem extend_orbit (H : OrbitCat G) (hH : (ofSpace (G ⧸ H.sub) : GTopPair G).IsComplexPair a)
    (x : (h.h 0).obj (ofSpace (G ⧸ H.sub))) :
    (extend φ hh hk ha ha').app 0 _ hH x = coefficientMap φ H x := by
  obtain ⟨K, _⟩ := id hH
  have h1 := mem_relation_extendHom φ hh hk ha ha' (n := 0) hH (K := K) K.skeletonLT_zero.le x
  refine IsAdditiveGraph.unique ?_ h1 (mem_relation_coefficientSpan_orbit φ hh hk H x)
  let L : PUnit.{u + 1} → OrbitCat G := fun _ => H
  have h2 := isAdditiveGraph_coefficientSpan_sigma φ hh hk L (h.hasSum_of_finite 0 _)
  let e := diskPairZeroIso (G := G) (OrbitSum L) ≪≫ diskPairUnitIso H 0 ≪≫
    (diskPairZeroIso (G := G) (G ⧸ H.sub)).symm
  exact (TheorySpan.isAdditiveGraph_iff_of_bijective e.hom (h.bijective_map_iso 0 _)
    (k.bijective_map_iso 0 _) fun _ => bijective_map_iso _ 0 _).1 h2

end Extend

/-! ### The classification theorem -/

section Classification

variable {C : GTopPair G → Prop} (hC : IsCellularClass a C)
  (φ : h.coefficients ⟶ k.coefficients) (hh : h.IsOrdinary) (hk : k.IsOrdinary)
  (ha : a → h.IsAdditive) (ha' : a → k.IsAdditive)

include hC hh hk ha ha'

/-- **Ordinary homology theories are determined by their coefficients** (tom Dieck II (9.1) for a
topological group). Every homomorphism `φ` from the coefficient system `G/H ↦ h_0(G/H)` to the
coefficient system `G/H ↦ k_0(G/H)` extends uniquely to a natural transformation `h → k` on the
pairs of finite `G`-complexes and subcomplexes (`isCellularClass_isSubcomplexPair`), and on the
finite relative `G`-complexes (`isCellularClass_isComplexPair`). For additive theories (`a = True`)
the same holds for complexes of finite dimension. -/
theorem existsUnique_transformationOn : ∃! t : TransformationOn h k C,
    ∀ (H : OrbitCat G) (x : (h.h 0).obj (ofSpace (G ⧸ H.sub))),
      t.app 0 _ (hC.orbit H) x = coefficientMap φ H x := by
  refine ⟨(extend φ hh hk ha ha').restrict fun P hP => hC.isComplexPair hP, fun H x =>
    extend_orbit φ hh hk ha ha' H _ x, fun t ht => ?_⟩
  exact TransformationOn.eq_of_orbit hC hh hk ha ha' fun H x =>
    (ht H x).trans (extend_orbit φ hh hk ha ha' H _ x).symm

omit hh hk ha ha' in
/-- The homomorphism of coefficient systems given by a transformation on a cellular class. -/
def TransformationOn.coefficientHom (t : TransformationOn h k C) :
    h.coefficients ⟶ k.coefficients where
  app H := AddCommGrpCat.ofHom (t.app 0 _ (hC.orbit H))
  naturality _ _ f := by
    ext x
    exact t.naturality 0 _ _ _ x

/-- The transformations `h → k` on the finite `G`-complexes correspond bijectively to the
homomorphisms of the coefficient systems. -/
def transformationOnEquiv : TransformationOn h k C ≃ (h.coefficients ⟶ k.coefficients) where
  toFun t := t.coefficientHom hC
  invFun φ := (existsUnique_transformationOn hC φ hh hk ha ha').choose
  left_inv t := ((existsUnique_transformationOn hC (t.coefficientHom hC) hh hk ha ha').choose_spec.2
    t fun _ _ => rfl).symm
  right_inv φ := by
    ext H x
    exact (existsUnique_transformationOn hC φ hh hk ha ha').choose_spec.1 H x

/-- **Isomorphisms of coefficient systems extend to isomorphisms of homology theories.** If `φ` is
an isomorphism, a transformation which extends `φ` is an isomorphism on all pairs in the class, and
its inverse is the extension of the inverse of `φ`. -/
theorem existsUnique_equiv (φ : h.coefficients ≅ k.coefficients) :
    ∃! t : TransformationOn h k C × TransformationOn k h C,
      (∀ (H : OrbitCat G) x, t.1.app 0 _ (hC.orbit H) x = coefficientMap φ.hom H x) ∧
        (∀ q P hP x, t.2.app q P hP (t.1.app q P hP x) = x) ∧
          ∀ q P hP x, t.1.app q P hP (t.2.app q P hP x) = x := by
  obtain ⟨t, ht, hut⟩ := existsUnique_transformationOn hC φ.hom hh hk ha ha'
  obtain ⟨s, hs, -⟩ := existsUnique_transformationOn hC φ.inv hk hh ha' ha
  have h1 : s.comp t = .id h C := TransformationOn.eq_of_orbit hC hh hh ha ha fun H x => by
    refine (congrArg _ (ht H x)).trans ((hs H _).trans ?_)
    exact ConcreteCategory.congr_hom (φ.hom_inv_id_app H) x
  have h2 : t.comp s = .id k C := TransformationOn.eq_of_orbit hC hk hk ha' ha' fun H x => by
    refine (congrArg _ (hs H x)).trans ((ht H _).trans ?_)
    exact ConcreteCategory.congr_hom (φ.inv_hom_id_app H) x
  have h1' : ∀ q P hP x, s.app q P hP (t.app q P hP x) = x := fun q P hP x =>
    congrArg (fun r : TransformationOn h h C => r.app q P hP x) h1
  have h2' : ∀ q P hP x, t.app q P hP (s.app q P hP x) = x := fun q P hP x =>
    congrArg (fun r : TransformationOn k k C => r.app q P hP x) h2
  refine ⟨(t, s), ⟨ht, h1', h2'⟩, ?_⟩
  rintro ⟨t', s'⟩ ⟨ht', h3, h4⟩
  obtain rfl : t' = t := hut t' ht'
  refine Prod.ext rfl (TransformationOn.ext (funext fun q => funext fun P => funext fun hP =>
    AddMonoidHom.ext fun x => ?_))
  have h5 := h3 q P hP (s.app q P hP x)
  rwa [h2'] at h5

/-- A transformation which extends an isomorphism of coefficient systems is bijective. -/
theorem TransformationOn.bijective_of_orbit (t : TransformationOn h k C)
    (ht : ∀ H : OrbitCat G, Bijective (t.app 0 _ (hC.orbit H))) (q : ℤ) (P : GTopPair G)
    (hP : C P) : Bijective (t.app q P hP) := by
  let φ : h.coefficients ≅ k.coefficients := NatIso.ofComponents
    (fun H => (AddEquiv.ofBijective _ (ht H)).toAddCommGrpIso) fun f => by
      ext x
      exact t.naturality 0 _ _ _ x
  obtain ⟨⟨t', s⟩, ⟨h1, h2, h3⟩, -⟩ := existsUnique_equiv hC hh hk ha ha' φ
  obtain rfl : t = t' := TransformationOn.eq_of_orbit hC hh hk ha ha' fun H x => (h1 H x).symm
  exact bijective_iff_has_inverse.2 ⟨s.app q P hP, h2 q P hP, h3 q P hP⟩

end Classification

end GHomologyTheory

end TopComb
