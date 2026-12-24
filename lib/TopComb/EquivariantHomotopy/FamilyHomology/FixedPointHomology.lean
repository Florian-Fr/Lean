module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.AlgebraicTopology.Singular.Empty
public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.Point
public import TopComb.EquivariantHomotopy.FamilyHomology.Theory

/-!
# The singular homology of fixed point sets as an equivariant homology theory

For a subgroup `K` of a topological group `G` and an abelian group `M`, the singular homology
`(X, A) ↦ H_*(X^K, A^K; M)` of the fixed point sets is an equivariant homology theory for `G` in the
sense of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Sections II.6 and II.7. For
`K = 1` it is the singular homology of the underlying pair.

* `GHomologyTheory.ofNat`: a homology theory from functors `h_n`, `n ∈ ℕ`, extended by zero to
  negative degrees;
* `fixedPointHomology K M`: the homology theory `(X, A) ↦ H_*(X^K, A^K; M)`;
* `isAdditive_fixedPointHomology`: it is additive;
* `nonempty_fixedPointHomology_point`: its value in degree `0` on a one-point space is `M`; so
  there are additive equivariant homology theories with nonzero values
  (`exists_gHomologyTheory_nontrivial`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set unitInterval Topology

namespace TopComb

universe v u

/-- Exactness is transported along maps `a`, `b`, `c` with `a` surjective, `b` bijective
and `c` injective. -/
theorem exact_of_ladder_of_bijective {A B C A' B' C' : Type*} [AddCommGroup C]
    [AddCommGroup C'] {f : A → B} {g : B → C} {f' : A' → B'} {g' : B' → C'}
    (a : A → A') (b : B → B') (c : C →+ C') (h₁ : ∀ x, f' (a x) = b (f x))
    (h₂ : ∀ y, g' (b y) = c (g y)) (ha : Function.Surjective a) (hb : Function.Bijective b)
    (hc : Function.Injective c) (h : Function.Exact f g) : Function.Exact f' g' := by
  intro y'
  obtain ⟨y, rfl⟩ := hb.2 y'
  rw [h₂, map_eq_zero_iff c hc, h y]
  refine ⟨fun ⟨x, hx⟩ => ⟨a x, by rw [h₁, hx]⟩, fun ⟨x', hx⟩ => ?_⟩
  obtain ⟨x, rfl⟩ := ha x'
  exact ⟨x, hb.1 (by rw [← h₁, hx])⟩

namespace GHomologyTheory

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The functors `F n`, `n ∈ ℕ`, extended by zero to negative degrees. -/
def extendFunctor (F : ℕ → GTopPair G ⥤ AddCommGrpCat.{v}) : ℤ → (GTopPair G ⥤ AddCommGrpCat.{v})
  | Int.ofNat n => F n
  | Int.negSucc _ => (Functor.const _).obj (AddCommGrpCat.of PUnit)

/-- The connecting homomorphisms extended by zero to negative degrees. -/
def extendδ (F : ℕ → GTopPair G ⥤ AddCommGrpCat.{v})
    (d : ∀ n, F (n + 1) ⟶ GTopPair.absSub G ⋙ F n) :
    ∀ q, extendFunctor F (q + 1) ⟶ GTopPair.absSub G ⋙ extendFunctor F q
  | Int.ofNat n => d n
  | Int.negSucc _ =>
    { app := fun _ => AddCommGrpCat.ofHom 0
      naturality := fun _ _ _ => by ext; rfl }

/-- A homology theory from functors `h_n`, `n ∈ ℕ`, with connecting homomorphisms, such that the
long sequences of pairs are exact, `h_0(X) → h_0(X, A)` is surjective, and homotopy invariance and
excision hold. In negative degrees the theory is zero. -/
def ofNat (F : ℕ → GTopPair G ⥤ AddCommGrpCat.{v})
    (d : ∀ n, F (n + 1) ⟶ GTopPair.absSub G ⋙ F n)
    (hsub : ∀ n P, Function.Exact ((d n).app P) ((F n).map ((GTopPair.subToSpace G).app P)))
    (hspace : ∀ n P, Function.Exact ((F n).map ((GTopPair.subToSpace G).app P))
      ((F n).map ((GTopPair.spaceToPair G).app P)))
    (hpair : ∀ n P, Function.Exact ((F (n + 1)).map ((GTopPair.spaceToPair G).app P))
      ((d n).app P))
    (hzero : ∀ P, Function.Surjective ((F 0).map ((GTopPair.spaceToPair G).app P)))
    (hhom : ∀ n {P Q : GTopPair G} {f₀ f₁ : P ⟶ Q}, GTopPair.GHomotopic f₀ f₁ →
      (F n).map f₀ = (F n).map f₁)
    (hexc : ∀ n (P : GTopPair G) (S : SubMulAction G P.carrier),
      closure (S : Set P.carrier)ᶜ ⊆ interior P.sub →
        Function.Bijective ((F n).map (GTopPair.withinToPair S P.sub))) :
    GHomologyTheory.{v} G where
  h := extendFunctor F
  δ := extendδ F d
  exact_sub q P := match q with
    | Int.ofNat n => hsub n P
    | Int.negSucc _ => fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_space q P := match q with
    | Int.ofNat n => hspace n P
    | Int.negSucc _ => fun _ => ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩
  exact_pair q P := match q with
    | Int.ofNat n => hpair n P
    | Int.negSucc 0 => fun y => ⟨fun _ => hzero P y, fun _ => rfl⟩
    | Int.negSucc (_ + 1) => fun _ => ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩
  homotopy q _ _ _ _ h := match q with
    | Int.ofNat n => hhom n h
    | Int.negSucc _ => rfl
  excision q P S hS := match q with
    | Int.ofNat n => hexc n P S hS
    | Int.negSucc _ => ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩

end GHomologyTheory

namespace FixedPointHomology

variable {G : Type u} [Group G] [TopologicalSpace G] (K : Subgroup G)

/-- The restriction of a `G`-map to the `K`-fixed points. -/
def fixedMap {X Y : Type u} [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
    [MulAction G Y] (f : EquivariantMap G X Y) :
    C(MulAction.fixedPoints K X, MulAction.fixedPoints K Y) where
  toFun x := ⟨f x.1, fun k => (f.map_smul (k : G) x.1).symm.trans (congrArg f (x.2 k))⟩
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _

/-- The pair `(X^K, A^K)` of a pair of `G`-spaces `(X, A)`. -/
abbrev fixedPair (P : GTopPair G) : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of (MulAction.fixedPoints K P.carrier))
    (Subtype.val ⁻¹' (P.sub : Set P.carrier))

/-- The map `(X^K, A^K) → (Y^K, B^K)` induced by a map of pairs of `G`-spaces. -/
abbrev fixedPairMap {P Q : GTopPair G} (f : P ⟶ Q) : fixedPair K P ⟶ fixedPair K Q :=
  TopPair.ofHom (TopCat.ofHom (fixedMap K f.toMap))
    (TopCat.ofHom ⟨fun x => ⟨fixedMap K f.toMap x.1, f.mapsTo x.1.1 x.2⟩,
      ((fixedMap K f.toMap).continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl

variable (G) in
/-- The functor `(X, A) ↦ (X^K, A^K)`. -/
def pairFunctor : GTopPair G ⥤ TopPair.{u} where
  obj P := fixedPair K P
  map f := fixedPairMap K f
  map_id P := by ext : 2 <;> rfl
  map_comp f h := by ext : 2 <;> rfl

variable (M : AddCommGrpCat.{u})

/-- The functor `(X, A) ↦ H_n(X^K, A^K; M)`. -/
def functor (n : ℕ) : GTopPair G ⥤ AddCommGrpCat.{u} where
  obj P := (fixedPair K P).singularHomology M n
  map f := TopPair.singularHomologyMap (fixedPairMap K f) M n
  map_id P := (congrArg (TopPair.singularHomologyMap · M n) ((pairFunctor G K).map_id P)).trans
    (TopPair.singularHomologyMap_id _ M n)
  map_comp f h := (congrArg (TopPair.singularHomologyMap · M n)
    ((pairFunctor G K).map_comp f h)).trans (TopPair.singularHomologyMap_comp _ M _ n)

/-- The subspace `A^K` of `X^K` is the fixed point set of the `G`-space `A`. -/
def subHomeomorph (P : GTopPair G) :
    (Subtype.val ⁻¹' (P.sub : Set P.carrier) : Set (MulAction.fixedPoints K P.carrier)) ≃ₜ
      MulAction.fixedPoints K P.sub where
  toFun x := ⟨⟨x.1.1, x.2⟩, fun k => Subtype.ext (x.1.2 k)⟩
  invFun x := ⟨⟨x.1.1, fun k => congrArg Subtype.val (x.2 k)⟩, x.1.2⟩
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- The homeomorphism from the subspace `A^K` of `X^K` to the fixed point set of the `G`-space `A`,
as an isomorphism of topological spaces. -/
def subIso (P : GTopPair G) : (fixedPair K P).snd ≅ (fixedPair K (GTopPair.ofSpace P.sub)).fst :=
  TopCat.isoOfHomeo (subHomeomorph K P)

/-- The isomorphism `H_n(A^K; M) ≅ H_n(A^K, ∅; M)`. -/
def subHom (n : ℕ) (P : GTopPair G) :
    (TopPair.toSSetPair.obj (fixedPair K P)).left.homology M n ⟶
      (fixedPair K (GTopPair.ofSpace P.sub)).singularHomology M n :=
  SSet.homologyMap (TopCat.toSSet.map (subIso K P).hom) M n ≫
    (fixedPair K (GTopPair.ofSpace P.sub)).singularHomologyπ M n

/-- The connecting homomorphism `H_{n+1}(X^K, A^K; M) → H_n(A^K; M)`. -/
def connecting (n : ℕ) (P : GTopPair G) :
    (fixedPair K P).singularHomology M (n + 1) ⟶
      (fixedPair K (GTopPair.ofSpace P.sub)).singularHomology M n :=
  (fixedPair K P).singularHomologyδ M (n + 1) n rfl ≫ subHom K M n P

instance isEmpty_snd (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    IsEmpty (fixedPair K (GTopPair.ofSpace X)).snd :=
  ⟨fun x => x.2.elim⟩

instance isIso_π (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (n : ℕ) :
    IsIso ((fixedPair K (GTopPair.ofSpace X)).singularHomologyπ M n) :=
  inferInstance

instance isIso_subHom (n : ℕ) (P : GTopPair G) : IsIso (subHom K M n P) := by
  have h : IsIso (SSet.homologyMap (TopCat.toSSet.map (subIso K P).hom) M n) :=
    Functor.map_isIso ((AlgebraicTopology.singularHomologyFunctor _ n).obj M) _
  exact IsIso.comp_isIso' h (isIso_π K M _ n)

/-- The isomorphism `H_n(A^K; M) ≅ H_n(A^K, ∅; M)` is natural. -/
theorem subHom_naturality (n : ℕ) {P Q : GTopPair G} (f : P ⟶ Q) :
    SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd (fixedPairMap K f))) M n ≫
        subHom K M n Q =
      subHom K M n P ≫ TopPair.singularHomologyMap
        (fixedPairMap K (GTopPair.ofMap (GTopPair.subMap f))) M n := by
  have h := TopPair.singularHomologyπ_naturality
    (fixedPairMap K (GTopPair.ofMap (GTopPair.subMap f))) M n
  refine ((Category.assoc _ _ _).symm.trans ?_).trans ((Category.assoc _ _ _).trans
    (congrArg (SSet.homologyMap (TopCat.toSSet.map (subIso K P).hom) M n ≫ ·) h.symm)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ (fixedPair K (GTopPair.ofSpace Q.sub)).singularHomologyπ M n) ?_
  rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- The connecting homomorphisms as a natural transformation. -/
def δ (n : ℕ) : functor K M (n + 1) ⟶ GTopPair.absSub G ⋙ functor K M n where
  app P := connecting K M n P
  naturality P Q f := by
    have h := TopPair.singularHomologyδ_naturality M (fixedPairMap K f) (n + 1) n rfl
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ subHom K M n Q) h.symm)).trans
      ((Category.assoc _ _ _).trans ((congrArg
        ((fixedPair K P).singularHomologyδ M (n + 1) n rfl ≫ ·)
          (subHom_naturality K M n f)).trans (Category.assoc _ _ _).symm))

/-- `H_n(A^K) → H_n(X^K)`, computed with the pairs `(A^K, ∅)` and `(X^K, ∅)`. -/
theorem subHom_comp (n : ℕ) (P : GTopPair G) :
    subHom K M n P ≫ TopPair.singularHomologyMap (fixedPairMap K (GTopPair.fromSub P)) M n =
      SSet.homologyMap (TopCat.toSSet.map (fixedPair K P).map) M n ≫
        (fixedPair K (GTopPair.ofSpace P.carrier)).singularHomologyπ M n := by
  have h := TopPair.singularHomologyπ_naturality (fixedPairMap K (GTopPair.fromSub P)) M n
  refine ((Category.assoc _ _ _).trans (congrArg
    (SSet.homologyMap (TopCat.toSSet.map (subIso K P).hom) M n ≫ ·) h.symm)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine congrArg (· ≫ (fixedPair K (GTopPair.ofSpace P.carrier)).singularHomologyπ M n) ?_
  rw [← SSet.homologyMap_comp, ← Functor.map_comp]
  rfl

/-- `H_n(X^K) → H_n(X^K, A^K)`, computed with the pair `(X^K, ∅)`. -/
theorem π_comp (n : ℕ) (P : GTopPair G) :
    (fixedPair K (GTopPair.ofSpace P.carrier)).singularHomologyπ M n ≫
        TopPair.singularHomologyMap (fixedPairMap K (GTopPair.toPair P)) M n =
      (fixedPair K P).singularHomologyπ M n := by
  refine (TopPair.singularHomologyπ_naturality (fixedPairMap K (GTopPair.toPair P)) M n).symm.trans
    ?_
  have h : SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst
      (fixedPairMap K (GTopPair.toPair P)))) M n = 𝟙 _ :=
    (congrArg (SSet.homologyMap · M n) (TopCat.toSSet.map_id (fixedPair K P).fst)).trans
      (SSet.homologyMap_id _ M n)
  exact (congrArg (· ≫ (fixedPair K P).singularHomologyπ M n) h).trans (Category.id_comp _)

theorem bijective_of_isIso {A B : AddCommGrpCat.{u}} (f : A ⟶ B) (h : IsIso f) :
    Function.Bijective f :=
  (ConcreteCategory.isIso_iff_bijective f).1 h

theorem exact_sub (n : ℕ) (P : GTopPair G) : Function.Exact ((δ K M n).app P)
    ((functor K M n).map ((GTopPair.subToSpace G).app P)) := by
  have h := (ShortComplex.ab_exact_iff_function_exact _).1
    ((fixedPair K P).singularHomology_exact_subspace M (n + 1) n rfl)
  exact exact_of_ladder_of_bijective id (subHom K M n P)
    ((fixedPair K (GTopPair.ofSpace P.carrier)).singularHomologyπ M n).hom (fun _ => rfl)
    (fun y => ConcreteCategory.congr_hom (subHom_comp K M n P) y) Function.surjective_id
    (bijective_of_isIso _ (isIso_subHom K M n P)) (bijective_of_isIso _ (isIso_π K M _ n)).1 h

theorem exact_space (n : ℕ) (P : GTopPair G) :
    Function.Exact ((functor K M n).map ((GTopPair.subToSpace G).app P))
      ((functor K M n).map ((GTopPair.spaceToPair G).app P)) := by
  have h := (ShortComplex.ab_exact_iff_function_exact _).1
    ((fixedPair K P).singularHomology_exact_space M n)
  exact exact_of_ladder_of_bijective (subHom K M n P)
    ((fixedPair K (GTopPair.ofSpace P.carrier)).singularHomologyπ M n) (AddMonoidHom.id _)
    (fun x => ConcreteCategory.congr_hom (subHom_comp K M n P) x)
    (fun y => ConcreteCategory.congr_hom (π_comp K M n P) y)
    (bijective_of_isIso _ (isIso_subHom K M n P)).2 (bijective_of_isIso _ (isIso_π K M _ n))
    Function.injective_id h

theorem exact_pair (n : ℕ) (P : GTopPair G) :
    Function.Exact ((functor K M (n + 1)).map ((GTopPair.spaceToPair G).app P))
      ((δ K M n).app P) := by
  have h := (ShortComplex.ab_exact_iff_function_exact _).1
    ((fixedPair K P).singularHomology_exact_relative M (n + 1) n rfl)
  exact exact_of_ladder_of_bijective
    ((fixedPair K (GTopPair.ofSpace P.carrier)).singularHomologyπ M (n + 1)) id (subHom K M n P).hom
    (fun x => ConcreteCategory.congr_hom (π_comp K M (n + 1) P) x) (fun _ => rfl)
    (bijective_of_isIso _ (isIso_π K M _ (n + 1))).2 Function.bijective_id
    (bijective_of_isIso _ (isIso_subHom K M n P)).1 h

theorem surjective_zero (P : GTopPair G) :
    Function.Surjective ((functor K M 0).map ((GTopPair.spaceToPair G).app P)) := by
  have h : Function.Surjective ((fixedPair K P).singularHomologyπ M 0) :=
    (AddCommGrpCat.epi_iff_surjective _).1 inferInstance
  intro y
  obtain ⟨x, hx⟩ := h y
  exact ⟨(fixedPair K (GTopPair.ofSpace P.carrier)).singularHomologyπ M 0 x,
    (ConcreteCategory.congr_hom (π_comp K M 0 P) x).trans hx⟩

theorem homotopy (n : ℕ) {P Q : GTopPair G} {f₀ f₁ : P ⟶ Q} (h : GTopPair.GHomotopic f₀ f₁) :
    (functor K M n).map f₀ = (functor K M n).map f₁ := by
  obtain ⟨F, h0, h1, hG, hs⟩ := h
  let Φ : C(I × MulAction.fixedPoints K P.carrier, MulAction.fixedPoints K Q.carrier) :=
    ⟨fun p => ⟨F (p.1, p.2.1), fun k => (hG p.1 k p.2.1).symm.trans
      (congrArg (fun x => F (p.1, x)) (p.2.2 k))⟩,
      (F.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let H : TopPair.Homotopy (fixedPairMap K f₀) (fixedPairMap K f₁) :=
    { fst :=
        { toContinuousMap := Φ
          map_zero_left := fun x => Subtype.ext (h0 x.1)
          map_one_left := fun x => Subtype.ext (h1 x.1) }
      snd :=
        { toFun := fun p => ⟨Φ (p.1, p.2.1), hs p.1 p.2.1.1 p.2.2⟩
          continuous_toFun := (Φ.continuous.comp (continuous_fst.prodMk
            (continuous_subtype_val.comp continuous_snd))).subtype_mk _
          map_zero_left := fun x => Subtype.ext (Subtype.ext (h0 x.1.1))
          map_one_left := fun x => Subtype.ext (Subtype.ext (h1 x.1.1)) }
      w := rfl }
  exact H.congr_singularHomologyMap M n

theorem excision (n : ℕ) (P : GTopPair G) (S : SubMulAction G P.carrier)
    (hS : closure (S : Set P.carrier)ᶜ ⊆ interior P.sub) :
    Function.Bijective ((functor K M n).map (GTopPair.withinToPair S P.sub)) := by
  let V : Bool → Set P.carrier := fun b => bif b then (closure (S : Set P.carrier)ᶜ)ᶜ else
    interior P.sub
  have hV : ∀ b, IsOpen (V b) := by
    rintro (_ | _)
    · exact isOpen_interior
    · exact isClosed_closure.isOpen_compl
  refine bijective_of_isIso _ (TopPair.isIso_singularHomologyMap_of_open_cover M
    (fixedPairMap K (GTopPair.withinToPair S P.sub)) ?_ ?_
    (fun b => (Subtype.val ⁻¹' V b : Set (MulAction.fixedPoints K P.carrier)))
    (fun b => (hV b).preimage continuous_subtype_val) ?_ ?_ n)
  · refine IsEmbedding.of_comp (fixedMap K _).continuous continuous_subtype_val ?_
    exact (IsEmbedding.subtypeVal (p := (· ∈ S))).comp
      (IsEmbedding.subtypeVal (p := (· ∈ MulAction.fixedPoints K S)))
  · rintro x ⟨y, hy⟩
    exact ⟨⟨x, (congrArg (fun z => z.1 ∈ P.sub) hy).mp y.2⟩, rfl⟩
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    by_cases hx : x.1 ∈ closure (S : Set P.carrier)ᶜ
    · exact ⟨false, hS hx⟩
    · exact ⟨true, hx⟩
  · rintro (_ | _)
    · exact .inl fun x hx => ⟨⟨x, interior_subset (s := (P.sub : Set P.carrier)) hx⟩, rfl⟩
    · refine .inr fun x hx => ?_
      have hx' : x.1 ∈ S := by_contra fun h => hx (subset_closure h)
      exact ⟨⟨⟨x.1, hx'⟩, fun k => Subtype.ext (x.2 k)⟩, rfl⟩

end FixedPointHomology

section Theory

variable {G : Type u} [Group G] [TopologicalSpace G] (K : Subgroup G) (M : AddCommGrpCat.{u})

open FixedPointHomology in
/-- The equivariant homology theory `(X, A) ↦ H_*(X^K, A^K; M)`: the singular homology with
coefficients `M` of the fixed point sets of the subgroup `K` of `G`. -/
def fixedPointHomology : GHomologyTheory.{u} G :=
  .ofNat (functor K M) (δ K M) (exact_sub K M) (exact_space K M) (exact_pair K M)
    (surjective_zero K M) (homotopy K M) (excision K M)

theorem subsingleton_of_isZero_addCommGrpCat {A : AddCommGrpCat.{u}} (h : IsZero A) :
    Subsingleton A :=
  subsingleton_of_forall_eq 0 fun x =>
    ConcreteCategory.congr_hom ((IsZero.iff_id_eq_zero A).1 h) x

/-- The theory `H_*(X^K, A^K; M)` vanishes on `G`-spaces without `K`-fixed points. -/
theorem subsingleton_fixedPointHomology (q : ℤ) (X : Type u) [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [IsEmpty (MulAction.fixedPoints K X)] :
    Subsingleton (((fixedPointHomology K M).h q).obj (GTopPair.ofSpace X)) := by
  obtain n | n := q
  · exact subsingleton_of_isZero_addCommGrpCat
      (TopPair.isZero_singularHomology_of_surjective_map
        (FixedPointHomology.fixedPair K (GTopPair.ofSpace X)) M (fun x => isEmptyElim
          (show MulAction.fixedPoints K X from x)) n)
  · exact inferInstanceAs (Subsingleton PUnit)

/-- The `n`-th homology of the `K`-fixed points of a one-point space is that of the chain complex
`M` concentrated in degree `0`. -/
theorem nonempty_functor_point_iso (n : ℕ) (X : Type u) [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [Unique X] :
    Nonempty ((FixedPointHomology.functor K M n).obj (GTopPair.ofSpace X) ≅
      ((ChainComplex.single₀ AddCommGrpCat.{u}).obj M).homology n) := by
  let Y : TopCat.{u} := TopCat.of (MulAction.fixedPoints K X)
  have : Unique Y :=
    { default := ⟨default, fun _ => Subsingleton.elim _ _⟩
      uniq := fun _ => Subtype.ext (Subsingleton.elim _ _) }
  have hπ := FixedPointHomology.isIso_π K M X n
  exact ⟨(@asIso _ _ _ _ _ hπ).symm ≪≫
    (TauCeti.pointSingularChainHomotopyEquiv M Y).toHomologyIso n⟩

/-- **The value on a point in degree `0`.** On a one-point space the theory `H_*(X^K, A^K; M)` is
`M` in degree `0`. -/
theorem nonempty_fixedPointHomology_point (X : Type u) [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [Unique X] :
    Nonempty (((fixedPointHomology K M).h 0).obj (GTopPair.ofSpace X) ≃+ M) := by
  obtain ⟨e⟩ := nonempty_functor_point_iso K M 0 X
  exact ⟨(e ≪≫ (HomologicalComplex.homologyFunctorSingleIso AddCommGrpCat.{u}
    (ComplexShape.down ℕ) 0).app M).addCommGroupIsoToAddEquiv⟩

/-- **The dimension axiom.** On a one-point space the theory `H_*(X^K, A^K; M)` vanishes in all
degrees `q ≠ 0`. -/
theorem subsingleton_fixedPointHomology_point {q : ℤ} (hq : q ≠ 0) (X : Type u)
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [Unique X] :
    Subsingleton (((fixedPointHomology K M).h q).obj (GTopPair.ofSpace X)) := by
  obtain n | n := q
  · obtain ⟨e⟩ := nonempty_functor_point_iso K M n X
    exact subsingleton_of_isZero_addCommGrpCat (IsZero.of_iso
      (HomologicalComplex.isZero_single_obj_homology _ 0 M n fun h => hq (h ▸ rfl)) e)
  · exact inferInstanceAs (Subsingleton PUnit)

/-- A coproduct of abelian groups is their direct sum. -/
theorem bijective_toAddMonoid_of_isColimit {J : Type u} [DecidableEq J] {B : J → AddCommGrpCat.{u}}
    {c : Cofan B} (hc : IsColimit c) :
    Function.Bijective (DirectSum.toAddMonoid (β := fun j => B j) fun j => (c.inj j).hom) := by
  let s : c.pt ⟶ AddCommGrpCat.of (DirectSum J fun j => B j) :=
    Cofan.IsColimit.desc hc fun j => AddCommGrpCat.ofHom (DirectSum.of (fun j => B j) j)
  have hs (j : J) (x : B j) : s (c.inj j x) = DirectSum.of (fun j => B j) j x :=
    ConcreteCategory.congr_hom (Cofan.IsColimit.fac hc
      (fun j => AddCommGrpCat.ofHom (DirectSum.of (fun j => B j) j)) j) x
  refine Function.bijective_iff_has_inverse.2 ⟨s, fun x => ?_, fun y => ?_⟩
  · refine DFunLike.congr_fun (f := s.hom.comp (DirectSum.toAddMonoid (β := fun j => B j)
      fun j => (c.inj j).hom)) (g := AddMonoidHom.id _) (DirectSum.addHom_ext fun j x => ?_) x
    simpa [DirectSum.toAddMonoid_of] using hs j x
  · refine ConcreteCategory.congr_hom (f := s ≫ AddCommGrpCat.ofHom (DirectSum.toAddMonoid
      (β := fun j => B j) fun j => (c.inj j).hom)) (g := 𝟙 _)
        (Cofan.IsColimit.hom_ext hc _ _ fun j => ?_) y
    ext x
    refine (congrArg (DirectSum.toAddMonoid (β := fun j => B j) fun j => (c.inj j).hom)
      (hs j x)).trans ?_
    exact DirectSum.toAddMonoid_of (β := fun j => B j) (fun j => (c.inj j).hom) j x

section Sigma

variable {J : Type u} (X : J → Type u) [∀ j, TopologicalSpace (X j)] [∀ j, MulAction G (X j)]
  [∀ j, ContinuousSMul G (X j)]

/-- The fixed points of a disjoint union are the disjoint union of the fixed points. -/
def sigmaFixedPointsHomeomorph :
    (Σ j, MulAction.fixedPoints K (X j)) ≃ₜ MulAction.fixedPoints K (Σ j, X j) := by
  let f : (Σ j, MulAction.fixedPoints K (X j)) → MulAction.fixedPoints K (Σ j, X j) :=
    fun p => ⟨⟨p.1, p.2.1⟩, fun k => congrArg (Sigma.mk p.1) (p.2.2 k)⟩
  have hv : Continuous fun p : Σ j, MulAction.fixedPoints K (X j) => (⟨p.1, p.2.1⟩ : Σ j, X j) :=
    continuous_sigma fun j =>
      (continuous_sigmaMk : Continuous (Sigma.mk j : X j → Σ j, X j)).comp continuous_subtype_val
  have hf : Continuous f := hv.subtype_mk _
  refine (IsEmbedding.of_comp hf continuous_subtype_val ?_).toHomeomorphOfSurjective ?_
  · exact (isEmbedding_sigmaMap (f₁ := id) (f₂ := fun j =>
      (Subtype.val : MulAction.fixedPoints K (X j) → X j)) Function.injective_id).2
        fun j => IsEmbedding.subtypeVal
  · rintro ⟨⟨j, x⟩, hx⟩
    exact ⟨⟨j, x, fun k => eq_of_heq (Sigma.mk.inj (hx k)).2⟩, rfl⟩

/-- The pair `((⨿ X_j)^K, ∅)` is the disjoint union of the pairs `(X_j^K, ∅)`. -/
def sigmaFixedPairIso :
    TopPair.sigma (fun j => FixedPointHomology.fixedPair K (GTopPair.ofSpace (X j))) ≅
      FixedPointHomology.fixedPair K (GHomologyTheory.sigmaSpace X) where
  hom := TopPair.ofHom (TopCat.isoOfHomeo (sigmaFixedPointsHomeomorph K X)).hom
    (TopCat.ofHom ⟨fun x => x.2.2.elim, continuous_iff_continuousAt.2 fun x =>
      x.2.2.elim⟩) (by ext x; exact x.2.2.elim)
  inv := TopPair.ofHom (TopCat.isoOfHomeo (sigmaFixedPointsHomeomorph K X)).inv
    (TopCat.ofHom ⟨fun x => x.2.elim, continuous_iff_continuousAt.2 fun x => x.2.elim⟩)
    (by ext x; exact x.2.elim)
  hom_inv_id := by
    ext x : 2
    · exact x.2.2.elim
    · exact (sigmaFixedPointsHomeomorph K X).symm_apply_apply x
  inv_hom_id := by
    ext x : 2
    · exact x.2.elim
    · exact (sigmaFixedPointsHomeomorph K X).apply_symm_apply x

/-- The homology of the fixed points of a disjoint union is the coproduct of the homologies of the
fixed points of the summands. -/
def isColimitSigma (n : ℕ) :
    IsColimit (Cofan.mk ((FixedPointHomology.functor K M n).obj (GHomologyTheory.sigmaSpace X))
      fun j => (FixedPointHomology.functor K M n).map (GHomologyTheory.sigmaIncl X j)) :=
  IsColimit.ofIsoColimit (TopPair.isColimitCofanSingularHomology
    (fun j => FixedPointHomology.fixedPair K (GTopPair.ofSpace (X j))) AddCommGrpCat.{u} M n)
      (Cofan.ext (TopPair.singularHomologyMapIso M (sigmaFixedPairIso K X) n) fun j => by
        refine (TopPair.singularHomologyMap_comp (TopPair.sigmaι _ j) M
          (sigmaFixedPairIso K X).hom n).symm.trans
            (congrArg (TopPair.singularHomologyMap · M n) ?_)
        ext x : 2
        · exact x.2.elim
        · rfl)

end Sigma

/-- **Additivity**: the theory `H_*(X^K, A^K; M)` takes disjoint unions of `G`-spaces to direct
sums. -/
theorem isAdditive_fixedPointHomology : (fixedPointHomology K M).IsAdditive := by
  intro q J X _ _ _
  obtain n | n := q
  · let _ : DecidableEq J := fun a b => Classical.propDecidable (a = b)
    exact bijective_toAddMonoid_of_isColimit (isColimitSigma K M X n)
  · refine ⟨fun x y _ => ?_, fun y => ⟨0, rfl⟩⟩
    refine DFinsupp.ext fun j => ?_
    rfl

variable (G) in
/-- For every topological group `G` there is an additive equivariant homology theory which is `ℤ`
in degree `0` and zero in the other degrees on one-point spaces: the singular homology of the
underlying pair. -/
theorem exists_gHomologyTheory_nontrivial :
    ∃ h : GHomologyTheory.{u} G, h.IsAdditive ∧ ∀ (X : Type u) [TopologicalSpace X]
      [MulAction G X] [ContinuousSMul G X] [Unique X],
        Nonempty ((h.h 0).obj (GTopPair.ofSpace X) ≃+ ℤ) ∧
          ∀ q ≠ 0, Subsingleton ((h.h q).obj (GTopPair.ofSpace X)) :=
  ⟨fixedPointHomology ⊥ (AddCommGrpCat.of (ULift.{u} ℤ)), isAdditive_fixedPointHomology _ _,
    fun X _ _ _ _ => ⟨(nonempty_fixedPointHomology_point ⊥ _ X).map
      fun e => e.trans AddEquiv.ulift, fun _ hq => subsingleton_fixedPointHomology_point ⊥ _ hq X⟩⟩

end Theory

end TopComb
