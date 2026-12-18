module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative

@[expose] public section

/-!
# The relative cap product on simplicial pairs

The relative Alexander–Whitney diagonal and cap product are defined on
pairs of simplicial sets. This includes the small singular pairs used by
excision as well as the singular simplicial pair of a topological pair.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe w v u

namespace TopComb

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

section Diagonal

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C] {R S T : C}

/-- The Alexander–Whitney diagonal of a simplicial set, after a coefficient map. -/
def simplicialAlexanderWhitneyDiagonal (X : SSet.{w}) (u : T ⟶ R ⊗ S) :
    X.chainComplex T ⟶ X.chainComplex R ⊗ X.chainComplex S :=
  ((SSet.chainComplexFunctor C).map u).app X ≫
    SSet.chainComplexMap (lift (𝟙 X) (𝟙 X)) (R ⊗ S) ≫ SSet.alexanderWhitney X X R S

/-- The simplicial diagonal commutes with the chain map induced by a simplicial map. -/
@[reassoc]
theorem simplicialAlexanderWhitneyDiagonal_naturality {X Y : SSet.{w}}
    (f : X ⟶ Y) (u : T ⟶ R ⊗ S) :
    SSet.chainComplexMap f T ≫ simplicialAlexanderWhitneyDiagonal Y u =
      simplicialAlexanderWhitneyDiagonal X u ≫
        (SSet.chainComplexMap f R ⊗ₘ SSet.chainComplexMap f S) := by
  have hdiag : f ≫ lift (𝟙 Y) (𝟙 Y) = lift (𝟙 X) (𝟙 X) ≫ (f ⊗ₘ f) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [simplicialAlexanderWhitneyDiagonal, simplicialAlexanderWhitneyDiagonal, Category.assoc,
    Category.assoc, ((SSet.chainComplexFunctor C).map u).naturality_assoc,
    ← Functor.map_comp_assoc, hdiag, Functor.map_comp, Category.assoc,
    SSet.alexanderWhitney_naturality]

/-- On the singular simplicial set, the simplicial diagonal is the existing singular diagonal. -/
theorem simplicialAlexanderWhitneyDiagonal_toSSet (X : TopCat.{w}) (u : T ⟶ R ⊗ S) :
    simplicialAlexanderWhitneyDiagonal (TopCat.toSSet.obj X) u = X.alexanderWhitneyDiagonal u := by
  ext n σ
  rw [TopCat.ιChainComplex_alexanderWhitneyDiagonal_f]
  simp only [simplicialAlexanderWhitneyDiagonal, HomologicalComplex.comp_f,
    SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc, SSet.ι_chainComplexMap_f_assoc]
  exact congrArg (u ≫ ·) (SSet.ιChainComplex_alexanderWhitney_f (TopCat.toSSet.obj X)
    (TopCat.toSSet.obj X) R S (n := n) (σ, σ))

/-- The absolute diagonal followed by quotienting the first factor vanishes on subobject chains. -/
theorem simplicialAlexanderWhitneyDiagonal_vanishes_on_subobject (P : SSetPair.{w})
    (u : T ⟶ R ⊗ S) :
    SSet.chainComplexMap P.hom T ≫ simplicialAlexanderWhitneyDiagonal P.right u ≫
      (P.chainComplexπ R ▷ P.right.chainComplex S) = 0 := by
  exact (simplicialAlexanderWhitneyDiagonal_naturality_assoc P.hom u _).trans <|
    (congrArg (_ ≫ ·) <| (tensorHom_comp_whiskerRight _ _ _).trans <|
      (congrArg (· ⊗ₘ _) (P.chainComplex_condition R)).trans
        (HomologicalComplex.zero_tensorHom _)).trans comp_zero

/-- The relative Alexander–Whitney diagonal on a simplicial pair, with the first factor relative. -/
def simplicialRelativeAlexanderWhitneyDiagonal (P : SSetPair.{w}) (u : T ⟶ R ⊗ S) :
    P.chainComplex T ⟶ P.chainComplex R ⊗ P.right.chainComplex S :=
  (CokernelCofork.IsColimit.desc' (P.isColimitCokernelCoforkChainComplex T)
    (simplicialAlexanderWhitneyDiagonal P.right u ≫ (P.chainComplexπ R ▷ P.right.chainComplex S))
    (simplicialAlexanderWhitneyDiagonal_vanishes_on_subobject P u)).1

/-- The relative diagonal is obtained by descending the absolute diagonal to relative chains. -/
@[reassoc (attr := simp)]
theorem chainComplexπ_simplicialRelativeAlexanderWhitneyDiagonal (P : SSetPair.{w})
    (u : T ⟶ R ⊗ S) :
    P.chainComplexπ T ≫ simplicialRelativeAlexanderWhitneyDiagonal P u =
      simplicialAlexanderWhitneyDiagonal P.right u ≫ (P.chainComplexπ R ▷ P.right.chainComplex S) :=
  (CokernelCofork.IsColimit.desc' (P.isColimitCokernelCoforkChainComplex T) _
    (simplicialAlexanderWhitneyDiagonal_vanishes_on_subobject P u)).2

/-- The relative diagonal is natural in maps of simplicial pairs. -/
@[reassoc]
theorem simplicialRelativeAlexanderWhitneyDiagonal_naturality {P Q : SSetPair.{w}}
    (f : P ⟶ Q) (u : T ⟶ R ⊗ S) :
    SSetPair.chainComplexMap f T ≫ simplicialRelativeAlexanderWhitneyDiagonal Q u =
      simplicialRelativeAlexanderWhitneyDiagonal P u ≫
        (SSetPair.chainComplexMap f R ⊗ₘ SSet.chainComplexMap f.right S) := by
  rw [← cancel_epi (P.chainComplexπ T), ← SSetPair.chainComplexπ_naturality_assoc,
    chainComplexπ_simplicialRelativeAlexanderWhitneyDiagonal,
    simplicialAlexanderWhitneyDiagonal_naturality_assoc, tensorHom_comp_whiskerRight,
    chainComplexπ_simplicialRelativeAlexanderWhitneyDiagonal_assoc,
    whiskerRight_comp_tensorHom, SSetPair.chainComplexπ_naturality]

/-- The simplicial relative diagonal agrees with the existing singular relative diagonal. -/
theorem simplicialRelativeAlexanderWhitneyDiagonal_toSSetPair (P : TopPair.{w})
    (u : T ⟶ R ⊗ S) :
    simplicialRelativeAlexanderWhitneyDiagonal (TopPair.toSSetPair.obj P) u =
      P.alexanderWhitneyDiagonal u := by
  apply (cancel_epi (P.singularChainComplexπ T)).1
  rw [show P.singularChainComplexπ T = (TopPair.toSSetPair.obj P).chainComplexπ T from rfl,
    chainComplexπ_simplicialRelativeAlexanderWhitneyDiagonal]
  exact (congrArg (· ≫ _) (simplicialAlexanderWhitneyDiagonal_toSSet P.fst u)).trans
    (P.singularChainComplexπ_alexanderWhitneyDiagonal u).symm

end Diagonal

section Cap

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C] {R S T M N : C}
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorLeft M)]

/-- Cap relative simplicial homology by a relative cohomology class to obtain absolute homology. -/
def simplicialRelativeCap (P : SSetPair.{w}) (k : Type*) [Ring k] [Linear k C]
    [MonoidalLinear k C] (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n) :
    ((P.chainComplex R).linearYonedaObj k M).homology p →ₗ[k]
      (P.homology T n ⟶ P.right.homology N q) :=
  TauCeti.ChainComplex.cap k (simplicialRelativeAlexanderWhitneyDiagonal P u)
    (P.right.chainComplexPairing μ) p q n h

/-- The relative simplicial cap product on classes of cycles and cocycles. -/
@[reassoc]
theorem simplicialRelativeCap_homologyπ (P : SSetPair.{w}) (k : Type*) [Ring k] [Linear k C]
    [MonoidalLinear k C] (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n)
    (φ : ((P.chainComplex R).linearYonedaObj k M).cycles p) :
    (P.chainComplex T).homologyπ n ≫ simplicialRelativeCap P k u μ p q n h
        (((P.chainComplex R).linearYonedaObj k M).homologyπ p φ) =
      TauCeti.ChainComplex.capCycles k (simplicialRelativeAlexanderWhitneyDiagonal P u)
        (P.right.chainComplexPairing μ) p q n h φ ≫ (P.right.chainComplex N).homologyπ q :=
  TauCeti.ChainComplex.cap_homologyπ _ _ _ _ _ _ _

/-- Cap a lift of a relative chain using the pullback of the relative cochain. -/
@[reassoc]
theorem chainComplexπ_simplicialRelativeCapChain (P : SSetPair.{w}) (k : Type*) [Ring k] [Linear k C]
    [MonoidalLinear k C] (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n)
    (φ : (P.chainComplex R).X p ⟶ M) :
    (P.chainComplexπ T).f n ≫
        TauCeti.ChainComplex.capChain k (simplicialRelativeAlexanderWhitneyDiagonal P u)
          (P.right.chainComplexPairing μ) p q n h φ =
      TauCeti.ChainComplex.capChain k (simplicialAlexanderWhitneyDiagonal P.right u)
        (P.right.chainComplexPairing μ) p q n h ((P.chainComplexπ R).f p ≫ φ) := by
  have hnat := TauCeti.ChainComplex.capChain_naturality (k := k)
    (simplicialRelativeAlexanderWhitneyDiagonal P u) (P.right.chainComplexPairing μ)
    (simplicialAlexanderWhitneyDiagonal P.right u) (P.right.chainComplexPairing μ)
    (P.chainComplexπ T) (P.chainComplexπ R) (𝟙 _) (𝟙 _)
    (chainComplexπ_simplicialRelativeAlexanderWhitneyDiagonal P u) (by simp) p q n h φ
  rw [HomologicalComplex.id_f, Category.comp_id] at hnat
  exact hnat.symm

/-- The projection formula for the relative simplicial cap product. -/
theorem simplicialRelativeCap_naturality {P Q : SSetPair.{w}} (f : P ⟶ Q) (k : Type*)
    [Ring k] [Linear k C] [MonoidalLinear k C] (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N)
    (p q n : ℕ) (h : p + q = n) (α : ((Q.chainComplex R).linearYonedaObj k M).homology p) :
    simplicialRelativeCap P k u μ p q n h
          (HomologicalComplex.homologyMap (SSetPair.cochainComplexMap f) p α) ≫
        SSet.homologyMap f.right N q =
      SSetPair.homologyMap f T n ≫ simplicialRelativeCap Q k u μ p q n h α := by
  exact TauCeti.ChainComplex.cap_naturality _ _ _ _ _ _ _ _
    (simplicialRelativeAlexanderWhitneyDiagonal_naturality f u)
    (SSet.chainComplexPairing_naturality f.right μ).symm p q n h α

/-- The relative cap product on the singular simplicial pair of a topological pair is
TauCeti's relative singular cap product. -/
theorem simplicialRelativeCap_toSSetPair (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C]
    [MonoidalLinear k C] (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n) :
    simplicialRelativeCap (TopPair.toSSetPair.obj P) k u μ p q n h = P.singularCap k u μ p q n h := by
  rw [simplicialRelativeCap, simplicialRelativeAlexanderWhitneyDiagonal_toSSetPair,
    TopPair.singularCap_def]
  rfl

end Cap

end TopComb
