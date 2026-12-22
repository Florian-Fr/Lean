module

public import TopComb.Homology.CrossPrismVertex

/-!
# The oriented interval and the coefficient identification

The generator is the class of the identity path, with boundary the top
vertex minus the bottom vertex. We identify the product pair and its
coefficient object with those of the prism construction.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
open TopComb.RelativeProduct TauCeti TauCeti.TopTriple unitInterval Simplicial

universe v u

namespace TopComb.PrismProduct

open RelativeProduct



attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [HasCoproducts.{0} C] {X Y : TopCat.{0}} (S : C)

/-- The unit interval as an object of `TopCat`. -/
abbrev segment := TopCat.of I

/-- Its boundary. -/
def ends : Set segment := {t | t = (0 : I) ∨ t = (1 : I)}

variable (C) in
/-- The singular edge from zero to one. -/
def edge : 𝟙_ C ⟶ (chains segment (𝟙_ C)).X 1 :=
  (TopCat.toSSet.obj segment).ιChainComplex (TopCat.simplex₁ (ContinuousMap.id I))

/-- The oriented boundary of the interval. -/
def topEnd : TopCat.of ends := ⟨(1 : I), Or.inr rfl⟩

def botEnd : TopCat.of ends := ⟨(0 : I), Or.inl rfl⟩

variable (C) in
def edgeBoundary : 𝟙_ C ⟶ (chains (TopCat.of ends) (𝟙_ C)).X 0 :=
  vertex C _ topEnd - vertex C _ botEnd

variable (C) in
theorem edge_d :
    edgeBoundary C ≫ (push (TopPair.ofSubset ends).map (𝟙_ C)).f 0 =
      edge C ≫ (chains segment (𝟙_ C)).d 1 0 := by
  unfold edgeBoundary edge chains
  erw [Preadditive.sub_comp, vertex_map, vertex_map, SSet.ιChainComplex_d _ _ (n := 0),
    Fin.sum_univ_two, TopCat.δ_zero_simplex₁, TopCat.δ_one_simplex₁]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, sub_eq_add_neg]
  rfl

variable (C) in
/-- The relative class of the identity path. -/
def generator : 𝟙_ C ⟶ (TopPair.ofSubset ends).singularHomology (𝟙_ C) 1 :=
  relativeClass ends (𝟙_ C) (ChainComplex.next_nat_succ 0) (edge C) (edgeBoundary C) (edge_d C)

variable (Q : Set Y)

/-- The two conventions for the order of the unions in the base of the cylinder. -/
def bridgeBase : (pair ends Q).snd ⟶ (RelativeSuspension.pair Q).snd :=
  TopCat.ofHom ⟨fun z ↦ ⟨z.1, by
      rcases z.2 with (h | h) | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]⟩, by fun_prop⟩

/-- Identity of the product pair with the pair used in the prism construction. -/
def bridge : pair ends Q ⟶ RelativeSuspension.pair Q :=
  TopPair.ofHom (𝟙 _) (bridgeBase Q) rfl

/-- Coefficient identification on relative chains. -/
abbrev normalizePair (P : TopPair.{0}) :
    P.singularChainComplex (𝟙_ C ⊗ S) ⟶ P.singularChainComplex S :=
  ((SSetPair.chainComplexFunctor C).map (λ_ S).hom).app (TopPair.toSSetPair.obj P)

/-- Coefficient identification on the short exact sequence of a pair. -/
def normalizeSeq (P : TopPair.{0}) :
    P.singularChainComplexShortComplex (𝟙_ C ⊗ S) ⟶ P.singularChainComplexShortComplex S :=
  ShortComplex.homMk (normalize S P.snd) (normalize S P.fst) (normalizePair S P)
    (normalize_map S P.map).symm (TopPair.singularChainComplexπ_coefficient_naturality P _)

theorem normalize_δ (P : TopPair.{0}) (p : ℕ) :
    homologyMap (normalizePair S P) (p + 1) ≫ P.singularHomologyδ S (p + 1) p rfl =
    P.singularHomologyδ (𝟙_ C ⊗ S) (p + 1) p rfl ≫ homologyMap (normalize S P.snd) p :=
  (HomologySequence.δ_naturality (normalizeSeq S P)
    (P.shortExact_singularChainComplexShortComplex (𝟙_ C ⊗ S))
    (P.shortExact_singularChainComplexShortComplex S) (p + 1) p rfl).symm

/-- Map to the inner pair of the triple, on chains in the boundary of the cylinder. -/
def reduce :
    chains (pair ends Q).snd (𝟙_ C ⊗ S) ⟶
      (innerPair.obj (RelativeSuspension.triple Q)).singularChainComplex S :=
  push (bridgeBase Q) (𝟙_ C ⊗ S) ≫ normalize S (RelativeSuspension.pair Q).snd ≫
    (innerPair.obj (RelativeSuspension.triple Q)).singularChainComplexπ S

theorem bridge_δ (p : ℕ) :
    TopPair.singularHomologyMap (bridge Q) (𝟙_ C ⊗ S) (p + 1) ≫
      homologyMap (normalizePair S (RelativeSuspension.pair Q)) (p + 1) ≫
        (RelativeSuspension.triple Q).singularHomologyδ S (p + 1) p rfl =
    (pair ends Q).singularHomologyδ (𝟙_ C ⊗ S) (p + 1) p rfl ≫ homologyMap (reduce S Q) p := by
  rw [singularHomologyδ_eq_comp_singularHomologyπ _ _ (p + 1) p rfl]
  erw [← Category.assoc (homologyMap (normalizePair _ _) _), normalize_δ,
    Category.assoc, ← Category.assoc, ← TopPair.singularHomologyδ_naturality _ _ _ _ rfl,
    Category.assoc, reduce, homologyMap_comp, homologyMap_comp]
  rfl

end TopComb.PrismProduct
