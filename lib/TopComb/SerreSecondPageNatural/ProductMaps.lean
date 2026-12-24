module

public import TopComb.SerreSecondPageNatural.FilteredProducts
public import TopComb.SerreSecondPageNatural.FilteredMaps

/-!
# Naturality of the products

Products of the cohomology of pairs of simplicial sets and of the pages of the spectral sequences of
the skeletal filtration (`TopComb.PairProduct`) are natural for maps that commute with the maps
defining the products (`TopComb.PairProduct.relProduct_relPullback`,
`TopComb.PairProduct.skeletalSequenceMap_pageProduct`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb.PairProduct

variable {k : Type} [CommRing k] {P₁ P₂ P₃ P₁' P₂' P₃' : SSetPair.{0}}

/-- Maps of pairs of simplicial sets that commute with the maps defining products. -/
structure IsMap (m' : PairProduct P₁' P₂' P₃') (m : PairProduct P₁ P₂ P₃) (Φ₁ : P₁' ⟶ P₁)
    (Φ₂ : P₂' ⟶ P₂) (Φ₃ : P₃' ⟶ P₃) : Prop where
  fst_comm : m'.fst ≫ Φ₁.right = Φ₃.right ≫ m.fst
  snd_comm : m'.snd ≫ Φ₂.right = Φ₃.right ≫ m.snd

variable {m' : PairProduct P₁' P₂' P₃'} {m : PairProduct P₁ P₂ P₃} {Φ₁ : P₁' ⟶ P₁} {Φ₂ : P₂' ⟶ P₂}
  {Φ₃ : P₃' ⟶ P₃} (hΦ : IsMap m' m Φ₁ Φ₂ Φ₃)

include hΦ

theorem cochain_comp {p q n : ℕ} (h : p + q = n) (x : P₁.right _⦋p⦌ → k) (y : P₂.right _⦋q⦌ → k) :
    m.cochain h x y ∘ Φ₃.right.app (op ⦋n⦌) =
      m'.cochain h (x ∘ Φ₁.right.app (op ⦋p⦌)) (y ∘ Φ₂.right.app (op ⦋q⦌)) := by
  funext ρ
  refine (m.cochain_apply h x y _).trans (Eq.trans ?_ (m'.cochain_apply h _ _ ρ).symm)
  have h₁ : Φ₁.right.app (op ⦋n⦌) (m'.fst.app (op ⦋n⦌) ρ) =
      m.fst.app (op ⦋n⦌) (Φ₃.right.app (op ⦋n⦌) ρ) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hΦ.fst_comm (op ⦋n⦌)) ρ
  have h₂ : Φ₂.right.app (op ⦋n⦌) (m'.snd.app (op ⦋n⦌) ρ) =
      m.snd.app (op ⦋n⦌) (Φ₃.right.app (op ⦋n⦌) ρ) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hΦ.snd_comm (op ⦋n⦌)) ρ
  refine congrArg₂ (fun a b ↦ x a * y b) ?_ ?_
  · exact (congrArg (simplexFront p (by omega)) h₁.symm).trans (simplexFront_app _ _ _ _)
  · exact (congrArg (simplexBack p q h.le) h₂.symm).trans
      (NatTrans.naturality_apply Φ₂.right (SimplexCategory.subinterval p q h.le).op _).symm

/-- **Naturality of the product in cohomology**: `Φ₃^* (v · w) = Φ₁^* v · Φ₂^* w`. -/
theorem relProduct_relPullback {p q n : ℕ} (h : p + q = n) (v : (relCochains k P₁).homology p)
    (w : (relCochains k P₂).homology q) :
    relPullback k Φ₃ n (m.relProduct h v w) =
      m'.relProduct h (relPullback k Φ₁ p v) (relPullback k Φ₂ q w) := by
  obtain ⟨x, rfl⟩ := surjective_relClass v
  obtain ⟨y, rfl⟩ := surjective_relClass w
  refine (congrArg _ (m.relProduct_relClass h x y)).trans ((homologyMap_relClass Φ₃ _).trans ?_)
  refine Eq.trans ?_ (congrArg₂ (fun a b ↦ m'.relProduct h a b) (homologyMap_relClass Φ₁ x)
    (homologyMap_relClass Φ₂ y)).symm
  refine Eq.trans ?_ (m'.relProduct_relClass h _ _).symm
  exact congrArg _ (Subtype.ext (cochain_comp hΦ h x.1 y.1))

variable {B : SSet.{0}} {π₁ : P₁.right ⟶ B} {π₂ : P₂.right ⟶ B} {π₃ : P₃.right ⟶ B}
  {π₁' : P₁'.right ⟶ B} {π₂' : P₂'.right ⟶ B} {π₃' : P₃'.right ⟶ B} (hm : m.IsOver π₁ π₂ π₃)
  (hm' : m'.IsOver π₁' π₂' π₃') (h₁ : Φ₁.right ≫ π₁ = π₁') (h₂ : Φ₂.right ≫ π₂ = π₂')
  (h₃ : Φ₃.right ≫ π₃ = π₃')

/-- **Naturality of the products on the pages**: `Φ₃^* (u · v) = Φ₁^* u · Φ₂^* v`. -/
theorem skeletalSequenceMap_pageProduct (r : ℕ) (hr : 1 ≤ r) {p q p' q' R Q : ℕ} (hR : p + p' = R)
    (hQ : q + q' = Q)
    (u : ((skeletalTower k π₁).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p : ℤ), (q : ℤ)))
    (v : ((skeletalTower k π₂).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p' : ℤ), (q' : ℤ))) :
    ((skeletalSequenceMap k Φ₃ h₃).hom r (by exact_mod_cast hr)).f ((R : ℤ), (Q : ℤ))
        (pageProduct hm r hr hR hQ u v) =
      pageProduct hm' r hr hR hQ
        (((skeletalSequenceMap k Φ₁ h₁).hom r (by exact_mod_cast hr)).f ((p : ℤ), (q : ℤ)) u)
        (((skeletalSequenceMap k Φ₂ h₂).hom r (by exact_mod_cast hr)).f
          ((p' : ℤ), (q' : ℤ)) v) := by
  obtain ⟨x, rfl⟩ := surjective_filteredPageClass k π₁ r hr p q _ rfl u
  obtain ⟨y, rfl⟩ := surjective_filteredPageClass k π₂ r hr p' q' _ rfl v
  rw [pageProduct_filteredPageClass hm r hr hR hQ rfl rfl rfl (by omega) x y,
    skeletalSequenceMap_filteredPageClass Φ₃ h₃ r hr R Q _ _ _,
    skeletalSequenceMap_filteredPageClass Φ₁ h₁ r hr p q _ _ x,
    skeletalSequenceMap_filteredPageClass Φ₂ h₂ r hr p' q' _ _ y,
    pageProduct_filteredPageClass hm' r hr hR hQ rfl rfl rfl (by omega) _ _]
  exact congrArg _ (Subtype.ext (cochain_comp hΦ rfl x.1 y.1))

end TopComb.PairProduct
