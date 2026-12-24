module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Excision
public import TauCeti.Algebra.Homology.ShortComplex.Colimit
public import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Relative chains of pairs of simplicial sets as coproducts

Let `f i : P i ⟶ Q` be a family of maps of pairs of simplicial sets such that every simplex of the
ambient simplicial set of `Q` outside of the subobject is the image of exactly one simplex of
exactly one `P i` outside of the subobject. Then the relative chain complex of `Q` is the coproduct
of the relative chain complexes of the `P i` (`TopComb.isColimitCofanRelativeChains`), and the same
holds for the relative homology if coproducts are exact
(`TopComb.isColimitCofanRelativeHomology`).
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory Limits Opposite TauCeti

open scoped Simplicial

namespace TopComb

section Sigma

variable {ι : Type w} (F : ι → SSet.{w})

/-- The disjoint union of a family of simplicial sets. -/
def sigmaSSet : SSet.{w} where
  obj n := Σ i, (F i).obj n
  map f := ↾fun p => ⟨p.1, (F p.1).map f p.2⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨i, x⟩ => ?_
    exact congrArg (fun y => (⟨i, y⟩ : Σ i, (F i).obj n))
      (ConcreteCategory.congr_hom ((F i).map_id n) x)
  map_comp {_ _ n} f g := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨i, x⟩ => ?_
    exact congrArg (fun y => (⟨i, y⟩ : Σ i, (F i).obj n))
      (ConcreteCategory.congr_hom ((F i).map_comp f g) x)

/-- The inclusion of a member of the family into the disjoint union. -/
def sigmaSSetι (i : ι) : F i ⟶ sigmaSSet F where
  app n := ↾fun x => ⟨i, x⟩
  naturality m n f := by ext x; rfl

/-- The disjoint union is the coproduct. -/
def isColimitSigmaSSet : IsColimit (Cofan.mk (sigmaSSet F) (sigmaSSetι F)) :=
  Cofan.IsColimit.mk _
    (fun s =>
      { app n := ↾fun p => (s.inj p.1).app n p.2
        naturality m n f := by
          refine ConcreteCategory.hom_ext _ _ fun ⟨i, x⟩ => ?_
          exact NatTrans.naturality_apply (s.inj i) f x })
    (fun s i => by ext n x; rfl)
    (fun s m hm => by
      ext n ⟨i, x⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm i) n) x)

end Sigma

variable {ι : Type w} {P : ι → SSetPair.{w}} {Q : SSetPair.{w}}

variable (P) in
/-- The disjoint union of a family of pairs of simplicial sets. -/
def sigmaSSetPair : SSetPair.{w} :=
  let j : sigmaSSet (fun i => (P i).left) ⟶ sigmaSSet (fun i => (P i).right) :=
    { app n := ↾fun p => ⟨p.1, (P p.1).hom.app n p.2⟩
      naturality m n f := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨i, x⟩ => ?_
        exact congrArg (fun y => (⟨i, y⟩ : Σ i, (P i).right.obj n))
          (NatTrans.naturality_apply (P i).hom f x) }
  have : Mono j := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    have hi (i : ι) : Function.Injective ((P i).hom.app n) :=
      (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp (P i).prop n)
    exact Function.Injective.sigma_map (f₁ := id) (β₁ := fun i => (P i).left.obj n)
      (β₂ := fun i => (P i).right.obj n) Function.injective_id hi
  SSetPair.of j

/-- The inclusion of a member of the family into the disjoint union of the pairs. -/
def sigmaSSetPairι (i : ι) : P i ⟶ sigmaSSetPair P :=
  SSetPair.homMk (sigmaSSetι (fun i => (P i).left) i) (sigmaSSetι (fun i => (P i).right) i) rfl

/-- The map from the disjoint union that is given by maps on the members of the family. -/
def sigmaSSetPairDesc (f : ∀ i, P i ⟶ Q) : sigmaSSetPair P ⟶ Q :=
  SSetPair.homMk
    { app n := ↾fun p => (f p.1).left.app n p.2
      naturality m n g := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨i, x⟩ => ?_
        exact NatTrans.naturality_apply (f i).left g x }
    { app n := ↾fun p => (f p.1).right.app n p.2
      naturality m n g := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨i, x⟩ => ?_
        exact NatTrans.naturality_apply (f i).right g x }
    (by
      ext n ⟨i, x⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (f i).w n) x)

/-- The defining property of `TopComb.sigmaSSetPairDesc`. -/
theorem sigmaSSetPairι_desc (f : ∀ i, P i ⟶ Q) (i : ι) :
    sigmaSSetPairι i ≫ sigmaSSetPairDesc f = f i :=
  MorphismProperty.Arrow.Hom.ext rfl rfl

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]

section Chains

variable [Preadditive C] (R : C)

variable (P) in
/-- Relative chains are additive: the relative chain complex of a disjoint union of pairs is the
coproduct of the relative chain complexes. -/
def isColimitCofanSigmaSSetPair :
    IsColimit (Cofan.mk ((sigmaSSetPair P).chainComplex R)
      fun i => SSetPair.chainComplexMap (sigmaSSetPairι (P := P) i) R) :=
  isColimitCofanMkCokernelCofork
    (fun i => (P i).isColimitCokernelCoforkChainComplex R)
    (isColimitCofanMkObjOfIsColimit ((SSet.chainComplexFunctor C).obj R) _ _
      (isColimitSigmaSSet fun i => (P i).left))
    (isColimitCofanMkObjOfIsColimit ((SSet.chainComplexFunctor C).obj R) _ _
      (isColimitSigmaSSet fun i => (P i).right))
    (fun i => ((SSetPair.chainComplexFunctorLeftToRight C).app R).naturality
      (sigmaSSetPairι (P := P) i))
    ((sigmaSSetPair P).isColimitCokernelCoforkChainComplex R) _
    (fun i => (((SSetPair.chainComplexFunctorπ C).app R).naturality
      (sigmaSSetPairι (P := P) i)).symm)

variable (f : ∀ i, P i ⟶ Q)
  (h₁ : ∀ i n, ∀ x ∉ Set.range ((P i).hom.app (op ⦋n⦌)),
    (f i).right.app _ x ∉ Set.range (Q.hom.app (op ⦋n⦌)))
  (h₂ : ∀ n i j, ∀ x ∉ Set.range ((P i).hom.app (op ⦋n⦌)),
    ∀ y ∉ Set.range ((P j).hom.app (op ⦋n⦌)), (f i).right.app _ x = (f j).right.app _ y →
      (⟨i, x⟩ : Σ i, (P i).right _⦋n⦌) = ⟨j, y⟩)
  (h₃ : ∀ n, ∀ z ∉ Set.range (Q.hom.app (op ⦋n⦌)),
    ∃ i, ∃ x ∉ Set.range ((P i).hom.app (op ⦋n⦌)), (f i).right.app _ x = z)

include h₁ h₂ h₃ in
/-- If the simplices of `Q` outside of the subobject correspond to those of the pairs `P i`, then
the map from the disjoint union of the pairs is an isomorphism on relative chains. -/
theorem isIso_chainComplexMap_sigmaSSetPairDesc :
    IsIso (SSetPair.chainComplexMap (sigmaSSetPairDesc f) R) := by
  have hr {n : ℕ} {i : ι} {x : (P i).right _⦋n⦌} :
      (⟨i, x⟩ : (sigmaSSetPair P).right _⦋n⦌) ∈
        Set.range ((sigmaSSetPair P).hom.app (op ⦋n⦌)) ↔
      x ∈ Set.range ((P i).hom.app (op ⦋n⦌)) := by
    constructor
    · rintro ⟨⟨j, y⟩, h⟩
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
      exact ⟨y, eq_of_heq h⟩
    · rintro ⟨y, rfl⟩
      exact ⟨⟨i, y⟩, rfl⟩
  let φ (n : ℕ) (x : (sigmaSSetPair P).RelativeSimplex n) : Q.RelativeSimplex n :=
    ⟨(f x.1.1).right.app _ x.1.2, h₁ x.1.1 n x.1.2 fun h => x.2 (hr.mpr h)⟩
  have hφ (n : ℕ) : Function.Bijective (φ n) := by
    constructor
    · rintro ⟨⟨i, x⟩, hx⟩ ⟨⟨j, y⟩, hy⟩ h
      exact Subtype.ext (h₂ n i j x (fun h => hx (hr.mpr h)) y (fun h => hy (hr.mpr h))
        (congrArg Subtype.val h))
    · rintro ⟨z, hz⟩
      obtain ⟨i, x, hx, rfl⟩ := h₃ n z hz
      exact ⟨⟨⟨i, x⟩, fun h => hx (hr.mp h)⟩, rfl⟩
  exact SSetPair.isIso_chainComplexMap_of_relativeSimplex_equiv _ R
    (fun n => Equiv.ofBijective (φ n) (hφ n)) fun _ _ => rfl

/-- **Relative chains as a coproduct**: if every simplex of `Q` outside of the subobject is the
image of exactly one simplex of exactly one `P i` outside of the subobject, then the relative chain
complex of `Q` is the coproduct of those of the `P i`. -/
def isColimitCofanRelativeChains :
    IsColimit (Cofan.mk (Q.chainComplex R) fun i => SSetPair.chainComplexMap (f i) R) :=
  have := isIso_chainComplexMap_sigmaSSetPairDesc R f h₁ h₂ h₃
  IsColimit.ofIsoColimit (isColimitCofanSigmaSSetPair P R)
    (Cofan.ext (asIso (SSetPair.chainComplexMap (sigmaSSetPairDesc f) R)) fun i =>
      ((((SSetPair.chainComplexFunctor C).obj R).map_comp (sigmaSSetPairι i)
        (sigmaSSetPairDesc f)).symm.trans
          (congrArg ((SSetPair.chainComplexFunctor C).obj R).map (sigmaSSetPairι_desc f i))))

end Chains

variable [Abelian C] [HasExactColimitsOfShape (Discrete ι) C] (R : C) (f : ∀ i, P i ⟶ Q)
  (h₁ : ∀ i n, ∀ x ∉ Set.range ((P i).hom.app (op ⦋n⦌)),
    (f i).right.app _ x ∉ Set.range (Q.hom.app (op ⦋n⦌)))
  (h₂ : ∀ n i j, ∀ x ∉ Set.range ((P i).hom.app (op ⦋n⦌)),
    ∀ y ∉ Set.range ((P j).hom.app (op ⦋n⦌)), (f i).right.app _ x = (f j).right.app _ y →
      (⟨i, x⟩ : Σ i, (P i).right _⦋n⦌) = ⟨j, y⟩)
  (h₃ : ∀ n, ∀ z ∉ Set.range (Q.hom.app (op ⦋n⦌)),
    ∃ i, ∃ x ∉ Set.range ((P i).hom.app (op ⦋n⦌)), (f i).right.app _ x = z)

/-- **Relative homology as a coproduct**: under the assumptions of
`TopComb.isColimitCofanRelativeChains`, and if coproducts are exact, the relative homology of `Q`
is the coproduct of the relative homology of the pairs `P i`. -/
def isColimitCofanRelativeHomology (k : ℕ) :
    IsColimit (Cofan.mk (Q.homology R k) fun i => SSetPair.homologyMap (f i) R k) :=
  isColimitCofanMkObjOfIsColimit (HomologicalComplex.homologyFunctor C _ k) _ _
    (isColimitCofanRelativeChains R f h₁ h₂ h₃)

end TopComb
