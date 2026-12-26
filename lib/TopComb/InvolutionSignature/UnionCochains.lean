module

public import TopComb.ChernClasses.CoefficientRings
public import TopComb.InvolutionSignature.OpenCovers
public import TopComb.InvolutionSignature.TubeForm

@[expose] public section

/-!
# Cochains for the product with values in the cohomology of a union

The product `Hᵖ(X, A; k) × H^q(X, B; k) → Hⁿ(X, A ∪ B; k)`, for open sets `A` and `B`, is computed
by cochains that vanish on the simplices of `A` and on the simplices of `B`: if the product of a
cocycle of `(X, A)` and a cocycle of `(X, B)` differs from a cocycle of `(X, A ∪ B)` by the
coboundary of a cochain that vanishes on the simplices of `A` and on those of `B`, then the last
cocycle represents the product (`TopComb.InvolutionSignature.unionCup_eq_of_coboundary`).
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Set Topology TauCeti Opposite Simplicial
open TopComb.FramedManifolds TopComb.SimplexCochains
open scoped TensorProduct

namespace TopComb.InvolutionSignature

variable {k : Type} [CommRing k] {X : TopCat.{0}} {ι : Type} {F : ι → Set X} {n : ℕ}

local notation "𝕜" => ModuleCat.of k k

/-- A homomorphism that vanishes on the first term of a split sequence factors through the last. -/
theorem comp_section_comp {C : Type*} [Category* C] [Preadditive C] {A B D E : C} {f : A ⟶ B}
    {g : B ⟶ D} {r : B ⟶ A} {s : D ⟶ B} (h : r ≫ f + g ≫ s = 𝟙 B) {φ : B ⟶ E} (hφ : f ≫ φ = 0) :
    g ≫ s ≫ φ = φ := by
  have := congrArg (· ≫ φ) h
  simpa [hφ] using this

/-- The values on the simplices of `X` of a cochain of the relative chains of a family. -/
def smallValues (F : ι → Set X) (n : ℕ)
    (z : (((smallPair F).chainComplex 𝕜).linearYonedaObj k 𝕜).X n) : Sing X n → k :=
  cochainValuesEquiv k 𝕜 (TopCat.toSSet.obj X) n (((smallPair F).chainComplexπ 𝕜).f n ≫ z)

theorem smallValues_injective : Function.Injective (smallValues (k := k) F n) := by
  intro x y h
  have := epi_chainComplexπ (T := 𝕜) F
  have h₁ := (cochainValuesEquiv k 𝕜 _ n).injective h
  exact (cancel_epi (((smallPair F).chainComplexπ 𝕜).f n)).1 h₁

theorem smallValues_sub (x y : (((smallPair F).chainComplex 𝕜).linearYonedaObj k 𝕜).X n) :
    smallValues F n (x - y) = smallValues F n x - smallValues F n y := by
  unfold smallValues
  refine (congrArg _ (Preadditive.comp_sub _ x y)).trans ?_
  exact map_sub _ _ _

theorem smallValues_d (x : (((smallPair F).chainComplex 𝕜).linearYonedaObj k 𝕜).X n) :
    smallValues F (n + 1) ((((smallPair F).chainComplex 𝕜).linearYonedaObj k 𝕜).d n (n + 1) x) =
      coboundary (smallValues F n x) := by
  have h : ((smallPair F).chainComplexπ 𝕜).f (n + 1) ≫
      (((smallPair F).chainComplex 𝕜).linearYonedaObj k 𝕜).d n (n + 1) x =
        ((TopCat.toSSet.obj X).chainComplex 𝕜).d (n + 1) n ≫
          ((smallPair F).chainComplexπ 𝕜).f n ≫ x := by
    refine (congrArg _ (TauCeti.ChainComplex.linearYonedaObj_d_apply _ _ _)).trans ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x)
      (((smallPair F).chainComplexπ 𝕜).comm (n + 1) n))).trans (Category.assoc _ _ _)
  exact (congrArg _ h).trans (values_d _)

/-- A cochain that vanishes on the simplices of the members of the family is a cochain of the
relative chains. -/
theorem exists_smallValues {ψ : Sing X n → k} (h : ∀ i, VanishesOn (F i) ψ) :
    ∃ x, smallValues F n x = ψ := by
  obtain ⟨φ, rfl⟩ := (cochainValuesEquiv k 𝕜 (TopCat.toSSet.obj X) n).surjective ψ
  have h₀ : (SSet.chainComplexMap (X.smallSingularSubcomplex F).ι 𝕜).f n ≫ φ = 0 := by
    refine (cochainValuesEquiv k 𝕜 _ n).injective (funext fun σ ↦ ?_)
    rw [map_zero]
    refine (cochainValuesEquiv_chainComplexMap k 𝕜 _ _ n φ σ).trans ?_
    obtain ⟨i, hi⟩ := (TopCat.mem_smallSingularSubcomplex_iff X F σ.1).1 σ.2
    exact (vanishesOn_iff (X := X) (A := F i) _).1 (h i) σ.1 fun t ↦ hi (mem_range_self t)
  let S := SSetPair.chainComplexXSplitting 𝕜 (smallPair F) n
  exact ⟨S.s ≫ φ, congrArg (cochainValuesEquiv k 𝕜 (TopCat.toSSet.obj X) n)
    (comp_section_comp S.id h₀)⟩

/-- The restriction of a relative cocycle to the relative chains of a family. -/
theorem smallValues_toSmall {Z : Set X} (hZ : ∀ i, F i ⊆ Z)
    (z : ((TopPair.ofSubset Z).singularCochainComplex 𝕜 k 𝕜).X n) :
    smallValues F n ((SSetPair.chainComplexMap (smallPairTo F hZ) 𝕜).f n ≫ z) =
      relValues Z n z := by
  refine congrArg (cochainValuesEquiv k 𝕜 (TopCat.toSSet.obj X) n) ?_
  have h := congrArg (fun f ↦ HomologicalComplex.Hom.f f n)
    (SSetPair.chainComplexπ_naturality 𝕜 (smallPairTo F hZ))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z) h.symm).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  have h₁ : (SSet.chainComplexMap (𝟙 (TopCat.toSSet.obj X)) 𝕜).f n = 𝟙 _ :=
    congrArg (fun f ↦ HomologicalComplex.Hom.f f n)
      ((SSet.chainComplexFunctor _ |>.obj 𝕜).map_id (TopCat.toSSet.obj X))
  exact (congrArg (· ≫ (((TopPair.ofSubset Z).singularChainComplexπ 𝕜).f n ≫ z)) h₁).trans
    (Category.id_comp _)

/-- The values of a product of cochains of `(X, A)` and `(X, B)`. -/
theorem smallValues_cup {A B : Set X} {p q : ℕ} (h : p + q = n)
    (ζ : ((TopPair.ofSubset A).singularCochainComplex 𝕜 k 𝕜).X p)
    (η : ((TopPair.ofSubset B).singularCochainComplex 𝕜 k 𝕜).X q) :
    smallValues ![A, B] n (TauCeti.ChainComplex.cupCochain k
        (familyDiagonal ![A, B] (vanishOn_pair A B) (λ_ (𝟙_ (ModuleCat.{0} k))).inv)
        (ρ_ (𝟙_ (ModuleCat.{0} k))).hom p q n h ζ η) =
      prod (AddMonoidHom.mul (R := k)) h (relValues A p ζ) (relValues B q η) := by
  have h₁ := TauCeti.ChainComplex.cupCochain_naturality (k := k)
    (familyDiagonal ![A, B] (vanishOn_pair A B) (λ_ (𝟙_ (ModuleCat.{0} k))).inv)
    (ρ_ (𝟙_ (ModuleCat.{0} k))).hom (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} k))).inv)
    ((smallPair ![A, B]).chainComplexπ 𝕜) ((TopPair.ofSubset A).singularChainComplexπ 𝕜)
    ((TopPair.ofSubset B).singularChainComplexπ 𝕜)
    (familyDiagonal_comp ![A, B] (vanishOn_pair A B) _) p q n h ζ η
  refine (congrArg (cochainValuesEquiv k 𝕜 (TopCat.toSSet.obj X) n) h₁.symm).trans
    (funext fun σ ↦ ?_)
  exact (values_cupCochain _ h _ _ σ).trans (mul_comm _ _)

/-- Cocycles that differ by a coboundary have the same class. -/
theorem homologyπ_eq_of_d {R : Type} [Ring R] (L : CochainComplex (ModuleCat.{0} R) ℕ)
    (u v : L.cycles (n + 1)) (t : L.X n)
    (h : L.d n (n + 1) t = L.iCycles (n + 1) u - L.iCycles (n + 1) v) :
    L.homologyπ (n + 1) u = L.homologyπ (n + 1) v := by
  refine sub_eq_zero.1 ((map_sub (L.homologyπ (n + 1)).hom _ _).symm.trans ?_)
  refine (L.moduleCat_homologyπ_eq_zero_iff (m := n) (by simp) _).2 ⟨t, ?_⟩
  refine L.moduleCat_iCycles_injective _ ?_
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply, map_sub, h]

section Classes

variable {A B Z : Set X} {p q : ℕ}

theorem toSmall_represents (hZ : ∀ i, F i ⊆ Z) {χ : Sing X n → k}
    {c : (TopPair.ofSubset Z).singularCohomology 𝕜 k 𝕜 n}
    (hχ : RelRepresents (k := k) (M := 𝕜) χ c) :
    ∃ u : (((smallPair F).chainComplex 𝕜).linearYonedaObj k 𝕜).cycles n,
      (((smallPair F).chainComplex 𝕜).linearYonedaObj k 𝕜).homologyπ n u =
        toSmallCohomology k 𝕜 𝕜 F hZ n c ∧
      smallValues F n ((((smallPair F).chainComplex 𝕜).linearYonedaObj k 𝕜).iCycles n u) = χ := by
  obtain ⟨z, rfl, rfl⟩ := hχ
  refine ⟨_, (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply
    (SSetPair.chainComplexMap (smallPairTo F hZ) 𝕜) n z).symm, ?_⟩
  refine (congrArg (smallValues F n)
    (TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply _ _ _)).trans ?_
  exact smallValues_toSmall hZ _

theorem excisiveCup_represents (hE : IsExcisiveFamily 𝕜 ![A, B] Z) (h : p + q = n)
    {φ : Sing X p → k} {ψ : Sing X q → k} {a : (TopPair.ofSubset A).singularCohomology 𝕜 k 𝕜 p}
    {b : (TopPair.ofSubset B).singularCohomology 𝕜 k 𝕜 q}
    (hφ : RelRepresents (k := k) (M := 𝕜) φ a) (hψ : RelRepresents (k := k) (M := 𝕜) ψ b) :
    ∃ u : (((smallPair ![A, B]).chainComplex 𝕜).linearYonedaObj k 𝕜).cycles n,
      (((smallPair ![A, B]).chainComplex 𝕜).linearYonedaObj k 𝕜).homologyπ n u =
        toSmallCohomology k 𝕜 𝕜 ![A, B] hE.1 n
          (excisiveCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv (ρ_ (𝟙_ (ModuleCat.{0} k))).hom hE
            p q n h a b) ∧
      smallValues ![A, B] n ((((smallPair ![A, B]).chainComplex 𝕜).linearYonedaObj k 𝕜).iCycles
        n u) = prod (AddMonoidHom.mul (R := k)) h φ ψ := by
  obtain ⟨x, rfl, rfl⟩ := hφ
  obtain ⟨y, rfl, rfl⟩ := hψ
  have h₁ := toSmallCohomology_excisiveCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv
    (ρ_ (𝟙_ (ModuleCat.{0} k))).hom hE p q n h
    (((TopPair.ofSubset A).singularCochainComplex 𝕜 k 𝕜).homologyπ p x)
    (((TopPair.ofSubset B).singularCochainComplex 𝕜 k 𝕜).homologyπ q y)
  refine ⟨_, (h₁.trans (TauCeti.ChainComplex.cup_homologyπ _ _ p q n h x y)).symm, ?_⟩
  refine (congrArg (smallValues ![A, B] n)
    (TauCeti.ChainComplex.iCycles_cupCycles _ _ p q n h x y)).trans ?_
  exact smallValues_cup h _ _

theorem excisiveCup_eq_of_coboundary (hE : IsExcisiveFamily 𝕜 ![A, B] Z) (h : p + q = n + 1)
    {φ : Sing X p → k} {ψ : Sing X q → k} {χ : Sing X (n + 1) → k}
    {a : (TopPair.ofSubset A).singularCohomology 𝕜 k 𝕜 p}
    {b : (TopPair.ofSubset B).singularCohomology 𝕜 k 𝕜 q}
    {c : (TopPair.ofSubset Z).singularCohomology 𝕜 k 𝕜 (n + 1)}
    (hφ : RelRepresents (k := k) (M := 𝕜) φ a) (hψ : RelRepresents (k := k) (M := 𝕜) ψ b)
    (hχ : RelRepresents (k := k) (M := 𝕜) χ c) {θ : Sing X n → k}
    (hθA : VanishesOn A θ) (hθB : VanishesOn B θ)
    (hθ : coboundary θ = prod (AddMonoidHom.mul (R := k)) h φ ψ - χ) :
    excisiveCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv (ρ_ (𝟙_ (ModuleCat.{0} k))).hom hE
      p q (n + 1) h a b = c := by
  obtain ⟨u, hu, hu'⟩ := excisiveCup_represents hE h hφ hψ
  obtain ⟨v, hv, hv'⟩ := toSmall_represents hE.1 hχ
  obtain ⟨t, ht⟩ := exists_smallValues (F := ![A, B]) (Fin.forall_fin_two.2 ⟨hθA, hθB⟩)
  refine injective_toSmallCohomology k 𝕜 hE (n + 1) (hu.symm.trans (Eq.trans ?_ hv))
  refine homologyπ_eq_of_d _ u v t (smallValues_injective ?_)
  rw [smallValues_d, smallValues_sub, hu', hv', ht, hθ]

end Classes

/-- **The product with values in the cohomology of a union, by cochains.** Let `a` and `b` be
represented by the cocycles `φ` of `(X, A)` and `ψ` of `(X, B)`, and `c ∈ Hⁿ⁺¹(X, A ∪ B)` by `χ`.
If `φ ⌣ ψ - χ` is the coboundary of a cochain that vanishes on the simplices of `A` and on the
simplices of `B`, then `a ⌣ b = c`. -/
theorem unionCup_eq_of_coboundary {X : Type} [TopologicalSpace X] {A B : Set X} {p q : ℕ}
    (hA : IsOpen A) (hB : IsOpen B) (h : p + q = n + 1) {a : PairH k X A p} {b : PairH k X B q}
    {c : PairH k X (A ∪ B) (n + 1)} {φ : Sing (TopCat.of X) p → k} {ψ : Sing (TopCat.of X) q → k}
    {χ : Sing (TopCat.of X) (n + 1) → k}
    (hφ : RelRepresents (k := k) (M := ModuleCat.of k k) φ a)
    (hψ : RelRepresents (k := k) (M := ModuleCat.of k k) ψ b)
    (hχ : RelRepresents (k := k) (M := ModuleCat.of k k) χ c) {θ : Sing (TopCat.of X) n → k}
    (hθA : VanishesOn (X := TopCat.of X) A θ) (hθB : VanishesOn (X := TopCat.of X) B θ)
    (hθ : coboundary θ = prod (AddMonoidHom.mul (R := k)) h φ ψ - χ) :
    unionCup hA hB h a b = c :=
  excisiveCup_eq_of_coboundary (isExcisiveFamily_union (k := k) hA hB) h hφ hψ hχ hθA hθB hθ

end TopComb.InvolutionSignature
