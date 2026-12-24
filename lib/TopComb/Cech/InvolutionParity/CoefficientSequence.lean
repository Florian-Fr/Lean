module

public import TopComb.Cech.Bockstein

@[expose] public section

/-!
# The exact sequence of a short exact sequence of coefficients in Čech cohomology

A short exact sequence `0 → M₁ → M₂ → M₃ → 0` of abelian groups gives the long exact sequence
`⋯ → Ȟⁿ(X, A; M₁) → Ȟⁿ(X, A; M₂) → Ȟⁿ(X, A; M₃) → Ȟⁿ⁺¹(X, A; M₁) → ⋯`, which starts with
`0 → Ȟ⁰(X, A; M₁) → Ȟ⁰(X, A; M₂)`: `Cech.coefficientConnecting`, `Cech.exact_coefficientMap_f_g`,
`Cech.exact_coefficientMap_g_connecting`, `Cech.exact_connecting_coefficientMap_f`,
`Cech.injective_coefficientMap_f_zero`. For `0 → ℤ → ℤ → ℤ/q → 0` this is the Bockstein sequence of
`TopComb.Cech.Bockstein`.
-/

noncomputable section

open Set CategoryTheory Limits AbstractSimplicialComplex

namespace TopComb.Cech

universe u

/- The cochains over `ℤ` are built with the `ℤ`-linear structure of `ModuleCat ℤ`. -/
attribute [local instance 2000] ModuleCat.instLinear

section Functoriality

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  (k : NerveKind) (A : Set X) (n : ℕ) {M N P : ModuleCat.{u} ℤ}

/-- **Coefficient maps compose.** -/
theorem coefficientMap_comp (g : M ⟶ N) (h : N ⟶ P) :
    coefficientMap (G := G) k A (g ≫ h) n =
      coefficientMap (G := G) k A g n ≫ coefficientMap (G := G) k A h n := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  rw [toCohomology_coefficientMap, toCohomology_coefficientMap_assoc, toCohomology_coefficientMap,
    ← Category.assoc, ← HomologicalComplex.homologyMap_comp]
  congr 2
  exact ((Smith.relChainComplex 𝒰.nerve (𝒰.subnerve k A) ℤ).linearYonedaObjFunctor ℤ).map_comp g h

end Functoriality

variable {S : ShortComplex (ModuleCat.{u} ℤ)} (hS : S.ShortExact)

section Nerve

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  (L : PreAbstractSimplicialComplex ι)

include hS in
/-- A short exact sequence of coefficients gives a short exact sequence of cochain complexes, the
chains being free. -/
theorem shortExact_cochains :
    (S.map ((Smith.relChainComplex K L ℤ).linearYonedaObjFunctor ℤ)).ShortExact :=
  ChainComplex.shortExact_map_linearYonedaObjFunctor ℤ _ hS

/-- The connecting map of a short exact sequence of coefficients for a pair of simplicial
complexes. -/
def nerveConnecting (n : ℕ) :
    Smith.relCohomology K L ℤ S.X₃ n ⟶ Smith.relCohomology K L ℤ S.X₁ (n + 1) :=
  (shortExact_cochains hS K L).δ n (n + 1) rfl

variable {K L} in
/-- The connecting map is natural in chain maps. -/
theorem nerveConnecting_naturality {κ : Type u} [LinearOrder κ]
    {K' : AbstractSimplicialComplex κ} {L' : PreAbstractSimplicialComplex κ}
    (φ : Smith.relChainComplex K L ℤ ⟶ Smith.relChainComplex K' L' ℤ) (n : ℕ) :
    Smith.cohomologyMap φ S.X₃ n ≫ nerveConnecting hS K L n =
      nerveConnecting hS K' L' n ≫ Smith.cohomologyMap φ S.X₁ (n + 1) := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    (S.mapNatTrans (ChainComplex.linearYonedaObjFunctorMap ℤ φ))
    (shortExact_cochains hS K' L') (shortExact_cochains hS K L) n (n + 1) rfl
  simp only [ShortComplex.mapNatTrans_τ₁, ShortComplex.mapNatTrans_τ₃,
    ChainComplex.linearYonedaObjFunctorMap_app] at h
  exact h.symm

end Nerve

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  (k : NerveKind) (A : Set X)

/-- The connecting maps of the nerves as a natural transformation over the `G`-coverings. -/
def connectingNatTrans (n : ℕ) :
    cohomologyDiagram G X k A S.X₃ n ⟶ cohomologyDiagram G X k A S.X₁ (n + 1) where
  app 𝒰 := nerveConnecting hS 𝒰.nerve (𝒰.subnerve k A) n
  naturality _ _ _ := nerveConnecting_naturality hS _ n

/-- **The connecting map of a short exact sequence of coefficients** `0 → M₁ → M₂ → M₃ → 0` in Čech
cohomology, `Ȟⁿ(X, A; M₃) → Ȟⁿ⁺¹(X, A; M₁)`. -/
def coefficientConnecting (n : ℕ) :
    cohomology G X A S.X₃ n k ⟶ cohomology G X A S.X₁ (n + 1) k :=
  colimMap (connectingNatTrans hS k A n)

include hS in
/-- The coefficient sequence is exact at `Ȟⁿ(X, A; M₂)`. -/
theorem exact_coefficientMap_f_g (n : ℕ) :
    Function.Exact (coefficientMap (G := G) k A S.f n).hom
      (coefficientMap (G := G) k A S.g n).hom :=
  exact_colimMap (coefficientNatTrans k A S.f n) (coefficientNatTrans k A S.g n) fun 𝒰 =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((shortExact_cochains hS 𝒰.nerve (𝒰.subnerve k A)).homology_exact₂ n)

/-- The coefficient sequence is exact at `Ȟⁿ(X, A; M₃)`. -/
theorem exact_coefficientMap_g_connecting (n : ℕ) :
    Function.Exact (coefficientMap (G := G) k A S.g n).hom
      (coefficientConnecting (G := G) hS k A n).hom :=
  exact_colimMap (coefficientNatTrans k A S.g n) (connectingNatTrans hS k A n) fun 𝒰 =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((shortExact_cochains hS 𝒰.nerve (𝒰.subnerve k A)).homology_exact₃ n (n + 1) rfl)

/-- The coefficient sequence is exact at `Ȟⁿ⁺¹(X, A; M₁)`. -/
theorem exact_connecting_coefficientMap_f (n : ℕ) :
    Function.Exact (coefficientConnecting (G := G) hS k A n).hom
      (coefficientMap (G := G) k A S.f (n + 1)).hom :=
  exact_colimMap (connectingNatTrans hS k A n) (coefficientNatTrans k A S.f (n + 1)) fun 𝒰 =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((shortExact_cochains hS 𝒰.nerve (𝒰.subnerve k A)).homology_exact₁ n (n + 1) rfl)

include hS in
/-- The coefficient sequence starts with the injective map `Ȟ⁰(X, A; M₁) → Ȟ⁰(X, A; M₂)`. -/
theorem injective_coefficientMap_f_zero :
    Function.Injective (coefficientMap (G := G) k A S.f 0).hom :=
  injective_colimMap (coefficientNatTrans k A S.f 0) fun 𝒰 =>
    Smith.injective_homologyMap_f_zero (shortExact_cochains hS 𝒰.nerve (𝒰.subnerve k A))

end TopComb.Cech
