module

public import TopComb.ProjectiveCohomologyBorel.ClassifyingDegrees
public import TopComb.ProjectiveCohomologyBorel.CoefficientTensor
public import TopComb.SerreSecondPageNatural.BorelLocalProducts

/-!
# Naturality of the tensor product form of the second page

Let `G` be a topological group that acts trivially on `H^q(X, A; k)`, and let this module be
finitely generated and free. Two homomorphisms of the second page of the Leray–Serre spectral
sequence of `(X_G, A_G) → BG` are isomorphisms:

* `TopComb.JoinBorel.baseTensorMap`: `Hᵖ(BG; k) ⊗ E₂^{0,q}(X, A) → E₂^{p,q}(X, A)`, `a ⊗ u ↦ a u`,
  by the operation of `H*(BG; k)`;
* `TopComb.JoinBorel.rowTensorMap`: `E₂^{p,0}(X) ⊗ E₂^{0,q}(X, A) → E₂^{p,q}(X, A)`, `u ⊗ v ↦ u v`,
  by the product of the spectral sequences, for a path connected space `X`.

Both are defined without any choice and are natural in `(X, A)`
(`TopComb.JoinBorel.baseTensorMap_naturality`, `TopComb.JoinBorel.rowTensorMap_naturality`).

References: T. tom Dieck, *Transformation Groups*, III.1, p. 182.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  TensorProduct Module

namespace TopComb

variable {k : Type} [CommRing k]

local notation "kk" => ModuleCat.of k k

/-- Let `ε : M → k` be a homomorphism and let `μ : M ⊗ N → N` be the pairing `m ⊗ n ↦ ε(m) n`. The
cup product for `μ` is the cup product of `H*(Y; k)` and `H*(Y; N)` after `ε` on the
coefficients. -/
theorem singularCup_of_unital {Y : TopCat.{0}} {M N : ModuleCat.{0} k} (ε : M ⟶ kk) (μ : M ⊗ N ⟶ N)
    (hμ : ∀ (m : M) (n : N), μ (m ⊗ₜ[k] n) = (show k from ε m) • n) {p q n : ℕ} (h : p + q = n)
    (a : Y.singularCohomology kk k M p) (b : Y.singularCohomology kk k N q) :
    Y.singularCup k (λ_ kk).inv μ p q n h a b =
      Y.singularCup k (λ_ kk).inv (λ_ N).hom p q n h
        ((coefficientFunctor k (TopCat.toSSet.obj Y) p).map ε a) b := by
  obtain ⟨a, rfl⟩ := surjective_normalizedClass a
  obtain ⟨b, rfl⟩ := surjective_normalizedClass b
  refine (singularCup_normalizedClass μ h a b).trans (Eq.trans ?_
    ((congrArg (fun z ↦ Y.singularCup k (λ_ kk).inv (λ_ N).hom p q n h z (normalizedClass _ N q b))
      (coefficientFunctor_map_normalizedClass ε a)).trans
        (singularCup_normalizedClass (λ_ N).hom h _ b)).symm)
  refine congrArg _ (Subtype.ext (funext fun σ ↦ (hμ _ _).trans ?_))
  exact (ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _).symm

namespace JoinBorel

open MilnorJoin

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (G) in
theorem pathConnectedSpace_base : PathConnectedSpace (TopCat.of (MilnorJoin.Base G)) := by
  have := (isUniversalPrincipal_iff.1 (isUniversalPrincipal_milnorJoin (G := G))).2
  exact inferInstanceAs (PathConnectedSpace (Quotient _))

variable {X Y : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] (A : SubMulAction G X)
  {B : SubMulAction G Y}

/-! ### The operation of the cohomology of the classifying space -/

variable (k) in
/-- The homomorphism `Hᵖ(BG; k) ⊗ E₂^{0,q}(X, A) → E₂^{p,q}(X, A)`, `a ⊗ u ↦ a u`. -/
def baseTensorMap (p q : ℕ) :
    (TopCat.of (MilnorJoin.Base G)).singularCohomology kk k kk p ⊗[k]
        ((serreTower A k).spectralSequence.page 2).X (((0 : ℕ) : ℤ), (q : ℤ)) →ₗ[k]
      ((serreTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) :=
  TensorProduct.lift (classifyingAction k A 2 le_rfl (add_zero p) q)

/-- **The tensor product form of the second page.** If `G` acts trivially on `H^q(X, A; k)` and
`H^q(X, A; k)` is finitely generated and free, the homomorphism
`Hᵖ(BG; k) ⊗ E₂^{0,q} → E₂^{p,q}`, `a ⊗ u ↦ a u`, is an isomorphism. -/
theorem bijective_baseTensorMap (p : ℕ) {q : ℕ}
    (h : ∀ (u : pairCohomology A k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A g) q u = u)
    [Module.Free k (pairCohomology A k q)] [Module.Finite k (pairCohomology A k q)] :
    Function.Bijective (baseTensorMap k A p q) := by
  have := pathConnectedSpace_base G
  have h₁ : (trivialPageEquiv p h).toLinearMap ∘ₗ baseTensorMap k A p q =
      TensorProduct.lift ((TopCat.of (MilnorJoin.Base G)).singularCup k (λ_ kk).inv
        (λ_ (ModuleCat.of k (pairCohomology A k q))).hom p 0 p (add_zero p)) ∘ₗ
          (TensorProduct.congr (LinearEquiv.refl k _) (trivialPageEquiv 0 h)).toLinearMap :=
    TensorProduct.ext' fun a u ↦ trivialPageEquiv_classifyingAction (add_zero p) h a u
  refine (Function.Bijective.of_comp_iff' (trivialPageEquiv p h).bijective _).1 ?_
  refine (congrArg Function.Bijective (funext fun z ↦ (LinearMap.congr_fun h₁ z).symm)).mp
    ((bijective_cup_zero (N := ModuleCat.of k (pairCohomology A k q)) p).comp
      (TensorProduct.congr (LinearEquiv.refl k _) (trivialPageEquiv 0 h)).bijective)

/-- **Naturality of the tensor product form.** For a `G`-map of pairs `f : (X, A) → (Y, B)` the
homomorphism `f^* : E₂(Y, B) → E₂(X, A)` satisfies `f^*(a u) = a f^*(u)`, for `a ∈ Hᵖ(BG; k)` and
`u ∈ E₂^{0,q}(Y, B)`. -/
theorem baseTensorMap_naturality (f : EquivariantMap G X Y) (hf : ∀ x ∈ A, f x ∈ B) (p q : ℕ)
    (z : (TopCat.of (MilnorJoin.Base G)).singularCohomology kk k kk p ⊗[k]
      ((serreTower B k).spectralSequence.page 2).X (((0 : ℕ) : ℤ), (q : ℤ))) :
    ((serreSequenceMap f hf k).hom 2 one_le_two).f ((p : ℤ), (q : ℤ)) (baseTensorMap k B p q z) =
      baseTensorMap k A p q (LinearMap.lTensor _
        (((serreSequenceMap f hf k).hom 2 one_le_two).f (((0 : ℕ) : ℤ), (q : ℤ))).hom z) :=
  LinearMap.congr_fun (f := (((serreSequenceMap f hf k).hom 2 one_le_two).f
      ((p : ℤ), (q : ℤ))).hom ∘ₗ baseTensorMap k B p q)
    (g := baseTensorMap k A p q ∘ₗ LinearMap.lTensor _
      (((serreSequenceMap f hf k).hom 2 one_le_two).f (((0 : ℕ) : ℤ), (q : ℤ))).hom)
    (TensorProduct.ext' fun a u ↦
      serreSequenceMap_classifyingAction f hf 2 le_rfl (add_zero p) a u) z

/-! ### The product with the row zero -/

variable (k) in
/-- The homomorphism `E₂^{p,0}(X) ⊗ E₂^{0,q}(X, A) → E₂^{p,q}(X, A)`, `u ⊗ v ↦ u v`, given by the
product of the spectral sequences. -/
def rowTensorMap (p q : ℕ) :
    ((serreTower (emptySub G X) k).spectralSequence.page 2).X ((p : ℤ), ((0 : ℕ) : ℤ)) ⊗[k]
        ((serreTower A k).spectralSequence.page 2).X (((0 : ℕ) : ℤ), (q : ℤ)) →ₗ[k]
      ((serreTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) :=
  TensorProduct.lift (serreProduct k (A₁ := emptySub G X) (A₂ := A) (A₃ := A)
    (EquivariantMap.id G X) (EquivariantMap.id G X) (.inr fun _ h ↦ h) 2 one_le_two (add_zero p)
      (zero_add q))

/-- **Naturality of the product with the row zero.** For a `G`-map of pairs `f : (X, A) → (Y, B)`
the homomorphisms `f^*` of the second pages satisfy `f^*(u v) = f^*(u) f^*(v)`, for
`u ∈ E₂^{p,0}(Y)` and `v ∈ E₂^{0,q}(Y, B)`. -/
theorem rowTensorMap_naturality (f : EquivariantMap G X Y) (hf : ∀ x ∈ A, f x ∈ B) (p q : ℕ)
    (z : ((serreTower (emptySub G Y) k).spectralSequence.page 2).X ((p : ℤ), ((0 : ℕ) : ℤ)) ⊗[k]
      ((serreTower B k).spectralSequence.page 2).X (((0 : ℕ) : ℤ), (q : ℤ))) :
    ((serreSequenceMap f hf k).hom 2 one_le_two).f ((p : ℤ), (q : ℤ)) (rowTensorMap k B p q z) =
      rowTensorMap k A p q (TensorProduct.map
        (((serreSequenceMap (A := emptySub G X) (B := emptySub G Y) f (fun _ h ↦ h.elim) k).hom 2
          one_le_two).f ((p : ℤ), ((0 : ℕ) : ℤ))).hom
        (((serreSequenceMap f hf k).hom 2 one_le_two).f (((0 : ℕ) : ℤ), (q : ℤ))).hom z) :=
  LinearMap.congr_fun (f := (((serreSequenceMap f hf k).hom 2 one_le_two).f
      ((p : ℤ), (q : ℤ))).hom ∘ₗ rowTensorMap k B p q)
    (g := rowTensorMap k A p q ∘ₗ TensorProduct.map
        (((serreSequenceMap (A := emptySub G X) (B := emptySub G Y) f (fun _ h ↦ h.elim) k).hom 2
          one_le_two).f ((p : ℤ), ((0 : ℕ) : ℤ))).hom
        (((serreSequenceMap f hf k).hom 2 one_le_two).f (((0 : ℕ) : ℤ), (q : ℤ))).hom)
    (TensorProduct.ext' fun u v ↦ serreSequenceMap_serreProduct _ _ _ _ f f f _ hf hf
      (fun _ ↦ rfl) (fun _ ↦ rfl) 2 one_le_two (add_zero p) (zero_add q) u v) z

section PathConnected

variable [PathConnectedSpace X]

variable (G X k) in
/-- The isomorphism `H⁰(X; k) ≅ k` for a path connected space `X`; it maps the unit class
to `1`. -/
def degreeZeroEquiv : pairCohomology (emptySub G X) k 0 ≃ₗ[k] k :=
  emptyEquiv G X k 0 ≪≫ₗ (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton k _ (cohomologyOne : CohomologyGroup k (TopCat.of X) 0))
      (bijective_smul_one k)).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] in
theorem emptyEquiv_degreeZeroEquiv_symm (r : k) :
    emptyEquiv G X k 0 ((degreeZeroEquiv k G X).symm r) = r • cohomologyOne :=
  (emptyEquiv G X k 0).apply_symm_apply _

omit [IsTopologicalGroup G] in
/-- `G` acts trivially on `H⁰(X; k)` for a path connected space `X`. -/
theorem singularCohomologyMap_smulPairMap_zero (u : pairCohomology (emptySub G X) k 0) (g : G) :
    TopPair.singularCohomologyMap (smulPairMap (emptySub G X) g) 0 u = u := by
  obtain ⟨r, rfl⟩ := (degreeZeroEquiv k G X).symm.surjective u
  refine (emptyEquiv G X k 0).injective ((emptyEquiv_smulPairMap g 0 _).trans ?_)
  rw [emptyEquiv_degreeZeroEquiv_symm, map_smul]
  exact congrArg (r • ·) (cohomologyMap_one _)

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The product with a class of `H⁰(X; k) ≅ k` is the scalar multiplication. -/
theorem pairCohomologyProduct_zero {q : ℕ} (u : pairCohomology (emptySub G X) k 0)
    (w : pairCohomology A k q) :
    pairCohomologyProduct k (A₁ := emptySub G X) (A₂ := A) (A₃ := A) (EquivariantMap.id G X)
        (EquivariantMap.id G X) (.inr fun _ h ↦ h) (zero_add q) u w =
      degreeZeroEquiv k G X u • w := by
  obtain ⟨r, rfl⟩ := (degreeZeroEquiv k G X).symm.surjective u
  rw [LinearEquiv.apply_symm_apply]
  refine (pairCohomologyProduct_eq_pullbackCup (A₁ := emptySub G X) (A₂ := A)
    (EquivariantMap.id G X) (zero_add q) _ w).trans ((pullbackCup_eq_cup _ _ _ _ w).trans ?_)
  have h : cohomologyMap (TopCat.ofHom (EquivariantMap.id G X).toContinuousMap) 0
      (emptyEquiv G X k 0 ((degreeZeroEquiv k G X).symm r)) = r • cohomologyOne := by
    rw [emptyEquiv_degreeZeroEquiv_symm, map_smul]
    exact congrArg (r • ·) (cohomologyMap_one _)
  refine (congrArg (fun z ↦ PairCohomology.cup (zero_add q) z w) h).trans ?_
  exact (LinearMap.map_smul₂ _ _ _ _).trans (congrArg (r • ·) (PairCohomology.cup_one _ w))

/-- **The tensor product form of the second page with the row zero.** Let `X` be path connected, let
`G` act trivially on `H^q(X, A; k)` and let `H^q(X, A; k)` be finitely generated and free. Then the
homomorphism `E₂^{p,0}(X) ⊗ E₂^{0,q}(X, A) → E₂^{p,q}(X, A)`, `u ⊗ v ↦ u v`, is an isomorphism. -/
theorem bijective_rowTensorMap (p : ℕ) {q : ℕ}
    (h : ∀ (u : pairCohomology A k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A g) q u = u)
    [Module.Free k (pairCohomology A k q)] [Module.Finite k (pairCohomology A k q)] :
    Function.Bijective (rowTensorMap k A p q) := by
  have := pathConnectedSpace_base G
  let F := coefficientFunctor k (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))) p
  let ε : ModuleCat.of k (pairCohomology (emptySub G X) k 0) ≅ kk :=
    (degreeZeroEquiv k G X).toModuleIso
  let E := trivialPageEquiv p
    (singularCohomologyMap_smulPairMap_zero (G := G) (X := X) (k := k)) ≪≫ₗ
      (F.mapIso ε).toLinearEquiv
  have h₁ : (trivialPageEquiv p h).toLinearMap ∘ₗ rowTensorMap k A p q =
      TensorProduct.lift ((TopCat.of (MilnorJoin.Base G)).singularCup k (λ_ kk).inv
        (λ_ (ModuleCat.of k (pairCohomology A k q))).hom p 0 p (add_zero p)) ∘ₗ
          (TensorProduct.congr E (trivialPageEquiv 0 h)).toLinearMap :=
    TensorProduct.ext' fun u v ↦ by
      refine (trivialPageEquiv_serreProduct (EquivariantMap.id G X) (EquivariantMap.id G X)
        (.inr fun _ h ↦ h) (add_zero p) (zero_add q) singularCohomologyMap_smulPairMap_zero h h u
          v).trans ?_
      rw [zero_mul, pow_zero, one_smul]
      exact singularCup_of_unital ε.hom _ (fun m n ↦ pairCohomologyProduct_zero A m n) _ _ _
  refine (Function.Bijective.of_comp_iff' (trivialPageEquiv p h).bijective _).1 ?_
  refine (congrArg Function.Bijective (funext fun z ↦ (LinearMap.congr_fun h₁ z).symm)).mp
    ((bijective_cup_zero (N := ModuleCat.of k (pairCohomology A k q)) p).comp
      (TensorProduct.congr E (trivialPageEquiv 0 h)).bijective)

end PathConnected

end JoinBorel

end TopComb
