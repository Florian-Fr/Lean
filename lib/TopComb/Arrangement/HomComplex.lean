module

public import TopComb.AcyclicCat.HallTheorem
public import TopComb.Arrangement.FreeComplexes
public import TopComb.SpectralSequence.CellHomology
public import TopComb.SpectralSequence.CellRanks
public import TopComb.SpectralSequence.ReducedCells

/-!
# Augmented chains with coefficients, and homomorphisms into a module

Let `R` be a ring, `N` an `R`-module and `X` a simplicial set.

* `TopComb.augCellChains`: the augmented normalized chain complex of `X` with coefficients in `N`.
  The `n`-chains have degree `n + 1`, and the summand `N` of the empty simplex has degree `0`.
* `TopComb.augCellHomology`: the reduced homology `H̃_d(X; N)` for `d ∈ ℤ`. For `X = ∅` it is `N`
  in degree `-1` and zero in the other degrees.
* `TopComb.homComplex`: the complex `Hom(K, N)` for a complex `K` of abelian groups. It is a complex
  of `R`-modules. Homotopy equivalent chain complexes have isomorphic cohomology with coefficients
  in `N` (`TopComb.nonempty_homComplex_homology_equiv`).
* `TopComb.homAugCellChainsIso`: the augmented cochains of `X` with values in `N` are the
  homomorphisms from the augmented chains with integral coefficients to `N`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module Opposite Simplicial SSet

namespace TopComb

/-! ### Augmented chains -/

section Chains

variable (R : Type) [Ring R] (N : Type) [AddCommGroup N] [Module R N] (X : SSet.{0})

/-- The chain `y σ` for a simplex `σ` of dimension `n` and a coefficient `y`, in the normalized
chains. It is zero if `σ` is degenerate. -/
def cellChain {n : ℕ} (σ : X _⦋n⦌) :
    N →ₗ[R] (X.normalizedChainComplex (ModuleCat.of R N)).X n :=
  (X.ιNormalizedChainComplex (R := ModuleCat.of R N) σ).hom

variable {R N X} in
/-- The normalized chain given by a degenerate simplex is zero. -/
theorem cellChain_eq_zero {n : ℕ} {σ : X _⦋n⦌} (hσ : σ ∈ X.degenerate n) (y : N) :
    cellChain R N X σ y = 0 :=
  congrArg (fun u : ModuleCat.of R N ⟶ _ => u y) (X.ιNormalizedChainComplex_eq_zero σ hσ)

variable {R N X} in
/-- Homomorphisms from the normalized chains are determined by the values on the chains `y σ`. -/
theorem cellChains_hom_ext {n : ℕ} {B : Type} [AddCommGroup B] [Module R B]
    {f g : (X.normalizedChainComplex (ModuleCat.of R N)).X n →ₗ[R] B}
    (h : ∀ σ ∈ X.nonDegenerate n, ∀ y : N, f (cellChain R N X σ y) = g (cellChain R N X σ y)) :
    f = g := by
  have h' : ModuleCat.ofHom f = ModuleCat.ofHom g :=
    X.normalizedChainComplex_hom_ext fun σ hσ => ModuleCat.hom_ext (LinearMap.ext (h σ hσ))
  exact congrArg ModuleCat.Hom.hom h'

/-- The homomorphism from the normalized `n`-chains to a module given on the chains `y σ` for the
nondegenerate simplices `σ`. -/
def cellChainsLift (n : ℕ) {B : Type} [AddCommGroup B] [Module R B]
    (f : X.nonDegenerate n → N →ₗ[R] B) :
    (X.normalizedChainComplex (ModuleCat.of R N)).X n →ₗ[R] B :=
  ((X.isColimitCofanNormalizedChainComplex (ModuleCat.of R N) n).desc
    (Cofan.mk (ModuleCat.of R B) fun σ => ModuleCat.ofHom (f σ))).hom

/-- The value on the generators of the linear map with given values on the nondegenerate simplices.
-/
theorem cellChainsLift_cellChain (n : ℕ) {B : Type} [AddCommGroup B] [Module R B]
    (f : X.nonDegenerate n → N →ₗ[R] B) (σ : X.nonDegenerate n) (y : N) :
    cellChainsLift R N X n f (cellChain R N X σ.1 y) = f σ y :=
  congrArg (fun u : ModuleCat.of R N ⟶ ModuleCat.of R B => u y)
    ((X.isColimitCofanNormalizedChainComplex (ModuleCat.of R N) n).fac
      (Cofan.mk (ModuleCat.of R B) fun σ => ModuleCat.ofHom (f σ)) ⟨σ⟩)

variable {R N X} in
/-- The boundary of the chain `y σ`. -/
theorem cellChain_d {n : ℕ} (σ : X _⦋n + 1⦌) (y : N) :
    (X.normalizedChainComplex (ModuleCat.of R N)).d (n + 1) n (cellChain R N X σ y) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • cellChain R N X (X.δ i σ) y := by
  refine (congrArg (fun u : ModuleCat.of R N ⟶ _ => u y)
    (X.ιNormalizedChainComplex_d (R := ModuleCat.of R N) σ)).trans ?_
  change (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    X.ιNormalizedChainComplex (R := ModuleCat.of R N) (X.δ i σ)).hom y = _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  rfl

/-- The augmentation: the sum of the coefficients of a `0`-chain. -/
def cellChainAugmentation : (X.normalizedChainComplex (ModuleCat.of R N)).X 0 →ₗ[R] N :=
  cellChainsLift R N X 0 fun _ => LinearMap.id

variable {R N X} in
/-- The augmentation of the chain given by a vertex and a coefficient is the coefficient. -/
theorem cellChainAugmentation_cellChain (σ : X _⦋0⦌) (y : N) :
    cellChainAugmentation R N X (cellChain R N X σ y) = y :=
  cellChainsLift_cellChain R N X 0 _ ⟨σ, by simp⟩ y

/-- The augmentation vanishes on the boundaries. -/
theorem d_comp_cellChainAugmentation :
    (X.normalizedChainComplex (ModuleCat.of R N)).d 1 0 ≫
      ModuleCat.ofHom (cellChainAugmentation R N X) = 0 := by
  refine ModuleCat.hom_ext (cellChains_hom_ext fun σ _ y => ?_)
  refine (congrArg (cellChainAugmentation R N X) (cellChain_d σ y)).trans ?_
  rw [map_sum, Fin.sum_univ_two, map_zsmul, map_zsmul, cellChainAugmentation_cellChain,
    cellChainAugmentation_cellChain]
  exact (by simp : (-1 : ℤ) ^ 0 • y + (-1 : ℤ) ^ 1 • y = 0)

/-- **The augmented cellular chains**: the normalized `n`-chains with coefficients in `N` are in
degree `n + 1`, and the summand `N` of the empty simplex is in degree `0`. -/
def augCellChains : ChainComplex (ModuleCat.{0} R) ℕ :=
  (X.normalizedChainComplex (ModuleCat.of R N)).augment (X := ModuleCat.of R N)
    (ModuleCat.ofHom (cellChainAugmentation R N X)) (d_comp_cellChainAugmentation R N X)

/-- **The reduced homology** `H̃_d(X; N)`, `d ∈ ℤ`, of a simplicial set: the homology of the
augmented chain complex at the `d`-chains. -/
abbrev augCellHomology (d : ℤ) : ModuleCat.{0} R :=
  ((augCellChains R N X).extend ComplexShape.embeddingDownNat).homology (-(d + 1))

variable {X} in
/-- The components of the map of augmented chains induced by a map of simplicial sets. -/
def augCellChainsMapF {Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ) :
    (augCellChains R N X).X n ⟶ (augCellChains R N Y).X n :=
  match n with
  | 0 => 𝟙 _
  | n + 1 => (normalizedChainComplexMap f (ModuleCat.of R N)).f n

variable {R N X} in
/-- The map induced by `f` sends `y σ` to `y f(σ)`. -/
theorem normalizedChainComplexMap_cellChain {Y : SSet.{0}} (f : X ⟶ Y) {n : ℕ} (σ : X _⦋n⦌)
    (y : N) : (normalizedChainComplexMap f (ModuleCat.of R N)).f n (cellChain R N X σ y) =
      cellChain R N Y (n := n) (f.app (op ⦋n⦌) σ) y :=
  congrArg (fun u : ModuleCat.of R N ⟶ _ => u y)
    (ι_normalizedChainComplexMap_f f (ModuleCat.of R N) σ)

variable {X} in
/-- The map of the augmented chains induced by a map of simplicial sets. -/
def augCellChainsMap {Y : SSet.{0}} (f : X ⟶ Y) : augCellChains R N X ⟶ augCellChains R N Y where
  f := augCellChainsMapF R N f
  comm' := by
    rintro _ n rfl
    cases n with
    | zero =>
      refine ModuleCat.hom_ext (cellChains_hom_ext fun σ _ y => ?_)
      refine (congrArg (cellChainAugmentation R N Y)
        (normalizedChainComplexMap_cellChain f σ y)).trans ?_
      exact (cellChainAugmentation_cellChain _ y).trans
        (cellChainAugmentation_cellChain σ y).symm
    | succ n => exact (normalizedChainComplexMap f (ModuleCat.of R N)).comm (n + 1) n

/-- The identity induces the identity of the augmented chain complex. -/
theorem augCellChainsMap_id : augCellChainsMap R N (𝟙 X) = 𝟙 _ := by
  ext n : 1
  cases n with
  | zero => rfl
  | succ n =>
    refine ModuleCat.hom_ext (cellChains_hom_ext fun σ _ y => ?_)
    exact normalizedChainComplexMap_cellChain (𝟙 X) σ y

variable {X} in
/-- The maps of the augmented chain complexes are compatible with compositions. -/
theorem augCellChainsMap_comp {Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    augCellChainsMap R N (f ≫ g) = augCellChainsMap R N f ≫ augCellChainsMap R N g := by
  ext n : 1
  cases n with
  | zero => rfl
  | succ n =>
    refine ModuleCat.hom_ext (cellChains_hom_ext fun σ _ y => ?_)
    refine (normalizedChainComplexMap_cellChain (f ≫ g) σ y).trans ?_
    exact ((congrArg ((normalizedChainComplexMap g (ModuleCat.of R N)).f n)
      (normalizedChainComplexMap_cellChain f σ y)).trans
        (normalizedChainComplexMap_cellChain g _ y)).symm

variable {X} in
/-- Isomorphic simplicial sets have isomorphic augmented chains. -/
def augCellChainsIso {Y : SSet.{0}} (e : X ≅ Y) : augCellChains R N X ≅ augCellChains R N Y where
  hom := augCellChainsMap R N e.hom
  inv := augCellChainsMap R N e.inv
  hom_inv_id := by rw [← augCellChainsMap_comp, e.hom_inv_id, augCellChainsMap_id]
  inv_hom_id := by rw [← augCellChainsMap_comp, e.inv_hom_id, augCellChainsMap_id]

variable {X} in
/-- Isomorphic simplicial sets have isomorphic reduced homology. -/
def augCellHomologyEquivOfIso {Y : SSet.{0}} (e : X ≅ Y) (d : ℤ) :
    augCellHomology R N X d ≃ₗ[R] augCellHomology R N Y d :=
  ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{0} R) ⋙
    homologyFunctor _ _ (-(d + 1))).mapIso (augCellChainsIso R N e)).toLinearEquiv

/-- The reduced homology in equal degrees. -/
def augCellHomologyCongr {d d' : ℤ} (h : d = d') :
    augCellHomology R N X d ≃ₗ[R] augCellHomology R N X d' := by
  subst h
  exact LinearEquiv.refl R _

/-- The reduced homology of an order complex depends only on the isomorphism class of the partially
ordered set. -/
def augCellHomologyNerveEquiv {P Q : Type} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) (d : ℤ) :
    augCellHomology R N (nerve P) d ≃ₗ[R] augCellHomology R N (nerve Q) d :=
  augCellHomologyEquivOfIso R N (AcyclicCat.nerveIsoOfEquivalence e.equivalence) d

end Chains

/-! ### Homomorphisms into a module -/

section Hom

variable (R : Type) [Ring R] (N : Type) [AddCommGroup N] [Module R N]

/-- The restriction of homomorphisms along a homomorphism of abelian groups. -/
def precompHom {A B : ModuleCat.{0} ℤ} (f : A ⟶ B) : (B →+ N) →ₗ[R] (A →+ N) where
  toFun φ := φ.comp f.hom.toAddMonoidHom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The functor `A ↦ Hom(A, N)` from abelian groups to the opposite category of `R`-modules. -/
def homFunctor : ModuleCat.{0} ℤ ⥤ (ModuleCat.{0} R)ᵒᵖ where
  obj A := op (ModuleCat.of R (A →+ N))
  map f := (ModuleCat.ofHom (precompHom R N f)).op
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (homFunctor R N).Additive where
  map_add {_ _ f g} := Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun φ =>
    AddMonoidHom.ext fun x => φ.map_add (f x) (g x)))

/-- **The cochain complex `Hom(K, N)`** of a chain complex `K` of abelian groups. -/
def homComplex (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) : CochainComplex (ModuleCat.{0} R) ℕ :=
  (((homFunctor R N).mapHomologicalComplex _).obj K).unop

/-- The differential of `Hom(K, N)` is the composition with the differential of `K`. -/
theorem homComplex_d_apply (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (i j : ℕ) (φ : K.X i →+ N)
    (x : K.X j) :
    (show K.X j →+ N from (homComplex R N K).d i j φ) x = φ (K.d j i x) := rfl

/-- The map `Hom(L, N) → Hom(K, N)` of a map of chain complexes `K → L`. -/
def homComplexMap {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : K ⟶ L) :
    homComplex R N L ⟶ homComplex R N K :=
  (unopFunctor _ _).map (((homFunctor R N).mapHomologicalComplex _).map f).op

/-- Homotopic maps of chain complexes induce homotopic maps of the complexes of homomorphisms. -/
def homComplexMapHomotopy {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} {f g : K ⟶ L}
    (h : Homotopy f g) : Homotopy (homComplexMap R N f) (homComplexMap R N g) :=
  ((homFunctor R N).mapHomotopy h).unop

/-- The identity induces the identity of `Hom(K, N)`. -/
theorem homComplexMap_id (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) :
    homComplexMap R N (𝟙 K) = 𝟙 _ := rfl

/-- The induced maps of the complexes `Hom(K, N)` are compatible with compositions. -/
theorem homComplexMap_comp {K L P : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : K ⟶ L) (g : L ⟶ P) :
    homComplexMap R N (f ≫ g) = homComplexMap R N g ≫ homComplexMap R N f := rfl

/-- **Homotopy equivalent chain complexes** have isomorphic cohomology with coefficients in `N`. -/
theorem nonempty_homComplex_homology_equiv {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (e : HomotopyEquiv K L) (n : ℕ) :
    Nonempty ((homComplex R N K).homology n ≃ₗ[R] (homComplex R N L).homology n) := by
  have h₁ := homComplexMapHomotopy R N e.homotopyHomInvId
  have h₂ := homComplexMapHomotopy R N e.homotopyInvHomId
  rw [homComplexMap_comp, homComplexMap_id] at h₁ h₂
  let e' : HomotopyEquiv (homComplex R N K) (homComplex R N L) :=
    ⟨homComplexMap R N e.inv, homComplexMap R N e.hom, h₁, h₂⟩
  exact ⟨(e'.toHomologyIso n).toLinearEquiv⟩

end Hom

/-! ### Cochains are homomorphisms from chains -/

section Values

variable (R : Type) [Ring R] (N : Type) [AddCommGroup N] [Module R N] (X : SSet.{0})

/-- An additive homomorphism is a homomorphism of `ℤ`-modules, for all `ℤ`-module structures. -/
def linearOfAdd {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℤ A] [Module ℤ B]
    (φ : A →+ B) : A →ₗ[ℤ] B where
  toFun := φ
  map_add' := φ.map_add
  map_smul' c x := by simpa using map_intCast_smul φ ℤ ℤ c x

/-- An isomorphism of abelian groups is an isomorphism of `ℤ`-modules, for all `ℤ`-module
structures. -/
def linearEquivOfAdd {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℤ A] [Module ℤ B]
    (e : A ≃+ B) : A ≃ₗ[ℤ] B :=
  { e with map_smul' := (linearOfAdd e.toAddMonoidHom).map_smul' }

variable {N X} in
/-- Additive homomorphisms from the normalized integral chains are determined by the values on the
simplices. -/
theorem cellChains_addHom_ext {n : ℕ}
    {φ ψ : (X.normalizedChainComplex (ModuleCat.of ℤ ℤ)).X n →+ N}
    (h : ∀ σ, φ (cellChain ℤ ℤ X σ (1 : ℤ)) = ψ (cellChain ℤ ℤ X σ (1 : ℤ))) : φ = ψ := by
  have h' : linearOfAdd φ = linearOfAdd ψ := by
    refine cellChains_hom_ext fun σ _ y => ?_
    have h₁ : cellChain ℤ ℤ X σ y = y • cellChain ℤ ℤ X σ (1 : ℤ) :=
      (congrArg (cellChain ℤ ℤ X σ) (mul_one y).symm).trans (map_zsmul (cellChain ℤ ℤ X σ) y 1)
    rw [h₁]
    exact ((map_zsmul φ y _).trans (congrArg (y • ·) (h σ))).trans (map_zsmul ψ y _).symm
  exact AddMonoidHom.ext fun x => LinearMap.congr_fun h' x

/-- The cochain of a homomorphism from the augmented integral chains to `N`: its values on the
simplices. -/
def chainValues (n : ℕ) :
    ((augCellChains ℤ ℤ X).X n →+ N) →ₗ[R] (augCellCochains R N X).X n :=
  match n with
  | 0 =>
    { toFun := fun φ _ => φ (1 : ℤ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | n + 1 =>
    { toFun := fun φ => (⟨fun σ => φ (cellChain ℤ ℤ X σ (1 : ℤ)),
          fun _ hσ => (congrArg φ (cellChain_eq_zero hσ 1)).trans φ.map_zero,
          fun σ hσ => absurd hσ (Set.notMem_empty σ)⟩ : cellFunctions R N X ⊥ n)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- A homomorphism from the integral augmented chains to `N` is given by its values on the
nondegenerate simplices. -/
theorem bijective_chainValues (n : ℕ) : Function.Bijective (chainValues R N X n) := by
  cases n with
  | zero =>
    constructor
    · intro φ ψ h
      exact AddMonoidHom.ext_int (congrFun h PUnit.unit)
    · intro m
      refine ⟨(zmultiplesHom N) (m PUnit.unit), funext fun _ => ?_⟩
      exact one_zsmul (m PUnit.unit)
  | succ n =>
    constructor
    · intro φ ψ h
      exact cellChains_addHom_ext fun σ => congrFun (congrArg Subtype.val h) σ
    · intro ψ
      let ψ' : cellFunctions R N X ⊥ n := ψ
      let φ := cellChainsLift ℤ ℤ X n fun σ => LinearMap.toSpanSingleton ℤ N (ψ'.1 σ.1)
      refine ⟨φ.toAddMonoidHom, Subtype.ext (funext fun σ => ?_)⟩
      by_cases hσ : σ ∈ X.degenerate n
      · exact ((congrArg φ (cellChain_eq_zero hσ 1)).trans φ.map_zero).trans (ψ'.2.1 σ hσ).symm
      · exact (cellChainsLift_cellChain ℤ ℤ X n _ ⟨σ, hσ⟩ 1).trans (one_smul ℤ (ψ'.1 σ))

/-- The passage to the values on the simplices is compatible with the differentials. -/
theorem chainValues_d (n : ℕ) (φ : (augCellChains ℤ ℤ X).X n →+ N) :
    (augCellCochains R N X).d n (n + 1) (chainValues R N X n φ) =
      chainValues R N X (n + 1)
        (φ.comp ((augCellChains ℤ ℤ X).d (n + 1) n).hom.toAddMonoidHom) := by
  cases n with
  | zero =>
    refine Subtype.ext (funext fun σ => ?_)
    exact congrArg φ (cellChainAugmentation_cellChain (R := ℤ) (N := ℤ) σ 1).symm
  | succ n =>
    refine Subtype.ext (funext fun σ => ?_)
    refine (cellCochains_d_apply R n (chainValues R N X (n + 1) φ) σ).trans ?_
    refine Eq.trans ?_ (congrArg φ (cellChain_d (R := ℤ) (N := ℤ) σ 1)).symm
    refine Eq.trans ?_ (map_sum φ _ _).symm
    exact Finset.sum_congr rfl fun i _ => (map_zsmul φ ((-1 : ℤ) ^ (i : ℕ))
      (cellChain ℤ ℤ X (X.δ i σ) (1 : ℤ))).symm

/-- **Cochains with values in `N` are homomorphisms from the integral chains to `N`**, for the
augmented complexes. -/
def homAugCellChainsIso : homComplex R N (augCellChains ℤ ℤ X) ≅ augCellCochains R N X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (LinearEquiv.ofBijective _ (bijective_chainValues R N X n)).toModuleIso)
    fun n m h => by
      obtain rfl : n + 1 = m := h
      exact ModuleCat.hom_ext (LinearMap.ext fun φ => chainValues_d R N X n φ)

end Values

end TopComb
