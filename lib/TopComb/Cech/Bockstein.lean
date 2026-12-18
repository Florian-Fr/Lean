module

public import TopComb.Cech.SmithTau
public import TopComb.Smith.CoefficientSequence
public import TopComb.Smith.CohomologyRank

@[expose] public section

/-!
# Coefficient sequences in Čech cohomology

Bredon, *Introduction to Compact Transformation Groups*, proof of Theorem III.5.4 (p. 131), used
for Theorem III.7.12 (p. 145) in Čech cohomology.

* `Cech.coefficientMap g`: the map `Ȟⁿ(X, A; M) → Ȟⁿ(X, A; N)` of a coefficient homomorphism
  `g : M → N`, the colimit of the maps of the cochains of the nerves; it commutes with the maps
  of spaces (`Cech.cohomologyMap_comp_coefficientMap`).
* `Cech.bockstein q`: the Bockstein map `Ȟⁿ(X, A; ℤ_q) → Ȟⁿ⁺¹(X, A; ℤ)` of
  `0 → ℤ → ℤ → ℤ_q → 0` (`Cech.coeffShortComplex`), the colimit of the connecting maps of the
  nerves (`Cech.nerveBockstein`), and the exactness of
  `Ȟⁿ(ℤ) → Ȟⁿ(ℤ) → Ȟⁿ(ℤ_q) → Ȟⁿ⁺¹(ℤ) → Ȟⁿ⁺¹(ℤ)` with `0 → Ȟ⁰(ℤ) → Ȟ⁰(ℤ)`
  (`Cech.exact_coefficientMap_mul_reduction`, `Cech.exact_coefficientMap_reduction_bockstein`,
  `Cech.exact_bockstein_coefficientMap_mul`, `Cech.injective_coefficientMap_mul_zero`). Exactness
  passes to the colimit since the colimits are filtered.
* `Cech.modCohomologyIso q`: `Ȟⁿ(X, A; 𝔽_q)`, as an abelian group, is `Ȟⁿ(X, A; ℤ_q)` computed
  with integral cochains (`φ ↦ φ ∘ ρ` with `ρ` the reduction of chains), naturally in the space
  (`Cech.modCohomologyIso_naturality`).

Here `ℤ` is `Cech.intCoeff` and `ℤ_q` is `Cech.modCoeff q`, both as `ℤ`-modules.
-/

noncomputable section

open Set CategoryTheory Limits AbstractSimplicialComplex

namespace TopComb.Cech

universe u v

section Coefficients

variable {R : Type v} [CommRing R] {M N : ModuleCat.{max u v} R}

/-- **Coefficient maps commute with the maps of chain maps** in the cohomology of cochain
complexes `Hom(C, M)`. -/
theorem _root_.TopComb.Smith.cohomologyMap_comp_homologyMap_linearYonedaObjMap
    {C C' : ChainComplex (ModuleCat.{max u v} R) ℕ} (φ : C ⟶ C') (g : M ⟶ N) (n : ℕ) :
    Smith.cohomologyMap φ M n ≫ HomologicalComplex.homologyMap (C.linearYonedaObjMap R g) n =
      HomologicalComplex.homologyMap (C'.linearYonedaObjMap R g) n ≫
        Smith.cohomologyMap φ N n := by
  rw [Smith.cohomologyMap, Smith.cohomologyMap, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun f => HomologicalComplex.homologyMap f n)
    (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map R φ g).symm

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  (k : NerveKind) (A : Set X) (g : M ⟶ N) (n : ℕ)

/-- **A coefficient homomorphism as a natural transformation** of the diagrams of the cohomology
of the nerves: `Hⁿ(K(𝒰), K(𝒰|A); M) → Hⁿ(K(𝒰), K(𝒰|A); N)`. -/
def coefficientNatTrans : cohomologyDiagram G X k A M n ⟶ cohomologyDiagram G X k A N n where
  app 𝒰 := HomologicalComplex.homologyMap
    ((Smith.relChainComplex 𝒰.nerve (𝒰.subnerve k A) R).linearYonedaObjMap R g) n
  naturality _ _ _ := Smith.cohomologyMap_comp_homologyMap_linearYonedaObjMap _ g n

/-- **The map of a coefficient homomorphism** `g : M → N` in Čech cohomology,
`Ȟⁿ(X, A; M) → Ȟⁿ(X, A; N)`. -/
def coefficientMap : cohomology G X A M n k ⟶ cohomology G X A N n k :=
  colimMap (coefficientNatTrans k A g n)

/-- The coefficient map on the cohomology of a nerve. -/
@[reassoc]
theorem toCohomology_coefficientMap (𝒰 : GCovering G X) :
    toCohomology k A M n 𝒰 ≫ coefficientMap k A g n =
      HomologicalComplex.homologyMap
        ((Smith.relChainComplex 𝒰.nerve (𝒰.subnerve k A) R).linearYonedaObjMap R g) n ≫
        toCohomology k A N n 𝒰 :=
  ι_colimMap _ _

variable {k A g n}

/-- **Coefficient maps commute with the maps of spaces**: `f^* ∘ g_* = g_* ∘ f^*`. -/
theorem cohomologyMap_comp_coefficientMap {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    {B : Set Y} {f : X → Y} (hf : Continuous f) (hfe : ∀ (c : G) x, f (c • x) = c • f x)
    (hAB : A ⊆ f ⁻¹' B) :
    cohomologyMap k M n hf hfe hAB ≫ coefficientMap k A g n =
      coefficientMap k B g n ≫ cohomologyMap k N n hf hfe hAB := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  have hp := GCovering.isProjectionAlong_comapProjection hf hfe 𝒰
  rw [toCohomology_comp_cohomologyMap_assoc hf hfe hp, toCohomology_coefficientMap,
    toCohomology_coefficientMap_assoc, toCohomology_comp_cohomologyMap hf hfe hp,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (Smith.cohomologyMap_comp_homologyMap_linearYonedaObjMap _ g n)

/-- **Multiplication by an integer on the coefficients** is multiplication by that integer. -/
theorem coefficientMap_nsmul_id (m : ℕ) :
    coefficientMap (G := G) k A (m • 𝟙 M) n = m • 𝟙 _ := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  rw [toCohomology_coefficientMap, Preadditive.comp_nsmul, Category.comp_id]
  have h₁ : (Smith.relChainComplex 𝒰.nerve (𝒰.subnerve k A) R).linearYonedaObjMap R (m • 𝟙 M) =
      m • 𝟙 _ := by
    refine ((Smith.relChainComplex 𝒰.nerve (𝒰.subnerve k A) R).linearYonedaObjFunctor
      R).map_nsmul.trans ?_
    rw [CategoryTheory.Functor.map_id]
    rfl
  have h₂ : HomologicalComplex.homologyMap (m • 𝟙 ((Smith.relChainComplex 𝒰.nerve
      (𝒰.subnerve k A) R).linearYonedaObj R M)) n = m • 𝟙 _ := by
    change (HomologicalComplex.homologyFunctor _ _ n).map (m • 𝟙 _) = _
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  rw [h₁, h₂, Preadditive.nsmul_comp, Category.id_comp]

end Coefficients

section Bockstein

/- The cochains of the nerves over `ℤ` are built with the `ℤ`-linear structure of `ModuleCat ℤ`
(`ModuleCat.instLinear`), not with that of an arbitrary preadditive category. -/
attribute [local instance 2000] ModuleCat.instLinear

variable (q : ℕ) [Fact q.Prime]

/-- **Integral coefficients** `ℤ`, in the universe of the cochains of the nerves. -/
abbrev intCoeff : ModuleCat.{u} ℤ :=
  Smith.fieldCoeff.{0, u} ℤ

/-- **The coefficients `ℤ_q`** as an abelian group. -/
abbrev modCoeff : ModuleCat.{u} ℤ :=
  ModuleCat.of ℤ (ULift.{u} (ZMod q))

/-- **Reduction mod `q`** of the coefficients, `ℤ → ℤ_q`. -/
def reductionLinear : ULift.{u} ℤ →ₗ[ℤ] ULift.{u} (ZMod q) where
  toFun x := ⟨(x.down : ZMod q)⟩
  map_add' x y := ULift.ext (by simp)
  map_smul' z x := ULift.ext (by simp)

/-- **Reduction mod `q`** of the coefficients, `ℤ → ℤ_q`. -/
def reductionCoeff : intCoeff.{u} ⟶ modCoeff.{u} q :=
  ModuleCat.ofHom (reductionLinear q)

theorem reductionCoeff_apply (x : ULift.{u} ℤ) :
    (reductionCoeff q).hom x = (⟨(x.down : ZMod q)⟩ : ULift.{u} (ZMod q)) :=
  rfl

/-- **The coefficient sequence** `0 → ℤ → ℤ → ℤ_q → 0`: multiplication by `q`, then reduction. -/
def coeffShortComplex : ShortComplex (ModuleCat.{u} ℤ) :=
  ShortComplex.mk (q • 𝟙 intCoeff.{u}) (reductionCoeff q) (by
    ext (x : ULift.{u} ℤ)
    change (((q • x).down : ℤ) : ZMod q) = 0
    simp)

/-- **The coefficient sequence is short exact.** -/
theorem coeffShortComplex_shortExact : (coeffShortComplex.{u} q).ShortExact := by
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro (x : ULift.{u} ℤ) hx
    have hx' : ((x.down : ℤ) : ZMod q) = 0 := congrArg ULift.down hx
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hx'
    refine ⟨(⟨c⟩ : ULift.{u} ℤ), ULift.ext ?_⟩
    change (q • (⟨c⟩ : ULift.{u} ℤ)).down = x.down
    simp [hc]
  · rw [ModuleCat.mono_iff_injective]
    intro (x : ULift.{u} ℤ) (y : ULift.{u} ℤ) hxy
    have h : (q • x).down = (q • y).down := congrArg ULift.down hxy
    simp only [nsmul_eq_mul] at h
    exact ULift.ext (mul_left_cancel₀ hq h)
  · rw [ModuleCat.epi_iff_surjective]
    intro (y : ULift.{u} (ZMod q))
    refine ⟨(⟨(y.down.val : ℤ)⟩ : ULift.{u} ℤ), ULift.ext ?_⟩
    change (((y.down.val : ℤ)) : ZMod q) = y.down
    simp

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  (L : PreAbstractSimplicialComplex ι)

instance projective_relChainComplex_X (i : ℕ) :
    Projective ((Smith.relChainComplex K L ℤ).X i) :=
  ModuleCat.projective_of_free (Finsupp.basisSingleOne (R := ℤ) (ι := Smith.RelCell K L i))

/-- **The coefficient sequence on cochains** (Bredon, p. 131):
`0 → Hom(C(K, L), ℤ) → Hom(C(K, L), ℤ) → Hom(C(K, L), ℤ_q) → 0` is short exact, `C(K, L)`
being free. -/
theorem cochainCoeffShortExact :
    ((coeffShortComplex.{u} q).map
      ((Smith.relChainComplex K L ℤ).linearYonedaObjFunctor ℤ)).ShortExact :=
  ChainComplex.shortExact_map_linearYonedaObjFunctor ℤ _ (coeffShortComplex_shortExact q)

/-- **The Bockstein map** `Hⁿ(K, L; ℤ_q) → Hⁿ⁺¹(K, L; ℤ)` of the coefficient sequence. -/
def nerveBockstein (n : ℕ) :
    Smith.relCohomology K L ℤ (modCoeff.{u} q) n ⟶ Smith.relCohomology K L ℤ intCoeff.{u} (n + 1) :=
  (cochainCoeffShortExact q K L).δ n (n + 1) rfl

variable {K L} in
/-- **The Bockstein map is natural** in chain maps. -/
theorem nerveBockstein_naturality {κ : Type u} [LinearOrder κ]
    {K' : AbstractSimplicialComplex κ} {L' : PreAbstractSimplicialComplex κ}
    (φ : Smith.relChainComplex K L ℤ ⟶ Smith.relChainComplex K' L' ℤ) (n : ℕ) :
    Smith.cohomologyMap φ (modCoeff.{u} q) n ≫ nerveBockstein q K L n =
      nerveBockstein q K' L' n ≫ Smith.cohomologyMap φ intCoeff.{u} (n + 1) := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    ((coeffShortComplex.{u} q).mapNatTrans (ChainComplex.linearYonedaObjFunctorMap ℤ φ))
    (cochainCoeffShortExact q K' L') (cochainCoeffShortExact q K L) n (n + 1) rfl
  simp only [ShortComplex.mapNatTrans_τ₁, ShortComplex.mapNatTrans_τ₃,
    ChainComplex.linearYonedaObjFunctorMap_app] at h
  exact h.symm

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  (k : NerveKind) (A : Set X)

/-- **The Bockstein maps of the nerves as a natural transformation**:
`Hⁿ(K(𝒰), K(𝒰|A); ℤ_q) → Hⁿ⁺¹(K(𝒰), K(𝒰|A); ℤ)`, natural in the `G`-covering `𝒰`. -/
def bocksteinNatTrans (n : ℕ) :
    cohomologyDiagram G X k A (modCoeff.{u} q) n ⟶
      cohomologyDiagram G X k A intCoeff.{u} (n + 1) where
  app 𝒰 := nerveBockstein q 𝒰.nerve (𝒰.subnerve k A) n
  naturality _ _ _ := nerveBockstein_naturality q _ n

/-- **The Bockstein map in Čech cohomology** `Ȟⁿ(X, A; ℤ_q) → Ȟⁿ⁺¹(X, A; ℤ)` (Bredon, p. 131),
the colimit of the Bockstein maps of the nerves. -/
def bockstein (n : ℕ) :
    cohomology G X A (modCoeff.{u} q) n k ⟶ cohomology G X A intCoeff.{u} (n + 1) k :=
  colimMap (bocksteinNatTrans q k A n)

/-- **The coefficient sequence in Čech cohomology, exactness at `Ȟⁿ(X, A; ℤ)`**:
`Ȟⁿ(X, A; ℤ) → Ȟⁿ(X, A; ℤ) → Ȟⁿ(X, A; ℤ_q)`, multiplication by `q`, then reduction. -/
theorem exact_coefficientMap_mul_reduction (n : ℕ) :
    Function.Exact (coefficientMap (G := G) k A (q • 𝟙 intCoeff.{u}) n).hom
      (coefficientMap (G := G) k A (reductionCoeff q) n).hom :=
  exact_colimMap (coefficientNatTrans k A (q • 𝟙 intCoeff.{u}) n)
    (coefficientNatTrans k A (reductionCoeff q) n) fun 𝒰 =>
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((cochainCoeffShortExact q 𝒰.nerve (𝒰.subnerve k A)).homology_exact₂ n)

/-- **The coefficient sequence in Čech cohomology, exactness at `Ȟⁿ(X, A; ℤ_q)`**. -/
theorem exact_coefficientMap_reduction_bockstein (n : ℕ) :
    Function.Exact (coefficientMap (G := G) k A (reductionCoeff q) n).hom
      (bockstein q k A n).hom :=
  exact_colimMap (coefficientNatTrans k A (reductionCoeff q) n) (bocksteinNatTrans q k A n)
    fun 𝒰 => (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((cochainCoeffShortExact q 𝒰.nerve (𝒰.subnerve k A)).homology_exact₃ n (n + 1) rfl)

/-- **The coefficient sequence in Čech cohomology, exactness at `Ȟⁿ⁺¹(X, A; ℤ)`**. -/
theorem exact_bockstein_coefficientMap_mul (n : ℕ) :
    Function.Exact (bockstein q k A n).hom
      (coefficientMap (G := G) k A (q • 𝟙 intCoeff.{u}) (n + 1)).hom :=
  exact_colimMap (bocksteinNatTrans q k A n)
    (coefficientNatTrans k A (q • 𝟙 intCoeff.{u}) (n + 1)) fun 𝒰 =>
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((cochainCoeffShortExact q 𝒰.nerve (𝒰.subnerve k A)).homology_exact₁ n (n + 1) rfl)

/-- **The coefficient sequence in Čech cohomology starts with `0 →`**: multiplication by `q` on
`Ȟ⁰(X, A; ℤ)` is injective. -/
theorem injective_coefficientMap_mul_zero :
    Function.Injective (coefficientMap (G := G) k A (q • 𝟙 intCoeff.{u}) 0).hom :=
  injective_colimMap (coefficientNatTrans k A (q • 𝟙 intCoeff.{u}) 0) fun 𝒰 =>
    Smith.injective_homologyMap_f_zero (cochainCoeffShortExact q 𝒰.nerve (𝒰.subnerve k A))

omit [Fact q.Prime] in
/-- **Multiplication by `q` on `Ȟⁿ(X, A; ℤ)`**, through the coefficients. -/
theorem coefficientMap_mul_apply (n : ℕ) (x : cohomology G X A intCoeff.{u} n k) :
    (coefficientMap (G := G) k A (q • 𝟙 intCoeff.{u}) n).hom x = q • x := by
  rw [coefficientMap_nsmul_id]
  rfl

end Bockstein

section Comparison

attribute [local instance 2000] ModuleCat.instLinear

/- The `ℤ`-module structure of a module over `𝔽_q` regarded as an abelian group is the one of
`ModuleCat.restrictScalars`. -/
attribute [local instance 2000] ModuleCat.isModule

variable (q : ℕ) [Fact q.Prime]

section Reduction

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
  {L' : PreAbstractSimplicialComplex κ}
  (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')

/-- **Reduction mod `q` commutes with the maps of simplicial maps** on relative chains. -/
theorem reduction_map (n : ℕ) (x : Smith.RelChain K L ℤ n) :
    Smith.reduction q n (Smith.RelChain.map ℤ f hf n x) =
      Smith.RelChain.map (ZMod q) f hf n (Smith.reduction q n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single c r =>
    rw [Smith.reduction_single]
    ext d
    simp only [Smith.RelChain.map, LinearMap.comp_apply, Smith.RelChain.incl_single,
      TauCeti.OrderedSimplicialChain.map_single, Smith.reduction_apply,
      Smith.RelChain.proj_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hinj : Function.Injective (f ∘ c.cell.vertexEmbedding)
    · have hcK : Finset.univ.image c.cell.vertexEmbedding ∈ K :=
        c.cell.image_vertexEmbedding ▸ c.cell.1.2
      obtain ⟨e, σ, he⟩ :=
        RealizationCell.exists_eq_vertexEmbedding_comp hinj (f.image_comp_mem hcK)
      rw [he, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp,
        TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp]
      simp only [Finsupp.smul_apply, Units.smul_def, Finsupp.single_apply]
      split_ifs <;> simp
    · rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj,
        TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj]
      simp

end Reduction

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  (L : PreAbstractSimplicialComplex ι)

omit [LinearOrder ι] in
theorem reduction_smul (n : ℕ) (z : ℤ) (x : Smith.RelChain K L ℤ n) :
    Smith.reduction q n (z • x) = (z : ZMod q) • Smith.reduction q n x := by
  ext c
  simp

/-- **A cochain mod `q` as a cochain over `ℤ`**: `φ : C_n(K, L; 𝔽_q) → 𝔽_q` gives
`φ ∘ ρ : C_n(K, L; ℤ) → ℤ_q`, `ρ` the reduction of the coefficients. -/
def reductionCochain {n : ℕ} (φ : Smith.RelChain K L (ZMod q) n →ₗ[ZMod q] ULift.{u} (ZMod q)) :
    Smith.RelChain K L ℤ n →ₗ[ℤ] ULift.{u} (ZMod q) where
  toFun x := φ (Smith.reduction q n x)
  map_add' x y := by simp
  map_smul' z x := by
    rw [reduction_smul, map_smul]
    exact Int.cast_smul_eq_zsmul (ZMod q) z _

omit [LinearOrder ι] in
theorem reductionCochain_apply {n : ℕ}
    (φ : Smith.RelChain K L (ZMod q) n →ₗ[ZMod q] ULift.{u} (ZMod q))
    (x : Smith.RelChain K L ℤ n) : reductionCochain q K L φ x = φ (Smith.reduction q n x) :=
  rfl

/-- **Cochains mod `q` over `ℤ` and over `𝔽_q`**, one degree: `φ ↦ φ ∘ ρ` (`Cech.reductionCochain`)
from `Hom(C_n(K, L; 𝔽_q), 𝔽_q)`, regarded as an abelian group, to `Hom(C_n(K, L; ℤ), ℤ_q)`. -/
def cochainReductionLinear (n : ℕ) :
    ((Smith.restrictModP q).obj (((Smith.relChainComplex K L (ZMod q)).linearYonedaObj (ZMod q)
      (Smith.fieldCoeff.{0, u} (ZMod q))).X n)) →ₗ[ℤ]
      ((Smith.relChainComplex K L ℤ).linearYonedaObj ℤ (modCoeff.{u} q)).X n where
  toFun ψ := ModuleCat.ofHom (reductionCochain q K L
    (ψ : (Smith.relChainComplex K L (ZMod q)).X n ⟶ Smith.fieldCoeff.{0, u} (ZMod q)).hom)
  map_add' ψ ψ' := rfl
  map_smul' z ψ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact Int.cast_smul_eq_zsmul (ZMod q) z _

/-- **Cochains mod `q` over `ℤ` and over `𝔽_q`**: the cochain map
`Hom(C(K, L; 𝔽_q), 𝔽_q) → Hom(C(K, L; ℤ), ℤ_q)`, `φ ↦ φ ∘ ρ`, the first complex regarded as a
complex of abelian groups. -/
def cochainReduction :
    ((Smith.restrictModP q).mapHomologicalComplex _).obj
        ((Smith.relChainComplex K L (ZMod q)).linearYonedaObj (ZMod q)
          (Smith.fieldCoeff.{0, u} (ZMod q))) ⟶
      (Smith.relChainComplex K L ℤ).linearYonedaObj ℤ (modCoeff.{u} q) where
  f n := ModuleCat.ofHom (X := (Smith.restrictModP q).obj
      (((Smith.relChainComplex K L (ZMod q)).linearYonedaObj (ZMod q)
        (Smith.fieldCoeff.{0, u} (ZMod q))).X n))
    (Y := ((Smith.relChainComplex K L ℤ).linearYonedaObj ℤ (modCoeff.{u} q)).X n)
    (cochainReductionLinear q K L n)
  comm' i j h := by
    obtain rfl : i + 1 = j := h
    refine ModuleCat.hom_ext (LinearMap.ext fun ψ => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    change (ψ : (Smith.relChainComplex K L (ZMod q)).X i ⟶ Smith.fieldCoeff.{0, u} (ZMod q)).hom
        (Smith.reduction q i (((Smith.relChainComplex K L ℤ).d (i + 1) i).hom x)) =
      (ψ : (Smith.relChainComplex K L (ZMod q)).X i ⟶ Smith.fieldCoeff.{0, u} (ZMod q)).hom
        (((Smith.relChainComplex K L (ZMod q)).d (i + 1) i).hom (Smith.reduction q (i + 1) x))
    rw [Smith.relChainComplex_d, Smith.relChainComplex_d]
    exact congrArg _ (Smith.reduction_boundary q i x)

/-- **`φ ↦ φ ∘ ρ` is bijective** in every degree. -/
theorem bijective_cochainReductionLinear (n : ℕ) :
    Function.Bijective (cochainReductionLinear q K L n) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun ψ hψ => ?_, fun φ => ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    obtain ⟨x, rfl⟩ := Smith.reduction_surjective (K := K) (L := L) q n y
    exact congrArg (fun χ : ((Smith.relChainComplex K L ℤ).linearYonedaObj ℤ
      (modCoeff.{u} q)).X n => (χ : (Smith.relChainComplex K L ℤ).X n ⟶ modCoeff.{u} q).hom x) hψ
  · let φ' : Smith.RelChain K L ℤ n →ₗ[ℤ] ULift.{u} (ZMod q) :=
      (φ : (Smith.relChainComplex K L ℤ).X n ⟶ modCoeff.{u} q).hom
    let ψ : Smith.RelChain K L (ZMod q) n →ₗ[ZMod q] ULift.{u} (ZMod q) :=
      Finsupp.linearCombination (ZMod q) fun c => φ' (Finsupp.single c 1)
    refine ⟨(ModuleCat.ofHom ψ : (Smith.relChainComplex K L (ZMod q)).X n ⟶
      Smith.fieldCoeff.{0, u} (ZMod q)), ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
    change ψ (Smith.reduction q n x) = φ' x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | single c r =>
      rw [Smith.reduction_single, Finsupp.linearCombination_single,
        show Finsupp.single c r = r • Finsupp.single c (1 : ℤ) by simp, map_smul]
      exact Int.cast_smul_eq_zsmul (ZMod q) r _

instance isIso_cochainReduction : IsIso (cochainReduction q K L) := by
  have : ∀ n, IsIso ((cochainReduction q K L).f n) := fun n =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_cochainReductionLinear q K L n)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- **Cohomology mod `q` over `ℤ` and over `𝔽_q`**: `Hⁿ(K, L; 𝔽_q)`, regarded as an abelian
group, is `Hⁿ(K, L; ℤ_q)` computed with integral cochains. -/
def nerveModCohomologyIso (n : ℕ) :
    (Smith.restrictModP q).obj
        (Smith.relCohomology K L (ZMod q) (Smith.fieldCoeff.{0, u} (ZMod q)) n) ≅
      Smith.relCohomology K L ℤ (modCoeff.{u} q) n :=
  ((((Smith.relChainComplex K L (ZMod q)).linearYonedaObj (ZMod q)
      (Smith.fieldCoeff.{0, u} (ZMod q))).sc n).mapHomologyIso (Smith.restrictModP q)).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (asIso (cochainReduction q K L))

section Naturality

variable {K L} {κ : Type u} [LinearOrder κ] {K' : AbstractSimplicialComplex κ}
  {L' : PreAbstractSimplicialComplex κ}
  (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')

/-- **`φ ↦ φ ∘ ρ` is natural** in simplicial maps. -/
theorem cochainReduction_naturality :
    ((Smith.restrictModP q).mapHomologicalComplex _).map
        (Smith.cochainMap (Smith.relChainComplexMap (ZMod q) f hf)
          (Smith.fieldCoeff.{0, u} (ZMod q))) ≫ cochainReduction q K L =
      cochainReduction q K' L' ≫
        Smith.cochainMap (Smith.relChainComplexMap ℤ f hf) (modCoeff.{u} q) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun ψ =>
    ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  change (ψ : (Smith.relChainComplex K' L' (ZMod q)).X n ⟶
      Smith.fieldCoeff.{0, u} (ZMod q)).hom
        (((Smith.relChainComplexMap (ZMod q) f hf).f n).hom (Smith.reduction q n x)) =
    (ψ : (Smith.relChainComplex K' L' (ZMod q)).X n ⟶ Smith.fieldCoeff.{0, u} (ZMod q)).hom
      (Smith.reduction q n (((Smith.relChainComplexMap ℤ f hf).f n).hom x))
  rw [Smith.relChainComplexMap_f, Smith.relChainComplexMap_f]
  exact congrArg _ (reduction_map q f hf n x).symm

/-- **The isomorphism `Cech.nerveModCohomologyIso` is natural** in simplicial maps. -/
theorem nerveModCohomologyIso_naturality (n : ℕ) :
    (Smith.restrictModP q).map (Smith.cohomologyMap (Smith.relChainComplexMap (ZMod q) f hf)
        (Smith.fieldCoeff.{0, u} (ZMod q)) n) ≫ (nerveModCohomologyIso q K L n).hom =
      (nerveModCohomologyIso q K' L' n).hom ≫
        Smith.cohomologyMap (Smith.relChainComplexMap ℤ f hf) (modCoeff.{u} q) n := by
  have h := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map
      (Smith.cochainMap (Smith.relChainComplexMap (ZMod q) f hf)
        (Smith.fieldCoeff.{0, u} (ZMod q)))) (Smith.restrictModP q)
  simp only [nerveModCohomologyIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom,
    HomologicalComplex.homologyFunctor_map]
  rw [← Category.assoc]
  refine (congrArg (· ≫ _) h).trans ?_
  rw [Category.assoc, Category.assoc]
  congr 1
  change HomologicalComplex.homologyMap (((Smith.restrictModP q).mapHomologicalComplex _).map
      (Smith.cochainMap (Smith.relChainComplexMap (ZMod q) f hf)
        (Smith.fieldCoeff.{0, u} (ZMod q)))) n ≫ _ = _
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    cochainReduction_naturality]

end Naturality

section Cech

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  (k : NerveKind) (A : Set X) (n : ℕ)

/-- **`φ ↦ φ ∘ ρ` over the `G`-coverings**: the isomorphisms `Cech.nerveModCohomologyIso` of the
nerves as a natural isomorphism of diagrams. -/
def modCohomologyNatIso :
    cohomologyDiagram G X k A (Smith.fieldCoeff.{0, u} (ZMod q)) n ⋙ Smith.restrictModP q ≅
      cohomologyDiagram G X k A (modCoeff.{u} q) n :=
  NatIso.ofComponents (fun 𝒰 => nerveModCohomologyIso q 𝒰.nerve (𝒰.subnerve k A) n)
    fun _ => nerveModCohomologyIso_naturality q _ _ n

/-- **Čech cohomology mod `q` over `ℤ` and over `𝔽_q`**: `Ȟⁿ(X, A; 𝔽_q)`, regarded as an abelian
group, is `Ȟⁿ(X, A; ℤ_q)` computed with integral cochains. -/
def modCohomologyIso :
    (Smith.restrictModP q).obj (cohomology G X A (Smith.fieldCoeff.{0, u} (ZMod q)) n k) ≅
      cohomology G X A (modCoeff.{u} q) n k :=
  (preservesColimitIso (Smith.restrictModP q)
      (cohomologyDiagram G X k A (Smith.fieldCoeff.{0, u} (ZMod q)) n)) ≪≫
    HasColimit.isoOfNatIso (modCohomologyNatIso q k A n)

/-- The isomorphism `Cech.modCohomologyIso` on the cohomology of the nerves. -/
@[reassoc]
theorem map_toCohomology_modCohomologyIso_hom (𝒰 : GCovering G X) :
    (Smith.restrictModP q).map (toCohomology k A (Smith.fieldCoeff.{0, u} (ZMod q)) n 𝒰) ≫
        (modCohomologyIso q k A n).hom =
      (nerveModCohomologyIso q 𝒰.nerve (𝒰.subnerve k A) n).hom ≫
        toCohomology k A (modCoeff.{u} q) n 𝒰 := by
  change (Smith.restrictModP q).map (colimit.ι (cohomologyDiagram G X k A
      (Smith.fieldCoeff.{0, u} (ZMod q)) n) 𝒰) ≫ (preservesColimitIso (Smith.restrictModP q)
        (cohomologyDiagram G X k A (Smith.fieldCoeff.{0, u} (ZMod q)) n)).hom ≫
      (HasColimit.isoOfNatIso (modCohomologyNatIso q k A n)).hom = _
  rw [ι_preservesColimitIso_hom_assoc, HasColimit.ι_isoOfNatIso_hom]
  rfl

variable {k A n}

/-- **The isomorphism `Cech.modCohomologyIso` commutes with the maps of spaces.** -/
theorem modCohomologyIso_naturality {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    {B : Set Y} {f : X → Y} (hf : Continuous f) (hfe : ∀ (c : G) x, f (c • x) = c • f x)
    (hAB : A ⊆ f ⁻¹' B) :
    (Smith.restrictModP q).map (cohomologyMap k (Smith.fieldCoeff.{0, u} (ZMod q)) n hf hfe hAB) ≫
        (modCohomologyIso q k A n).hom =
      (modCohomologyIso q k B n).hom ≫ cohomologyMap k (modCoeff.{u} q) n hf hfe hAB := by
  refine (isColimitOfPreserves (Smith.restrictModP q) (colimit.isColimit _)).hom_ext fun 𝒰 => ?_
  have hp := GCovering.isProjectionAlong_comapProjection hf hfe 𝒰
  change (Smith.restrictModP q).map (toCohomology k B _ n 𝒰) ≫ _ =
    (Smith.restrictModP q).map (toCohomology k B _ n 𝒰) ≫ _
  rw [← Functor.map_comp_assoc, toCohomology_comp_cohomologyMap hf hfe hp,
    Functor.map_comp_assoc, map_toCohomology_modCohomologyIso_hom,
    map_toCohomology_modCohomologyIso_hom_assoc, toCohomology_comp_cohomologyMap hf hfe hp,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (nerveModCohomologyIso_naturality q _ _ n)

end Cech

end Comparison

end TopComb.Cech
