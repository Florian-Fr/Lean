module

public import TopComb.Smith.Acyclic
public import TopComb.Smith.Floyd
public import TopComb.Smith.Realization
public import PaperLib.AlgebraicTopology.SimplicialComplex.FreeQuotientCovering
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction

@[expose] public section

/-!
# Smith theory in singular homology of the realization

The topological forms of Bredon's results of Sections III.4–III.5 (*Introduction to Compact
Transformation Groups*, pp. 126–131): the hypotheses and conclusions are about the singular
homology of the spaces `|K|`, `|K|^G` (the fixed set of the realized action) and `|K|/G` (its orbit
space). The comparison with the simplicial homology of `K`, `K^G` and `K/G` is TauCeti's
`TauCeti.orderedSimplicialHomologyIsoSingularHomology`, through `Smith.relChainComplexBotIso`
(`Smith.relHomologyBotIsoSingularHomology`); the spaces are compared through
`|K^G| ≅ |K|^G` (`Smith.fixedRealizationHomeomorph`) and `|K/G| ≅ |K|/G`
(`Smith.realizationQuotientHomeomorph`). A simplicial action becomes regular on the second
barycentric subdivision, whose realization is `G`-homeomorphic to `|K|`
(`Smith.exists_regularModel`), so the topological forms hold for every simplicial action.

The simplicial statements are computed with an orbit-compatible vertex order; the singular
statements do not depend on any order.

* `Smith.singular_floyd_euler`: `χ(|K|) + (p − 1) χ(|K|^G) = p χ(|K|/G)` (Theorem III.4.3).
* `Smith.singular_fixed_isModHomologySphere`: Theorem III.5.1.
* `Smith.singular_fixed_isModAcyclic`: Theorem III.5.2 for `L = ∅`.
* `Smith.singular_quotient_isAcyclic`: Theorem III.5.4.
* `Smith.exists_fixedPoint_of_isPGroup`: a `p`-group acting simplicially on a finite-dimensional
  complex whose realization is mod `p` acyclic has a fixed point in `|K|`.

Singular homology lives in `Type`, so the vertex types here are in `Type` as well.
-/

noncomputable section

open CategoryTheory Topology TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u

section Singular

/-- Singular homology `H_n(X; R)` of a space, as an `R`-module. -/
abbrev singularHomologyModule (R : Type) [Ring R] (X : Type) [TopologicalSpace X] (n : ℕ) :
    ModuleCat.{0} R :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).obj
    (TopCat.of X)

variable (R : Type) [Ring R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homeomorphic spaces have isomorphic singular homology. -/
def singularHomologyEquivOfHomeomorph (e : X ≃ₜ Y) (n : ℕ) :
    singularHomologyModule R X n ≃ₗ[R] singularHomologyModule R Y n :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) n).obj
    (ModuleCat.of R R)).mapIso (TopCat.isoOfHomeo e)).toLinearEquiv

/-- **Simplicial homology is singular homology of the realization**, for any vertex order:
`H_n(K; R) ≅ H_n(|K|; R)`. -/
def relHomologyBotIsoSingularHomology {ι : Type} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (n : ℕ) :
    (relChainComplex K ⊥ R).homology n ≅ singularHomologyModule R K.Realization n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (relChainComplexBotIso K R) ≪≫
    orderedSimplicialHomologyIsoSingularHomology K R n

/-- `H_n(K; R) ≃ H_n(|K|; R)` as a linear equivalence. -/
def relHomologyBotEquivSingular {ι : Type} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (n : ℕ) : (relChainComplex K ⊥ R).homology n ≃ₗ[R] singularHomologyModule R K.Realization n :=
  (relHomologyBotIsoSingularHomology R K n).toLinearEquiv

variable (p : ℕ)

/-- A space is a **mod `p` homology `n`-sphere** in singular homology:
`H_i(X; 𝔽_p) ≅ H_i(Sⁿ; 𝔽_p)` for all `i`. -/
def IsSingularModHomologySphere (X : Type) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ i, rankENat (ZMod p) (singularHomologyModule (ZMod p) X i) =
    (((if i = 0 then 1 else 0) + (if i = n then 1 else 0) : ℕ) : ℕ∞)

/-- A space is **mod `p` acyclic** in singular homology: `H_0(X; 𝔽_p) ≅ 𝔽_p` and
`H_i(X; 𝔽_p) = 0` for `i ≥ 1`. -/
def IsSingularModAcyclic (X : Type) [TopologicalSpace X] : Prop :=
  ∀ i, rankENat (ZMod p) (singularHomologyModule (ZMod p) X i) = ((if i = 0 then 1 else 0 : ℕ) : ℕ∞)

/-- The **Euler characteristic** `∑ (−1)^i dim H_i(X; k)` of a space in singular homology over a
field `k` (a `finsum`; meaningful when the total rank is finite). -/
def singularEulerChar (k : Type) [Field k] (X : Type) [TopologicalSpace X] : ℤ :=
  ∑ᶠ j : ℕ, (-1) ^ j * (Module.finrank k (singularHomologyModule k X j) : ℤ)

/-- A space is **acyclic over `R`** in singular homology: `H_0(X; R) ≅ R` and `H_i(X; R) = 0` for
`i ≥ 1` (for `R ≠ 0` commutative: `X` is path-connected with vanishing reduced homology). -/
def IsSingularAcyclic (X : Type) [TopologicalSpace X] : Prop :=
  (∀ i, Subsingleton (singularHomologyModule R X (i + 1))) ∧
    Nonempty (singularHomologyModule R X 0 ≃ₗ[R] R)

end Singular

section Transfer

/-! ### Transport along degreewise isomorphisms -/

variable {A B : ℕ → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] {k : Type} [Field k]
  [∀ i, Module k (A i)] [∀ i, Module k (B i)] (e : ∀ i, A i ≃ₗ[k] B i)
include e

/-- Degreewise isomorphic families have the same total rank. -/
theorem tsum_rankENat_congr : ∑' i, rankENat k (A i) = ∑' i, rankENat k (B i) :=
  tsum_congr fun i => rankENat_congr (e i)

/-- Degreewise isomorphic families have the same Euler characteristic. -/
theorem finsum_finrank_congr :
    ∑ᶠ j : ℕ, (-1 : ℤ) ^ j * (Module.finrank k (A j) : ℤ) =
      ∑ᶠ j : ℕ, (-1 : ℤ) ^ j * (Module.finrank k (B j) : ℤ) :=
  finsum_congr fun j => by rw [(e j).finrank_eq]

end Transfer

section AcyclicH0

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {R : Type} [CommRing R]
  [Nontrivial R]

/-- **Acyclicity through `H_0 ≅ R`**: over a nonzero commutative ring, `K` is acyclic iff
`H_i(K; R) = 0` for `i ≥ 1` and `H_0(K; R)` is isomorphic to `R` (by any isomorphism). -/
theorem isAcyclic_iff :
    IsAcyclic K R ↔ (∀ i, Subsingleton ((relChainComplex K ⊥ R).homology (i + 1))) ∧
      Nonempty ((relChainComplex K ⊥ R).homology 0 ≃ₗ[R] R) := by
  refine ⟨fun h => ⟨h.1, ⟨homologyZeroEquivOfIsAcyclic h⟩⟩, fun ⟨h1, ⟨e⟩⟩ => ?_⟩
  let X := relChainComplex K ⊥ R
  let φ : X.X 0 ⟶ ModuleCat.of R (ULift.{u} R) :=
    ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ relAugmentation K ⊥ R)
  have hφ : X.d 1 0 ≫ φ = 0 := by
    ext y
    exact relAugmentation_boundary K R y
  -- `K` has a vertex since `H_0 ≠ 0`, so the augmentation is onto
  have hne : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    have : Subsingleton (X.homology 0) := by
      refine subsingleton_homology_of_subsingleton _ 0 ?_
      have : IsEmpty (RelCell K (⊥ : PreAbstractSimplicialComplex ι) 0) := ⟨fun c => by
        obtain ⟨v, -⟩ := (K.isRelLowerSet_faces c.cell.1.2).1
        exact isEmptyElim v⟩
      change Subsingleton (RelCell K ⊥ 0 →₀ R)
      infer_instance
    exact not_subsingleton R ⟨fun a b => e.symm.injective (Subsingleton.elim _ _)⟩
  obtain ⟨v⟩ := hne
  let c : RelCell K (⊥ : PreAbstractSimplicialComplex ι) 0 :=
    ⟨RealizationCell.vertex K v, fun h => h.elim⟩
  have hsurj : Function.Surjective (relAugmentation K ⊥ R) := fun r =>
    ⟨Finsupp.single c r, by simp⟩
  -- the map `H_0 → R` induced by the augmentation is onto, hence injective (Orzech)
  let D := X.descOpcycles φ 1 (by simp) hφ
  have hpD : X.pOpcycles 0 ≫ D = φ := X.p_descOpcycles φ 1 (by simp) hφ
  have hDsurj : Function.Surjective D.hom := by
    intro r
    obtain ⟨x, hx⟩ := hsurj r.down
    refine ⟨(X.pOpcycles 0).hom x, ?_⟩
    calc D.hom ((X.pOpcycles 0).hom x) = (X.pOpcycles 0 ≫ D).hom x := rfl
      _ = φ.hom x := by rw [hpD]
      _ = r := congrArg ULift.up hx
  let eO : X.opcycles 0 ≃ₗ[R] R := X.isoHomologyι₀.symm.toLinearEquiv.trans e
  let uE : ULift.{u} R ≃ₗ[R] R := ULift.moduleEquiv
  let f : R →ₗ[R] R := uE.toLinearMap ∘ₗ D.hom ∘ₗ eO.symm.toLinearMap
  have hfi : Function.Injective f := OrzechProperty.injective_of_surjective_endomorphism f
    (uE.surjective.comp (hDsurj.comp eO.symm.surjective))
  have hDinj : Function.Injective D.hom := fun a b hab => by
    have h := @hfi (eO a) (eO b) (by simp [f, hab])
    exact eO.injective h
  have : Mono D := (ModuleCat.mono_iff_injective D).mpr hDinj
  have : Epi D := (ModuleCat.epi_iff_surjective D).mpr hDsurj
  have : IsIso D := isIso_of_mono_of_epi D
  obtain ⟨hex, -⟩ := (ChainComplex.isIso_descOpcycles_iff X φ hφ).mp this
  rw [ShortComplex.moduleCat_exact_iff] at hex
  exact ⟨h1, fun x hx => hex x (congrArg ULift.up hx), hsurj⟩

end AcyclicH0

section Comparison

/-! ### Comparison of the rank conditions -/

variable {ι : Type} [LinearOrder ι] (K : AbstractSimplicialComplex ι) {Y : Type}
  [TopologicalSpace Y]

/-- Mod `p` homology spheres, through degreewise isomorphisms with singular homology. -/
theorem isModHomologySphere_iff_of_equiv {p : ℕ} [Fact p.Prime] (E : ∀ j,
    (relChainComplex K ⊥ (ZMod p)).homology j ≃ₗ[ZMod p] singularHomologyModule (ZMod p) Y j)
    {n : ℕ} : IsModHomologySphere p K n ↔ IsSingularModHomologySphere p Y n :=
  forall_congr' fun i => by rw [rankENat_congr (E i)]

/-- Mod `p` acyclicity, through degreewise isomorphisms with singular homology. -/
theorem isModHomologyDisk_bot_zero_iff_of_equiv {p : ℕ} [Fact p.Prime] (E : ∀ j,
    (relChainComplex K ⊥ (ZMod p)).homology j ≃ₗ[ZMod p] singularHomologyModule (ZMod p) Y j) :
    IsModHomologyDisk p K ⊥ 0 ↔ IsSingularModAcyclic p Y :=
  forall_congr' fun i => by rw [rankENat_congr (E i)]

/-- Euler characteristics, through degreewise isomorphisms with singular homology. -/
theorem homologyEulerChar_eq_of_equiv {k : Type} [Field k]
    (E : ∀ j, (relChainComplex K ⊥ k).homology j ≃ₗ[k] singularHomologyModule k Y j) :
    homologyEulerChar (relChainComplex K ⊥ k) = singularEulerChar k Y :=
  finsum_finrank_congr E

/-- Acyclicity over `R`, through degreewise isomorphisms with singular homology. -/
theorem isAcyclic_iff_of_equiv {R : Type} [CommRing R] [Nontrivial R]
    (E : ∀ j, (relChainComplex K ⊥ R).homology j ≃ₗ[R] singularHomologyModule R Y j) :
    IsAcyclic K R ↔ IsSingularAcyclic R Y := by
  rw [isAcyclic_iff]
  refine and_congr (forall_congr' fun i => ⟨fun _ => (E (i + 1)).symm.injective.subsingleton,
    fun _ => (E (i + 1)).injective.subsingleton⟩) ⟨fun ⟨f⟩ => ⟨(E 0).symm.trans f⟩,
    fun ⟨f⟩ => ⟨(E 0).trans f⟩⟩

/-- A complex is a mod `p` homology sphere iff its realization is one in singular homology; in
particular the condition does not depend on the vertex order. -/
theorem isModHomologySphere_iff_singular {p : ℕ} [Fact p.Prime] {n : ℕ} :
    IsModHomologySphere p K n ↔ IsSingularModHomologySphere p K.Realization n :=
  isModHomologySphere_iff_of_equiv K (relHomologyBotEquivSingular (ZMod p) K)

/-- A complex is acyclic over `R` iff its realization is, in singular homology; in particular
the condition does not depend on the vertex order. -/
theorem isAcyclic_iff_singular {R : Type} [CommRing R] [Nontrivial R] :
    IsAcyclic K R ↔ IsSingularAcyclic R K.Realization :=
  isAcyclic_iff_of_equiv K (relHomologyBotEquivSingular R K)

end Comparison

section Spaces

/-! ### Fixed sets and orbit spaces -/

attribute [local instance] Classical.decEq

/-- The realization of a complex on an empty vertex type is empty. -/
theorem isEmpty_realization {κ : Type*} [IsEmpty κ] (K : AbstractSimplicialComplex κ) :
    IsEmpty K.Realization :=
  ⟨fun x => by
    have h := Realization.sum_eq_one K x
    rw [Subsingleton.elim x.1 0] at h
    simp at h⟩

variable {V : Type*} (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V]

/-- The realization of the inclusion `K^G → K` is a closed embedding. -/
theorem isClosedEmbedding_fixedRealizationMap : IsClosedEmbedding (fixedRealizationMap K G) :=
  K.isClosedEmbedding_restrictInclusion_realizationMap _

/-- **`|K^G| ≅ |K|^G`** (Bredon, p. 117): under (A), the realization of the fixed complex is
homeomorphic to the fixed set of the realized action. -/
def fixedRealizationHomeomorph [K.IsSimplicialAction G] (hA : ConditionA K G) :
    letI := realizationMulAction K G
    (fixedComplex G K).Realization ≃ₜ MulAction.fixedPoints G K.Realization :=
  letI := realizationMulAction K G
  (isClosedEmbedding_fixedRealizationMap K G).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_fixedRealizationMap hA))

variable {G} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X]
  [MulAction G Y] (e : X ≃ₜ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
include he

/-- A `G`-homeomorphism restricts to the fixed sets. -/
def fixedPointsHomeomorph : MulAction.fixedPoints G X ≃ₜ MulAction.fixedPoints G Y :=
  e.subtype fun x => ⟨fun h g => by rw [← he, h g], fun h g => e.injective (by rw [he, h g])⟩

/-- The inverse of a `G`-homeomorphism is equivariant. -/
theorem homeomorph_symm_smul (g : G) (y : Y) : e.symm (g • y) = g • e.symm y :=
  e.symm_apply_eq.mpr (by rw [he, e.apply_symm_apply])

/-- A `G`-homeomorphism induces a homeomorphism of orbit spaces. -/
def orbitRelQuotientHomeomorph :
    MulAction.orbitRel.Quotient G X ≃ₜ MulAction.orbitRel.Quotient G Y where
  toFun := Quotient.map' e fun x y ⟨g, hg⟩ => ⟨g, show g • e y = e x by rw [← he, ← hg]⟩
  invFun := Quotient.map' e.symm fun x y ⟨g, hg⟩ =>
    ⟨g, show g • e.symm y = e.symm x by rw [← homeomorph_symm_smul e he, ← hg]⟩
  left_inv q := by
    induction q using Quotient.inductionOn' with
    | h x => exact congrArg Quotient.mk'' (e.symm_apply_apply x)
  right_inv q := by
    induction q using Quotient.inductionOn' with
    | h x => exact congrArg Quotient.mk'' (e.apply_symm_apply x)
  continuous_toFun := e.continuous.quotient_map' _
  continuous_invFun := e.symm.continuous.quotient_map' _

end Spaces

section Model

/-! ### Regular models -/

variable {V : Type u} (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V]

/-- **Every simplicial `G`-complex has a regular model**: the second barycentric subdivision
`K'` is a regular `G`-complex, `G`-homeomorphic to `K` and finite-dimensional if `K` is
(Bredon, p. 117). -/
theorem exists_regularModel [K.IsSimplicialAction G] :
    letI := realizationMulAction K G
    ∃ (W : Type u) (_ : MulAction G W) (K' : AbstractSimplicialComplex W)
      (_ : IsRegularAction K' G) (e : K'.Realization ≃ₜ K.Realization),
      (letI := realizationMulAction K' G; ∀ (g : G) x, e (g • x) = g • e x) ∧
      ((∃ N, ∀ s ∈ K, s.card ≤ N) → ∃ N, ∀ s ∈ K', s.card ≤ N) := by
  let _ := realizationMulAction K G
  let _ := faceMulAction K G
  have : K.barycentricSubdivision.IsSimplicialAction G := IsSimplicialAction.barycentricSubdivision
  let _ := faceMulAction K.barycentricSubdivision G
  refine ⟨_, faceMulAction K.barycentricSubdivision G,
    K.barycentricSubdivision.barycentricSubdivision,
    isRegularAction_sd_sd (K := K) (G := G),
    K.barycentricSubdivision.barycentricSubdivisionRealizationHomeomorph.trans
      K.barycentricSubdivisionRealizationHomeomorph, fun g x => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply,
      K.barycentricSubdivision.barycentricSubdivisionRealizationHomeomorph_smul,
      K.barycentricSubdivisionRealizationHomeomorph_smul]
  · rintro ⟨N, hN⟩
    exact ⟨N, fun s hs => TauCeti.PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision
      (fun t ht => TauCeti.PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision
        hN ht) hs⟩

end Model

section ModelHomology

/-! ### Homology of a regular model -/

variable {G : Type*} [Group G] {W : Type} [LinearOrder W] [MulAction G W]
  {K' : AbstractSimplicialComplex W} {Y : Type} [TopologicalSpace Y] [MulAction G Y]
  (R : Type) [Ring R]

/-- `H_j(K'^G; R) ≅ H_j(Y^G; R)` for a `G`-homeomorphism `|K'| ≅ Y`. -/
def fixedHomologyEquivOfModel [K'.IsSimplicialAction G] (hA : ConditionA K' G)
    (e : K'.Realization ≃ₜ Y)
    (he : letI := realizationMulAction K' G; ∀ (g : G) x, e (g • x) = g • e x) (j : ℕ) :
    (relChainComplex (fixedComplex G K') ⊥ R).homology j ≃ₗ[R]
      singularHomologyModule R (MulAction.fixedPoints G Y) j :=
  letI := realizationMulAction K' G
  (relHomologyBotEquivSingular R (fixedComplex G K') j).trans
    (singularHomologyEquivOfHomeomorph R
      ((fixedRealizationHomeomorph K' G hA).trans (fixedPointsHomeomorph e he)) j)

/-- `H_j(K'/G; R) ≅ H_j(Y/G; R)` for a regular `G`-complex `K'` and a `G`-homeomorphism
`|K'| ≅ Y`. -/
def quotientHomologyEquivOfModel [IsRegularAction K' G]
    [LinearOrder (MulAction.orbitRel.Quotient G W)] (e : K'.Realization ≃ₜ Y)
    (he : letI := realizationMulAction K' G; ∀ (g : G) x, e (g • x) = g • e x) (j : ℕ) :
    (relChainComplex (K'.quotient G) ⊥ R).homology j ≃ₗ[R]
      singularHomologyModule R (MulAction.orbitRel.Quotient G Y) j :=
  letI := realizationMulAction K' G
  (relHomologyBotEquivSingular R (K'.quotient G) j).trans
    (singularHomologyEquivOfHomeomorph R
      ((realizationQuotientHomeomorph K' G).symm.trans (orbitRelQuotientHomeomorph e he)) j)

/-- `H_j(K'; R) ≅ H_j(Y; R)` for a homeomorphism `|K'| ≅ Y`. -/
def homologyEquivOfModel (e : K'.Realization ≃ₜ Y) (j : ℕ) :
    (relChainComplex K' ⊥ R).homology j ≃ₗ[R] singularHomologyModule R Y j :=
  (relHomologyBotEquivSingular R K' j).trans (singularHomologyEquivOfHomeomorph R e j)

end ModelHomology

section Forms

/-! ### The topological forms -/

variable {V : Type} (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V]
  [K.IsSimplicialAction G] {p : ℕ} [Fact p.Prime]

/-- **Floyd's Euler characteristic formula in singular homology** (Bredon, Theorem III.4.3 for
`L = ∅`): for a simplicial action of a group of prime order `p` on a finite-dimensional complex
`K` whose realization has finite total rank over `𝔽_p`, the fixed set and the orbit space have
finite total rank and `χ(|K|) + (p − 1) χ(|K|^G) = p χ(|K|/G)`; in particular
`χ(|K|^G) ≡ χ(|K|) (mod p)`. -/
theorem singular_floyd_euler (hG : Nat.card G = p) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    (hfin : ∑' j, rankENat (ZMod p) (singularHomologyModule (ZMod p) K.Realization j) < ⊤) :
    letI := realizationMulAction K G
    ∑' j, rankENat (ZMod p)
        (singularHomologyModule (ZMod p) (MulAction.fixedPoints G K.Realization) j) < ⊤ ∧
      ∑' j, rankENat (ZMod p)
        (singularHomologyModule (ZMod p) (MulAction.orbitRel.Quotient G K.Realization) j) < ⊤ ∧
      singularEulerChar (ZMod p) K.Realization +
          ((p : ℤ) - 1) * singularEulerChar (ZMod p) (MulAction.fixedPoints G K.Realization) =
        (p : ℤ) * singularEulerChar (ZMod p) (MulAction.orbitRel.Quotient G K.Realization) ∧
      singularEulerChar (ZMod p) (MulAction.fixedPoints G K.Realization) ≡
        singularEulerChar (ZMod p) K.Realization [ZMOD p] := by
  let _ := realizationMulAction K G
  obtain ⟨W, _, K', _, e, he, hK'⟩ := exists_regularModel K G
  let _ := orbitLinearOrder G W
  let _ := orbitQuotientLinearOrder G W
  have := isOrbitOrder_orbitLinearOrder G W
  have : Fact (Nat.card G).Prime := hG ▸ inferInstance
  obtain ⟨g, hg⟩ := (isCyclic_of_prime_card (p := Nat.card G) rfl).exists_generator
  have hS := SmithHypotheses.of_isRegularAction (K := K') hG hg
  have hLK : (⊥ : PreAbstractSimplicialComplex W) ≤ K'.toPreAbstractSimplicialComplex :=
    fun _ h => h.elim
  let E0 := homologyEquivOfModel (ZMod p) e
  let E1 := fixedHomologyEquivOfModel (ZMod p) IsRegularAction.conditionA e he
  let E2 := quotientHomologyEquivOfModel (ZMod p) e he
  have hfin' : ∑' j, rankENat (ZMod p) (relHomology K' ⊥ p j) < ⊤ := by
    rwa [tsum_rankENat_congr E0]
  obtain ⟨h1, h2, h3⟩ := floyd_euler hS hLK (hK' hK) hfin'
  have hm := floyd_euler_modEq hS hLK (hK' hK) hfin'
  let E1' := fun j =>
    (eqToIso (fixedHomology_bot (K := K') (p := p) (G := G) j)).toLinearEquiv.trans (E1 j)
  let E2' := fun j => (eqToIso (congrArg (fun L => (relChainComplex (K'.quotient G) L
    (ZMod p)).homology j) (preQuotient_bot (G := G)))).toLinearEquiv.trans (E2 j)
  rw [preFixedComplex_bot, preQuotient_bot, homologyEulerChar_eq_of_equiv _ E0,
    homologyEulerChar_eq_of_equiv _ E1, homologyEulerChar_eq_of_equiv _ E2] at h3
  rw [preFixedComplex_bot, homologyEulerChar_eq_of_equiv _ E0,
    homologyEulerChar_eq_of_equiv _ E1] at hm
  exact ⟨(tsum_rankENat_congr E1').symm.trans_lt h1, (tsum_rankENat_congr E2').symm.trans_lt h2,
    h3, hm⟩

/-- **Smith's theorem on homology spheres in singular homology** (Bredon, Theorem III.5.1): if a
`p`-group acts simplicially on a finite-dimensional complex whose realization is a mod `p`
homology `n`-sphere, then `|K|^G` is empty (with `n` odd if `p` is odd) or a mod `p` homology
`r`-sphere for some `r ≤ n` (with `n − r` even if `p` is odd). -/
theorem singular_fixed_isModHomologySphere [Finite G] (hG : IsPGroup p G)
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ}
    (hS : IsSingularModHomologySphere p K.Realization n) :
    letI := realizationMulAction K G
    (IsEmpty (MulAction.fixedPoints G K.Realization) ∧ (p ≠ 2 → Odd n)) ∨
      ∃ r ≤ n, IsSingularModHomologySphere p (MulAction.fixedPoints G K.Realization) r ∧
        (p ≠ 2 → Even (n - r)) := by
  let _ := realizationMulAction K G
  obtain ⟨W, _, K', _, e, he, hK'⟩ := exists_regularModel K G
  let _ := orbitLinearOrder G W
  let _ := orbitQuotientLinearOrder G W
  have := isOrbitOrder_orbitLinearOrder G W
  have hS' := (isModHomologySphere_iff_of_equiv K' (homologyEquivOfModel (ZMod p) e)).mpr hS
  rcases fixed_isModHomologySphere _ rfl hG K'
      (smulStrictMonoOnFaces_of_isOrbitOrder IsRegularAction.conditionA') (hK' hK) hS' with
    ⟨hem, hpar⟩ | ⟨r, hr, hsph, hpar⟩
  · refine Or.inl ⟨?_, hpar⟩
    have := isEmpty_realization (fixedComplex G K')
    let _ := realizationMulAction K' G
    exact ((fixedRealizationHomeomorph K' G IsRegularAction.conditionA).trans
      (fixedPointsHomeomorph e he)).symm.toEquiv.isEmpty
  · exact Or.inr ⟨r, hr, (isModHomologySphere_iff_of_equiv _
      (fixedHomologyEquivOfModel (ZMod p) IsRegularAction.conditionA e he)).mp hsph, hpar⟩

/-- For a `p`-group acting simplicially on a finite-dimensional complex with mod `p` acyclic
realization, the fixed complex of a regular model is mod `p` acyclic. -/
theorem exists_regularModel_fixed_acyclic [Finite G] (hG : IsPGroup p G)
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) (hac : IsSingularModAcyclic p K.Realization) :
    letI := realizationMulAction K G
    ∃ (W : Type) (_ : MulAction G W) (K' : AbstractSimplicialComplex W)
      (_ : IsRegularAction K' G) (e : K'.Realization ≃ₜ K.Realization),
      (letI := realizationMulAction K' G; ∀ (g : G) x, e (g • x) = g • e x) ∧
      (letI := orbitLinearOrder G W; IsModHomologyDisk p (fixedComplex G K') ⊥ 0) := by
  let _ := realizationMulAction K G
  obtain ⟨W, _, K', _, e, he, hK'⟩ := exists_regularModel K G
  let _ := orbitLinearOrder G W
  let _ := orbitQuotientLinearOrder G W
  have := isOrbitOrder_orbitLinearOrder G W
  have hD := (isModHomologyDisk_bot_zero_iff_of_equiv K' (homologyEquivOfModel (ZMod p) e)).mpr hac
  obtain ⟨r, hr, hdisk, -⟩ := fixed_isModHomologyDisk _ rfl hG K' ⊥
    (smulStrictMonoOnFaces_of_isOrbitOrder IsRegularAction.conditionA') (hK' hK) hD
  obtain rfl : r = 0 := Nat.le_zero.mp hr
  rw [preFixedComplex_bot] at hdisk
  exact ⟨W, _, K', inferInstance, e, he, hdisk⟩

/-- **Smith's theorem on acyclic complexes in singular homology** (Bredon, Theorem III.5.2 for
`L = ∅`, the remark after (5.3), p. 131): if a `p`-group acts simplicially on a
finite-dimensional complex whose realization is mod `p` acyclic, then the fixed set `|K|^G` is
mod `p` acyclic. -/
theorem singular_fixed_isModAcyclic [Finite G] (hG : IsPGroup p G)
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) (hac : IsSingularModAcyclic p K.Realization) :
    letI := realizationMulAction K G
    IsSingularModAcyclic p (MulAction.fixedPoints G K.Realization) := by
  let _ := realizationMulAction K G
  obtain ⟨W, _, K', _, e, he, hdisk⟩ := exists_regularModel_fixed_acyclic K G hG hK hac
  let _ := orbitLinearOrder G W
  exact (isModHomologyDisk_bot_zero_iff_of_equiv _
    (fixedHomologyEquivOfModel (ZMod p) IsRegularAction.conditionA e he)).mp hdisk

/-- **The fixed-point theorem for `p`-groups**: a finite `p`-group acting simplicially on a
finite-dimensional complex whose realization is mod `p` acyclic (in singular homology) has a
fixed point in `|K|`. -/
theorem exists_fixedPoint_of_isPGroup [Finite G] (hG : IsPGroup p G)
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) (hac : IsSingularModAcyclic p K.Realization) :
    letI := realizationMulAction K G
    ∃ x : K.Realization, ∀ g : G, g • x = x := by
  let _ := realizationMulAction K G
  obtain ⟨W, _, K', _, e, he, hdisk⟩ := exists_regularModel_fixed_acyclic K G hG hK hac
  let _ := orbitLinearOrder G W
  let _ := realizationMulAction K' G
  obtain ⟨v⟩ := nonempty_of_isModHomologyDisk hdisk
  let y := fixedPointsHomeomorph e he
    (fixedRealizationHomeomorph K' G IsRegularAction.conditionA ((fixedComplex G K').vertex v))
  exact ⟨y.1, y.2⟩

/-- **Acyclic orbit spaces in singular homology** (Bredon, Theorem III.5.4): if a finite group
acts simplicially on a finite-dimensional complex whose realization is acyclic over the integers,
then the orbit space `|K|/G` is acyclic over the integers. -/
theorem singular_quotient_isAcyclic [Fintype G] (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    (hac : IsSingularAcyclic ℤ K.Realization) :
    letI := realizationMulAction K G
    IsSingularAcyclic ℤ (MulAction.orbitRel.Quotient G K.Realization) := by
  let _ := realizationMulAction K G
  obtain ⟨W, _, K', _, e, he, hK'⟩ := exists_regularModel K G
  let _ := orbitLinearOrder G W
  let _ := orbitQuotientLinearOrder G W
  have := isOrbitOrder_orbitLinearOrder G W
  have h := (isAcyclic_iff_of_equiv K' (homologyEquivOfModel ℤ e)).mpr hac
  exact (isAcyclic_iff_of_equiv _ (quotientHomologyEquivOfModel ℤ e he)).mp
    (isAcyclic_quotient (hK' hK) h)

end Forms

end TopComb.Smith
