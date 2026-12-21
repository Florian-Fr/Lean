module

public import TauCeti.AlgebraicTopology.Cellular.Permutation
public import TauCeti.AlgebraicTopology.Cellular.Equivariant
public import TauCeti.RepresentationTheory.FreeOfBasis
public import Mathlib.CategoryTheory.Abelian.Ext
public import TopComb.GCW.ClassicalCW

/-!
# Equivariant cellular chains and cochains of relative `G`-complexes

T. tom Dieck, *Transformation Groups*, II §3 (pp. 111–113), for a discrete group `G`. Let
`(X, A)` be a relative `G`-complex (`TopComb.RelGCWComplex`) with skeleta `Xₙ`.

* (3.1) The cellular chain complex `Hₙ(Xₙ, Xₙ₋₁) ← Hₙ₊₁(Xₙ₊₁, Xₙ)` (singular homology, the
  differential the connecting morphism of the triple `(Xₙ₊₁, Xₙ, Xₙ₋₁)`), with `G` acting through
  the translations, is a chain complex of representations
  (`TopComb.RelGCWComplex.cellularChains`). It is the cellular chain complex of the classical CW
  structure `TopComb.RelGCWComplex.toRelCWComplex` with the same skeleta, so all of TauCeti's
  cellular homology applies to it.
* p. 113: the translation by `g` sends the basis vector of the ordinary cell `(j, qH_j)` to that
  of `(j, gqH_j)` (`TopComb.RelGCWComplex.cellularChains_basis`); for a complex with free action on
  `X ∖ A` the chain group is therefore the free `R[G]`-module on the `n`-cells
  (`TopComb.RelGCWComplex.cellularChainsIsoFree`), and an equivariant cochain is a function on
  the `n`-cells (`TopComb.RelGCWComplex.cellularCochainsEquiv`).
* (3.2), (3.3) The equivariant cochains `C^n_G(X, A; M) = Hom_G(Cₙ(X, A), M)`
  (`TopComb.RelGCWComplex.cellularCochains`) and their cohomology `𝔥ⁿ_G(X, A; M)`
  (`TopComb.RelGCWComplex.cellularCohomology`), which vanishes in dimensions without cells
  (`TopComb.RelGCWComplex.isZero_cellularCohomology_of_isEmpty`).
* (3.5) An equivariant cellular map of relative `G`-complexes induces a map of equivariant
  cellular chains (`TopComb.RelGCWComplex.cellularChainsMap`), hence of cochains and cohomology
  (`TopComb.RelGCWComplex.cellularCohomologyMap`).

For a discrete group the identity component `G₀` is trivial, so the book's `ℤ[G/G₀]`-modules are
`ℤ[G]`-modules; coefficients are taken in a commutative ring `R` (the book: `R = ℤ`).

The first section is the relative version of TauCeti's `TauCeti.cellularActionComplex` (which is
stated for absolute CW complexes): a family of cellular self-maps of a relative CW complex
satisfying the action laws makes its cellular chain complex a complex of representations.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex Metric

universe u

namespace TopComb

section RelativeAction

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  {G : Type u} [Monoid G] (ρ : G → (TopCat.of C ⟶ TopCat.of C))
  (hcell : ∀ g, TauCeti.IsCellular C C (ρ g))
  (hone : ρ 1 = 𝟙 _) (hmul : ∀ g h, ρ (g * h) = ρ h ≫ ρ g)
  (R : Type u) [Ring R]

/-- The representation induced on cellular chains of a relative CW complex by a cellular
action. -/
def relCellularActionRepresentation (n : ℕ) :
    Representation R G (TauCeti.cellularChainGroup C (ModuleCat.of R R) n : ModuleCat R) where
  toFun g := (TauCeti.cellularChainGroupMap C C (hcell g) (ModuleCat.of R R) n).hom
  map_one' := by
    simp only [hone, TauCeti.cellularChainGroupMap_id, ModuleCat.hom_id]
    rfl
  map_mul' g h := by
    simpa only [hmul, ModuleCat.hom_comp, Module.End.mul_eq_comp] using
      congrArg ModuleCat.Hom.hom
        (TauCeti.cellularChainGroupMap_comp C C (hcell h) C (hcell g) (ModuleCat.of R R) n)

@[simp]
theorem relCellularActionRepresentation_apply (n : ℕ) (g : G) :
    relCellularActionRepresentation C ρ hcell hone hmul R n g =
      (TauCeti.cellularChainGroupMap C C (hcell g) (ModuleCat.of R R) n).hom := rfl

/-- The cellular differential as a morphism of representations. -/
def relCellularActionDifferential (n : ℕ) :
    Rep.of (relCellularActionRepresentation C ρ hcell hone hmul R (n + 1)) ⟶
      Rep.of (relCellularActionRepresentation C ρ hcell hone hmul R n) :=
  Rep.ofHom
    { toLinearMap := (TauCeti.cellularDifferential C (ModuleCat.of R R) n).hom
      isIntertwining' g := by
        simpa only [relCellularActionRepresentation_apply, ModuleCat.hom_comp] using
          congrArg ModuleCat.Hom.hom
            (TauCeti.cellularChainGroupMap_comp_cellularDifferential C C (hcell g)
              (ModuleCat.of R R) n) }

/-- The cellular chains of a relative CW complex with a cellular monoid action, as a chain complex
of representations. -/
def relCellularActionComplex : ChainComplex (Rep R G) ℕ :=
  ChainComplex.of (fun n ↦ Rep.of (relCellularActionRepresentation C ρ hcell hone hmul R n))
    (relCellularActionDifferential C ρ hcell hone hmul R) fun n ↦ by
      ext x
      exact ConcreteCategory.congr_hom
        (TauCeti.cellularDifferential_comp_cellularDifferential C (ModuleCat.of R R) n) x

theorem relCellularActionComplex_X (n : ℕ) :
    (relCellularActionComplex C ρ hcell hone hmul R).X n =
      Rep.of (relCellularActionRepresentation C ρ hcell hone hmul R n) := rfl

theorem relCellularActionComplex_d (n : ℕ) :
    (relCellularActionComplex C ρ hcell hone hmul R).d (n + 1) n =
      relCellularActionDifferential C ρ hcell hone hmul R n :=
  ChainComplex.of_d (V := Rep R G)
    (fun n ↦ Rep.of (relCellularActionRepresentation C ρ hcell hone hmul R n))
    (relCellularActionDifferential C ρ hcell hone hmul R) n

end RelativeAction

namespace RelGCWComplex

variable {G X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{u, u} G C D) (R : Type u) [CommRing R]

/-- Translation by `g`, as a self-map of the complex. -/
def smulHom (g : G) : TopCat.of C ⟶ TopCat.of C :=
  TopCat.ofHom ⟨fun x ↦ ⟨g • x.1, K.smul_mem g x.2⟩,
    ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩

omit [DiscreteTopology G] [T2Space X] in
@[simp] theorem coe_smulHom_apply (g : G) (x : C) : ((K.smulHom g x : C) : X) = g • (x : X) :=
  rfl

theorem isCellular_smulHom (g : G) :
    letI := K.toRelCWComplex
    TauCeti.IsCellular C C (K.smulHom g) := by
  let := K.toRelCWComplex
  intro n x hx
  change g • (x : X) ∈ (Topology.RelCWComplex.skeletonLT C (n : ℕ∞) : Set X)
  change (x : X) ∈ (Topology.RelCWComplex.skeletonLT C (n : ℕ∞) : Set X) at hx
  rw [K.coe_skeletonLT_toRelCWComplex] at hx ⊢
  exact K.smul_mem_skeletonLT g hx

omit [DiscreteTopology G] [T2Space X] in
theorem smulHom_one : K.smulHom 1 = 𝟙 _ := by
  ext x
  exact one_smul G (x : X)

omit [DiscreteTopology G] [T2Space X] in
theorem smulHom_mul (g h : G) : K.smulHom (g * h) = K.smulHom h ≫ K.smulHom g := by
  ext x
  exact mul_smul g h (x : X)

/-- **tom Dieck II(3.1).** The cellular chain complex `Hₙ(Xₙ, Xₙ₋₁)` of a relative `G`-complex,
as a chain complex of representations of `G` over `R`. -/
def cellularChains : ChainComplex (Rep R G) ℕ :=
  letI := K.toRelCWComplex
  relCellularActionComplex C K.smulHom K.isCellular_smulHom K.smulHom_one K.smulHom_mul R

/-- The cellular chain group in degree `n` is the relative singular homology of the classical
skeletal pair, which is the pair `(Xₙ, Xₙ₋₁)` of skeleta of `K`
(`TopComb.RelGCWComplex.coe_skeletonLT_toRelCWComplex`). -/
theorem cellularChains_X (n : ℕ) :
    letI := K.toRelCWComplex
    ((K.cellularChains R).X n : Type u) =
      (TauCeti.cellularChainGroup C (ModuleCat.of R R) n : ModuleCat R) := rfl

theorem cellularChains_ρ (n : ℕ) (g : G) :
    letI := K.toRelCWComplex
    ((K.cellularChains R).X n).ρ g =
      (TauCeti.cellularChainGroupMap C C (K.isCellular_smulHom g) (ModuleCat.of R R) n).hom :=
  rfl

/-- The differential of the equivariant cellular chain complex is the cellular differential, the
connecting morphism of the triple `(Xₙ₊₁, Xₙ, Xₙ₋₁)`. -/
theorem cellularChains_d (n : ℕ) :
    letI := K.toRelCWComplex
    (K.cellularChains R).d (n + 1) n = relCellularActionDifferential C K.smulHom
      K.isCellular_smulHom K.smulHom_one K.smulHom_mul R n :=
  letI := K.toRelCWComplex
  relCellularActionComplex_d C _ _ _ _ R n

theorem cellularChains_d_hom (n : ℕ) :
    letI := K.toRelCWComplex
    ((K.cellularChains R).d (n + 1) n).hom.toLinearMap =
      (TauCeti.cellularDifferential C (ModuleCat.of R R) n).hom := by
  let := K.toRelCWComplex
  rw [cellularChains_d]
  rfl

/-- The cellular basis of `Cₙ(X, A)`: one vector for each ordinary cell `(j, gH_j)` (tom Dieck,
p. 113: the images of the generator of `Hₙ(Dⁿ, Sⁿ⁻¹)` under the characteristic maps). -/
def cellularBasis (n : ℕ) : Module.Basis (K.OrdCell n) R ((K.cellularChains R).X n) :=
  letI := K.toRelCWComplex
  TauCeti.cellularChainBasis C R n

/-- **tom Dieck p. 113.** Translation by `g` carries the basis vector of the ordinary cell
`(j, qH_j)` to that of `(j, gqH_j)`. -/
theorem cellularChains_basis (n : ℕ) (g : G) (i : K.OrdCell n) :
    ((K.cellularChains R).X n).ρ g (K.cellularBasis R n i) =
      K.cellularBasis R n ⟨i.1, g • i.2⟩ := by
  let := K.toRelCWComplex
  rw [cellularChains_ρ]
  exact TauCeti.cellularChainGroupMap_cellularChainBasis C C (K.isCellular_smulHom g) R
    fun x _ _ ↦ (K.cells n).smul_ordMap g i x

/-- For a cell with trivial isotropy group, `g ↦ gH_j` is a bijection `G ≃ G/H_j`. -/
def ordCellEquivOfFree (n : ℕ) (hfree : ∀ j, K.isotropy n j = ⊥) :
    (Σ _ : K.cell n, G) ≃ K.OrdCell n :=
  Equiv.sigmaCongrRight fun j ↦ Equiv.ofBijective (fun g : G ↦ (g : G ⧸ K.isotropy n j))
    ⟨fun g g' h ↦ by
      have := QuotientGroup.eq.1 h
      rw [hfree j, Subgroup.mem_bot, inv_mul_eq_one] at this
      exact this, QuotientGroup.mk_surjective⟩

/-- **tom Dieck p. 113.** For a relative `G`-complex with free action on `X ∖ A` (all isotropy
groups of cells trivial), the cellular chain group `Cₙ(X, A)` is the free representation on the
`n`-cells: the generator of the cell `j` and the element `g` is the basis vector of the ordinary
cell `(j, gH_j)`. -/
def cellularChainsIsoFree (n : ℕ) (hfree : ∀ j, K.isotropy n j = ⊥) :
    Rep.free R G (K.cell n) ≅ (K.cellularChains R).X n :=
  Rep.mkIso (((K.cellularChains R).X n).ρ.freeEquivOfBasis (K.cellularBasis R n)
    (K.ordCellEquivOfFree n hfree) fun g h i ↦ by
      rw [K.cellularChains_basis]
      rfl)

/-- **tom Dieck II(3.2).** The equivariant cellular cochains `C^n_G(X, A; M) = Hom_G(Cₙ, M)`, a
cochain complex of `R`-modules. -/
def cellularCochains (M : Rep R G) : CochainComplex (ModuleCat R) ℕ :=
  (K.cellularChains R).linearYonedaObj R M

/-- **tom Dieck II(3.3).** The equivariant cellular cohomology `𝔥ⁿ_G(X, A; M)`. -/
def cellularCohomology (M : Rep R G) (n : ℕ) : ModuleCat R :=
  (K.cellularCochains R M).homology n

/-- **tom Dieck p. 113.** For a relative `G`-complex with free action on `X ∖ A`, an equivariant
`n`-cochain is a function on the `n`-cells with values in `M`. -/
def cellularCochainsEquiv (M : Rep R G) (n : ℕ) (hfree : ∀ j, K.isotropy n j = ⊥) :
    (K.cellularCochains R M).X n ≃ₗ[R] (K.cell n → M) :=
  (Linear.homCongr R (K.cellularChainsIsoFree R n hfree).symm (Iso.refl M)).trans
    (Rep.freeLiftLEquiv R G (K.cell n) M)

/-- In a degree without cells, the cellular chain group vanishes. -/
theorem isZero_cellularChains_X_of_isEmpty (n : ℕ) [IsEmpty (K.cell n)] :
    IsZero ((K.cellularChains R).X n) := by
  let := K.toRelCWComplex
  have : IsEmpty (Topology.RelCWComplex.cell C n) :=
    inferInstanceAs (IsEmpty (Σ j : K.cell n, _))
  have h := TauCeti.isZero_cellularChainGroup (C := C) (R := ModuleCat.of R R) (n := n)
  have hs : Subsingleton (TauCeti.cellularChainGroup C (ModuleCat.of R R) n : ModuleCat R) :=
    ModuleCat.subsingleton_of_isZero h
  rw [IsZero.iff_id_eq_zero]
  ext x
  exact hs.elim _ _

/-- **tom Dieck p. 113.** `𝔥ⁿ_G(X, A; M) = 0` if `(X, A)` has no `n`-cells. -/
theorem isZero_cellularCohomology_of_isEmpty (M : Rep R G) (n : ℕ) [IsEmpty (K.cell n)] :
    IsZero (K.cellularCohomology R M n) := by
  have h0 : IsZero ((K.cellularCochains R M).X n) := by
    rw [IsZero.iff_id_eq_zero]
    ext f
    exact ((K.isZero_cellularChains_X_of_isEmpty R n).eq_of_src f 0)
  exact (HomologicalComplex.ExactAt.of_isZero h0).isZero_homology

section Functoriality

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  {C' D' : Set Y} (L : RelGCWComplex.{u, u} G C' D')

/-- An equivariant map `C → C'` which is cellular: it carries each skeleton `Xₙ` into `Yₙ`. -/
structure CellularGMap where
  /-- The underlying map. -/
  toFun : C(C, C')
  map_smul : ∀ (g : G) (x : C), (toFun (K.smulHom g x) : Y) = g • (toFun x : Y)
  mapsTo_skeletonLT : ∀ n (x : C), (x : X) ∈ K.skeletonLT n → (toFun x : Y) ∈ L.skeletonLT n

variable {K L}

theorem CellularGMap.isCellular (f : CellularGMap K L) :
    letI := K.toRelCWComplex
    letI := L.toRelCWComplex
    TauCeti.IsCellular C C' (TopCat.ofHom f.toFun) := by
  let := K.toRelCWComplex
  let := L.toRelCWComplex
  intro n x hx
  change (f.toFun x : Y) ∈ (Topology.RelCWComplex.skeletonLT C' (n : ℕ∞) : Set Y)
  change (x : X) ∈ (Topology.RelCWComplex.skeletonLT C (n : ℕ∞) : Set X) at hx
  rw [K.coe_skeletonLT_toRelCWComplex] at hx
  rw [L.coe_skeletonLT_toRelCWComplex]
  exact f.mapsTo_skeletonLT n x hx

/-- **tom Dieck II(3.5).** An equivariant cellular map induces a map of equivariant cellular
chain complexes. -/
def cellularChainsMapApp (f : CellularGMap K L) (n : ℕ) :
    (K.cellularChains R).X n ⟶ (L.cellularChains R).X n :=
  letI := K.toRelCWComplex
  letI := L.toRelCWComplex
  Rep.ofHom
    { toLinearMap := (TauCeti.cellularChainGroupMap C C' f.isCellular (ModuleCat.of R R) n).hom
      isIntertwining' g := by
        change (TauCeti.cellularChainGroupMap C C' f.isCellular (ModuleCat.of R R) n).hom ∘ₗ
            (TauCeti.cellularChainGroupMap C C (K.isCellular_smulHom g) (ModuleCat.of R R) n).hom
            = (TauCeti.cellularChainGroupMap C' C' (L.isCellular_smulHom g)
              (ModuleCat.of R R) n).hom ∘ₗ
            (TauCeti.cellularChainGroupMap C C' f.isCellular (ModuleCat.of R R) n).hom
        rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
          ← TauCeti.cellularChainGroupMap_comp, ← TauCeti.cellularChainGroupMap_comp]
        congr 2
        ext x
        exact f.map_smul g x }

theorem cellularChainsMapApp_hom (f : CellularGMap K L) (n : ℕ) :
    letI := K.toRelCWComplex
    letI := L.toRelCWComplex
    (cellularChainsMapApp R f n).hom.toLinearMap =
      (TauCeti.cellularChainGroupMap C C' f.isCellular (ModuleCat.of R R) n).hom := rfl

/-- **tom Dieck II(3.5).** An equivariant cellular map induces a map of equivariant cellular
chain complexes. -/
def cellularChainsMap (f : CellularGMap K L) : K.cellularChains R ⟶ L.cellularChains R where
  f := cellularChainsMapApp R f
  comm' i j hij := by
    let := K.toRelCWComplex
    let := L.toRelCWComplex
    obtain rfl : i = j + 1 := hij.symm
    refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
    dsimp only
    rw [Rep.hom_comp_toLinearMap, Rep.hom_comp_toLinearMap, cellularChainsMapApp_hom,
      cellularChainsMapApp_hom, cellularChains_d_hom, cellularChains_d_hom]
    exact congrArg ModuleCat.Hom.hom
      (TauCeti.cellularChainGroupMap_comp_cellularDifferential C C' f.isCellular
        (ModuleCat.of R R) j)

/-- **tom Dieck II(3.5).** The induced map of equivariant cochains `f^♯ : C_G(Y, B; M) →
C_G(X, A; M)`. -/
def cellularCochainsMap (f : CellularGMap K L) (M : Rep R G) :
    L.cellularCochains R M ⟶ K.cellularCochains R M :=
  (HomologicalComplex.unopFunctor (ModuleCat R) (ComplexShape.down ℕ)).map
    ((((linearYoneda R (Rep R G)).obj M).rightOp.mapHomologicalComplex _).map
      (cellularChainsMap R f)).op

/-- **tom Dieck II(3.5).** The induced map `f^* : 𝔥ⁿ_G(Y, B; M) → 𝔥ⁿ_G(X, A; M)`. -/
def cellularCohomologyMap (f : CellularGMap K L) (M : Rep R G) (n : ℕ) :
    L.cellularCohomology R M n ⟶ K.cellularCohomology R M n :=
  HomologicalComplex.homologyMap (cellularCochainsMap R f M) n

end Functoriality

end RelGCWComplex

end TopComb
