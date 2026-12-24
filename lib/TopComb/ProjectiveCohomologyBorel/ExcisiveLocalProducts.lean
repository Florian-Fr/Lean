module

public import TopComb.ProjectiveCohomologyBorel.ExcisiveSecondPage

/-!
# Products on the second page for excisive pairs, with local coefficients

Let `G` be an arbitrary topological group. The second page of the Leray–Serre spectral sequence of
`(X, A)` is the cohomology of `BG` with coefficients in the system `H^q(X, A; k)` given by the
operation of `π₀(G)` (`TopComb.JoinBorel.localPageEquiv`). For an excisive pair `B₁`, `B₂` for `A₃`
the product `H^q(X₁, A₁; k) ⊗ H^{q'}(X₂, A₂; k) → H^{q + q'}(X₃, A₃; k)` is equivariant
(`TopComb.JoinBorel.excisiveFibreProduct_componentRepresentation`), and the product on the second
page is `(-1)^{q p'}` times the cup product with local coefficients
(`TopComb.JoinBorel.localPageEquiv_excisivePageProduct`).

References: T. tom Dieck, *Transformation Groups*, III.1, p. 182, and III.(1.5).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  TauCeti.LocalCoefficientSystem

namespace TopComb

variable {k : Type} [CommRing k]

namespace ChartSystem.Comparison

variable {P P' Q Q' : SSetPair.{0}} {Y : TopCat.{0}} {π : P.right ⟶ TopCat.toSSet.obj Y}
  {π' : P'.right ⟶ TopCat.toSSet.obj Y} {G : Type} {act' : G → (Q' ⟶ Q')}
  {S' : ChartSystem k π' act'} {Φ : P ⟶ P'} {φ : Q ⟶ Q'} {act : G → (Q ⟶ Q)}
  (C : S'.Comparison Φ φ π act) {q : ℕ} {L : LocalCoefficientSystem.{0, 0, 0} k Y}

/-- A system of local coefficients that represents the groups `H^q(Y', D'; k)` for the charts of
`(E', Z')` represents the isomorphic groups `H^q(Y, D; k)` for the charts of `(E, Z)`. -/
def localValues (V : S'.LocalValues q L) : C.chartSystem.LocalValues q L where
  equiv σ e h := (V.equiv σ e h).trans (LinearEquiv.ofBijective _ (C.bijective q))
  symm_valueClass hn σ e e' h h' x := by
    obtain ⟨x', hx'⟩ := C.exists_valueClass_eq hn x
    have key (e) (h : S'.proj.app _ e = σ) :
        ((V.equiv σ e h).trans (LinearEquiv.ofBijective _ (C.bijective q))).symm
          ((C.chart e).valueClass hn x) = (V.equiv σ e h).symm ((S'.chart e).valueClass hn x') := by
      rw [LinearEquiv.symm_apply_eq, hx', LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      rfl
    exact (key e h).trans ((V.symm_valueClass hn σ e e' h h' x').trans (key e' h').symm)
  equiv_map α σ e h h' y := congrArg (relPullback k φ q) (V.equiv_map α σ e h h' y)

/-- The comparison of the second pages is compatible with the isomorphisms with the cohomology with
local coefficients. -/
theorem localValues_secondPageEquiv (V : S'.LocalValues q L) (p : ℕ)
    (u : ((skeletalTower k π').spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    (C.localValues V).secondPageEquiv p
        (((skeletalSequenceMap k Φ C.comp_eq).hom 2 one_le_two).f ((p : ℤ), (q : ℤ)) u) =
      V.secondPageEquiv p u := by
  refine ((C.localValues V).secondPageEquiv_naturality V Φ C.comp_eq φ (𝟙 L)
    (fun e ↦ ⟨e, rfl, C.chart_comp e, fun _ ↦ rfl⟩) p u).trans ?_
  rw [cohomologyCoefficientMap_id]
  rfl

end ChartSystem.Comparison

namespace JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X₁ X₂ X₃ : Type}
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X₃] [MulAction G X₃] [ContinuousSMul G X₃]
  {A₁ : SubMulAction G X₁} {A₂ : SubMulAction G X₂} {A₃ B₁ B₂ : SubMulAction G X₃}
  (f₁ : EquivariantMap G X₃ X₁) (f₂ : EquivariantMap G X₃ X₂)
  (hf₁ : ∀ x ∈ B₁, f₁ x ∈ A₁) (hf₂ : ∀ x ∈ B₂, f₂ x ∈ A₂)

/-- **The product in the cohomology of the fibres is equivariant** for the operations of
`π₀(G)`. -/
theorem excisiveFibreProduct_componentRepresentation (h : IsFibreExcisive k B₁ B₂ A₃)
    {q q' Q : ℕ} (hQ : q + q' = Q) (a : G ⧸ Subgroup.pathComponentOne G)
    (v : pairCohomology A₁ k q) (w : pairCohomology A₂ k q') :
    excisiveFibreProduct f₁ f₂ hf₁ hf₂ h hQ (componentRepresentation A₁ k q a v)
        (componentRepresentation A₂ k q' a w) =
      componentRepresentation A₃ k Q a (excisiveFibreProduct f₁ f₂ hf₁ hf₂ h hQ v w) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  refine (bijective_relPullback_smallToFibre h Q).1 ?_
  rw [relPullback_excisiveFibreProduct]
  have hs {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
      {A : SubMulAction G X} (f : EquivariantMap G X₃ X) :
      TopCat.toSSet.map (TopCat.ofHom f.toContinuousMap) ≫ (singularSmul A g⁻¹).right =
        (smallFibreSmul B₁ B₂ g⁻¹).right ≫ TopCat.toSSet.map (TopCat.ofHom f.toContinuousMap) := by
    refine (smulPairMap_comp_toSSet (A := A₃) f g⁻¹).trans (congrArg (· ≫ _) ?_)
    exact congrArg TopCat.toSSet.map (TopPair.ofSubsetMap_fst _ _)
  have h₁ := PairProduct.relProduct_relPullback (m' := smallFibreProductMaps f₁ f₂ hf₁ hf₂)
    (m := smallFibreProductMaps f₁ f₂ hf₁ hf₂) (Φ₁ := singularSmul A₁ g⁻¹)
    (Φ₂ := singularSmul A₂ g⁻¹) (Φ₃ := smallFibreSmul B₁ B₂ g⁻¹) ⟨hs f₁, hs f₂⟩ hQ v w
  refine h₁.symm.trans ?_
  rw [← relPullback_excisiveFibreProduct f₁ f₂ hf₁ hf₂ h, ← relPullback_comp,
    (smallComparison h).comm, relPullback_comp]
  rfl

/-- **The pairing** `H^q(X₁, A₁; k) ⊗ H^{q'}(X₂, A₂; k) → H^{q + q'}(X₃, A₃; k)` of the systems of
local coefficients on `BG` for an excisive pair. -/
def excisiveSystemPairing (h : IsFibreExcisive k B₁ B₂ A₃) {q q' Q : ℕ} (hQ : q + q' = Q) :
    pairCohomologySystem A₁ k q ⊗ pairCohomologySystem A₂ k q' ⟶ pairCohomologySystem A₃ k Q :=
  componentSystemPairing (excisiveFibreProduct f₁ f₂ hf₁ hf₂ h hQ)
    (excisiveFibreProduct_componentRepresentation f₁ f₂ hf₁ hf₂ h hQ)

/-- **Products on the second page for excisive pairs.** For every topological group `G` the product
`E₂^{p,q}(X₁, A₁) × E₂^{p',q'}(X₂, A₂) → E₂^{p + p',q + q'}(X₃, A₃)` corresponds to `(-1)^{q p'}`
times the cup product `Hᵖ(BG; H^q(X₁, A₁; k)) × H^{p'}(BG; H^{q'}(X₂, A₂; k)) →
H^{p + p'}(BG; H^{q + q'}(X₃, A₃; k))` with local coefficients for the product in the cohomology of
the fibres. -/
theorem localPageEquiv_excisivePageProduct (h : IsFibreExcisive k B₁ B₂ A₃) {p p' R q q' Q : ℕ}
    (hR : p + p' = R) (hQ : q + q' = Q)
    (u : ((serreTower A₁ k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)))
    (v : ((serreTower A₂ k).spectralSequence.page 2).X ((p' : ℤ), (q' : ℤ))) :
    localPageEquiv A₃ k R Q (excisivePageProduct f₁ f₂ hf₁ hf₂ h 2 one_le_two hR hQ u v) =
      (-1 : ℤ) ^ (q * p') • localCupProduct (excisiveSystemPairing f₁ f₂ hf₁ hf₂ h hQ) hR
        (localPageEquiv A₁ k p q u) (localPageEquiv A₂ k p' q' v) := by
  refine ((smallComparison h).localValues_secondPageEquiv (pairCohomologyValues A₃ k Q) R _).symm
    |>.trans ?_
  refine (congrArg _ (smallPageEquiv_excisivePageProduct f₁ f₂ hf₁ hf₂ h 2 one_le_two hR hQ u
    v)).trans ?_
  exact ChartSystem.LocalValues.secondPageEquiv_pageProduct (V₁ := pairCohomologyValues A₁ k q)
    (V₂ := pairCohomologyValues A₂ k q')
    (V₃ := (smallComparison h).localValues (pairCohomologyValues A₃ k Q))
    (m := smallProductMaps f₁ f₂ hf₁ hf₂) (f := smallFibreProductMaps f₁ f₂ hf₁ hf₂)
    (μ := excisiveSystemPairing f₁ f₂ hf₁ hf₂ h hQ)
    (fun e ↦ ⟨e, e, rfl, rfl, borelChart_induced (A₃ := B₁) f₁ e,
      borelChart_induced (A₃ := B₁) f₂ e,
        fun _ _ ↦ relPullback_excisiveFibreProduct f₁ f₂ hf₁ hf₂ h hQ _ _⟩)
    (smallProductMaps_isOver f₁ f₂ hf₁ hf₂) hR u v

end JoinBorel

end TopComb
