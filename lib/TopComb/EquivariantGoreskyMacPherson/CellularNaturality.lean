module

public import TopComb.Shelling.Cohomology
public import TopComb.SpectralSequence.ReducedCells
public import TopComb.AcyclicCat.HallTheorem

/-!
# Naturality of cellular cohomology and of reduced cohomology

* `TopComb.EquivariantGM.cellCochainsHomologySingularEquiv_naturality`: the isomorphism of the
  cohomology of the cellular cochains of a simplicial set `X` with the singular cohomology of the
  realization `|X|` is natural in `X`.
* `TopComb.EquivariantGM.reducedMap`: the map `H̃ᵈ(Y; M) → H̃ᵈ(X; M)` of a map `X → Y` of
  simplicial sets.
* `TopComb.EquivariantGM.exists_toReduced`: the natural surjection `Hᵐ(X; M) → H̃ᵐ(X; M)`, `m ≥ 0`,
  whose kernel consists of the classes that come from a point.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Opposite Simplicial SSet

namespace TopComb.EquivariantGM

variable (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]

/-- The map of the cohomology of the cellular cochains that is induced by a map of simplicial
sets. -/
abbrev cellularMap {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ) :
    (cellCochains R M Y ⊥).homology n ⟶ (cellCochains R M X ⊥).homology n :=
  HomologicalComplex.homologyMap (cellCochainsMap R M f (B := ⊥) bot_le) n

/-- The cellular cochains as homomorphisms of the normalized chains, naturally. -/
theorem cellCochainsIso_naturality {X Y : SSet.{0}} (f : X ⟶ Y) :
    (TauCeti.ChainComplex.linearYonedaFunctor R (ModuleCat.of R M)).map
        (normalizedChainComplexMap f (ModuleCat.of R R)).op ≫ (cellCochainsIso R M X).hom =
      (cellCochainsIso R M Y).hom ≫ cellCochainsMap R M f (B := ⊥) bot_le := by
  ext n φ
  refine Subtype.ext (funext fun σ => ?_)
  have h := ι_normalizedChainComplexMap_f f (ModuleCat.of R R) σ
  change (X.ιNormalizedChainComplex σ ≫ (normalizedChainComplexMap f (ModuleCat.of R R)).f n ≫
      (show (Y.normalizedChainComplex (ModuleCat.of R R)).X n ⟶ ModuleCat.of R M from φ)) (1 : R) =
    (Y.ιNormalizedChainComplex (f.app _ σ) ≫
      (show (Y.normalizedChainComplex (ModuleCat.of R R)).X n ⟶ ModuleCat.of R M from φ)) (1 : R)
  rw [← h, Category.assoc]

/-- Two commutative squares with isomorphisms, on homology. -/
theorem homologyMap_apply_of_squares {ι : Type} {c : ComplexShape ι}
    {CX CY PX PY QX QY : HomologicalComplex (ModuleCat.{0} R) c} {iX : PX ≅ CX} {iY : PY ≅ CY}
    {f : CY ⟶ CX} {p : PY ⟶ PX} {q : QY ⟶ QX} {tX : PX ⟶ QX} {tY : PY ⟶ QY}
    (h₁ : p ≫ iX.hom = iY.hom ≫ f) (h₂ : p ≫ tX = tY ≫ q) (n : ι) (z : CY.homology n) :
    HomologicalComplex.homologyMap tX n (HomologicalComplex.homologyMap iX.inv n
        (HomologicalComplex.homologyMap f n z)) =
      HomologicalComplex.homologyMap q n (HomologicalComplex.homologyMap tY n
        (HomologicalComplex.homologyMap iY.inv n z)) := by
  have h₃ : f ≫ iX.inv = iY.inv ≫ p := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
  have h : f ≫ iX.inv ≫ tX = iY.inv ≫ tY ≫ q := by
    rw [← Category.assoc, h₃, Category.assoc, h₂]
  have h₄ := congrArg (HomologicalComplex.homologyMap · n) h
  simp only [HomologicalComplex.homologyMap_comp] at h₄
  exact ConcreteCategory.congr_hom h₄ z

/-- The isomorphism of the cohomology of the cellular cochains with the cohomology of all cochains
is natural. -/
theorem cellCochainsHomologyEquiv_naturality {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ)
    (z : (cellCochains R M Y ⊥).homology n) :
    cellCochainsHomologyEquiv R M X n (cellularMap R M f n z) =
      HomologicalComplex.homologyMap (SSet.cochainComplexMap (R := ModuleCat.of R R) (k := R)
        (M := ModuleCat.of R M) f) n (cellCochainsHomologyEquiv R M Y n z) := by
  refine homologyMap_apply_of_squares R (cellCochainsIso_naturality R M f) ?_ n z
  rw [HomotopyEquiv.linearYonedaFunctorMap_hom, HomotopyEquiv.linearYonedaFunctorMap_hom]
  have h := congrArg (fun u => (TauCeti.ChainComplex.linearYonedaFunctor (α := ℕ) R
    (ModuleCat.of R M)).map u.op) (toNormalizedChainComplex_normalizedChainComplexMap f
      (ModuleCat.of R R))
  exact h

/-- **Cellular and singular cohomology, naturally**: the isomorphism of the cohomology of the
cellular cochains of a simplicial set with the singular cohomology of its realization is natural. -/
theorem cellCochainsHomologySingularEquiv_naturality {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ)
    (z : (cellCochains R M Y ⊥).homology n) :
    cellCochainsHomologySingularEquiv R M X n (cellularMap R M f n z) =
      TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R M)
        (SSet.toTop.map f) n (cellCochainsHomologySingularEquiv R M Y n z) := by
  let iX := GluingData.singularCohomologyIsoSSet R M X n
  let iY := GluingData.singularCohomologyIsoSSet R M Y n
  change iX.inv (cellCochainsHomologyEquiv R M X n (cellularMap R M f n z)) =
    TopCat.singularCohomologyMap (SSet.toTop.map f) n (iY.inv (cellCochainsHomologyEquiv R M Y n z))
  rw [cellCochainsHomologyEquiv_naturality]
  have h := GluingData.singularCohomologyIsoSSet_naturality R M f n
  have h' : HomologicalComplex.homologyMap (SSet.cochainComplexMap (R := ModuleCat.of R R) (k := R)
      (M := ModuleCat.of R M) f) n ≫ iX.inv =
      iY.inv ≫ TopCat.singularCohomologyMap (SSet.toTop.map f) n := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom h' _

/-! ### Reduced cohomology -/

/-- The map `H̃ᵈ(Y; M) → H̃ᵈ(X; M)` of the reduced cohomology of the cellular cochains that is
induced by a map `X → Y` of simplicial sets. -/
def reducedMap {X Y : SSet.{0}} (f : X ⟶ Y) (d : ℤ) :
    augCellCohomology R M Y d →ₗ[R] augCellCohomology R M X d :=
  (HomologicalComplex.homologyMap
    (extendMap (augCellCochainsMap R M f) ComplexShape.embeddingUpNat) (d + 1)).hom

theorem augCellCohomologyNatEquiv_reducedMap {X Y : SSet.{0}} (f : X ⟶ Y) {d : ℤ} {n : ℕ}
    (h : d + 1 = n) (z : augCellCohomology R M Y d) :
    augCellCohomologyNatEquiv R M X h (reducedMap R M f d z) =
      HomologicalComplex.homologyMap (augCellCochainsMap R M f) n
        (augCellCohomologyNatEquiv R M Y h z) :=
  ConcreteCategory.congr_hom (extendHomologyIso_hom_naturality (augCellCochainsMap R M f)
    ComplexShape.embeddingUpNat (h.symm : (n : ℤ) = d + 1)) z

/-- A linear map that vanishes on the kernel of a surjective map factors through it. -/
theorem exists_factor {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] (π : A →ₗ[R] B) (hπ : Function.Surjective π)
    (q : A →ₗ[R] C) (h : ∀ a, π a = 0 → q a = 0) : ∃ T : B →ₗ[R] C, ∀ a, T (π a) = q a := by
  refine ⟨(LinearMap.ker π).liftQ q (fun a ha => h a ha) ∘ₗ
    (π.quotKerEquivOfSurjective hπ).symm.toLinearMap, fun a => ?_⟩
  have : (π.quotKerEquivOfSurjective hπ).symm (π a) = Submodule.Quotient.mk a := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, this]
  rfl

/-- **From cohomology to reduced cohomology**: for `m ≥ 0` there are surjective homomorphisms
`Hᵐ(X; M) → H̃ᵐ(X; M)`, natural in the simplicial set `X`, whose kernel consists of the classes that
come from a point. -/
theorem exists_toReduced (m : ℕ) :
    ∃ T : ∀ X : SSet.{0}, (cellCochains R M X ⊥).homology m →ₗ[R] augCellCohomology R M X m,
      (∀ X, Function.Surjective (T X)) ∧
      (∀ (X Y : SSet.{0}) (f : X ⟶ Y) (z : (cellCochains R M Y ⊥).homology m),
        T X (cellularMap R M f m z) = reducedMap R M f m (T Y z)) ∧
      ∀ (X : SSet.{0}) (f : X ⟶ nerve PUnit.{1}) (z : (cellCochains R M X ⊥).homology m),
        T X z = 0 ↔ ∃ c, z = cellularMap R M f m c := by
  have hn : (ComplexShape.up ℕ).next m = m + 1 := CochainComplex.next _ _
  have hn' : (ComplexShape.up ℕ).next (m + 1) = m + 2 := CochainComplex.next _ _
  have hp' : (ComplexShape.up ℕ).prev (m + 1) = m := CochainComplex.prev_nat_succ _
  let π := fun X : SSet.{0} => (cellCochains R M X ⊥).moduleCatKerHomologyClass hn
  have hπ : ∀ X, Function.Surjective (π X) := fun X =>
    (cellCochains R M X ⊥).moduleCatKerHomologyClass_surjective hn
  let q := fun X : SSet.{0} => (augCellCochains R M X).moduleCatKerHomologyClass hn'
  have hq : ∀ X, Function.Surjective (q X) := fun X =>
    (augCellCochains R M X).moduleCatKerHomologyClass_surjective hn'
  have hqz : ∀ X z, q X z = 0 ↔ ∃ y, (augCellCochains R M X).d m (m + 1) y = z.1 := fun X z =>
    kerHomologyClass_eq_zero_iff (augCellCochains R M X) hp' hn' z
  -- a cycle that is a boundary is a boundary in the augmented complex
  have h₀ : ∀ X z, π X z = 0 → q X z = 0 := by
    intro X z hz
    cases m with
    | zero =>
      obtain ⟨y, hy⟩ := (kerHomologyClass_eq_zero_iff (cellCochains R M X ⊥)
        CochainComplex.prev_nat_zero hn z).1 hz
      have hz0 : z = 0 := Subtype.ext (hy.symm.trans (by
        rw [(cellCochains R M X ⊥).shape 0 0 (by simp)]
        rfl))
      rw [hz0]
      exact map_zero (q X)
    | succ k =>
      obtain ⟨y, hy⟩ := (kerHomologyClass_eq_zero_iff (cellCochains R M X ⊥)
        (CochainComplex.prev_nat_succ k) hn z).1 hz
      exact (hqz X z).2 ⟨y, hy⟩
  choose T hT using fun X => exists_factor R (π X) (hπ X) (q X) (h₀ X)
  let e := fun X : SSet.{0} => augCellCohomologyNatEquiv R M X
    (show ((m : ℤ) + 1 : ℤ) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl)
  refine ⟨fun X => (e X).symm.toLinearMap ∘ₗ T X, fun X => (e X).symm.surjective.comp fun y => ?_,
    fun X Y f z => ?_, fun X f z => ?_⟩
  · obtain ⟨z, rfl⟩ := hq X y
    exact ⟨π X z, hT X z⟩
  · obtain ⟨z, rfl⟩ := hπ Y z
    refine (e X).injective ?_
    change (e X) ((e X).symm (T X _)) = (e X) (reducedMap R M f m ((e Y).symm (T Y (π Y z))))
    rw [LinearEquiv.apply_symm_apply]
    refine Eq.trans ?_ (augCellCohomologyNatEquiv_reducedMap R M f _ _).symm
    change _ = HomologicalComplex.homologyMap (augCellCochainsMap R M f) (m + 1)
      ((e Y) ((e Y).symm (T Y (π Y z))))
    rw [LinearEquiv.apply_symm_apply, hT]
    refine (congrArg (T X) (HomologicalComplex.homologyMap_moduleCatKerHomologyClass hn
      (cellCochainsMap R M f (B := ⊥) bot_le) z)).trans ((hT X _).trans ?_)
    exact (HomologicalComplex.homologyMap_moduleCatKerHomologyClass hn'
      (augCellCochainsMap R M f) z).symm
  · obtain ⟨z, rfl⟩ := hπ X z
    change (e X).symm (T X (π X z)) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, hT]
    let P := nerve PUnit.{1}
    have hmap : ∀ w, cellularMap R M f m (π P w) = π X
        ⟨(cellCochainsMap R M f (B := ⊥) bot_le).f m w,
        HomologicalComplex.Hom.d_apply_eq_zero_of_d_apply_eq_zero _ _ _ _ w.2⟩ := fun w =>
      HomologicalComplex.homologyMap_moduleCatKerHomologyClass hn _ w
    refine (hqz X z).trans ⟨?_, ?_⟩
    · rintro ⟨y, hy⟩
      cases m with
      | zero =>
        have hw : (cellCochains R M P ⊥).d 0 1 (cellAugmentation R M P y) = 0 :=
          ConcreteCategory.congr_hom (cellAugmentation_comp_d R M P) y
        refine ⟨π P ⟨cellAugmentation R M P y, hw⟩, ?_⟩
        rw [hmap]
        exact congrArg (π X) (Subtype.ext hy.symm)
      | succ k =>
        refine ⟨0, ?_⟩
        rw [map_zero]
        exact (kerHomologyClass_eq_zero_iff (cellCochains R M X ⊥)
          (CochainComplex.prev_nat_succ k) hn z).2 ⟨y, hy⟩
    · rintro ⟨c, hc⟩
      obtain ⟨w, rfl⟩ := hπ P c
      rw [hmap] at hc
      refine (hqz X z).1 ((hT X z).symm.trans ((congrArg (T X) hc).trans ((hT X _).trans
        ((hqz X _).2 ?_))))
      cases m with
      | zero =>
        let σ₀ : P _⦋0⦌ := nerveEquiv.symm PUnit.unit
        refine ⟨fun _ => (w.1 : cellFunctions R M P ⊥ 0).1 σ₀, Subtype.ext (funext fun σ => ?_)⟩
        refine congrArg (w.1 : cellFunctions R M P ⊥ 0).1 (nerveEquiv.injective ?_)
        exact Subsingleton.elim _ _
      | succ k =>
        have h0 : w.1 = 0 := Subtype.ext (funext fun σ => by
          refine (w.1 : cellFunctions R M P ⊥ (k + 1)).2.1 σ ?_
          by_contra hσ
          have := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono σ).1 hσ
          exact (this (Fin.zero_lt_one (n := k))).ne (Subsingleton.elim _ _))
        refine ⟨0, ?_⟩
        rw [map_zero]
        exact (congrArg ((cellCochainsMap R M f (B := ⊥) bot_le).f (k + 1)) h0).trans
          (map_zero _) |>.symm

end TopComb.EquivariantGM
