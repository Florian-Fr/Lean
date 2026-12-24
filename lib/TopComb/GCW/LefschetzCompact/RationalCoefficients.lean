module

public import TopComb.GCW.LefschetzCompact.Rationalization
public import TopComb.EulerCharacteristic.Basic
public import TopComb.Cech.Finitistic

@[expose] public section

/-!
# Čech cohomology with rational coefficients

For a compact space `X` and a subset `A` the groups `Ȟⁿ(X, A; ℚ)` are the rationalizations of the
groups `Ȟⁿ(X, A; ℤ)`:

* `Cech.toRational`: the natural map `Ȟⁿ(X, A; ℤ) → Ȟⁿ(X, A; ℚ)`, the colimit of the maps that
  extend integral cochains of the nerves `ℚ`-linearly;
* `Cech.isRationalIso_toRational`: its kernel and its cokernel are torsion groups. The nerve of a
  finite covering has finitely many cells, so that a rational cochain has a nonzero multiple with
  integral values, and the finite coverings are cofinal;
* `Cech.finrank_cohomology_rat`, `Cech.gradedFG_cohomology_rat`,
  `Cech.eulerChar_eq_gradedEulerChar_rat`: hence `dim_ℚ Ȟⁿ(X, A; ℚ)` is the rank of `Ȟⁿ(X, A; ℤ)`,
  and `χ(X, A)` can be computed with rational coefficients.
-/

noncomputable section

open Set CategoryTheory Limits AbstractSimplicialComplex

universe u

namespace TopComb.Cech

attribute [local instance 2000] ModuleCat.instLinear
attribute [local instance 2000] ModuleCat.isModule

/-- Restriction of scalars from `ℚ` to `ℤ`. -/
abbrev restrictRat : ModuleCat.{u} ℚ ⥤ ModuleCat.{u} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom ℚ)

/-- **Rational coefficients** `ℚ`, in the universe of the cochains of the nerves. -/
abbrev ratCoeff : ModuleCat.{u} ℚ :=
  Smith.fieldCoeff.{0, u} ℚ

section Chains

variable {ι κ : Type u} {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}

/-- The inclusion `C_n(K, L; ℤ) → C_n(K, L; ℚ)`. -/
def ratChain (n : ℕ) : Smith.RelChain K L ℤ n →+ Smith.RelChain K L ℚ n :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)

theorem ratChain_apply (n : ℕ) (x : Smith.RelChain K L ℤ n) (c : Smith.RelCell K L n) :
    ratChain n x c = ((x c : ℤ) : ℚ) :=
  rfl

theorem ratChain_single {n : ℕ} (c : Smith.RelCell K L n) (r : ℤ) :
    ratChain n (Finsupp.single c r) = Finsupp.single c (r : ℚ) :=
  Finsupp.mapRange_single (hf := map_zero _)

/-- Two rational cochains that agree on integral chains are equal. -/
theorem ratChain_hom_ext {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    {φ ψ : Smith.RelChain K L ℚ n →ₗ[ℚ] V}
    (h : ∀ x : Smith.RelChain K L ℤ n, φ (ratChain n x) = ψ (ratChain n x)) : φ = ψ :=
  Finsupp.lhom_ext' fun c => LinearMap.ext_ring (by
    have := h (Finsupp.single c 1)
    rwa [ratChain_single, Int.cast_one] at this)

/-- The `ℚ`-linear extension of an integral cochain. -/
def ratCochain {n : ℕ} (φ : Smith.RelChain K L ℤ n →ₗ[ℤ] ULift.{u} ℤ) :
    Smith.RelChain K L ℚ n →ₗ[ℚ] ULift.{u} ℚ :=
  Finsupp.linearCombination ℚ fun c => ULift.up ((φ (Finsupp.single c 1)).down : ℚ)

/-- The extension of an integral cochain has its values on integral chains. -/
theorem ratCochain_ratChain {n : ℕ} (φ : Smith.RelChain K L ℤ n →ₗ[ℤ] ULift.{u} ℤ)
    (x : Smith.RelChain K L ℤ n) : ratCochain φ (ratChain n x) = ULift.up ((φ x).down : ℚ) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, ULift.zero_down, Int.cast_zero]; rfl
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    exact ULift.ext (by simp)
  | single c r =>
    rw [ratChain_single, ratCochain, Finsupp.linearCombination_single,
      show Finsupp.single c r = r • Finsupp.single c (1 : ℤ) by simp, map_smul]
    exact ULift.ext (by simp)

variable [LinearOrder ι] [LinearOrder κ] {K' : AbstractSimplicialComplex κ}
  {L' : PreAbstractSimplicialComplex κ}

/-- The inclusion of the integral chains commutes with the boundaries. -/
theorem ratChain_boundary (n : ℕ) (x : Smith.RelChain K L ℤ (n + 1)) :
    ratChain n (Smith.RelChain.boundary ℤ n x) =
      Smith.RelChain.boundary ℚ n (ratChain (n + 1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single c r =>
    rw [ratChain_single, Smith.RelChain.boundary_single, Smith.RelChain.boundary_single]
    ext d
    simp only [ratChain_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Smith.RelChain.proj_apply, Finsupp.single_apply, smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

/-- The inclusion of the integral chains commutes with the maps of simplicial maps. -/
theorem ratChain_map (f : PreAbstractSimplicialComplex.SimplicialMap
    K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex)
    (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L') (n : ℕ) (x : Smith.RelChain K L ℤ n) :
    ratChain n (Smith.RelChain.map ℤ f hf n x) =
      Smith.RelChain.map ℚ f hf n (ratChain n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single c r =>
    rw [ratChain_single]
    ext d
    simp only [Smith.RelChain.map, LinearMap.comp_apply, Smith.RelChain.incl_single,
      TauCeti.OrderedSimplicialChain.map_single, ratChain_apply,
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

variable (K L)

/-- `φ ↦ φ_ℚ` in one degree, as a homomorphism of abelian groups. -/
def cochainRatLinear (n : ℕ) :
    ((Smith.relChainComplex K L ℤ).linearYonedaObj ℤ intCoeff.{u}).X n →ₗ[ℤ]
      (restrictRat.obj (((Smith.relChainComplex K L ℚ).linearYonedaObj ℚ ratCoeff.{u}).X n)) where
  toFun φ := (ModuleCat.ofHom (ratCochain
    (φ : (Smith.relChainComplex K L ℤ).X n ⟶ intCoeff.{u}).hom) :
      (Smith.relChainComplex K L ℚ).X n ⟶ ratCoeff.{u})
  map_add' φ ψ := by
    refine ModuleCat.hom_ext (ratChain_hom_ext fun x => ?_)
    refine (ratCochain_ratChain _ x).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· + ·) (ratCochain_ratChain
      (φ : (Smith.relChainComplex K L ℤ).X n ⟶ intCoeff.{u}).hom x) (ratCochain_ratChain
      (ψ : (Smith.relChainComplex K L ℤ).X n ⟶ intCoeff.{u}).hom x)).symm
    exact ULift.ext (Int.cast_add _ _)
  map_smul' z φ := by
    refine ModuleCat.hom_ext (ratChain_hom_ext fun x => ?_)
    refine (ratCochain_ratChain _ x).trans ?_
    refine Eq.trans ?_ (congrArg (((z : ℤ) : ℚ) • ·) (ratCochain_ratChain
      (φ : (Smith.relChainComplex K L ℤ).X n ⟶ intCoeff.{u}).hom x)).symm
    exact ULift.ext (Int.cast_mul _ _)

/-- **The `ℚ`-linear extension of integral cochains** as a map of cochain complexes
`Hom(C(K, L; ℤ), ℤ) → Hom(C(K, L; ℚ), ℚ)`, the second one regarded as a complex of abelian
groups. -/
def cochainRat :
    (Smith.relChainComplex K L ℤ).linearYonedaObj ℤ intCoeff.{u} ⟶
      (restrictRat.mapHomologicalComplex _).obj
        ((Smith.relChainComplex K L ℚ).linearYonedaObj ℚ ratCoeff.{u}) where
  f n := ModuleCat.ofHom (X := ((Smith.relChainComplex K L ℤ).linearYonedaObj ℤ intCoeff.{u}).X n)
    (Y := restrictRat.obj (((Smith.relChainComplex K L ℚ).linearYonedaObj ℚ ratCoeff.{u}).X n))
    (cochainRatLinear K L n)
  comm' i j h := by
    obtain rfl : i + 1 = j := h
    refine ModuleCat.hom_ext (LinearMap.ext fun φ => ModuleCat.hom_ext
      (ratChain_hom_ext fun x => ?_))
    change ratCochain (φ : (Smith.relChainComplex K L ℤ).X i ⟶ intCoeff.{u}).hom
        (((Smith.relChainComplex K L ℚ).d (i + 1) i).hom (ratChain (i + 1) x)) =
      ratCochain ((φ : (Smith.relChainComplex K L ℤ).X i ⟶ intCoeff.{u}).hom ∘ₗ
        ((Smith.relChainComplex K L ℤ).d (i + 1) i).hom) (ratChain (i + 1) x)
    rw [ratCochain_ratChain, Smith.relChainComplex_d, Smith.relChainComplex_d]
    refine (congrArg _ (ratChain_boundary i x).symm).trans ?_
    exact ratCochain_ratChain _ _

/-- **Integral and rational cochains of a finite complex**: if `K` has finitely many cells that are
not in `L`, then `φ ↦ φ_ℚ` is a rational isomorphism in every degree. -/
theorem isRationalIso_cochainRat (n : ℕ) [Finite (Smith.RelCell K L n)] :
    IsRationalIso ((cochainRat K L).f n).hom where
  exists_smul_eq_zero φ hφ := by
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ULift.ext ?_)
    have h1 : ratCochain (φ : (Smith.relChainComplex K L ℤ).X n ⟶ intCoeff.{u}).hom
        (ratChain n x) = 0 := congrArg (fun χ : (restrictRat.obj
          (((Smith.relChainComplex K L ℚ).linearYonedaObj ℚ ratCoeff.{u}).X n)) =>
            (χ : (Smith.relChainComplex K L ℚ).X n ⟶ ratCoeff.{u}).hom (ratChain n x)) hφ
    exact Int.cast_eq_zero.1 (congrArg ULift.down ((ratCochain_ratChain _ x).symm.trans h1))
  exists_eq_smul ψ := by
    classical
    have := Fintype.ofFinite (Smith.RelCell K L n)
    let ψ' : Smith.RelChain K L ℚ n →ₗ[ℚ] ULift.{u} ℚ :=
      (ψ : (Smith.relChainComplex K L ℚ).X n ⟶ ratCoeff.{u}).hom
    let v : Smith.RelCell K L n → ℚ := fun c => (ψ' (Finsupp.single c 1)).down
    let N : ℤ := ∏ c, ((v c).den : ℤ)
    have hN : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => by
      exact_mod_cast (v c).den_nz
    have hv : ∀ c, ∃ m : ℤ, (m : ℚ) = N * v c := by
      intro c
      obtain ⟨d, hd⟩ : ((v c).den : ℤ) ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ c)
      refine ⟨d * (v c).num, ?_⟩
      have h := Rat.mul_den_eq_num (v c)
      rw [hd]
      push_cast
      rw [← h]
      ring
    choose m hm using hv
    let φ : Smith.RelChain K L ℤ n →ₗ[ℤ] ULift.{u} ℤ :=
      Finsupp.linearCombination ℤ fun c => ULift.up (m c)
    refine ⟨N, hN, (ModuleCat.ofHom φ : (Smith.relChainComplex K L ℤ).X n ⟶ intCoeff.{u}), ?_⟩
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_)
    change ratCochain φ (Finsupp.single c 1) = (N • ψ') (Finsupp.single c 1)
    rw [LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul ℚ]
    refine ULift.ext ?_
    rw [ratCochain, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul, ULift.smul_down]
    exact hm c

/-- **The map `Hⁿ(K, L; ℤ) → Hⁿ(K, L; ℚ)`** of the `ℚ`-linear extension of cochains. -/
def nerveToRational (n : ℕ) :
    Smith.relCohomology K L ℤ intCoeff.{u} n ⟶
      restrictRat.obj (Smith.relCohomology K L ℚ ratCoeff.{u} n) :=
  HomologicalComplex.homologyMap (cochainRat K L) n ≫
    ((((Smith.relChainComplex K L ℚ).linearYonedaObj ℚ ratCoeff.{u}).sc n).mapHomologyIso
      restrictRat).hom

/-- For a complex with finitely many cells the map `Hⁿ(K, L; ℤ) → Hⁿ(K, L; ℚ)` is a rational
isomorphism. -/
theorem isRationalIso_nerveToRational (n : ℕ) [∀ i, Finite (Smith.RelCell K L i)] :
    IsRationalIso (nerveToRational K L n).hom := by
  have h := IsRationalIso.homologyMap (cochainRat K L) (fun i => isRationalIso_cochainRat K L i) n
  let e := ((((Smith.relChainComplex K L ℚ).linearYonedaObj ℚ ratCoeff.{u}).sc n).mapHomologyIso
      restrictRat).toLinearEquiv
  constructor
  · intro x hx
    exact h.exists_smul_eq_zero x (e.injective (hx.trans (map_zero e).symm))
  · intro y
    obtain ⟨N, hN, x, hx⟩ := h.exists_eq_smul (e.symm y)
    refine ⟨N, hN, x, ?_⟩
    change e _ = _
    refine (congrArg e hx).trans ?_
    rw [map_zsmul, e.apply_symm_apply]

variable {K L}

/-- The maps `Hⁿ(K, L; ℤ) → Hⁿ(K, L; ℚ)` are natural in simplicial maps. -/
theorem nerveToRational_naturality (f : PreAbstractSimplicialComplex.SimplicialMap
    K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex)
    (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L') (n : ℕ) :
    Smith.cohomologyMap (Smith.relChainComplexMap ℤ f hf) intCoeff.{u} n ≫ nerveToRational K L n =
      nerveToRational K' L' n ≫
        restrictRat.map (Smith.cohomologyMap (Smith.relChainComplexMap ℚ f hf) ratCoeff.{u} n) := by
  have h := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map
      (Smith.cochainMap (Smith.relChainComplexMap ℚ f hf) ratCoeff.{u})) restrictRat
  have h2 : Smith.cochainMap (Smith.relChainComplexMap ℤ f hf) intCoeff.{u} ≫ cochainRat K L =
      cochainRat K' L' ≫ (restrictRat.mapHomologicalComplex _).map
        (Smith.cochainMap (Smith.relChainComplexMap ℚ f hf) ratCoeff.{u}) := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun φ =>
      ModuleCat.hom_ext (ratChain_hom_ext fun x => ?_))
    change ratCochain ((φ : (Smith.relChainComplex K' L' ℤ).X n ⟶ intCoeff.{u}).hom ∘ₗ
        ((Smith.relChainComplexMap ℤ f hf).f n).hom) (ratChain n x) =
      ratCochain (φ : (Smith.relChainComplex K' L' ℤ).X n ⟶ intCoeff.{u}).hom
        (((Smith.relChainComplexMap ℚ f hf).f n).hom (ratChain n x))
    rw [Smith.relChainComplexMap_f, Smith.relChainComplexMap_f, ratCochain_ratChain]
    refine Eq.symm ((congrArg _ (ratChain_map f hf n x).symm).trans ?_)
    exact ratCochain_ratChain _ _
  rw [nerveToRational, nerveToRational, Category.assoc, ← Category.assoc,
    ← HomologicalComplex.homologyMap_comp, h2, HomologicalComplex.homologyMap_comp, Category.assoc]
  exact congrArg (_ ≫ ·) h

end Chains

section Colimit

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  (k : NerveKind) (A : Set X) (n : ℕ)

/-- The maps `Cech.nerveToRational` of the nerves as a natural transformation. -/
def toRationalNatTrans :
    cohomologyDiagram G X k A intCoeff.{u} n ⟶ cohomologyDiagram G X k A ratCoeff.{u} n ⋙
      restrictRat where
  app 𝒰 := nerveToRational 𝒰.nerve (𝒰.subnerve k A) n
  naturality _ _ _ := nerveToRational_naturality _ _ n

/-- **The natural map `Ȟⁿ(X, A; ℤ) → Ȟⁿ(X, A; ℚ)`** (the second group regarded as an abelian
group). -/
def toRational :
    cohomology G X A intCoeff.{u} n k ⟶ restrictRat.obj (cohomology G X A ratCoeff.{u} n k) :=
  colimMap (toRationalNatTrans k A n) ≫
    (preservesColimitIso restrictRat (cohomologyDiagram G X k A ratCoeff.{u} n)).inv

/-- The map `Cech.toRational` on the cohomology of the nerve of a covering. -/
theorem toCohomology_toRational (𝒰 : GCovering G X) :
    toCohomology k A intCoeff.{u} n 𝒰 ≫ toRational k A n =
      nerveToRational 𝒰.nerve (𝒰.subnerve k A) n ≫
        restrictRat.map (toCohomology k A ratCoeff.{u} n 𝒰) := by
  change colimit.ι (cohomologyDiagram G X k A intCoeff.{u} n) 𝒰 ≫
    colimMap (toRationalNatTrans k A n) ≫ _ = _
  exact (ι_colimMap_assoc _ _ _).trans
    (congrArg (nerveToRational 𝒰.nerve (𝒰.subnerve k A) n ≫ ·)
      (ι_preservesColimitIso_inv restrictRat (cohomologyDiagram G X k A ratCoeff.{u} n) 𝒰))

end Colimit

/-- The forgetful functor from modules to sets preserves filtered colimits. -/
theorem preservesColimit_forget_moduleCat {J : Type u} [SmallCategory J] [IsFiltered J]
    {R : Type*} [Ring R] (F : J ⥤ ModuleCat.{u} R) :
    PreservesColimit F (forget (ModuleCat.{u} R)) :=
  have : PreservesColimit F
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ⋙ forget AddCommGrpCat.{u}) := inferInstance
  preservesColimit_of_natIso _ (eqToIso (HasForget₂.forget_comp
    (C := ModuleCat.{u} R) (D := AddCommGrpCat.{u})))

section Compact

variable {X : Type u} [TopologicalSpace X]

/-- The nerve of a finite covering has finitely many cells. -/
theorem finite_relCell_nerve (𝒰 : Covering X) (h𝒰 : 𝒰.sets.Finite) (k : NerveKind) (A : Set X)
    (n : ℕ) : Finite (Smith.RelCell 𝒰.nerve (𝒰.subnerve k A) n) := by
  have := h𝒰.to_subtype
  have : Finite 𝒰.Vertex := Finite.of_injective (fun V => (⟨V.val, V.mem⟩ : 𝒰.sets))
    fun V W h => GCovering.Vertex.val_injective (congrArg Subtype.val h)
  exact Finite.of_injective (fun c : Smith.RelCell 𝒰.nerve (𝒰.subnerve k A) n =>
    (c.cell.1.1 : Finset 𝒰.Vertex)) fun c d h =>
      Smith.RelCell.cell_injective (Subtype.ext (Subtype.ext h))

/-- Every covering of a compact space has a finite refinement. -/
theorem exists_finite_refinement [CompactSpace X] (𝒰 : Covering X) :
    ∃ 𝒱 : Covering X, 𝒰 ≤ 𝒱 ∧ 𝒱.sets.Finite := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i : 𝒰.sets => (i : Set X))
    (fun i => 𝒰.isOpen i i.2) (by rw [← sUnion_eq_iUnion, 𝒰.sUnion_eq])
  refine ⟨GCovering.ofSets ((t.image (↑) : Finset (Set X)) : Set (Set X)) (fun U hU => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hU
      exact 𝒰.isOpen i i.2) (eq_univ_of_forall fun x => by
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
      exact mem_sUnion.mpr ⟨i, Finset.mem_image_of_mem _ hi, hx⟩), fun U hU => ?_,
    Finset.finite_toSet _⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hU
  exact ⟨i, i.2, subset_rfl⟩

variable [CompactSpace X] (A : Set X) (n : ℕ)

/-- **Rational Čech cohomology of a compact space is the rationalization of the integral one**:
kernel and cokernel of `Ȟⁿ(X, A; ℤ) → Ȟⁿ(X, A; ℚ)` are torsion groups. -/
theorem isRationalIso_toRational :
    IsRationalIso (toRational (G := PUnit.{1}) (X := X) .rel A n).hom := by
  have := preservesColimit_forget_moduleCat (cohomologyDiagram PUnit.{1} X .rel A intCoeff.{u} n)
  have := preservesColimit_forget_moduleCat (cohomologyDiagram PUnit.{1} X .rel A ratCoeff.{u} n)
  have hnat : ∀ (𝒰 : Covering X) (a : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) ℤ
      intCoeff.{u} n), (toRational (G := PUnit.{1}) (X := X) .rel A n).hom
        ((toCohomology .rel A intCoeff.{u} n 𝒰).hom a) =
      (toCohomology .rel A ratCoeff.{u} n 𝒰).hom ((nerveToRational _ _ n).hom a) := fun 𝒰 a =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (toCohomology_toRational .rel A n 𝒰)) a
  constructor
  · intro x hx
    obtain ⟨𝒰, a, rfl⟩ := Concrete.colimit_exists_rep _ x
    have h0 : (colimit.ι (cohomologyDiagram PUnit.{1} X .rel A ratCoeff.{u} n) 𝒰).hom
        ((nerveToRational _ _ n).hom a) =
        (colimit.ι (cohomologyDiagram PUnit.{1} X .rel A ratCoeff.{u} n) 𝒰).hom 0 :=
      ((hnat 𝒰 a).symm.trans hx).trans (map_zero _).symm
    obtain ⟨𝒱, f, g, hfg⟩ := Concrete.colimit_exists_of_rep_eq _ _ _ h0
    obtain ⟨𝒲, h𝒲, hfin⟩ := exists_finite_refinement 𝒱
    have := finite_relCell_nerve 𝒲 hfin .rel A
    let q : 𝒰 ⟶ 𝒲 := f ≫ homOfLE h𝒲
    have h1 : (nerveToRational _ _ n).hom
        (((cohomologyDiagram PUnit.{1} X .rel A intCoeff.{u} n).map q).hom a) = 0 := by
      have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        ((toRationalNatTrans (G := PUnit.{1}) .rel A n).naturality q)) a
      refine h2.trans ?_
      change ((cohomologyDiagram PUnit.{1} X .rel A ratCoeff.{u} n).map q).hom
        ((nerveToRational _ _ n).hom a) = 0
      have h3 := congrArg ((cohomologyDiagram PUnit.{1} X .rel A ratCoeff.{u} n).map
        (homOfLE h𝒲)).hom hfg
      rw [Functor.map_comp]
      refine h3.trans ?_
      exact (congrArg _ (map_zero _)).trans (map_zero _)
    obtain ⟨N, hN, hN'⟩ := (isRationalIso_nerveToRational _ _ n).exists_smul_eq_zero _ h1
    refine ⟨N, hN, ?_⟩
    have h4 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (colimit.w (cohomologyDiagram PUnit.{1} X .rel A intCoeff.{u} n) q)) a
    refine (congrArg (N • ·) h4.symm).trans ?_
    refine (map_zsmul (colimit.ι (cohomologyDiagram PUnit.{1} X .rel A intCoeff.{u} n)
      𝒲).hom N _).symm.trans ?_
    exact (congrArg _ hN').trans (map_zero _)
  · intro (y : cohomology PUnit.{1} X A ratCoeff.{u} n)
    obtain ⟨𝒰, b, rfl⟩ := Concrete.colimit_exists_rep _ y
    obtain ⟨𝒲, h𝒲, hfin⟩ := exists_finite_refinement 𝒰
    have := finite_relCell_nerve 𝒲 hfin .rel A
    let q : 𝒰 ⟶ 𝒲 := homOfLE h𝒲
    obtain ⟨N, hN, a, ha⟩ := (isRationalIso_nerveToRational _ _ n).exists_eq_smul
      (((cohomologyDiagram PUnit.{1} X .rel A ratCoeff.{u} n).map q).hom b)
    refine ⟨N, hN, (toCohomology .rel A intCoeff.{u} n 𝒲).hom a, ?_⟩
    refine (hnat 𝒲 a).trans ((congrArg _ ha).trans ?_)
    refine (map_zsmul (toCohomology .rel A ratCoeff.{u} n 𝒲).hom N _).trans ?_
    have h4 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (colimit.w (cohomologyDiagram PUnit.{1} X .rel A ratCoeff.{u} n) q)) b
    exact congrArg (N • ·) h4

/-- The natural map `Ȟⁿ(X, A; ℤ) → Ȟⁿ(X, A; ℚ)` as a homomorphism of abelian groups. -/
def toRationalAddHom :
    cohomology PUnit.{1} X A intCoeff.{u} n →+ cohomology PUnit.{1} X A ratCoeff.{u} n :=
  (toRational (G := PUnit.{1}) (X := X) .rel A n).hom.toAddMonoidHom

/-- **The dimension of `Ȟⁿ(X, A; ℚ)` is the rank of `Ȟⁿ(X, A; ℤ)`** for compact `X`. -/
theorem finrank_cohomology_rat :
    Module.finrank ℚ (cohomology PUnit.{1} X A ratCoeff.{u} n) =
      Module.finrank ℤ (cohomology PUnit.{1} X A intCoeff.{u} n) :=
  IsRationalIso.finrank_eq (toRationalAddHom A n) (isRationalIso_toRational A n)

variable {A}

/-- **Rational cohomology of pairs of finite type** is finite-dimensional. -/
theorem gradedFG_cohomology_rat (h : CohomologyFG X A intCoeff.{u}) :
    GradedFG ℚ fun i => (cohomology PUnit.{1} X A ratCoeff.{u} i : Type u) := by
  obtain ⟨hf, N, hN⟩ := h
  refine ⟨fun i => ?_, N, fun i hi => ?_⟩
  · have := hf i
    exact IsRationalIso.finite (toRationalAddHom A i) (isRationalIso_toRational A i)
  · have := hN i hi
    refine ⟨fun x y => ?_⟩
    obtain ⟨M, hM, z, hz⟩ := (isRationalIso_toRational A i).exists_eq_smul (x - y)
    have h0 : (toRational (G := PUnit.{1}) (X := X) .rel A i).hom z = 0 :=
      (congrArg _ (Subsingleton.elim z 0)).trans (map_zero _)
    have h1 : ((M : ℤ) : ℚ) • (x - y) = 0 :=
      (Int.cast_smul_eq_zsmul ℚ M (x - y)).trans (hz.symm.trans h0)
    exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left (by exact_mod_cast hM))

/-- **The Euler characteristic with rational coefficients**: for a compact space `X`, the integer
`χ(X, A)` is the alternating sum of the dimensions of the spaces `Ȟⁱ(X, A; ℚ)`. -/
theorem eulerChar_eq_gradedEulerChar_rat :
    eulerChar X A =
      gradedEulerChar ℚ fun i => (cohomology PUnit.{1} X A ratCoeff.{u} i : Type u) :=
  finsum_congr fun i => by rw [finrank_cohomology_rat]

end Compact

end TopComb.Cech
