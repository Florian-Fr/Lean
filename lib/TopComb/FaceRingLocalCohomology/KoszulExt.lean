module

public import TauCeti.Algebra.Homology.Ext.ProjectiveResolution
public import TopComb.MonomialIdeals.Depth

/-!
# The functor `Ext` and Koszul cohomology

Let `x_v` be finitely many elements of a commutative ring `A`, indexed by a linearly ordered set,
such that the Koszul complex of `A` is exact in positive degrees. It is a free resolution of the
quotient `A / (x)`, and the values of Mathlib's functor `Ext A (ModuleCat A) i` at `A / (x)` and a
module `M` are the Koszul cohomology of `M`. This file describes the isomorphism by classes of
cocycles, and its naturality in the elements `x_v`.

* `TopComb.FaceRingLocalCohomology.isoExt_hom_naturality`: the computation of `Ext` by projective
  resolutions is natural in the first variable.
* `TopComb.FaceRingLocalCohomology.koszulExtClass`: the class in `Ext^i(A / (x), M)` of a Koszul
  cocycle, with `TopComb.FaceRingLocalCohomology.koszulExtClass_surjective` and
  `TopComb.FaceRingLocalCohomology.koszulExtClass_eq_zero_iff`.
* `TopComb.FaceRingLocalCohomology.map_koszulExtClass`: if `y_v = c_v x_v`, the map
  `Ext^i(A / (x), M) → Ext^i(A / (y), M)` sends the class of `f` to the class of `σ ↦ c^σ f(σ)`.
-/

@[expose] public section

noncomputable section

open Finset TopComb.SetChain TopComb.FaceRing TopComb.MonomialIdeals CategoryTheory Opposite

universe u w

namespace TopComb.FaceRingLocalCohomology

/-! ### Naturality of the computation by resolutions -/

section Naturality

variable {R : Type*} [Ring R] {D : Type*} [Category* D] [Abelian D] [Linear R D]
  [EnoughProjectives D]

/-- The map of the complexes of morphisms to `Y` given by a map of chain complexes. -/
def linearYonedaObjPrecomp (R : Type*) [Ring R] [Linear R D] {P Q : ChainComplex D ℕ} (φ : P ⟶ Q)
    (Y : D) : Q.linearYonedaObj R Y ⟶ P.linearYonedaObj R Y :=
  (HomologicalComplex.unopFunctor _ _).map
    ((((linearYoneda R D).obj Y).rightOp.mapHomologicalComplex _).map φ).op

/-- **Naturality in the first variable of the computation of `Ext` by projective resolutions.** -/
theorem isoExt_hom_naturality {X X' : D} (f : X ⟶ X') (P : ProjectiveResolution X)
    (Q : ProjectiveResolution X') (φ : P.complex ⟶ Q.complex)
    (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f) (n : ℕ) (Y : D) :
    (Q.isoExt n Y).hom ≫ HomologicalComplex.homologyMap (linearYonedaObjPrecomp R φ Y) n =
      ((Ext R D n).map f.op).app Y ≫ (P.isoExt n Y).hom := by
  have h := congrArg Quiver.Hom.unop (ProjectiveResolution.isoLeftDerivedObj_inv_naturality f P Q φ
    comm ((linearYoneda R D).obj Y).rightOp n)
  have hn := TauCeti.HomologicalComplex.homologyUnop_inv_naturality
    ((((linearYoneda R D).obj Y).rightOp.mapHomologicalComplex _).map φ) n
  have e : (Q.isoExt n Y).hom =
      (Q.isoLeftDerivedObj ((linearYoneda R D).obj Y).rightOp n).inv.unop ≫
        (HomologicalComplex.homologyUnop _ n).inv := rfl
  rw [e]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hn.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _))))

end Naturality

/-! ### Koszul cocycles -/

section Cocycles

variable {ι : Type*} [LinearOrder ι] {A : Type*} [CommRing A] (x : ι → A) (M : Type*)
  [AddCommGroup M] [Module A M]

/-- The Koszul cocycles of degree `i` with values in `M`. -/
def koszulCocycles (i : ℕ) : Submodule A (Finset ι → M) where
  carrier := {f | (∀ τ, τ.card ≠ i → f τ = 0) ∧ ∀ τ, koszulDiff x f τ = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun τ => by simp [koszulDiff_apply]⟩
  add_mem' := fun {f g} hf hg => ⟨fun τ hτ => by rw [Pi.add_apply, hf.1 τ hτ, hg.1 τ hτ, add_zero],
    fun τ => (koszulDiff_add x f g τ).trans (by rw [hf.2, hg.2, add_zero])⟩
  smul_mem' := fun a f hf => ⟨fun τ hτ => by rw [Pi.smul_apply, hf.1 τ hτ, smul_zero],
    fun τ => (koszulDiff_smul x a f τ).trans (by rw [hf.2, smul_zero])⟩

variable {M}

/-- Multiplication of a cochain by the products `c^σ = ∏ v ∈ σ, c v`. -/
def scaleCochain (c : ι → A) (f : Finset ι → M) (τ : Finset ι) : M := (∏ v ∈ τ, c v) • f τ

theorem koszulDiff_scaleCochain (c : ι → A) (f : Finset ι → M) (τ : Finset ι) :
    koszulDiff (fun v => c v * x v) (scaleCochain c f) τ = (∏ v ∈ τ, c v) • koszulDiff x f τ := by
  rw [koszulDiff_apply, koszulDiff_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [scaleCochain, smul_smul, smul_smul, ← mul_prod_erase τ c hv]
  congr 1
  ring

theorem scaleCochain_mem_koszulCocycles (c : ι → A) {i : ℕ} {f : Finset ι → M}
    (hf : f ∈ koszulCocycles x M i) :
    scaleCochain c f ∈ koszulCocycles (fun v => c v * x v) M i :=
  ⟨fun τ hτ => by rw [scaleCochain, hf.1 τ hτ, smul_zero],
    fun τ => by rw [koszulDiff_scaleCochain, hf.2, smul_zero]⟩

end Cocycles

/-! ### Classes of cocycles in `Ext` -/

section Class

variable {ι : Type w} [Fintype ι] [LinearOrder ι]

section Maps

variable {A : Type*} [CommRing A] (x : ι → A) (M : Type*) [AddCommGroup M] [Module A M]

omit [LinearOrder ι] in
variable (A) in
/-- The linear map on the Koszul chains of the ring given by a cochain. -/
def cochainMap (i : ℕ) :
    (Finset ι → M) →ₗ[A] (({τ : Finset ι // τ.card = i} → A) →ₗ[A] M) where
  toFun f := Fintype.linearCombination A fun τ : {τ : Finset ι // τ.card = i} => f τ.1
  map_add' f g := LinearMap.ext fun a => by
    simp [Fintype.linearCombination_apply, Finset.sum_add_distrib]
  map_smul' c f := LinearMap.ext fun a => by
    simp [Fintype.linearCombination_apply, Finset.smul_sum, smul_comm c]

variable {M}

theorem cochainMap_single {i : ℕ} (f : Finset ι → M) (τ : {τ : Finset ι // τ.card = i}) :
    cochainMap A M i f (Pi.single τ 1) = f τ.1 :=
  (Fintype.linearCombination_apply_single A _ τ 1).trans (one_smul A _)

theorem koszulCochain_cochainMap {i : ℕ} {f : Finset ι → M} (hf : ∀ τ, τ.card ≠ i → f τ = 0) :
    koszulCochain (cochainMap A M i f) = f := by
  funext τ
  by_cases h : τ.card = i
  · rw [koszulCochain_apply _ ⟨τ, h⟩, cochainMap_single]
  · rw [koszulCochain_eq_zero _ h, hf τ h]

theorem cochainMap_koszulCochain {i : ℕ} (φ : ({τ : Finset ι // τ.card = i} → A) →ₗ[A] M) :
    cochainMap A M i (koszulCochain φ) = φ :=
  koszulCochain_injective (koszulCochain_cochainMap fun _ h => koszulCochain_eq_zero φ h)

omit [Fintype ι] in
theorem koszulCochain_zero {i : ℕ} :
    koszulCochain (0 : ({τ : Finset ι // τ.card = i} → A) →ₗ[A] M) = 0 :=
  map_zero (koszulExtend A M i)

/-- The map of the Koszul complexes of the ring for the elements `c_v x_v` and `x_v`. -/
def scaleChain (c : ι → A) (i : ℕ) :
    ({τ : Finset ι // τ.card = i} → A) →ₗ[A] ({τ : Finset ι // τ.card = i} → A) :=
  LinearMap.pi fun τ => (∏ v ∈ τ.1, c v) • LinearMap.proj τ

omit [Fintype ι] [LinearOrder ι] in
theorem scaleChain_apply (c : ι → A) {i : ℕ} (f : {τ : Finset ι // τ.card = i} → A)
    (τ : {τ : Finset ι // τ.card = i}) : scaleChain c i f τ = (∏ v ∈ τ.1, c v) * f τ := rfl

theorem koszulStep_scaleChain (c : ι → A) (i : ℕ) :
    koszulStep x A i ∘ₗ scaleChain c (i + 1) =
      scaleChain c i ∘ₗ koszulStep (fun v => c v * x v) A i := by
  refine LinearMap.ext fun f => funext fun τ => ?_
  have h : ∀ ρ : Finset ι, koszulExtend A A (i + 1) (scaleChain c (i + 1) f) ρ =
      (∏ v ∈ ρ, c v) * koszulExtend A A (i + 1) f ρ := fun ρ => by
    by_cases hρ : ρ.card = i + 1
    · rw [koszulExtend_apply _ hρ, koszulExtend_apply _ hρ, scaleChain_apply]
    · rw [koszulExtend_mem _ ρ hρ, koszulExtend_mem _ ρ hρ, mul_zero]
  change koszulBoundary x A (koszulExtend A A (i + 1) (scaleChain c (i + 1) f)) τ.1 =
    (∏ v ∈ τ.1, c v) * koszulBoundary (fun v => c v * x v) A (koszulExtend A A (i + 1) f) τ.1
  rw [koszulBoundary_apply, koszulBoundary_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [h, prod_insert (mem_compl.mp hv), smul_eq_mul, smul_eq_mul]
  ring

theorem cochainMap_comp_scaleChain (c : ι → A) {i : ℕ} (f : Finset ι → M) :
    cochainMap A M i f ∘ₗ scaleChain c i = cochainMap A M i (scaleCochain c f) := by
  refine LinearMap.pi_ext' fun τ => LinearMap.ext_ring ?_
  change cochainMap A M i f (scaleChain c i (Pi.single τ 1)) =
    cochainMap A M i (scaleCochain c f) (Pi.single τ 1)
  have h : scaleChain c i (Pi.single τ (1 : A)) = (∏ v ∈ τ.1, c v) • Pi.single τ 1 := by
    funext ρ
    rw [scaleChain_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hρ : ρ = τ
    · rw [hρ]
    · rw [Pi.single_eq_of_ne hρ, mul_zero, mul_zero]
  rw [h, map_smul, cochainMap_single, cochainMap_single]
  rfl

end Maps

variable {A : Type max u w} [CommRing A] (x : ι → A) (M : Type max u w)
  [AddCommGroup M] [Module A M]
  (h : ∀ i, koszulCycles x A (i + 1) ≤ koszulBoundaries x A (i + 1))

theorem koszulResolution_d (i : ℕ) :
    (koszulResolution.{u} x h).complex.d (i + 1) i = ModuleCat.ofHom (koszulStep x A i) :=
  moduleComplex_d (F := fun i => {τ : Finset ι // τ.card = i} → A) (koszulStep x A)
    (fun _ => LinearMap.ext fun f => koszulStep_koszulStep x f) i

theorem koszulResolution_π (f : {τ : Finset ι // τ.card = 0} → A) :
    ((koszulResolution.{u} x h).π.f 0).hom f =
      (Ideal.span (Set.range x)).mkQ (f ⟨∅, card_empty⟩) := by
  have h1 : (koszulResolution.{u} x h).π.f 0 = ModuleCat.ofHom
      ((Ideal.span (Set.range x)).mkQ ∘ₗ LinearMap.proj ⟨∅, card_empty⟩) :=
    ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  rw [h1]
  rfl

/-- The complex of the maps from the Koszul resolution to `M`. -/
abbrev koszulHomComplex : CochainComplex (ModuleCat.{max u w} A) ℕ :=
  (koszulResolution.{u} x h).complex.linearYonedaObj A (ModuleCat.of A M)

/-- A cochain as an element of the complex of the maps from the Koszul resolution to `M`. -/
def cocycleHom (i : ℕ) : koszulCocycles x M i →ₗ[A] (koszulHomComplex.{u} x M h).X i where
  toFun f := ModuleCat.ofHom (cochainMap A M i f.1)
  map_add' f g := ModuleCat.hom_ext (map_add (cochainMap A M i) f.1 g.1)
  map_smul' a f := ModuleCat.hom_ext (map_smul (cochainMap A M i) a f.1)

theorem koszulHomComplex_d (i : ℕ) (φ : ({τ : Finset ι // τ.card = i} → A) →ₗ[A] M) :
    (koszulHomComplex.{u} x M h).d i (i + 1) (ModuleCat.ofHom φ) =
      ModuleCat.ofHom (φ ∘ₗ koszulStep x A i) := by
  change (koszulResolution.{u} x h).complex.d (i + 1) i ≫ ModuleCat.ofHom φ = _
  rw [koszulResolution_d]
  rfl

theorem cocycleHom_d (i : ℕ) (f : koszulCocycles x M i) :
    (koszulHomComplex.{u} x M h).d i (i + 1) (cocycleHom.{u} x M h i f) = 0 := by
  refine (koszulHomComplex_d.{u} x M h i _).trans (ModuleCat.hom_ext (koszulCochain_injective ?_))
  change koszulCochain (cochainMap A M i f.1 ∘ₗ koszulStep x A i) = koszulCochain 0
  rw [koszulCochain_comp, koszulCochain_cochainMap f.2.1, koszulCochain_zero]
  exact funext f.2.2

/-- **The class of a Koszul cocycle** in `Ext^i(A / (x), M)`, if the Koszul complex of the ring is
exact in positive degrees. -/
def koszulExtClass (i : ℕ) : koszulCocycles x M i →ₗ[A]
    ((Ext A (ModuleCat.{max u w} A) i).obj
      (op (ModuleCat.of A (A ⧸ Ideal.span (Set.range x))))).obj (ModuleCat.of A M) :=
  ((koszulResolution.{u} x h).isoExt i (ModuleCat.of A M)).inv.hom ∘ₗ
    (koszulHomComplex.{u} x M h).moduleCatHomologyClass (CochainComplex.next ℕ i)
      (cocycleHom.{u} x M h i) (cocycleHom_d.{u} x M h i)

theorem isoExt_hom_koszulExtClass (i : ℕ) (f : koszulCocycles x M i) :
    ((koszulResolution.{u} x h).isoExt i (ModuleCat.of A M)).hom.hom
        (koszulExtClass.{u} x M h i f) =
      (koszulHomComplex.{u} x M h).moduleCatHomologyClass (CochainComplex.next ℕ i)
        (cocycleHom.{u} x M h i) (cocycleHom_d.{u} x M h i) f :=
  ((koszulResolution.{u} x h).isoExt i (ModuleCat.of A M)).toLinearEquiv.apply_symm_apply _

theorem koszulExtClass_surjective (i : ℕ) : Function.Surjective (koszulExtClass.{u} x M h i) := by
  refine ((koszulResolution.{u} x h).isoExt i (ModuleCat.of A M)).toLinearEquiv.symm.surjective.comp
    (HomologicalComplex.moduleCatHomologyClass_surjective _ _ _ _ fun φ hφ => ?_)
  let φ' : ({τ : Finset ι // τ.card = i} → A) →ₗ[A] M := ModuleCat.Hom.hom φ
  have h1 : φ' ∘ₗ koszulStep x A i = 0 :=
    congrArg ModuleCat.Hom.hom ((koszulHomComplex_d.{u} x M h i φ').symm.trans hφ)
  refine ⟨⟨koszulCochain φ', fun τ hτ => koszulCochain_eq_zero _ hτ, fun τ => ?_⟩,
    ModuleCat.hom_ext (cochainMap_koszulCochain φ')⟩
  rw [← koszulCochain_comp, h1, koszulCochain_zero]
  rfl

/-- The class of a cocycle vanishes if and only if the cocycle is a coboundary. -/
theorem koszulExtClass_eq_zero_iff {i : ℕ} (f : koszulCocycles x M i) :
    koszulExtClass.{u} x M h i f = 0 ↔
      ∃ g : Finset ι → M, (∀ τ, τ.card + 1 ≠ i → g τ = 0) ∧ ∀ τ, koszulDiff x g τ = f.1 τ := by
  have h0 : koszulExtClass.{u} x M h i f = 0 ↔
      (koszulHomComplex.{u} x M h).moduleCatHomologyClass (CochainComplex.next ℕ i)
        (cocycleHom.{u} x M h i) (cocycleHom_d.{u} x M h i) f = 0 :=
    ((koszulResolution.{u} x h).isoExt i (ModuleCat.of A M)).toLinearEquiv.symm.map_eq_zero_iff
  rw [h0]
  rcases i with _ | i
  · rw [HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ _ _ _
      (CochainComplex.prev_nat_zero)]
    constructor
    · rintro ⟨y, hy⟩
      rw [(koszulHomComplex.{u} x M h).shape 0 0 (by simp)] at hy
      have h1 : cochainMap A M 0 f.1 = 0 := (congrArg ModuleCat.Hom.hom hy).symm
      refine ⟨0, fun _ _ => rfl, fun τ => ?_⟩
      rw [← koszulCochain_cochainMap (A := A) f.2.1, h1, koszulCochain_zero]
      simp [koszulDiff_apply]
    · rintro ⟨g, hg, hgf⟩
      have h1 : f = 0 := Subtype.ext (funext fun τ => by
        rw [← hgf, koszulDiff_apply]
        exact Finset.sum_eq_zero fun v _ => by rw [hg _ (Nat.succ_ne_zero _), smul_zero])
      exact ⟨0, by rw [map_zero, h1, map_zero]⟩
  · rw [HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ _ _ _
      (CochainComplex.prev_nat_succ i)]
    constructor
    · rintro ⟨ψ, hψ⟩
      let ψ' : ({τ : Finset ι // τ.card = i} → A) →ₗ[A] M := ModuleCat.Hom.hom ψ
      have h1 : ψ' ∘ₗ koszulStep x A i = cochainMap A M (i + 1) f.1 :=
        congrArg ModuleCat.Hom.hom ((koszulHomComplex_d.{u} x M h i ψ').symm.trans hψ)
      refine ⟨koszulCochain ψ', fun τ hτ => koszulCochain_eq_zero _ fun h => hτ (by rw [h]),
        fun τ => ?_⟩
      rw [← koszulCochain_comp, h1, koszulCochain_cochainMap f.2.1]
    · rintro ⟨g, hg, hgf⟩
      refine ⟨ModuleCat.ofHom (cochainMap A M i g), (koszulHomComplex_d.{u} x M h i _).trans
        (ModuleCat.hom_ext (koszulCochain_injective ?_))⟩
      change koszulCochain (cochainMap A M i g ∘ₗ koszulStep x A i) =
        koszulCochain (cochainMap A M (i + 1) f.1)
      rw [koszulCochain_comp, koszulCochain_cochainMap fun τ hτ => hg τ (by omega),
        koszulCochain_cochainMap f.2.1]
      exact funext hgf

variable {x}

/-- **Naturality of the classes.** Let `y_v = c_v x_v`, and let the Koszul complexes of the ring for
the `x_v` and the `y_v` be exact in positive degrees. The map
`Ext^i(A / (x), M) → Ext^i(A / (y), M)` given by the projection `A / (y) → A / (x)` sends the class
of the cocycle `f` to the class of `σ ↦ c^σ f(σ)`. -/
theorem map_koszulExtClass {y : ι → A} (c : ι → A) (hy : y = fun v => c v * x v)
    (h' : ∀ i, koszulCycles y A (i + 1) ≤ koszulBoundaries y A (i + 1))
    (hle : Ideal.span (Set.range y) ≤ Ideal.span (Set.range x)) (i : ℕ) (f : koszulCocycles x M i) :
    (((Ext A (ModuleCat.{max u w} A) i).map
      (ModuleCat.ofHom (Submodule.mapQ _ _ LinearMap.id hle)).op).app (ModuleCat.of A M)).hom
        (koszulExtClass.{u} x M h i f) =
      koszulExtClass.{u} y M h' i ⟨scaleCochain c f.1, by
        subst hy
        exact scaleCochain_mem_koszulCocycles x c f.2⟩ := by
  subst hy
  -- The map of the resolutions.
  let φ : (koszulResolution.{u} (fun v => c v * x v) h').complex ⟶
      (koszulResolution.{u} x h).complex :=
    { f := fun j => ModuleCat.ofHom (scaleChain c j)
      comm' := by
        rintro j l (rfl : l + 1 = j)
        rw [koszulResolution_d, koszulResolution_d]
        exact ModuleCat.hom_ext (koszulStep_scaleChain x c l) }
  have comm : φ.f 0 ≫ (koszulResolution.{u} x h).π.f 0 =
      (koszulResolution.{u} (fun v => c v * x v) h').π.f 0 ≫
        ModuleCat.ofHom (Submodule.mapQ _ (Ideal.span (Set.range x)) LinearMap.id hle) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    have h1 (a : {τ : Finset ι // τ.card = 0} → A) :
        scaleChain c 0 a ⟨∅, card_empty⟩ = a ⟨∅, card_empty⟩ := by
      rw [scaleChain_apply, prod_empty, one_mul]
    refine (koszulResolution_π.{u} x h (scaleChain c 0 a)).trans ?_
    refine (congrArg (Ideal.span (Set.range x)).mkQ (h1 a)).trans ?_
    exact (congrArg (Submodule.mapQ _ (Ideal.span (Set.range x)) LinearMap.id hle)
      (koszulResolution_π.{u} _ h' a)).symm
  refine ((koszulResolution.{u} (fun v => c v * x v) h').isoExt i
    (ModuleCat.of A M)).toLinearEquiv.injective ?_
  refine Eq.trans ?_ (isoExt_hom_koszulExtClass.{u} _ M h' i _).symm
  refine Eq.trans (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (isoExt_hom_naturality (R := A)
    (ModuleCat.ofHom (Submodule.mapQ _ _ LinearMap.id hle)) _ _ φ comm i (ModuleCat.of A M)))
      (koszulExtClass.{u} x M h i f)).symm ?_
  refine (congrArg _ (isoExt_hom_koszulExtClass.{u} x M h i f)).trans ?_
  let g : koszulCocycles x M i →ₗ[A] koszulCocycles (fun v => c v * x v) M i :=
    { toFun := fun f => ⟨scaleCochain c f.1, scaleCochain_mem_koszulCocycles x c f.2⟩
      map_add' := fun f g => Subtype.ext (funext fun τ => smul_add _ _ _)
      map_smul' := fun a f => Subtype.ext (funext fun τ => smul_comm _ _ _) }
  exact HomologicalComplex.homologyMap_moduleCatHomologyClass (CochainComplex.next ℕ i)
    (cocycleHom.{u} x M h i) (cocycleHom_d.{u} x M h i)
    (linearYonedaObjPrecomp A φ (ModuleCat.of A M)) (cocycleHom.{u} _ M h' i)
    (cocycleHom_d.{u} _ M h' i) g
    (fun z => ModuleCat.hom_ext (cochainMap_comp_scaleChain c z.1)) f

end Class

end TopComb.FaceRingLocalCohomology
