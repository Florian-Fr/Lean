module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TopComb.FaceRing.KoszulHomology
public import TopComb.GraphComplexes.AlexanderDuality

/-!
# Koszul homology and Tor

Let `x_v` be elements of a commutative ring `A`, indexed by a finite linearly ordered set, and let
`M` be a module over `A`. If the Koszul complex of `A` is exact in positive degrees, it is a free
resolution of `A / (x)`, and the Koszul homology of `M` is `Tor_i^A(M, A / (x))`. This holds for the
variables of a polynomial ring over a commutative ring.

* `TopComb.MonomialIdeals.koszulBoundary_koszulBoundary`: the differential has square zero.
* `TopComb.MonomialIdeals.isWeaklyRegular_X`: distinct variables of a polynomial ring form a weakly
  regular sequence.
* `TopComb.MonomialIdeals.koszulCycles_le_koszulBoundaries_X`: **the Koszul complex of the variables
  is exact in positive degrees**.
* `TopComb.MonomialIdeals.koszulResolution`: the Koszul complex as a projective resolution.
* `TopComb.MonomialIdeals.torEquivKoszulHomology`: **`Tor` and Koszul homology**: the isomorphism of
  `Tor_i^A(M, A / (x))` with the Koszul homology.
* `TopComb.MonomialIdeals.torEquivKoszulHomologyX`: the case of the variables of a polynomial ring.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial TopComb.SetChain TopComb.FaceRing CategoryTheory RingTheory.Sequence

universe u w

namespace TopComb.MonomialIdeals

variable {ι : Type w} [Fintype ι] [LinearOrder ι]

/-! ### The duality of the two differentials -/

section Duality

variable {A : Type*} [CommRing A] (x : ι → A) {M : Type*} [AddCommGroup M] [Module A M]

variable (A) in
/-- The function `τ ↦ ± f(τᶜ)`. It exchanges the two differentials of the Koszul complex. -/
def koszulStar (f : Finset ι → M) (τ : Finset ι) : M := dualSign A τ • f τᶜ

theorem koszulStar_koszulStar (f : Finset ι → M) (τ : Finset ι) :
    dualSign A τᶜ • koszulStar A (koszulStar A f) τ = dualSign A τ • f τ := by
  rw [koszulStar, koszulStar, compl_compl, smul_comm, smul_smul, smul_smul, mul_assoc,
    dualSign_mul_self, mul_one]

theorem koszulDiff_koszulStar (f : Finset ι → M) (τ : Finset ι) :
    koszulDiff x (koszulStar A f) τ = koszulStar A (koszulBoundary x M f) τ := by
  rw [koszulDiff_apply, koszulStar, koszulBoundary_apply, compl_compl, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [koszulStar, compl_erase, smul_smul, smul_smul]
  congr 1
  linear_combination (x v) * dualSign_erase A hv

variable (M) in
/-- The differential of the Koszul complex has square zero. -/
theorem koszulBoundary_koszulBoundary (f : Finset ι → M) :
    koszulBoundary x M (koszulBoundary x M f) = 0 := by
  funext τ
  have h := koszulDiff_koszulDiff x (koszulStar A f) τᶜ
  have h1 : koszulDiff x (koszulStar A f) = koszulStar A (koszulBoundary x M f) :=
    funext fun τ => koszulDiff_koszulStar x f τ
  rw [h1, koszulDiff_koszulStar, koszulStar, compl_compl] at h
  have h2 := congrArg (dualSign A τᶜ • ·) h
  simpa only [smul_smul, dualSign_mul_self, one_smul, smul_zero, Pi.zero_apply] using h2

theorem koszulBoundary_mem_koszulChains {i : ℕ} {f : Finset ι → M}
    (hf : f ∈ koszulChains A M (i + 1)) : koszulBoundary x M f ∈ koszulChains A M i := by
  intro τ hτ
  rw [koszulBoundary_apply]
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [hf _ (by rw [card_insert_of_notMem (mem_compl.mp hv)]; omega), smul_zero]

theorem koszulBoundaries_le_koszulCycles (i : ℕ) :
    koszulBoundaries x M i ≤ koszulCycles x M i := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨koszulBoundary_mem_koszulChains x hf, koszulBoundary_koszulBoundary x M f⟩

/-- If the Koszul cohomology vanishes in degree `j`, the Koszul homology vanishes in degree
`|ι| - j`. -/
theorem koszulCycles_le_koszulBoundaries {i j : ℕ} (hij : i + j = Fintype.card ι)
    (h : KoszulExact x M j) : koszulCycles x M i ≤ koszulBoundaries x M i := by
  rintro f ⟨hf, hf0⟩
  obtain ⟨g, hg, hgf⟩ := h (koszulStar A f) (fun τ hτ => by
    rw [koszulStar, hf _ (by rw [card_compl]; have := card_le_univ τ; omega), smul_zero])
    fun τ => by
      rw [koszulDiff_koszulStar, koszulStar, show koszulBoundary x M f = 0 from hf0, Pi.zero_apply,
        smul_zero]
  let g' : Finset ι → M := fun τ => dualSign A τᶜ • g τᶜ
  have hg' : koszulStar A g' = g := funext fun τ => by
    rw [koszulStar]
    simp only [g']
    rw [compl_compl, smul_smul, dualSign_mul_self, one_smul]
  refine ⟨g', fun τ hτ => ?_, funext fun τ => ?_⟩
  · simp only [g']
    rw [hg _ (by rw [card_compl]; have := card_le_univ τ; omega), smul_zero]
  · have h1 := hgf τᶜ
    rw [← hg', koszulDiff_koszulStar, koszulStar, koszulStar, compl_compl] at h1
    have h2 := congrArg (dualSign A τᶜ • ·) h1
    simpa only [smul_smul, dualSign_mul_self, one_smul] using h2

end Duality

/-! ### The variables of a polynomial ring -/

section Variables

omit [Fintype ι] [LinearOrder ι] in
/-- Distinct variables of a polynomial ring form a weakly regular sequence. -/
theorem isWeaklyRegular_X (R : Type*) [CommRing R] {l : List ι} (hl : l.Nodup) :
    IsWeaklyRegular (MvPolynomial ι R) (l.map X : List (MvPolynomial ι R)) := by
  classical
  refine ⟨fun i hi => ?_⟩
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  have hspan : (Ideal.ofList ((l.map X : List (MvPolynomial ι R)).take i) • ⊤ :
      Submodule (MvPolynomial ι R) (MvPolynomial ι R)) =
        Ideal.span (X '' {v | v ∈ l.take i}) := by
    rw [smul_eq_mul, Ideal.mul_top, Ideal.ofList]
    congr 1
    ext p
    simp [← List.map_take]
  rw [hspan]
  intro p hp
  rw [mem_ideal_span_X_image] at hp ⊢
  intro m hm
  have hil : i < l.length := by simpa using hi
  obtain ⟨v, hv, hvm⟩ := hp (m + Finsupp.single l[i] 1) (by
    rw [mem_support_iff, List.getElem_map, smul_eq_mul, mul_comm, coeff_mul_X]
    exact mem_support_iff.mp hm)
  refine ⟨v, hv, ?_⟩
  have hne : l[i] ≠ v := by
    rintro rfl
    obtain ⟨j, hj, hj'⟩ := List.mem_take_iff_getElem.mp hv
    have := (hl.getElem_inj_iff).mp hj'
    omega
  rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm, add_zero] at hvm

/-- **The Koszul complex of the variables** of a polynomial ring over a commutative ring is exact in
positive degrees. -/
theorem koszulCycles_le_koszulBoundaries_X (R : Type*) [CommRing R] (i : ℕ) :
    koszulCycles (X : ι → MvPolynomial ι R) (MvPolynomial ι R) (i + 1) ≤
      koszulBoundaries X (MvPolynomial ι R) (i + 1) := by
  rcases le_or_gt (i + 1) (Fintype.card ι) with hi | hi
  · refine koszulCycles_le_koszulBoundaries X (j := Fintype.card ι - (i + 1)) (by omega)
      (koszulExact_of_isWeaklyRegular X (rs := (univ : Finset ι).toList.map X) ?_
        (isWeaklyRegular_X R (nodup_toList _)) ?_)
    · intro r hr
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      exact Ideal.subset_span ⟨v, rfl⟩
    · rw [List.length_map, length_toList, card_univ]
      omega
  · rintro f ⟨hf, -⟩
    have : f = 0 := funext fun τ => hf τ (by have := card_le_univ τ; omega)
    rw [this]
    exact Submodule.zero_mem _

end Variables

/-! ### The Koszul complex -/

section Complex

variable {A : Type*} [CommRing A] (x : ι → A) (M : Type*) [AddCommGroup M] [Module A M]

variable (A) in
/-- The Koszul chains of degree `i` as functions on the sets with `i` elements. -/
def koszulExtend (i : ℕ) : ({τ : Finset ι // τ.card = i} → M) →ₗ[A] (Finset ι → M) where
  toFun f τ := if h : τ.card = i then f ⟨τ, h⟩ else 0
  map_add' f g := by
    funext τ
    by_cases h : τ.card = i <;> simp [h]
  map_smul' a f := by
    funext τ
    by_cases h : τ.card = i <;> simp [h]

variable {M}

omit [Fintype ι] [LinearOrder ι] in
theorem koszulExtend_apply {i : ℕ} (f : {τ : Finset ι // τ.card = i} → M) {τ : Finset ι}
    (h : τ.card = i) : koszulExtend A M i f τ = f ⟨τ, h⟩ := dite_eq_left h

omit [Fintype ι] [LinearOrder ι] in
theorem koszulExtend_mem {i : ℕ} (f : {τ : Finset ι // τ.card = i} → M) :
    koszulExtend A M i f ∈ koszulChains A M i := fun _ h => dite_eq_right h

omit [Fintype ι] [LinearOrder ι] in
theorem koszulExtend_restrict {i : ℕ} {f : Finset ι → M} (hf : f ∈ koszulChains A M i) :
    koszulExtend A M i (fun τ => f τ.1) = f := by
  funext τ
  by_cases h : τ.card = i
  · rw [koszulExtend_apply _ h]
  · rw [hf τ h, koszulExtend_mem _ τ h]

omit [Fintype ι] [LinearOrder ι] in
theorem koszulExtend_injective (i : ℕ) :
    Function.Injective (koszulExtend (ι := ι) A M i) := fun f g h => funext fun τ => by
  rw [← koszulExtend_apply (A := A) f τ.2, h, koszulExtend_apply (A := A) g τ.2]

variable (M)

/-- The differential of the Koszul complex on the functions on the sets with `i + 1` elements. -/
def koszulStep (i : ℕ) :
    ({τ : Finset ι // τ.card = i + 1} → M) →ₗ[A] ({τ : Finset ι // τ.card = i} → M) :=
  LinearMap.funLeft A M Subtype.val ∘ₗ koszulBoundary x M ∘ₗ koszulExtend A M (i + 1)

variable {M}

theorem koszulExtend_koszulStep {i : ℕ} (f : {τ : Finset ι // τ.card = i + 1} → M) :
    koszulExtend A M i (koszulStep x M i f) = koszulBoundary x M (koszulExtend A M (i + 1) f) :=
  koszulExtend_restrict (koszulBoundary_mem_koszulChains x (koszulExtend_mem f))

theorem koszulStep_koszulStep {i : ℕ} (f : {τ : Finset ι // τ.card = i + 1 + 1} → M) :
    koszulStep x M i (koszulStep x M (i + 1) f) = 0 := by
  refine koszulExtend_injective (A := A) i ?_
  rw [koszulExtend_koszulStep, koszulExtend_koszulStep, koszulBoundary_koszulBoundary, map_zero]

theorem koszulBoundary_smul_const (f : Finset ι → A) (m : M) :
    koszulBoundary x M (fun τ => f τ • m) = fun τ => koszulBoundary x A f τ • m := by
  funext τ
  rw [koszulBoundary_apply, koszulBoundary_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun v _ => by rw [smul_smul, smul_eq_mul]

omit [Fintype ι] [LinearOrder ι] in
theorem koszulExtend_smul_const {i : ℕ} (f : {τ : Finset ι // τ.card = i} → A) (m : M) :
    koszulExtend A M i (fun τ => f τ • m) = fun τ => koszulExtend A A i f τ • m := by
  funext τ
  by_cases h : τ.card = i
  · rw [koszulExtend_apply _ h, koszulExtend_apply _ h]
  · rw [koszulExtend_mem _ τ h, koszulExtend_mem _ τ h, zero_smul]

theorem koszulStep_smul_const {i : ℕ} (f : {τ : Finset ι // τ.card = i + 1} → A) (m : M) :
    koszulStep x M i (fun τ => f τ • m) = fun τ => koszulStep x A i f τ • m := by
  funext τ
  change koszulBoundary x M (koszulExtend A M (i + 1) _) τ.1 =
    koszulBoundary x A (koszulExtend A A (i + 1) f) τ.1 • m
  rw [koszulExtend_smul_const, koszulBoundary_smul_const]

/-- In degree zero, the image of the differential of the Koszul complex of the ring is the ideal of
the `x_v`. -/
theorem range_koszulStep_zero (f : {τ : Finset ι // τ.card = 0} → A) :
    f ∈ LinearMap.range (koszulStep x A 0) ↔
      f ⟨∅, card_empty⟩ ∈ Ideal.span (Set.range x) := by
  have key : ∀ g : {τ : Finset ι // τ.card = 1} → A,
      koszulStep x A 0 g ⟨∅, card_empty⟩ = ∑ v, x v * g ⟨{v}, card_singleton v⟩ := by
    intro g
    change koszulBoundary x A (koszulExtend A A 1 g) ∅ = _
    rw [koszulBoundary_apply, compl_empty]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [insert_empty_eq, koszulExtend_apply _ (card_singleton v), sgn, pos, smul_eq_mul]
    simp [filter_singleton]
  constructor
  · rintro ⟨g, rfl⟩
    rw [key]
    exact Ideal.sum_mem _ fun v _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨v, rfl⟩)
  · intro h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp h
    let g : {τ : Finset ι // τ.card = 1} → A := fun τ => ∑ v, if τ.1 = {v} then c v else 0
    refine ⟨g, funext fun τ => ?_⟩
    obtain ⟨τ, hτ⟩ := τ
    obtain rfl := card_eq_zero.mp hτ
    rw [key, ← hc]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [g, mul_comm]

end Complex

/-! ### Resolutions by free modules -/

section Resolution

variable {A : Type u} [CommRing A] {F : ℕ → Type u} [∀ i, AddCommGroup (F i)] [∀ i, Module A (F i)]
  (d : ∀ i, F (i + 1) →ₗ[A] F i) (hd : ∀ i, d i ∘ₗ d (i + 1) = 0)

/-- The chain complex of a sequence of linear maps. -/
def moduleComplex : ChainComplex (ModuleCat.{u} A) ℕ :=
  ChainComplex.of (fun i => ModuleCat.of A (F i)) (fun i => ModuleCat.ofHom (d i))
    fun i => ModuleCat.hom_ext (hd i)

theorem moduleComplex_d (i : ℕ) : (moduleComplex d hd).d (i + 1) i = ModuleCat.ofHom (d i) := by
  simp [moduleComplex]

variable {Z : Type u} [AddCommGroup Z] [Module A Z] (ε : F 0 →ₗ[A] Z)

theorem moduleComplex_d_comp (h : LinearMap.range (d 0) ≤ LinearMap.ker ε) :
    (moduleComplex d hd).d 1 0 ≫ ModuleCat.ofHom ε = 0 := by
  rw [moduleComplex_d]
  exact ModuleCat.hom_ext (LinearMap.range_le_ker_iff.mp h)

/-- An exact sequence `⋯ → F 1 → F 0 → Z → 0` of projective modules is a projective resolution. -/
def moduleResolution [∀ i, Module.Projective A (F i)] (hε : Function.Surjective ε)
    (h0 : LinearMap.range (d 0) = LinearMap.ker ε)
    (h : ∀ i, LinearMap.range (d (i + 1)) = LinearMap.ker (d i)) :
    ProjectiveResolution (ModuleCat.of A Z) where
  complex := moduleComplex d hd
  projective i := (IsProjective.iff_projective (F i)).mp inferInstance
  π := ((moduleComplex d hd).toSingle₀Equiv _).symm
    ⟨ModuleCat.ofHom ε, moduleComplex_d_comp d hd ε h0.le⟩
  quasiIso := by
    have w := moduleComplex_d_comp d hd ε h0.le
    constructor
    rintro (_ | i)
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _
        ((moduleComplex d hd).shape _ _ (by simp))
        (HomologicalComplex.single_obj_d (c := .down ℕ) ..)
        (HomologicalComplex.single_obj_d (c := .down ℕ) ..)]
      have key : (((moduleComplex d hd).toSingle₀Equiv (ModuleCat.of A Z)).symm
          ⟨ModuleCat.ofHom ε, w⟩).f 0 = ModuleCat.ofHom ε :=
        ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
      constructor
      · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        change LinearMap.range ((moduleComplex d hd).d 1 0).hom = LinearMap.ker (((moduleComplex d
          hd).toSingle₀Equiv (ModuleCat.of A Z)).symm ⟨ModuleCat.ofHom ε, w⟩ |>.f 0).hom
        rw [key, moduleComplex_d]
        exact h0
      · change Epi ((((moduleComplex d hd).toSingle₀Equiv (ModuleCat.of A Z)).symm
          ⟨ModuleCat.ofHom ε, w⟩).f 0)
        rw [key]
        exact (ModuleCat.epi_iff_surjective _).mpr hε
    · rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff_range_eq_ker _ (i := i + 2) (k := i) (by simp) (by simp),
        moduleComplex_d, moduleComplex_d]
      exact h i

/-- The cycles of degree `i`; in degree `0` they are all elements. -/
def moduleCycles : ∀ i, Submodule A (F i)
  | 0 => ⊤
  | i + 1 => LinearMap.ker (d i)

/-- The homology of the chain complex of a sequence of linear maps. -/
def moduleComplexHomologyEquiv (i : ℕ) :
    (moduleCycles d i ⧸ (LinearMap.range (d i)).submoduleOf (moduleCycles d i)) ≃ₗ[A]
      (moduleComplex d hd).homology i := by
  let j : moduleCycles d i →ₗ[A] (moduleComplex d hd).X i := Submodule.subtype _
  have hj : ∀ z, (moduleComplex d hd).d i ((ComplexShape.down ℕ).next i) (j z) = 0 := by
    intro z
    rcases i with _ | i
    · rw [(moduleComplex d hd).shape _ _ (by simp)]
      rfl
    · rw [ChainComplex.next_nat_succ, moduleComplex_d]
      exact z.2
  let Φ := (moduleComplex d hd).moduleCatHomologyClass rfl j hj
  have hΦ : Function.Surjective Φ := by
    refine HomologicalComplex.moduleCatHomologyClass_surjective _ rfl j hj fun f hf => ?_
    refine ⟨⟨f, ?_⟩, rfl⟩
    rcases i with _ | i
    · exact Submodule.mem_top
    · rw [ChainComplex.next_nat_succ, moduleComplex_d] at hf
      exact hf
  have hker : (LinearMap.range (d i)).submoduleOf (moduleCycles d i) = LinearMap.ker Φ := by
    ext z
    rw [Submodule.submoduleOf, Submodule.mem_comap, LinearMap.mem_ker,
      HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ rfl j hj (ChainComplex.prev _ i),
      moduleComplex_d]
    rfl
  exact (Submodule.quotEquivOfEq _ _ hker).trans (Φ.quotKerEquivOfSurjective hΦ)

end Resolution

/-! ### The comparison -/

section Comparison

variable {A : Type max u w} [CommRing A] (x : ι → A)

/-- The Koszul complex of a module as a chain complex. -/
def koszulChainComplex (M : Type max u w) [AddCommGroup M] [Module A M] :
    ChainComplex (ModuleCat.{max u w} A) ℕ :=
  moduleComplex (F := fun i => {τ : Finset ι // τ.card = i} → M) (koszulStep x M)
    fun _ => LinearMap.ext fun f => koszulStep_koszulStep x f

/-- If the Koszul complex of the ring is exact in positive degrees, it is a projective resolution of
the quotient by the ideal of the `x_v`. -/
def koszulResolution (h : ∀ i, koszulCycles x A (i + 1) ≤ koszulBoundaries x A (i + 1)) :
    ProjectiveResolution (ModuleCat.of A (A ⧸ Ideal.span (Set.range x))) :=
  moduleResolution (F := fun i => {τ : Finset ι // τ.card = i} → A) (koszulStep x A)
    (fun _ => LinearMap.ext fun f => koszulStep_koszulStep x f)
    ((Ideal.span (Set.range x)).mkQ ∘ₗ LinearMap.proj ⟨∅, card_empty⟩)
    (by
      rw [LinearMap.coe_comp]
      exact (Submodule.mkQ_surjective _).comp fun a => ⟨fun _ => a, rfl⟩)
    (by
      ext f
      rw [range_koszulStep_zero, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      rfl)
    (fun i => by
      refine le_antisymm ?_ fun f hf => ?_
      · rintro _ ⟨f, rfl⟩
        exact koszulStep_koszulStep x f
      · obtain ⟨g, hg, hgf⟩ := h i (x := koszulExtend A A (i + 1) f)
          ⟨koszulExtend_mem f, by
            change koszulBoundary x A _ = 0
            rw [← koszulExtend_koszulStep, LinearMap.mem_ker.mp hf, map_zero]⟩
        refine ⟨fun τ => g τ.1, koszulExtend_injective (A := A) (i + 1) ?_⟩
        rw [koszulExtend_koszulStep, koszulExtend_restrict hg, hgf])

variable (M : Type max u w) [AddCommGroup M] [Module A M]

/-- The homology of the Koszul complex as a chain complex is the Koszul homology. -/
def koszulChainComplexHomologyEquiv (i : ℕ) :
    koszulHomology x M i ≃ₗ[A] (koszulChainComplex.{u} x M).homology i := by
  have hmem : ∀ f : {τ : Finset ι // τ.card = i} → M, f ∈ moduleCycles
      (F := fun i => {τ : Finset ι // τ.card = i} → M) (koszulStep x M) i ↔
        koszulBoundary x M (koszulExtend A M i f) = 0 := by
    intro f
    rcases i with _ | i
    · refine iff_of_true Submodule.mem_top (funext fun τ => ?_)
      rw [koszulBoundary_apply]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [koszulExtend_mem _ _ (by rw [ne_eq, card_eq_zero]; exact insert_ne_empty v τ), smul_zero]
    · change koszulStep x M i f = 0 ↔ _
      rw [← koszulExtend_koszulStep, ← map_zero (koszulExtend A M i),
        (koszulExtend_injective i).eq_iff]
  let e : koszulCycles x M i ≃ₗ[A] moduleCycles
      (F := fun i => {τ : Finset ι // τ.card = i} → M) (koszulStep x M) i :=
    { toFun := fun z => ⟨fun τ => z.1 τ.1, (hmem _).2 (by
        rw [koszulExtend_restrict z.2.1]; exact z.2.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨koszulExtend A M i f.1, koszulExtend_mem _, (hmem _).1 f.2⟩
      left_inv := fun z => Subtype.ext (koszulExtend_restrict z.2.1)
      right_inv := fun f => Subtype.ext (funext fun τ => koszulExtend_apply (A := A) f.1 τ.2) }
  refine (Submodule.Quotient.equiv _ ((LinearMap.range (koszulStep x M i)).submoduleOf (moduleCycles
    (F := fun i => {τ : Finset ι // τ.card = i} → M) (koszulStep x M) i)) e ?_).trans
      (moduleComplexHomologyEquiv (F := fun i => {τ : Finset ι // τ.card = i} → M) (koszulStep x M)
        _ i)
  ext f
  rw [Submodule.mem_map_equiv, Submodule.submoduleOf, Submodule.mem_comap, Submodule.submoduleOf,
    Submodule.mem_comap]
  constructor
  · rintro ⟨g, hg, hgz⟩
    refine ⟨fun τ => g τ.1, koszulExtend_injective (A := A) i ?_⟩
    rw [koszulExtend_koszulStep, koszulExtend_restrict hg, hgz]
    rfl
  · rintro ⟨g, hg⟩
    refine ⟨koszulExtend A M (i + 1) g, koszulExtend_mem g, ?_⟩
    rw [← koszulExtend_koszulStep, hg]
    rfl

open TensorProduct in
omit M [AddCommGroup M] [Module A M] in
theorem koszulStep_piScalarRight {A : Type*} [CommRing A] (x : ι → A) (M : Type*) [AddCommGroup M]
    [Module A M] (i : ℕ) (t : M ⊗[A] ({τ : Finset ι // τ.card = i + 1} → A)) :
    koszulStep x M i (TensorProduct.piScalarRight A A M _ t) =
      TensorProduct.piScalarRight A A M _ ((koszulStep x A i).lTensor M t) := by
  induction t with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul m f =>
    rw [LinearMap.lTensor_tmul, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, TensorProduct.piScalarRightHom_tmul,
      koszulStep_smul_const]

open MonoidalCategory in
/-- The tensor product of a module with the Koszul complex of the ring is the Koszul complex of the
module. -/
def tensorKoszulIso : (((tensoringLeft (ModuleCat.{max u w} A)).obj
      (ModuleCat.of A M)).mapHomologicalComplex _).obj (koszulChainComplex.{u} x A) ≅
    koszulChainComplex.{u} x M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (TensorProduct.piScalarRight A A M {τ : Finset ι // τ.card = i}).toModuleIso) (by
      rintro i j (rfl : j + 1 = i)
      rw [Functor.mapHomologicalComplex_obj_d]
      unfold koszulChainComplex
      rw [moduleComplex_d, moduleComplex_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun t => koszulStep_piScalarRight x M j t))

/-- **`Tor` and Koszul homology.** If the Koszul complex of the ring `A` for the elements `x_v` is
exact in positive degrees, `Tor_i^A(M, A / (x))` is the Koszul homology of `M` in degree `i`. -/
def torEquivKoszulHomology
    (h : ∀ i, koszulCycles x A (i + 1) ≤ koszulBoundaries x A (i + 1)) (i : ℕ) :
    ((Tor (ModuleCat.{max u w} A) i).obj (ModuleCat.of A M)).obj
      (ModuleCat.of A (A ⧸ Ideal.span (Set.range x))) ≃ₗ[A] koszulHomology x M i :=
  (((koszulResolution.{u} x h).isoLeftDerivedObj _ i).toLinearEquiv.trans
    ((HomologicalComplex.homologyFunctor _ _ i).mapIso
      (tensorKoszulIso.{u} x M)).toLinearEquiv).trans
        (koszulChainComplexHomologyEquiv.{u} x M i).symm

end Comparison

/-- **`Tor` and the Koszul homology for the variables.** For a module `M` over the polynomial ring
`S = R[x_v]` over a commutative ring `R`, `Tor_i^S(M, S / (x))` is the Koszul homology of `M` for
the variables in degree `i`; here `S / (x)` is `R`, as a module over `S`. -/
def torEquivKoszulHomologyX (R : Type u) [CommRing R] (M : Type max u w) [AddCommGroup M]
    [Module (MvPolynomial ι R) M] (i : ℕ) :
    ((Tor (ModuleCat.{max u w} (MvPolynomial ι R)) i).obj (ModuleCat.of _ M)).obj
      (ModuleCat.of _ (MvPolynomial ι R ⧸ Ideal.span (Set.range (X : ι → MvPolynomial ι R))))
        ≃ₗ[MvPolynomial ι R] koszulHomology (X : ι → MvPolynomial ι R) M i :=
  torEquivKoszulHomology.{u} X M (koszulCycles_le_koszulBoundaries_X R) i

end TopComb.MonomialIdeals
