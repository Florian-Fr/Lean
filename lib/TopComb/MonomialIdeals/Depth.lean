module

public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.RingTheory.Depth.Basic
public import TopComb.MonomialIdeals.LcmLattice
public import TopComb.MonomialIdeals.ProjectiveDimension

/-!
# The equality of Auslander and Buchsbaum for multigraded modules

Let `S = k[x_v]` be the polynomial ring in `n` variables over a field, `𝔪 = (x_v)` the ideal of the
variables, and `M ≠ 0` a multigraded `S`-module with parts of finite dimension. The depth of `M` for
the ideal `𝔪` is Mathlib's `Ideal.depth`: the least `i` with `Ext^i(S / 𝔪, M) ≠ 0`.

* `TopComb.MonomialIdeals.subsingleton_ext_iff_koszulExact`: if the Koszul complex of a ring `A` for
  the elements `x_v` is exact in positive degrees, then `Ext^i(A / (x), M)` vanishes if and only if
  the Koszul cohomology of `M` vanishes in degree `i`.
* `TopComb.MonomialIdeals.subsingleton_ext_iff_koszulHomology`: for `i + j = n` this is true if and
  only if the Koszul homology of `M` vanishes in degree `j`.
* `TopComb.MonomialIdeals.depth_add_projDim`: **the equality of Auslander and Buchsbaum**
  `depth M + pd M = n`, where `pd M` is defined through the Betti numbers.
* `TopComb.MonomialIdeals.depth_faceRing_eq_iff`: the face ring of a complex is Cohen–Macaulay if
  and only if its depth is its Krull dimension.

## References

* M. Auslander and D. A. Buchsbaum, *Homological dimension in local rings*, Trans. Amer. Math. Soc.
  85 (1957).
* C. A. Francisco, J. Mermin and J. Schweig, *A survey of Stanley–Reisner theory*.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial TopComb.SetChain TopComb.FaceRing CategoryTheory Abelian

universe u w

namespace TopComb.MonomialIdeals

/-! ### Linear maps on the Koszul complex -/

section Hom

variable {ι : Type w} [Fintype ι] [LinearOrder ι]
variable {A : Type*} [CommRing A] (x : ι → A) {M : Type*} [AddCommGroup M] [Module A M]

/-- The values of a linear map on the Koszul chains of the ring at the basis elements. -/
def koszulCochain {i : ℕ} (φ : ({τ : Finset ι // τ.card = i} → A) →ₗ[A] M) : Finset ι → M :=
  koszulExtend A M i fun τ => φ (Pi.single τ 1)

omit [Fintype ι] in
theorem koszulCochain_apply {i : ℕ} (φ : ({τ : Finset ι // τ.card = i} → A) →ₗ[A] M)
    (τ : {τ : Finset ι // τ.card = i}) : koszulCochain φ τ.1 = φ (Pi.single τ 1) :=
  koszulExtend_apply (A := A) _ τ.2

omit [Fintype ι] in
theorem koszulCochain_eq_zero {i : ℕ} (φ : ({τ : Finset ι // τ.card = i} → A) →ₗ[A] M)
    {τ : Finset ι} (h : τ.card ≠ i) : koszulCochain φ τ = 0 :=
  koszulExtend_mem (A := A) _ τ h

theorem koszulStep_single {i : ℕ} (σ : {τ : Finset ι // τ.card = i + 1}) :
    koszulStep x A i (Pi.single σ 1) = ∑ v ∈ σ.1.attach, (sgn A σ.1 v * x v) •
      Pi.single ⟨σ.1.erase v, by rw [card_erase_of_mem v.2, σ.2, Nat.add_sub_cancel]⟩ 1 := by
  funext τ
  change koszulBoundary x A (koszulExtend A A (i + 1) (Pi.single σ 1)) τ.1 = _
  have h1 : ∀ ρ : Finset ι, koszulExtend A A (i + 1) (Pi.single σ 1) ρ =
      if ρ = σ.1 then 1 else 0 := by
    intro ρ
    by_cases h : ρ.card = i + 1
    · rw [koszulExtend_apply _ h, Pi.single_apply]
      exact if_congr Subtype.ext_iff rfl rfl
    · rw [koszulExtend_mem _ ρ h, ite_eq_right fun h' => h (by rw [h', σ.2])]
  rw [koszulBoundary_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, Pi.single_apply, h1, Subtype.ext_iff, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_attach σ.1 fun v => if τ.1 = σ.1.erase v then sgn A σ.1 v * x v else 0,
    ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun v => ?_) fun v hv => ?_
  swap
  · rw [(mem_filter.mp hv).2, insert_erase (mem_filter.mp hv).1]
  rw [mem_filter, mem_filter, mem_compl]
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨h3 ▸ mem_insert_self v _, by rw [← h3, erase_insert h2]⟩
  · rintro ⟨h2, h3⟩
    exact ⟨h3 ▸ notMem_erase v _, by rw [h3, insert_erase h2]⟩

/-- The composition with the differential of the Koszul complex is the differential of the Koszul
cochains. -/
theorem koszulCochain_comp {i : ℕ} (φ : ({τ : Finset ι // τ.card = i} → A) →ₗ[A] M) :
    koszulCochain (φ ∘ₗ koszulStep x A i) = koszulDiff x (koszulCochain φ) := by
  funext σ
  by_cases h : σ.card = i + 1
  · rw [koszulCochain_apply _ ⟨σ, h⟩, LinearMap.comp_apply, koszulStep_single, map_sum,
      koszulDiff_apply, ← Finset.sum_attach σ]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, ← koszulCochain_apply]
  · rw [koszulCochain_eq_zero _ h, koszulDiff_apply]
    refine (Finset.sum_eq_zero fun v hv => ?_).symm
    rw [koszulCochain_eq_zero _ fun h' => h (by rw [← h', card_erase_add_one hv]), smul_zero]

theorem koszulCochain_injective {i : ℕ} : Function.Injective
    (koszulCochain : (({τ : Finset ι // τ.card = i} → A) →ₗ[A] M) → Finset ι → M) := by
  intro φ ψ h
  refine LinearMap.pi_ext' fun τ => LinearMap.ext_ring ?_
  change φ (Pi.single τ 1) = ψ (Pi.single τ 1)
  rw [← koszulCochain_apply, h, koszulCochain_apply]

theorem exists_koszulCochain_eq {i : ℕ} {f : Finset ι → M} (hf : ∀ τ, τ.card ≠ i → f τ = 0) :
    ∃ φ : ({τ : Finset ι // τ.card = i} → A) →ₗ[A] M, koszulCochain φ = f := by
  refine ⟨Fintype.linearCombination A fun τ => f τ.1, funext fun τ => ?_⟩
  by_cases h : τ.card = i
  · rw [koszulCochain_apply _ ⟨τ, h⟩, Fintype.linearCombination_apply_single, one_smul]
  · rw [koszulCochain_eq_zero _ h, hf τ h]

end Hom

/-! ### The groups `Ext` -/

section Ext

variable {ι : Type w} [Fintype ι] [LinearOrder ι]
variable {A : Type max u w} [CommRing A] (x : ι → A) (M : Type max u w)
  [AddCommGroup M] [Module A M]

omit [Fintype ι] in
/-- The Koszul cohomology in degree zero: the elements of `M` that are annihilated by the `x_v`. -/
theorem koszulExact_zero_iff : KoszulExact x M 0 ↔ ∀ m : M, (∀ v, x v • m = 0) → m = 0 := by
  constructor
  · intro h m hm
    obtain ⟨g, hg, hgf⟩ := h (fun τ => if τ = ∅ then m else 0)
      (fun τ hτ => ite_eq_right fun h => hτ (by rw [h, card_empty])) fun τ => by
        rw [koszulDiff_apply]
        refine Finset.sum_eq_zero fun v _ => ?_
        split_ifs
        · rw [mul_smul, hm, smul_zero]
        · rw [smul_zero]
    have h1 := hgf ∅
    rw [koszulDiff_apply, Finset.sum_empty, ite_eq_left rfl] at h1
    exact h1.symm
  · intro h f hf hf0
    refine ⟨0, fun _ _ => rfl, fun τ => ?_⟩
    have h1 : f ∅ = 0 := h _ fun v => by
      have h2 := hf0 {v}
      rw [koszulDiff_apply, sum_singleton, ← insert_empty_eq, erase_insert (notMem_empty v),
        mul_smul] at h2
      have h3 := congrArg (sgn A (insert v ∅) v • ·) h2
      simpa only [smul_smul, ← mul_assoc, sgn_sq, one_mul, smul_zero] using h3
    have h2 : f τ = 0 := by
      by_cases hτ : τ = ∅
      · rw [hτ, h1]
      · exact hf τ fun h => hτ (card_eq_zero.mp h)
    rw [h2, koszulDiff_apply]
    exact Finset.sum_eq_zero fun v _ => smul_zero _

/-- **`Ext` and Koszul cohomology.** If the Koszul complex of the ring `A` for the elements `x_v` is
exact in positive degrees, then `Ext^i(A / (x), M)` vanishes if and only if the Koszul cohomology of
`M` vanishes in degree `i`. -/
theorem subsingleton_ext_iff_koszulExact
    (h : ∀ i, koszulCycles x A (i + 1) ≤ koszulBoundaries x A (i + 1)) (i : ℕ) :
    Subsingleton (Ext.{max u w} (ModuleCat.of A (A ⧸ Ideal.span (Set.range x)))
      (ModuleCat.of A M) i) ↔ KoszulExact x M i := by
  rcases i with _ | i
  · rw [Ext.homEquiv₀.subsingleton_congr, koszulExact_zero_iff]
    constructor
    · intro hs m hm
      let φ : (A ⧸ Ideal.span (Set.range x)) →ₗ[A] M :=
        Submodule.liftQ _ (LinearMap.toSpanSingleton A M m) (Ideal.span_le.mpr (by
          rintro _ ⟨v, rfl⟩
          exact hm v))
      have h1 : ModuleCat.ofHom φ = 0 := Subsingleton.elim _ _
      have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) (Submodule.Quotient.mk 1)
      rwa [ModuleCat.hom_ofHom, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply,
        one_smul] at h2
    · intro hs
      refine subsingleton_of_forall_eq 0 fun φ => ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have h1 : φ.hom (Submodule.Quotient.mk 1) = 0 := hs _ fun v => by
        rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
          (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.subset_span (Set.mem_range_self v)),
          map_zero]
      have h2 : (Submodule.Quotient.mk a : A ⧸ Ideal.span (Set.range x)) =
          a • Submodule.Quotient.mk 1 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [h2, map_smul, h1, smul_zero]
      rfl
  · let P := koszulResolution.{u} x h
    have hd : ∀ j, P.complex.d (j + 1) j = ModuleCat.ofHom (koszulStep x A j) := fun j =>
      moduleComplex_d (F := fun i => {τ : Finset ι // τ.card = i} → A) (koszulStep x A)
        (fun _ => LinearMap.ext fun f => koszulStep_koszulStep x f) j
    constructor
    · intro hs f hf hf0
      obtain ⟨φ, rfl⟩ := exists_koszulCochain_eq (A := A) hf
      have hφ : P.complex.d (i + 1 + 1) (i + 1) ≫ ModuleCat.ofHom φ = 0 := by
        rw [hd]
        refine ModuleCat.hom_ext (koszulCochain_injective ?_)
        change koszulCochain (φ ∘ₗ koszulStep x A (i + 1)) = koszulCochain 0
        rw [koszulCochain_comp]
        funext τ
        rw [hf0 τ]
        exact ((koszulExtend A M (i + 1 + 1)).map_zero ▸ rfl :
          (0 : M) = koszulExtend A M (i + 1 + 1) 0 τ)
      obtain ⟨ψ, hψ⟩ := (P.extMk_eq_zero_iff (ModuleCat.ofHom φ) (i + 1 + 1) rfl hφ i rfl).mp
        (Subsingleton.elim _ _)
      let ψ' : ({τ : Finset ι // τ.card = i} → A) →ₗ[A] M := ψ.hom
      refine ⟨koszulCochain ψ', fun τ hτ => koszulCochain_eq_zero _ fun h => hτ (by rw [h]), ?_⟩
      intro τ
      rw [← koszulCochain_comp]
      rw [hd] at hψ
      exact congrFun (congrArg koszulCochain (congrArg ModuleCat.Hom.hom hψ)) τ
    · intro hs
      refine subsingleton_of_forall_eq 0 fun α => ?_
      obtain ⟨φ, hφ, rfl⟩ := P.extMk_surjective α (i + 1 + 1) rfl
      rw [P.extMk_eq_zero_iff φ (i + 1 + 1) rfl hφ i rfl]
      let φ' : ({τ : Finset ι // τ.card = i + 1} → A) →ₗ[A] M := φ.hom
      have h1 : φ' ∘ₗ koszulStep x A (i + 1) = 0 := by
        rw [hd] at hφ
        exact congrArg ModuleCat.Hom.hom hφ
      obtain ⟨g, hg, hgf⟩ := hs (koszulCochain φ') (fun τ hτ => koszulCochain_eq_zero _ hτ)
        fun τ => by
          rw [← koszulCochain_comp, h1]
          exact congrFun (map_zero (koszulExtend A M (i + 1 + 1))) τ
      obtain ⟨ψ, rfl⟩ := exists_koszulCochain_eq (A := A) (i := i) (f := g) fun τ hτ =>
        hg τ fun h => hτ (by omega)
      refine ⟨ModuleCat.ofHom ψ, ?_⟩
      rw [hd]
      refine ModuleCat.hom_ext (koszulCochain_injective ?_)
      change koszulCochain (ψ ∘ₗ koszulStep x A i) = koszulCochain φ'
      rw [koszulCochain_comp]
      exact funext hgf

end Ext

/-! ### The duality of Koszul homology and cohomology -/

section Duality

variable {ι : Type w} [Fintype ι] [LinearOrder ι]
variable {A : Type*} [CommRing A] (x : ι → A) (M : Type*) [AddCommGroup M] [Module A M]

/-- The Koszul homology of `M` in degree `j` vanishes if and only if the Koszul cohomology in degree
`|ι| - j` vanishes. -/
theorem koszulExact_iff {i j : ℕ} (hij : i + j = Fintype.card ι) :
    KoszulExact x M i ↔ Subsingleton (koszulHomology x M j) := by
  have hsub : Subsingleton (koszulHomology x M j) ↔ koszulCycles x M j ≤ koszulBoundaries x M j :=
    Submodule.Quotient.subsingleton_iff.trans Submodule.submoduleOf_eq_top
  rw [hsub]
  refine ⟨koszulCycles_le_koszulBoundaries x (by omega), fun h f hf hf0 => ?_⟩
  let f' : Finset ι → M := fun τ => dualSign A τᶜ • f τᶜ
  have hf' : koszulStar A f' = f := funext fun τ => by
    rw [koszulStar]
    simp only [f']
    rw [compl_compl, smul_smul, dualSign_mul_self, one_smul]
  have h1 : f' ∈ koszulCycles x M j := by
    refine ⟨fun τ hτ => ?_, ?_⟩
    · simp only [f']
      rw [hf _ (by rw [card_compl]; have := card_le_univ τ; omega), smul_zero]
    · refine LinearMap.mem_ker.mpr (funext fun τ => ?_)
      have h2 := hf0 τᶜ
      rw [← hf', koszulDiff_koszulStar, koszulStar, compl_compl] at h2
      have h3 := congrArg (dualSign A τᶜ • ·) h2
      simpa only [smul_smul, dualSign_mul_self, one_smul, smul_zero, Pi.zero_apply] using h3
  obtain ⟨g, hg, hgf⟩ := h h1
  refine ⟨koszulStar A g, fun τ hτ => ?_, fun τ => ?_⟩
  · rw [koszulStar, hg _ (by rw [card_compl]; have := card_le_univ τ; omega), smul_zero]
  · rw [koszulDiff_koszulStar, hgf, hf']

end Duality

/-- **`Ext` and Koszul homology.** If the Koszul complex of the ring `A` for the `n` elements `x_v`
is exact in positive degrees and `i + j = n`, then `Ext^i(A / (x), M)` vanishes if and only if the
Koszul homology of `M` vanishes in degree `j`. -/
theorem subsingleton_ext_iff_koszulHomology {ι : Type w} [Fintype ι] [LinearOrder ι]
    {A : Type max u w} [CommRing A] (x : ι → A) (M : Type max u w) [AddCommGroup M] [Module A M]
    (h : ∀ i, koszulCycles x A (i + 1) ≤ koszulBoundaries x A (i + 1)) {i j : ℕ}
    (hij : i + j = Fintype.card ι) :
    Subsingleton (Ext.{max u w} (ModuleCat.of A (A ⧸ Ideal.span (Set.range x)))
      (ModuleCat.of A M) i) ↔ Subsingleton (koszulHomology x M j) :=
  (subsingleton_ext_iff_koszulExact.{u} x M h i).trans (koszulExact_iff x M hij)

/-! ### Multigraded modules -/

section Multigraded

variable {ι : Type*} {k : Type*} [Field k] [Fintype ι] [LinearOrder ι]
  {M : Type*} [AddCommGroup M] [Module (MvPolynomial ι k) M] [Module k M]
  [IsScalarTower k (MvPolynomial ι k) M] {𝓜 : (ι →₀ ℕ) → Submodule k M}

/-- If the parts of `M` have finite dimension, then so do the parts of `Tor`. -/
theorem finite_torPiece [∀ a, Module.Finite k (𝓜 a)] (i : ℕ) (a : ι →₀ ℕ) :
    Module.Finite k (torPiece 𝓜 i a) := by
  have h1 : degreeChains 𝓜 a ≤
      ⨆ τ : Finset ι, (𝓜 (a - faceExp τ)).map (LinearMap.single k (fun _ => M) τ) := by
    intro f hf
    rw [← Finset.univ_sum_single f]
    refine Submodule.sum_mem _ fun τ _ => Submodule.mem_iSup_of_mem τ ⟨f τ, ?_, rfl⟩
    by_cases h : faceExp τ ≤ a
    · exact (hf τ).1 h
    · rw [(hf τ).2 h]
      exact Submodule.zero_mem _
  have h2 : Module.Finite k (degreeChains 𝓜 a) := Submodule.finiteDimensional_of_le h1
  let W : Submodule k (koszulCycles (X : ι → MvPolynomial ι k) M i) :=
    (degreeChains 𝓜 a).comap ((Submodule.subtype _).restrictScalars k)
  have h3 : Module.Finite k W := Module.Finite.of_injective
    ((((Submodule.subtype _).restrictScalars k).restrict fun z hz => hz : W →ₗ[k] degreeChains 𝓜 a))
      fun z z' h => Subtype.ext (Subtype.ext (congrArg (fun y => (y : degreeChains 𝓜 a).1) h))
  have h4 : torPiece 𝓜 i a = W.map (koszulClass k M i) := by
    ext y
    rw [mem_torPiece]
    rfl
  rw [h4]
  infer_instance

/-- For parts of finite dimension, `Tor_i(M, k)` vanishes if and only if all Betti numbers `β_{i,a}`
vanish. -/
theorem subsingleton_koszulHomology_iff (h : IsMultigraded 𝓜) [∀ a, Module.Finite k (𝓜 a)] (i : ℕ) :
    Subsingleton (koszulHomology (X : ι → MvPolynomial ι k) M i) ↔ ∀ a, bettiNumber 𝓜 i a = 0 := by
  constructor
  · intro hs a
    exact Module.finrank_zero_of_subsingleton
  · intro hb
    refine subsingleton_of_forall_eq 0 fun y => ?_
    have h1 : ∀ a, torPiece 𝓜 i a = ⊥ := fun a => by
      have := finite_torPiece (𝓜 := 𝓜) i a
      exact Submodule.finrank_eq_zero.mp (hb a)
    have h2 : y ∈ ⨆ a, torPiece 𝓜 i a := by
      rw [iSup_torPiece_eq_top h]
      exact Submodule.mem_top
    simpa only [h1, iSup_bot, Submodule.mem_bot] using h2

/-- The lemma of Nakayama for multigraded modules: `M ≠ 0` has minimal generators. -/
theorem nontrivial_koszulHomology_zero [Nontrivial M] (h : IsMultigraded 𝓜) :
    Nontrivial (koszulHomology (X : ι → MvPolynomial ι k) M 0) := by
  by_contra hs
  rw [not_nontrivial_iff_subsingleton] at hs
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨a₀, ha₀⟩ : ∃ a, h.proj a m ≠ 0 := by
    by_contra! hcon
    exact hm (h.proj_eq_zero_of_forall hcon)
  obtain ⟨a, -, ha⟩ := exists_minimal_le_of_wellFoundedLT (fun a => 𝓜 a ≠ ⊥) a₀
    fun h0 => ha₀ ((Submodule.eq_bot_iff _).mp h0 _ (h.proj_mem a₀ m))
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha.prop
  let f : Finset ι → M := Pi.single ∅ m
  have hf : f ∈ koszulCycles (X : ι → MvPolynomial ι k) M 0 := by
    refine ⟨fun τ hτ => Pi.single_eq_of_ne (fun h => hτ (by rw [h, card_empty])) _,
      LinearMap.mem_ker.mpr (funext fun τ => ?_)⟩
    rw [koszulBoundary_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [show f (insert v τ) = 0 from Pi.single_eq_of_ne (insert_ne_empty v τ) _, smul_zero]
  have h1 : koszulClass k M 0 ⟨f, hf⟩ = 0 := Subsingleton.elim _ _
  obtain ⟨g, hg, hgf⟩ := koszulClass_eq_zero_iff.mp h1
  have hfa : f ∈ degreeChains 𝓜 a := fun τ => by
    by_cases hτ : τ = ∅
    · subst hτ
      rw [faceExp_empty, tsub_zero]
      exact ⟨fun _ => by rw [show f ∅ = m from Pi.single_eq_same _ _]; exact hm,
        fun h => absurd bot_le h⟩
    · rw [show f τ = 0 from Pi.single_eq_of_ne hτ _]
      exact ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
  have h2 : koszulBoundary (X : ι → MvPolynomial ι k) M (chainProj h a g) = f := by
    rw [koszulBoundary_chainProj, hgf, chainProj_of_mem h hfa]
  have h3 := congrFun h2 ∅
  rw [koszulBoundary_apply, show f ∅ = m from Pi.single_eq_same _ _] at h3
  refine hm0 (h3.symm.trans (Finset.sum_eq_zero fun v _ => ?_))
  have h4 : chainProj h a g (insert v ∅) = 0 := by
    rw [chainProj_apply]
    split_ifs with h5
    · by_contra h6
      have h7 := ha.le_of_le (y := a - faceExp (insert v ∅))
        (fun h0 => h6 ((Submodule.eq_bot_iff _).mp h0 _ (h.proj_mem _ _))) tsub_le_self
      have h8 := h7 v
      have h9 := h5 v
      rw [faceExp_apply, ite_eq_left (mem_insert_self v ∅)] at h9
      rw [Finsupp.tsub_apply, faceExp_apply, ite_eq_left (mem_insert_self v ∅)] at h8
      omega
    · rfl
  rw [h4, smul_zero]

end Multigraded

/-- **The equality of Auslander and Buchsbaum.** Let `M ≠ 0` be a multigraded module with parts of
finite dimension over the polynomial ring `S = k[x_v]` in `n` variables. The sum of the depth of `M`
for the ideal of the variables and of the projective dimension of `M` is `n`. -/
theorem depth_add_projDim {ι : Type w} {k : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {M : Type max u w} [AddCommGroup M] [Module (MvPolynomial ι k) M] [Module k M]
    [IsScalarTower k (MvPolynomial ι k) M] {𝓜 : (ι →₀ ℕ) → Submodule k M} (h : IsMultigraded 𝓜)
    [∀ a, Module.Finite k (𝓜 a)] [Nontrivial M] :
    (Ideal.span (Set.range (X : ι → MvPolynomial ι k))).depth
      (ModuleCat.of (MvPolynomial ι k) M) + projDim 𝓜 = Fintype.card ι := by
  classical
  let H := koszulHomology (X : ι → MvPolynomial ι k) M
  have hH : ∀ i, Fintype.card ι < i → Subsingleton (H i) := fun i hi => by
    refine Submodule.Quotient.subsingleton_iff.mpr (Submodule.submoduleOf_eq_top.mpr ?_)
    rintro f ⟨hf, -⟩
    have : f = 0 := funext fun τ => hf τ (by have := card_le_univ τ; omega)
    rw [this]
    exact Submodule.zero_mem _
  have h0 : Nontrivial (H 0) := nontrivial_koszulHomology_zero h
  let p := Nat.findGreatest (fun i => Nontrivial (H i)) (Fintype.card ι)
  have hp : Nontrivial (H p) :=
    Nat.findGreatest_spec (P := fun i => Nontrivial (H i)) (Nat.zero_le _) h0
  have hpn : p ≤ Fintype.card ι := Nat.findGreatest_le _
  have hp' : ∀ i, p < i → Subsingleton (H i) := fun i hi => by
    rcases le_or_gt i (Fintype.card ι) with hin | hin
    · exact not_nontrivial_iff_subsingleton.mp (Nat.findGreatest_is_greatest hi hin)
    · exact hH i hin
  have hproj : projDim 𝓜 = p := by
    refine le_antisymm (projDim_le_iff.mpr fun i a hia => ?_) ?_
    · rw [Nat.cast_le]
      by_contra! hlt
      exact hia ((subsingleton_koszulHomology_iff h i).mp (hp' i hlt) a)
    · obtain ⟨a, ha⟩ : ∃ a, bettiNumber 𝓜 p a ≠ 0 := by
        by_contra! hcon
        exact not_subsingleton (H p) ((subsingleton_koszulHomology_iff h p).mpr hcon)
      exact le_projDim ha
  have hdepth : (Ideal.span (Set.range (X : ι → MvPolynomial ι k))).depth
      (ModuleCat.of (MvPolynomial ι k) M) = (Fintype.card ι - p : ℕ) := by
    rw [Ideal.depth, ModuleCat.depth_eq_of_iso_left _
      (Shrink.linearEquiv (MvPolynomial ι k) _).toModuleIso, ModuleCat.depth_eq_iff]
    constructor
    · rw [← not_subsingleton_iff_nontrivial, subsingleton_ext_iff_koszulHomology.{u} X M
        (koszulCycles_le_koszulBoundaries_X k) (j := p) (by omega), not_subsingleton_iff_nontrivial]
      exact hp
    · intro i hi
      rw [subsingleton_ext_iff_koszulHomology.{u} X M (koszulCycles_le_koszulBoundaries_X k)
        (j := Fintype.card ι - i) (by omega)]
      exact hp' _ (by omega)
  rw [hdepth, hproj, ← Nat.cast_add, Nat.sub_add_cancel hpn]

section FaceRing

theorem enat_eq_iff_of_add_eq {e q : ℕ∞} {n d : ℕ} (h : e + q = n) (hd : d ≤ n) :
    e = d ↔ q = (n - d : ℕ) := by
  have he : e ≠ ⊤ := fun h' => by rw [h', top_add] at h; exact ENat.top_ne_natCast _ h
  have hq : q ≠ ⊤ := fun h' => by rw [h', add_top] at h; exact ENat.top_ne_natCast _ h
  lift e to ℕ using he
  lift q to ℕ using hq
  norm_cast at h ⊢
  omega

variable {ι : Type w} {k : Type u} [Field k] [Fintype ι] [LinearOrder ι]

instance finite_ringPiece (a : ι →₀ ℕ) : Module.Finite k (ringPiece ι k a) := by
  have h : ringPiece ι k a ≤ k ∙ (monomial a (1 : k)) := fun p hp => by
    refine Submodule.mem_span_singleton.mpr ⟨p.coeff a, ?_⟩
    ext m
    rw [coeff_smul, coeff_monomial]
    split_ifs with hm
    · rw [hm, smul_eq_mul, mul_one]
    · rw [smul_zero, hp m (Ne.symm hm)]
  exact Submodule.finiteDimensional_of_le h

instance finite_ringQuotPiece (I : Ideal (MvPolynomial ι k)) (a : ι →₀ ℕ) :
    Module.Finite k (ringQuotPiece I a) := by
  unfold ringQuotPiece quotPiece
  infer_instance

/-- **The equality of Auslander and Buchsbaum for monomial ideals.** For a monomial ideal `I ≠ S` in
the polynomial ring in `n` variables, `depth S / I + pd S / I = n`. -/
theorem depth_quotient_add_projDim {I : Ideal (MvPolynomial ι k)} (hI : IsMonomialIdeal I)
    (hI1 : I ≠ ⊤) :
    (Ideal.span (Set.range (X : ι → MvPolynomial ι k))).depth
      (ModuleCat.of (MvPolynomial ι k) (MvPolynomial ι k ⧸ I)) + projDim (ringQuotPiece I) =
        Fintype.card ι := by
  have : Nontrivial (MvPolynomial ι k ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hI1
  exact depth_add_projDim.{u, w} hI.isMultigraded_ringQuotPiece

variable [Nonempty ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **Depth and the Cohen–Macaulay property of face rings.** Let `K` be a complex on a finite set of
vertices, not the full simplex, and `d` the largest number of vertices of a face, which is the Krull
dimension of the face ring. The face ring is Cohen–Macaulay if and only if its depth is `d`. -/
theorem depth_faceRing_eq_iff (hK : univ ∉ K) (hd : ∀ σ ∈ K, σ.card ≤ d)
    (hd' : ∃ σ ∈ augFaces K, σ.card = d) :
    (Ideal.span (Set.range (X : ι → MvPolynomial ι k))).depth (ModuleCat.of (MvPolynomial ι k)
      (MvPolynomial ι k ⧸ stanleyReisnerIdeal k K.faceIdeal)) = d ↔
        TauCeti.Ring.IsCohenMacaulay (K.StanleyReisnerRing k) := by
  rw [← projDim_faceRing_eq_iff hK hd hd']
  have h1 := depth_quotient_add_projDim (k := k) (isMonomialIdeal_faceIdeal K) faceIdeal_ne_top
  have hdn : d ≤ Fintype.card ι := by
    obtain ⟨σ, -, rfl⟩ := hd'
    exact card_le_univ σ
  exact enat_eq_iff_of_add_eq h1 hdn

end FaceRing

end TopComb.MonomialIdeals
