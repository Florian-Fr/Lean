module

public import TauCeti.AlgebraicTopology.Cohomology.Kunneth
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Prod
public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Part D2: reduction of `⌣ (Bχ)^* e` to the cyclic factor

Part D2 of the proof of Volovikov's theorem (see `Volovikov/Assembly.lean`). All cohomology is
singular cohomology with coefficients in a field `k` (later `𝔽_p`), with chain and cochain
coefficients `𝟙_ (ModuleCat k)` and the cup product along the unitors, as in `TauCeti.lsCupLength`.
Cup products are with the fixed class on the **left**, as in `Volovikov/Periodicity.lean`.

* `injective_singularCup_fst`: if `F` has finite-dimensional homology and `e ⌣ -` is injective on
  `H^*(F)`, then `pr₁^* e ⌣ -` is injective on `H^*(F × X)`. By the Künneth theorem
  (`TopCat.singularCohomologyKunneth_bijective`, `F` first), cross products give an isomorphism
  `⨁_{p + q = m} Hᵖ(F) ⊗ H^q(X) ≅ H^m(F × X)` (`bijective_kunnethCup`), under which
  `pr₁^* e ⌣ -` is `(e ⌣ -) ⊗ id` (`kunnethCup_cupLeftKSource`), injective over a field.
* `injective_singularCup_singularCohomologyMap`: the property transports along maps inducing
  bijections on cohomology.
* `exists_mulEquiv_prod_ker`: a nontrivial `χ : H →* ℤ/p` on a commutative group of exponent `p`
  is the first projection of a splitting `H ≃* ℤ/p × ker χ`.
* `injective_singularCup_classifyingSpaceMap`: the theorem of part D2. Via
  `B H ≅ B(C × K) ≃_w BC × BK` (`isWeakHomotopyEquivalence_classifyingSpaceProdMap`), the class
  `(Bχ)^* e` becomes `pr₁^* e`.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TauCeti AlgebraicTopology
open scoped DirectSum TensorProduct

namespace AdmissiblePrescribable.Volovikov

section Product

variable (k : Type) [Field k]

set_option quotPrecheck false in
/-- Singular cohomology with coefficients in the field `k`. -/
local notation "Hc" => TopCat.singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k))

set_option quotPrecheck false in
/-- The cup product on singular cohomology with coefficients in the field `k`. -/
local notation:max "cupk[" X "]" => TopCat.singularCup X k (λ_ (𝟙_ (ModuleCat.{0} k))).inv
  (λ_ (𝟙_ (ModuleCat.{0} k))).hom

/-- The degree-`m` part `⨁_{p + q = m} Hᵖ(F) ⊗ H^q(X)` of `H^*(F; k) ⊗ H^*(X; k)`. -/
abbrev KSource (F X : TopCat.{0}) (m : ℕ) : Type :=
  ⨁ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = m}, Hc F pq.1.1 ⊗[k] Hc X pq.1.2

/-- The cross product map `⨁_{p + q = m} Hᵖ(F) ⊗ H^q(X) ⟶ H^m(F × X)`,
`b ⊗ a ↦ pr₁^* b ⌣ pr₂^* a`. -/
def kunnethCup (F X : TopCat.{0}) (m : ℕ) : KSource k F X m →ₗ[k] Hc (F ⊗ X) m :=
  DirectSum.toModule k _ _ fun pq ↦ TensorProduct.lift
    ((cupk[F ⊗ X] pq.1.1 pq.1.2 m pq.2).compl₁₂
      (TopCat.singularCohomologyMap (fst F X) pq.1.1).hom
      (TopCat.singularCohomologyMap (snd F X) pq.1.2).hom)

lemma kunnethCup_lof (F X : TopCat.{0}) {m : ℕ} (p q : ℕ) (h : p + q = m) (b : Hc F p)
    (a : Hc X q) :
    kunnethCup k F X m (DirectSum.lof k _
        (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = m} ↦ Hc F pq.1.1 ⊗[k] Hc X pq.1.2)
        ⟨(p, q), h⟩ (b ⊗ₜ a)) =
      cupk[F ⊗ X] p q m h (TopCat.singularCohomologyMap (fst F X) p b)
        (TopCat.singularCohomologyMap (snd F X) q a) := by
  simp [kunnethCup]

/-- The identification of `KSource` with the graded tensor product used by the Künneth map. -/
def toTensorObj (F X : TopCat.{0}) (m : ℕ) :
    KSource k F X m →ₗ[k] (GradedObject.Monoidal.tensorObj (fun p ↦ Hc F p) (fun q ↦ Hc X q) m :
      ModuleCat.{0} k) :=
  DirectSum.toModule k _ _ fun pq ↦
    (GradedObject.Monoidal.ιTensorObj (fun p ↦ Hc F p) (fun q ↦ Hc X q) pq.1.1 pq.1.2 m pq.2).hom

/-- The inverse of `toTensorObj`. -/
def ofTensorObj (F X : TopCat.{0}) (m : ℕ) :
    GradedObject.Monoidal.tensorObj (fun p ↦ Hc F p) (fun q ↦ Hc X q) m ⟶
      ModuleCat.of k (KSource k F X m) :=
  GradedObject.Monoidal.tensorObjDesc fun p q h ↦ ModuleCat.ofHom (DirectSum.lof k _
    (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = m} ↦ Hc F pq.1.1 ⊗[k] Hc X pq.1.2) ⟨(p, q), h⟩)

lemma ofTensorObj_ιTensorObj (F X : TopCat.{0}) {m : ℕ} (p q : ℕ) (h : p + q = m)
    (t : Hc F p ⊗[k] Hc X q) :
    ofTensorObj k F X m
        (GradedObject.Monoidal.ιTensorObj (fun p ↦ Hc F p) (fun q ↦ Hc X q) p q m h t) =
      DirectSum.lof k _
        (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = m} ↦ Hc F pq.1.1 ⊗[k] Hc X pq.1.2) ⟨(p, q), h⟩
        t := by
  rw [ofTensorObj, ← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom (GradedObject.Monoidal.ι_tensorObjDesc _ p q h) _

lemma bijective_toTensorObj (F X : TopCat.{0}) (m : ℕ) :
    Function.Bijective (toTensorObj k F X m) := by
  have h₁ : (ofTensorObj k F X m).hom ∘ₗ toTensorObj k F X m = LinearMap.id := by
    refine DirectSum.linearMap_ext k fun ⟨⟨p, q⟩, h⟩ ↦ LinearMap.ext fun t ↦ ?_
    simp only [LinearMap.comp_apply, toTensorObj, DirectSum.toModule_lof, LinearMap.id_comp]
    exact ofTensorObj_ιTensorObj k F X p q h t
  have h₂ : ofTensorObj k F X m ≫ ModuleCat.ofHom (toTensorObj k F X m) = 𝟙 _ := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h ↦ ModuleCat.hom_ext ?_
    refine LinearMap.ext fun t ↦ ?_
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, Category.comp_id]
    rw [ofTensorObj_ιTensorObj]
    simp [toTensorObj]
  refine ⟨Function.LeftInverse.injective (g := (ofTensorObj k F X m).hom) fun y ↦ ?_,
    Function.RightInverse.surjective (g := (ofTensorObj k F X m).hom) fun t ↦ ?_⟩
  · exact LinearMap.congr_fun h₁ y
  · exact ConcreteCategory.congr_hom h₂ t

/-- **Künneth**: if `F` has finite-dimensional homology, the cross product map
`⨁_{p + q = m} Hᵖ(F) ⊗ H^q(X) ⟶ H^m(F × X)` is bijective. -/
lemma bijective_kunnethCup (F X : TopCat.{0})
    (hF : ∀ p, Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) p).obj
      (𝟙_ (ModuleCat.{0} k))).obj F)) (m : ℕ) :
    Function.Bijective (kunnethCup k F X m) := by
  have heq : kunnethCup k F X m =
      ((F ⊗ X).singularCohomologyChainCoefficientIso k (𝟙_ (ModuleCat.{0} k))
          (λ_ (𝟙_ (ModuleCat.{0} k))).symm m).hom.hom ∘ₗ
        (TopCat.singularCohomologyKunneth F X (𝟙_ (ModuleCat.{0} k)) (𝟙_ (ModuleCat.{0} k)) k
          (λ_ (𝟙_ (ModuleCat.{0} k))).hom m).hom ∘ₗ toTensorObj k F X m := by
    refine DirectSum.linearMap_ext k fun ⟨⟨p, q⟩, h⟩ ↦ TensorProduct.ext' fun b a ↦ ?_
    simp only [LinearMap.comp_apply, toTensorObj, DirectSum.toModule_lof]
    rw [kunnethCup_lof]
    rw [TopCat.singularCohomologyKunneth_ιTensorObj_tmul]
    rw [TauCeti.singularCross_eq_singularCup, TopCat.singularCohomologyChainCoefficientIso_hom,
      Iso.symm_hom, ← TopCat.singularCup_precomp, Category.comp_id]
  rw [heq]
  exact ((F ⊗ X).singularCohomologyChainCoefficientIso k (𝟙_ (ModuleCat.{0} k))
    (λ_ (𝟙_ (ModuleCat.{0} k))).symm m).toLinearEquiv.bijective.comp
    ((TopCat.singularCohomologyKunneth_bijective F X m fun p _ ↦ hF p).comp
      (bijective_toTensorObj k F X m))

variable {F : TopCat.{0}} {n : ℕ}

/-- Left multiplication by `e ∈ Hⁿ(F)` on the first tensor factor,
`KSource k F X m ⟶ KSource k F X (n + m)`, `b ⊗ a ↦ (e ⌣ b) ⊗ a`. -/
def cupLeftKSource (X : TopCat.{0}) (e : Hc F n) (m : ℕ) :
    KSource k F X m →ₗ[k] KSource k F X (n + m) :=
  DirectSum.toModule k _ _ fun pq ↦
    DirectSum.lof k _ (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n + m} ↦
        Hc F pq.1.1 ⊗[k] Hc X pq.1.2) ⟨(n + pq.1.1, pq.1.2), by have := pq.2; omega⟩ ∘ₗ
      LinearMap.rTensor _ (cupk[F] n pq.1.1 (n + pq.1.1) rfl e)

lemma kunnethCup_cupLeftKSource (X : TopCat.{0}) (e : Hc F n) (m : ℕ) (y : KSource k F X m) :
    kunnethCup k F X (n + m) (cupLeftKSource k X e m y) =
      cupk[F ⊗ X] n m (n + m) rfl (TopCat.singularCohomologyMap (fst F X) n e)
        (kunnethCup k F X m y) := by
  change (kunnethCup k F X (n + m) ∘ₗ cupLeftKSource k X e m) y =
    (cupk[F ⊗ X] n m (n + m) rfl (TopCat.singularCohomologyMap (fst F X) n e) ∘ₗ
      kunnethCup k F X m) y
  congr 1
  refine DirectSum.linearMap_ext k fun ⟨⟨p, q⟩, h⟩ ↦ TensorProduct.ext' fun b a ↦ ?_
  simp only [cupLeftKSource, LinearMap.comp_apply, DirectSum.toModule_lof,
    LinearMap.rTensor_tmul]
  rw [kunnethCup_lof, kunnethCup_lof, ← TopCat.singularCup_naturality,
    TopCat.singularCup_assoc_unit]

lemma component_cupLeftKSource (X : TopCat.{0}) (e : Hc F n) {m : ℕ} (p q : ℕ) (h : p + q = m)
    (y : KSource k F X m) :
    DirectSum.component k _ _ (⟨(n + p, q), by omega⟩ : {pq : ℕ × ℕ // pq.1 + pq.2 = n + m})
        (cupLeftKSource k X e m y) =
      LinearMap.rTensor _ (cupk[F] n p (n + p) rfl e)
        (DirectSum.component k _ _ (⟨(p, q), h⟩ : {pq : ℕ × ℕ // pq.1 + pq.2 = m}) y) := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | of pq t =>
    obtain ⟨⟨p', q'⟩, h'⟩ := pq
    simp only [← DirectSum.lof_eq_of k, cupLeftKSource, DirectSum.toModule_lof,
      LinearMap.comp_apply]
    by_cases hpq : p' = p ∧ q' = q
    · obtain ⟨rfl, rfl⟩ := hpq
      simp only [DirectSum.component.lof_self]
    · simp only [DirectSum.component.of]
      split_ifs with h₁ h₂ h₂
      all_goals first
        | (exfalso; simp only [Subtype.mk.injEq, Prod.mk.injEq] at *; omega)
        | simp

lemma cupLeftKSource_injective (X : TopCat.{0}) (e : Hc F n)
    (he : ∀ p, Function.Injective (cupk[F] n p (n + p) rfl e)) (m : ℕ) :
    Function.Injective (cupLeftKSource k X e m) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  refine DirectSum.ext_component k fun ⟨⟨p, q⟩, h⟩ ↦ ?_
  have h₀ : p + q = m := h
  have := congrArg (DirectSum.component k _ _
    (⟨(n + p, q), by omega⟩ : {pq : ℕ × ℕ // pq.1 + pq.2 = n + m})) hy
  rw [component_cupLeftKSource k X e p q h₀, map_zero] at this
  rw [map_zero]
  exact (injective_iff_map_eq_zero _).1
    (Module.Flat.rTensor_preserves_injective_linearMap _ (he p)) _ this

/-- **Left multiplication by a pulled-back class is injective on a product.** Let `F` have
finite-dimensional homology `Hₚ(F; k)` in every degree, over a field `k`, and let `e ∈ Hⁿ(F; k)` be
such that `e ⌣ -` is injective on `H^*(F; k)`. Then `pr₁^* e ⌣ -` is injective on
`H^*(F × X; k)`, for every space `X`. -/
theorem injective_singularCup_fst (F X : TopCat.{0})
    (hF : ∀ p, Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) p).obj
      (𝟙_ (ModuleCat.{0} k))).obj F))
    {n : ℕ} (e : Hc F n) (he : ∀ (i m : ℕ) (h : n + i = m), Function.Injective (cupk[F] n i m h e))
    (i m : ℕ) (h : n + i = m) :
    Function.Injective (cupk[F ⊗ X] n i m h (TopCat.singularCohomologyMap (fst F X) n e)) := by
  subst h
  intro x x' hxx'
  obtain ⟨y, rfl⟩ := (bijective_kunnethCup k F X hF i).2 x
  obtain ⟨y', rfl⟩ := (bijective_kunnethCup k F X hF i).2 x'
  rw [← kunnethCup_cupLeftKSource, ← kunnethCup_cupLeftKSource] at hxx'
  rw [cupLeftKSource_injective k X e (fun p ↦ he p _ rfl) i
    ((bijective_kunnethCup k F X hF (n + i)).1 hxx')]

/-- **Naturality.** If `f : Y ⟶ Z` induces bijections on cohomology and `u ⌣ -` is injective on
`H^*(Z; k)`, then `f^* u ⌣ -` is injective on `H^*(Y; k)`. -/
theorem injective_singularCup_singularCohomologyMap {Y Z : TopCat.{0}} (f : Y ⟶ Z)
    (hf : ∀ i, Function.Bijective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} k))
      (k := k) (M := 𝟙_ (ModuleCat.{0} k)) f i))
    {n : ℕ} (u : Hc Z n) (hu : ∀ (i m : ℕ) (h : n + i = m), Function.Injective (cupk[Z] n i m h u))
    (i m : ℕ) (h : n + i = m) :
    Function.Injective (cupk[Y] n i m h (TopCat.singularCohomologyMap f n u)) := by
  intro a a' haa'
  obtain ⟨b, rfl⟩ := (hf i).2 a
  obtain ⟨b', rfl⟩ := (hf i).2 a'
  rw [TopCat.singularCup_naturality, TopCat.singularCup_naturality] at haa'
  rw [hu i m h ((hf m).1 haa')]

/-- Homology of a chain complex of finitely generated modules over a noetherian ring is finitely
generated. -/
lemma finite_homology {R : Type} [CommRing R] [IsNoetherianRing R]
    (K : ChainComplex (ModuleCat.{0} R) ℕ) (i : ℕ) (hK : Module.Finite R (K.X i)) :
    Module.Finite R (K.homology i) := by
  have : Module.Finite R (K.cycles i) := Module.Finite.of_injective (K.iCycles i).hom
    ((ModuleCat.mono_iff_injective _).1 inferInstance)
  exact Module.Finite.of_surjective (K.homologyπ i).hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)

/-- The classifying space of a finite group has finite-dimensional homology over a field. -/
lemma finite_singularHomology_classifyingSpace (G : Type) [Group G] [Finite G] (i : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) i).obj
      (𝟙_ (ModuleCat.{0} k))).obj (TopCat.of (classifyingSpace G))) := by
  have : Module.Finite k (groupHomology (Rep.trivial k G k) i) :=
    finite_homology _ i (inferInstanceAs (Module.Finite k ((Fin i → G) →₀ k)))
  exact Module.Finite.equiv
    (classifyingSpaceSingularHomologyIsoGroupHomology k G i).toLinearEquiv.symm

end Product

/-- A nontrivial `χ : H →* ℤ/p` on a commutative group of exponent `p` is the second projection
of a splitting `H ≃* ker χ × ℤ/p`: pick `h₀` with `χ h₀ = 1` and split by `c ↦ h₀ ^ c`. -/
theorem exists_mulEquiv_ker_prod {p : ℕ} [Fact p.Prime] {H : Type*} [Group H]
    (hcomm : ∀ g h : H, g * h = h * g) (hexp : ∀ h : H, h ^ p = 1)
    (χ : H →* Multiplicative (ZMod p)) (hχ : χ ≠ 1) :
    ∃ ψ : H ≃* χ.ker × Multiplicative (ZMod p), ∀ h, (ψ h).2 = χ h := by
  obtain ⟨h₁, hh₁⟩ : ∃ h, χ h ≠ 1 := by
    by_contra hc
    push Not at hc
    exact hχ (MonoidHom.ext hc)
  set a := Multiplicative.toAdd (χ h₁) with ha_def
  have ha : a ≠ 0 := fun h ↦ hh₁ (by rw [← ofAdd_toAdd (χ h₁), ← ha_def, h, ofAdd_zero])
  set h₀ := h₁ ^ (a⁻¹).val
  have hχ₀ : χ h₀ = Multiplicative.ofAdd 1 := by
    rw [map_pow, ← ofAdd_toAdd (χ h₁), ← ha_def, ← ofAdd_nsmul, nsmul_eq_mul,
      ZMod.natCast_zmod_val, inv_mul_cancel₀ ha]
  have hmod (N : ℕ) : h₀ ^ (N % p) = h₀ ^ N := by
    conv_rhs => rw [← Nat.div_add_mod N p, pow_add, pow_mul, hexp, one_pow, one_mul]
  let s : Multiplicative (ZMod p) →* H :=
    { toFun := fun c ↦ h₀ ^ (Multiplicative.toAdd c).val
      map_one' := by simp
      map_mul' := fun c d ↦ by
        rw [toAdd_mul, ZMod.val_add, hmod, pow_add] }
  have hs (c : Multiplicative (ZMod p)) : χ (s c) = c := by
    change χ (h₀ ^ (Multiplicative.toAdd c).val) = c
    rw [map_pow, hχ₀, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val,
      ofAdd_toAdd]
  let φ : χ.ker × Multiplicative (ZMod p) →* H :=
    { toFun := fun x ↦ x.1 * s x.2
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul]
        rw [mul_assoc, mul_assoc, ← mul_assoc (y.1 : H), hcomm (y.1 : H) (s x.2), mul_assoc] }
  have hφχ (x : χ.ker × Multiplicative (ZMod p)) : χ (φ x) = x.2 := by
    change χ (x.1 * s x.2) = x.2
    rw [map_mul, x.1.2, hs, one_mul]
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y hxy ↦ ?_, fun h ↦ ?_⟩
    · have h2 : x.2 = y.2 := by rw [← hφχ, ← hφχ, hxy]
      have h1 : (x.1 : H) = y.1 := by
        have : (x.1 : H) * s x.2 = y.1 * s y.2 := hxy
        rwa [h2, mul_left_inj] at this
      exact Prod.ext (Subtype.ext h1) h2
    · refine ⟨(⟨h * (s (χ h))⁻¹, ?_⟩, χ h), ?_⟩
      · rw [MonoidHom.mem_ker, map_mul, map_inv, hs, mul_inv_cancel]
      · change h * (s (χ h))⁻¹ * s (χ h) = h
        rw [inv_mul_cancel_right]
  refine ⟨(MulEquiv.ofBijective φ hφ).symm, fun h ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hφ.2 h
  rw [hφχ]
  congr 1
  exact (MulEquiv.ofBijective φ hφ).symm_apply_apply x

/-- A nontrivial `χ : H →* ℤ/p` on a commutative group of exponent `p` is the first projection of
a splitting `H ≃* ℤ/p × ker χ`. -/
theorem exists_mulEquiv_prod_ker {p : ℕ} [Fact p.Prime] {H : Type*} [Group H]
    (hcomm : ∀ g h : H, g * h = h * g) (hexp : ∀ h : H, h ^ p = 1)
    (χ : H →* Multiplicative (ZMod p)) (hχ : χ ≠ 1) :
    ∃ ψ : H ≃* Multiplicative (ZMod p) × χ.ker, ∀ h, (ψ h).1 = χ h := by
  obtain ⟨ψ, hψ⟩ := exists_mulEquiv_ker_prod hcomm hexp χ hχ
  exact ⟨ψ.trans (MulEquiv.prodComm), fun h ↦ hψ h⟩

section Classifying

variable {p : ℕ} [Fact p.Prime]

/-- A group isomorphism induces isomorphisms on the cohomology of classifying spaces. -/
lemma isIso_singularCohomologyMap_classifyingSpaceMap {G G' : Type} [Group G] [Group G']
    (ψ : G ≃* G') (i : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod p)))
      (k := ZMod p) (M := 𝟙_ (ModuleCat.{0} (ZMod p)))
      (TopCat.ofHom ψ.toMonoidHom.classifyingSpaceMap) i) := by
  have h₁ : ψ.symm.toMonoidHom.comp ψ.toMonoidHom = MonoidHom.id G := by ext; simp
  have h₂ : ψ.toMonoidHom.comp ψ.symm.toMonoidHom = MonoidHom.id G' := by ext; simp
  let e : TopCat.of (classifyingSpace G) ≅ TopCat.of (classifyingSpace G') :=
    { hom := TopCat.ofHom ψ.toMonoidHom.classifyingSpaceMap
      inv := TopCat.ofHom ψ.symm.toMonoidHom.classifyingSpaceMap
      hom_inv_id := by
        ext x
        change (ψ.symm.toMonoidHom.classifyingSpaceMap.comp
          ψ.toMonoidHom.classifyingSpaceMap) x = x
        rw [← MonoidHom.classifyingSpaceMap_comp, h₁, MonoidHom.classifyingSpaceMap_id]
        rfl
      inv_hom_id := by
        ext x
        change (ψ.toMonoidHom.classifyingSpaceMap.comp
          ψ.symm.toMonoidHom.classifyingSpaceMap) x = x
        rw [← MonoidHom.classifyingSpaceMap_comp, h₂, MonoidHom.classifyingSpaceMap_id]
        rfl }
  exact ((TauCeti.singularCohomologyFunctor _ (ZMod p) _ i).mapIso e.op).isIso_hom

/-- **Theorem (D2).** Let `C = ℤ/p` and let `e ∈ Hⁿ(BC; 𝔽_p)` be such that `e ⌣ -` is injective
on `H^*(BC; 𝔽_p)`. Let `H` be a commutative group of exponent `p` and `χ : H →* C` nontrivial.
Then `(Bχ)^* e ⌣ -` is injective on `H^*(BH; 𝔽_p)`. -/
theorem injective_singularCup_classifyingSpaceMap {H : Type} [Group H]
    (hcomm : ∀ g h : H, g * h = h * g) (hexp : ∀ h : H, h ^ p = 1)
    (χ : H →* Multiplicative (ZMod p)) (hχ : χ ≠ 1) {n : ℕ}
    (e : (TopCat.of (classifyingSpace (Multiplicative (ZMod p)))).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) n)
    (he : ∀ (i m : ℕ) (h : n + i = m), Function.Injective
      ((TopCat.of (classifyingSpace (Multiplicative (ZMod p)))).singularCup (ZMod p)
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).hom n i m h e))
    (i m : ℕ) (h : n + i = m) :
    Function.Injective
      ((TopCat.of (classifyingSpace H)).singularCup (ZMod p)
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).hom n i m h
        (TopCat.singularCohomologyMap (TopCat.ofHom χ.classifyingSpaceMap) n e)) := by
  obtain ⟨ψ, hψ⟩ := exists_mulEquiv_prod_ker hcomm hexp χ hχ
  let BC := TopCat.of (classifyingSpace (Multiplicative (ZMod p)))
  let BK := TopCat.of (classifyingSpace χ.ker)
  let g : TopCat.of (classifyingSpace (Multiplicative (ZMod p) × χ.ker)) ⟶ BC ⊗ BK :=
    TopCat.ofHom (classifyingSpaceProdMap (Multiplicative (ZMod p)) χ.ker)
  let f : TopCat.of (classifyingSpace H) ⟶ BC ⊗ BK :=
    TopCat.ofHom ψ.toMonoidHom.classifyingSpaceMap ≫ g
  have hf (j : ℕ) : Function.Bijective (TopCat.singularCohomologyMap
      (R := 𝟙_ (ModuleCat.{0} (ZMod p))) (k := ZMod p) (M := 𝟙_ (ModuleCat.{0} (ZMod p))) f j) := by
    have hg : Function.Bijective (TopCat.singularCohomologyMap
        (R := 𝟙_ (ModuleCat.{0} (ZMod p))) (k := ZMod p) (M := 𝟙_ (ModuleCat.{0} (ZMod p)))
        g j) := by
      have hwe := isWeakHomotopyEquivalence_classifyingSpaceProdMap (Multiplicative (ZMod p))
        χ.ker
      have hb := (hwe.singularCohomologyFieldEquiv (ZMod p) j).bijective
      have heq : ⇑(hwe.singularCohomologyFieldEquiv (ZMod p) j) =
          ⇑(TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod p))) (k := ZMod p)
            (M := 𝟙_ (ModuleCat.{0} (ZMod p))) g j) :=
        funext fun α ↦ hwe.singularCohomologyFieldEquiv_apply (ZMod p) j α
      rwa [heq] at hb
    have hψ' := isIso_singularCohomologyMap_classifyingSpaceMap (p := p) ψ j
    rw [TopCat.singularCohomologyMap_comp, CategoryTheory.hom_comp]
    exact (ConcreteCategory.bijective_of_isIso _).comp hg
  have hfχ : f ≫ fst BC BK = TopCat.ofHom χ.classifyingSpaceMap := by
    have hfst : (MonoidHom.fst (Multiplicative (ZMod p)) χ.ker).comp ψ.toMonoidHom = χ := by
      ext h
      simp [hψ]
    ext x
    have hx : (MonoidHom.fst (Multiplicative (ZMod p)) χ.ker).classifyingSpaceMap
        (ψ.toMonoidHom.classifyingSpaceMap x) = χ.classifyingSpaceMap x := by
      rw [← ContinuousMap.comp_apply, ← MonoidHom.classifyingSpaceMap_comp, hfst]
    change (classifyingSpaceProdMap (Multiplicative (ZMod p)) χ.ker
      (ψ.toMonoidHom.classifyingSpaceMap x)).1 = χ.classifyingSpaceMap x
    rw [classifyingSpaceProdMap_apply]
    exact hx
  have key := injective_singularCup_singularCohomologyMap (ZMod p) f hf
    (TopCat.singularCohomologyMap (fst BC BK) n e)
    (injective_singularCup_fst (ZMod p) BC BK
      (finite_singularHomology_classifyingSpace (ZMod p) (Multiplicative (ZMod p))) e he) i m h
  rwa [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hfχ] at key

end Classifying

end AdmissiblePrescribable.Volovikov
