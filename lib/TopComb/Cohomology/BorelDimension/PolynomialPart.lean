module

public import TopComb.Cohomology.BorelDimension.PowerModel
public import TopComb.Cohomology.BorelDimension.CharacterSums
public import TopComb.Cohomology.BorelFormulaGysin

/-!
# The polynomial part of the cohomology of an elementary abelian group

Let `p` be a prime and `G ≅ (ℤ/p)ⁿ`. The cohomology ring `H^*(BG; 𝔽_p)` is
`𝔽_p[t₁, …, tₙ] ⊗ Λ[s₁, …, sₙ]` for odd `p` and `𝔽₂[s₁, …, sₙ]` for `p = 2`. Dividing by the
exterior generators gives a ring homomorphism onto a polynomial ring in `n` variables of degree
`d = 2`, respectively `d = 1`. It multiplies the degree by `d`, and it takes the class of a
character `χ` to the linear form of `χ`. This is the polynomial projection that is used in the proof
of Borel's formula; see T. tom Dieck, *Transformation Groups*, de Gruyter 1987, III.(4.37).

* `TopComb.BorelDimension.exists_projection`: the ring homomorphism;
* `TopComb.BorelDimension.polynomialPart`: the projection for a given isomorphism
  `G ≅ (ℤ/p)^σ`, with all the properties required in `TopComb.BorelFormula.PolynomialPart`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology DirectSum
open scoped TensorProduct

namespace TopComb.BorelDimension

/-! ### Gradings -/

section Grading

variable {K : Type} [Field K] {X : TopCat.{0}} {n d : ℕ}

/-- The map `H^*(X) → H^*(X)[T]` that multiplies a class of degree `k` by `Tᵏ`. -/
def degreeMap (K : Type) [Field K] (X : TopCat.{0}) :
    CohomologyRing K X →ₐ[K] Polynomial (CohomologyRing K X) :=
  DirectSum.toAlgebra K (CohomologyGroup K X)
    (fun k ↦ (Polynomial.monomial k).restrictScalars K ∘ₗ cohomologyOf k)
    (by
      change Polynomial.monomial 0 (cohomologyOf 0 cohomologyOne) = 1
      rw [cohomologyOf_one]
      rfl)
    (fun {i j} a b ↦ by
      change Polynomial.monomial (i + j) (cohomologyOf (i + j) (cohomologyCup rfl a b)) =
        Polynomial.monomial i (cohomologyOf i a) * Polynomial.monomial j (cohomologyOf j b)
      rw [Polynomial.monomial_mul_monomial, cohomologyOf_mul rfl])

theorem degreeMap_of (k : ℕ) (a : CohomologyGroup K X k) :
    degreeMap K X (cohomologyOf k a) = Polynomial.monomial k (cohomologyOf k a) :=
  DirectSum.toModule_lof K k a

/-- The substitution `Xᵢ ↦ Tᵈ Xᵢ`. -/
def weightMap (K : Type) [Field K] (n d : ℕ) :
    MvPolynomial (Fin n) K →ₐ[K] Polynomial (MvPolynomial (Fin n) K) :=
  MvPolynomial.aeval fun i ↦ Polynomial.monomial d (MvPolynomial.X i)

theorem weightMap_monomial (m : Fin n →₀ ℕ) (c : K) :
    weightMap K n d (MvPolynomial.monomial m c) =
      Polynomial.monomial (d * m.degree) (MvPolynomial.monomial m c) := by
  induction m using Finsupp.induction_linear generalizing c with
  | zero =>
    rw [map_zero, mul_zero, ← MvPolynomial.C_apply, weightMap, MvPolynomial.aeval_C]
    rfl
  | add f g hf hg =>
    rw [← mul_one c, ← MvPolynomial.monomial_mul_monomial, map_mul, hf, hg,
      Polynomial.monomial_mul_monomial,
      map_add, mul_add]
  | single i k =>
    rw [← mul_one c, ← MvPolynomial.C_mul_monomial, map_mul, ← MvPolynomial.X_pow_eq_monomial,
      map_pow]
    simp only [weightMap, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finsupp.degree_single]
    rw [Polynomial.monomial_pow]
    change Polynomial.C (MvPolynomial.C c) * _ = _
    rw [Polynomial.C_mul_monomial]

theorem coeff_weightMap (q : MvPolynomial (Fin n) K) (m : Fin n →₀ ℕ) (hm : q.coeff m ≠ 0) :
    ((weightMap K n d q).coeff (d * m.degree)).coeff m = q.coeff m := by
  classical
  have h (q : MvPolynomial (Fin n) K) :
      ((weightMap K n d q).coeff (d * m.degree)).coeff m = q.coeff m := by
    induction q using MvPolynomial.induction_on' with
    | add q r hq hr => rw [map_add, Polynomial.coeff_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, hq, hr, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    | monomial m' c =>
      rw [weightMap_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs with h
      · rfl
      · rw [MvPolynomial.coeff_monomial]
        have h' : m' ≠ m := by
          rintro rfl
          exact h rfl
        simp [h']
  exact h q

/-- A ring homomorphism to a polynomial ring that takes each of a set of homogeneous generators of
`H^*(X)` to a variable of weight `d`, or to zero, respects the gradings. -/
theorem degree_of_generators {ι : Type*} {D : ι → ℕ} {g : ∀ i, CohomologyGroup K X (D i)}
    (hg : Algebra.adjoin K (Set.range fun i ↦ cohomologyOf (D i) (g i)) = ⊤)
    (Φ : CohomologyRing K X →ₐ[K] MvPolynomial (Fin n) K)
    (hΦ : ∀ i, (∃ j, D i = d ∧ Φ (cohomologyOf (D i) (g i)) = MvPolynomial.X j) ∨
      Φ (cohomologyOf (D i) (g i)) = 0)
    {k : ℕ} (a : CohomologyGroup K X k) (m : Fin n →₀ ℕ)
    (hm : (Φ (cohomologyOf k a)).coeff m ≠ 0) : k = d * m.degree := by
  have h : (Polynomial.mapAlgHom Φ).comp (degreeMap K X) = (weightMap K n d).comp Φ := by
    refine AlgHom.ext_of_adjoin_eq_top hg ?_
    rintro _ ⟨i, rfl⟩
    change Polynomial.map (Φ : CohomologyRing K X →+* _) (degreeMap K X _) = weightMap K n d (Φ _)
    rw [degreeMap_of, Polynomial.map_monomial]
    change Polynomial.monomial (D i) (Φ _) = _
    obtain ⟨j, hj, h⟩ | h := hΦ i
    · rw [h, hj, weightMap, MvPolynomial.aeval_X]
    · rw [h, map_zero, map_zero]
  have h' := DFunLike.congr_fun h (cohomologyOf k a)
  change Polynomial.map (Φ : CohomologyRing K X →+* _) (degreeMap K X _) =
    weightMap K n d (Φ _) at h'
  rw [degreeMap_of, Polynomial.map_monomial] at h'
  have h₂ := coeff_weightMap (d := d) _ m hm
  rw [← h', Polynomial.coeff_monomial] at h₂
  by_contra hk
  rw [Finsupp.single_eq_of_ne (Ne.symm hk)] at h₂
  exact hm h₂.symm

end Grading

/-! ### The projection -/

variable {p : ℕ} [Fact p.Prime]

local notation "Cₚ" => Multiplicative (ZMod p)

/-- The quotient of `K[t₁, …, tₙ] ⊗ Λ[s₁, …, sₙ]` by the exterior generators. -/
def killExterior (K : Type) [Field K] (n : ℕ) :
    PolynomialTensorExterior K n →ₐ[K] MvPolynomial (Fin n) K :=
  Algebra.TensorProduct.lift (AlgHom.id K _)
    ((Algebra.ofId K (MvPolynomial (Fin n) K)).comp ExteriorAlgebra.algebraMapInv)
    fun _ _ ↦ Commute.all _ _

theorem killExterior_polynomial (K : Type) [Field K] {n : ℕ} (i : Fin n) :
    killExterior K n (polynomialGenerator K i) = MvPolynomial.X i := by
  rw [killExterior, polynomialGenerator, Algebra.TensorProduct.lift_tmul,
    map_one, mul_one]
  rfl

theorem killExterior_exterior (K : Type) [Field K] {n : ℕ} (i : Fin n) :
    killExterior K n (exteriorGenerator K i) = 0 := by
  rw [killExterior, exteriorGenerator, Algebra.TensorProduct.lift_tmul,
    AlgHom.comp_apply, ExteriorAlgebra.algebraMapInv, ExteriorAlgebra.lift_ι_apply,
    LinearMap.zero_apply, map_zero, mul_zero]

/-- **The polynomial part of `H^*((Bℤ/p)ⁿ; 𝔽_p)`.** -/
theorem exists_projection_power (n : ℕ) {d : ℕ} (hd : (p = 2 ∧ d = 1) ∨ (p ≠ 2 ∧ d = 2))
    {t : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace Cₚ)) d} (ht : t ≠ 0) :
    ∃ Φ : CohomologyRing (ZMod p) (TopCat.of (Fin n → classifyingSpace Cₚ)) →ₐ[ZMod p]
        MvPolynomial (Fin n) (ZMod p),
      (∀ i, Φ (cohomologyOf d (cohomologyMap
        (TopCat.ofHom (powerProj _ i)) d t)) = MvPolynomial.X i) ∧
      ∀ (k : ℕ) (a : CohomologyGroup (ZMod p) (TopCat.of (Fin n → classifyingSpace Cₚ)) k)
        (m : Fin n →₀ ℕ), (Φ (cohomologyOf k a)).coeff m ≠ 0 → k = d * m.degree := by
  obtain ⟨rfl, rfl⟩ | ⟨hp, rfl⟩ := hd
  · obtain ⟨e, he⟩ := CyclicCohomologyRing.exists_powerRingEquiv_two ht n
    have h (i) : e.symm.toAlgHom (cohomologyOf 1 (cohomologyMap
        (TopCat.ofHom (powerProj _ i)) 1 t)) = MvPolynomial.X i :=
      (AlgEquiv.symm_apply_eq e).2 (he i).symm
    refine ⟨e.symm.toAlgHom, h, fun k a m ↦ ?_⟩
    refine degree_of_generators (D := fun _ : Fin n ↦ 1) (g := fun i ↦ cohomologyMap
      (TopCat.ofHom (powerProj _ i)) 1 t) ?_ _
      (fun i ↦ Or.inl ⟨i, rfl, h i⟩) a m
    have h' := congrArg (Subalgebra.map e.toAlgHom) (MvPolynomial.adjoin_range_X (R := ZMod 2)
      (σ := Fin n))
    rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top,
      (AlgHom.range_eq_top _).2 e.surjective] at h'
    rwa [show (fun i ↦ cohomologyOf 1 (cohomologyMap (TopCat.ofHom
      (powerProj _ i)) 1 t)) = e.toAlgHom ∘ MvPolynomial.X from
        funext fun i ↦ (he i).symm]
  · have : Nontrivial (CyclicCohomologyRing.Coh p 1) :=
      Module.nontrivial_of_finrank_pos (R := ZMod p) (by
        rw [CyclicCohomologyRing.finrank_coh]; exact one_pos)
    obtain ⟨s, hs⟩ := exists_ne (0 : CyclicCohomologyRing.Coh p 1)
    obtain ⟨e, he, he'⟩ := CyclicCohomologyRing.exists_powerRingEquiv_odd p hp ht hs n
    let Φ := (killExterior (ZMod p) n).comp e.symm.toAlgHom
    have h (i) : Φ (cohomologyOf 2 (cohomologyMap
        (TopCat.ofHom (powerProj _ i)) 2 t)) = MvPolynomial.X i :=
      (congrArg _ ((AlgEquiv.symm_apply_eq e).2 (he i).symm)).trans (killExterior_polynomial _ i)
    have h₁ (i) : Φ (cohomologyOf 1 (cohomologyMap
        (TopCat.ofHom (powerProj _ i)) 1 s)) = 0 :=
      (congrArg _ ((AlgEquiv.symm_apply_eq e).2 (he' i).symm)).trans (killExterior_exterior _ i)
    refine ⟨Φ, h, fun k a m ↦ ?_⟩
    let D : Fin n ⊕ Fin n → ℕ := Sum.elim (fun _ ↦ 2) fun _ ↦ 1
    let g : ∀ i, CohomologyGroup (ZMod p) (TopCat.of (Fin n → classifyingSpace Cₚ)) (D i) :=
      Sum.rec (fun i ↦ cohomologyMap (TopCat.ofHom (powerProj _ i)) 2 t)
        fun i ↦ cohomologyMap (TopCat.ofHom (powerProj _ i)) 1 s
    refine degree_of_generators (D := D) (g := g) ?_ Φ (fun i ↦ ?_) a m
    · have h' := congrArg (Subalgebra.map e.toAlgHom)
        (adjoin_generators (K := ZMod p) (n := n))
      rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top,
        (AlgHom.range_eq_top _).2 e.surjective] at h'
      rwa [show (fun i ↦ cohomologyOf (D i) (g i)) = e.toAlgHom ∘ Sum.elim
        (polynomialGenerator (ZMod p) (n := n))
          (exteriorGenerator (ZMod p)) from funext fun i ↦ by
            rcases i with i | i
            exacts [(he i).symm, (he' i).symm]]
    · rcases i with i | i
      exacts [Or.inl ⟨i, rfl, h i⟩, Or.inr (h₁ i)]

/-- **The polynomial part of `H^*(BG; 𝔽_p)`** for `G ≅ (ℤ/p)ⁿ`: a ring homomorphism to a polynomial
ring that takes the class of the `i`-th coordinate character to the `i`-th variable, and that
divides degrees by `d`. -/
theorem exists_projection {G : Type} [Group G] {n : ℕ} (φ : G ≃* (Fin n → Cₚ)) {d : ℕ}
    (hd : (p = 2 ∧ d = 1) ∨ (p ≠ 2 ∧ d = 2))
    {t : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace Cₚ)) d} (ht : t ≠ 0) :
    ∃ Φ : CohomologyRing (ZMod p) (TopCat.of (classifyingSpace G)) →ₐ[ZMod p]
        MvPolynomial (Fin n) (ZMod p),
      (∀ i, Φ (cohomologyOf d (classMap p
        ((Pi.evalMonoidHom (fun _ : Fin n ↦ Cₚ) i).comp φ.toMonoidHom) d t)) =
          MvPolynomial.X i) ∧
      ∀ (k : ℕ) (a : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace G)) k)
        (m : Fin n →₀ ℕ), (Φ (cohomologyOf k a)).coeff m ≠ 0 → k = d * m.degree := by
  obtain ⟨Φ, h₁, h₂⟩ := exists_projection_power (p := p) n hd ht
  let f : TopCat.of (classifyingSpace G) ⟶ TopCat.of (Fin n → classifyingSpace Cₚ) :=
    TopCat.ofHom φ.toMonoidHom.classifyingSpaceMap ≫ TopCat.ofHom (powerMap Cₚ n)
  have hf (q : ℕ) : Function.Bijective (cohomologyMap (K := ZMod p) f q) := by
    have hi := Volovikov.isIso_singularCohomologyMap_classifyingSpaceMap (p := p) φ q
    have hb := (ConcreteCategory.bijective_of_isIso (TopCat.singularCohomologyMap
      (R := 𝟙_ (ModuleCat.{0} (ZMod p))) (k := ZMod p) (M := 𝟙_ (ModuleCat.{0} (ZMod p)))
      (TopCat.ofHom φ.toMonoidHom.classifyingSpaceMap) q)).comp (bijective_powerMap Cₚ n (ZMod p) q)
    convert hb using 1
    exact funext fun a ↦ cohomologyMap_comp _ _ q a
  let E := cohomologyRingEquiv f hf
  have hE (k : ℕ) (a : CohomologyGroup (ZMod p) (TopCat.of (Fin n → classifyingSpace Cₚ)) k) :
      E.symm (cohomologyOf k (cohomologyMap f k a)) = cohomologyOf k a := by
    rw [AlgEquiv.symm_apply_eq, cohomologyRingEquiv_apply, cohomologyRingMap_of]
  refine ⟨Φ.comp E.symm.toAlgHom, fun i ↦ ?_, fun k a m ↦ ?_⟩
  · have h : classMap p ((Pi.evalMonoidHom (fun _ : Fin n ↦ Cₚ) i).comp φ.toMonoidHom) d t =
        cohomologyMap f d (cohomologyMap
          (TopCat.ofHom (powerProj _ i)) d t) := by
      rw [classMap_comp, cohomologyMap_comp]
      refine congrArg _ ?_
      rw [← cohomologyMap_comp]
      rfl
    change Φ (E.symm _) = _
    rw [h, hE, h₁]
  · obtain ⟨a, rfl⟩ := (hf k).2 a
    change (Φ (E.symm _)).coeff m ≠ 0 → _
    rw [hE]
    exact h₂ k a m

/-! ### The projection for given coordinates -/

section Coordinates

variable {G : Type} [CommGroup G] {σ : Type*} [Fintype σ] (b : G ≃* Multiplicative (σ → ZMod p))

/-- The coordinates of `G ≅ (ℤ/p)^σ`, numbered by `Fin n`. -/
def coordinates : G ≃* (Fin (Fintype.card σ) → Cₚ) where
  toFun g i := Multiplicative.ofAdd (Multiplicative.toAdd (b g) ((Fintype.equivFin σ).symm i))
  invFun x := b.symm (Multiplicative.ofAdd fun j ↦ Multiplicative.toAdd (x (Fintype.equivFin σ j)))
  left_inv g := by
    rw [MulEquiv.symm_apply_eq]
    refine congrArg Multiplicative.ofAdd (funext fun j ↦ ?_)
    rw [toAdd_ofAdd, Equiv.symm_apply_apply]
    rfl
  right_inv x := funext fun i ↦ by
    beta_reduce
    rw [MulEquiv.apply_symm_apply, toAdd_ofAdd, Equiv.apply_symm_apply, ofAdd_toAdd]
  map_mul' g h := funext fun i ↦ by rw [map_mul]; rfl

/-- The `j`-th coordinate character of `G ≅ (ℤ/p)^σ`. -/
def coordinate (j : σ) : G →* Cₚ :=
  (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : σ ↦ ZMod p) j)).comp b.toMonoidHom

omit [Fintype σ] in
theorem coordinate_apply (j : σ) (g : G) :
    coordinate b j g = Multiplicative.ofAdd (Multiplicative.toAdd (b g) j) := rfl

/-- Every character is the product of powers of the coordinate characters, with the coefficients of
its linear form. -/
theorem character_eq_prod (χ : G →* Cₚ) :
    χ = ∏ j, coordinate b j ^
      (BorelFormula.functional b χ (Pi.basisFun (ZMod p) σ j)).val := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine MonoidHom.ext fun g ↦ ?_
  rw [MonoidHom.finsetProd_apply]
  have h := BorelFormula.eval_form b χ (Multiplicative.toAdd (b g))
  rw [BorelFormula.functional_apply, ofAdd_toAdd, MulEquiv.symm_apply_apply] at h
  apply Multiplicative.toAdd.injective
  rw [← h, BorelFormula.form, toAdd_prod]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MonoidHom.pow_apply, toAdd_pow, coordinate_apply, toAdd_ofAdd, nsmul_eq_mul, ZMod.natCast_val,
    ZMod.cast_id']
  rfl

/-- There is a ring homomorphism `H^*(BG; 𝔽_p) → 𝔽_p[X_j | j ∈ σ]` that takes the class of a
character to its linear form and divides degrees by the degree of the periodicity class. -/
theorem exists_coordinate_projection :
    ∃ Φ : CohomologyRing (ZMod p) (TopCat.of (classifyingSpace G)) →ₐ[ZMod p]
        MvPolynomial σ (ZMod p),
      (∀ χ : G →* Cₚ, Φ (cohomologyOf (Volovikov.periodicityDegree p)
        (ElementaryLocalization.linear χ).2) = BorelFormula.form b χ) ∧
      ∀ (k : ℕ) (a : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace G)) k)
        (m : σ →₀ ℕ), (Φ (cohomologyOf k a)).coeff m ≠ 0 →
          k = Volovikov.periodicityDegree p * m.degree := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have ht : ElementaryLocalization.generator p ≠ 0 := fun h ↦
    CyclicCohomologyRing.one_ne_zero p (Classical.choose_spec
      (Volovikov.exists_injective_singularCup p) 0 _ (add_zero _) (by
        change CyclicCohomologyRing.cup p _ _ _ _ (ElementaryLocalization.generator p) _ = _
        rw [h, map_zero, LinearMap.zero_apply, map_zero]))
  obtain ⟨Φ, h₁, h₂⟩ := exists_projection (p := p) (coordinates b) (periodicityDegree_cases p) ht
  let ε := (Fintype.equivFin σ).symm
  let R := MvPolynomial.renameEquiv (ZMod p) ε
  have hc (j : σ) : R (Φ (cohomologyOf (Volovikov.periodicityDegree p)
      (classMap p (coordinate b j) _ (ElementaryLocalization.generator p)))) =
        MvPolynomial.X j := by
    have h := h₁ (Fintype.equivFin σ j)
    rw [show (Pi.evalMonoidHom (fun _ ↦ Cₚ) (Fintype.equivFin σ j)).comp
      (coordinates b).toMonoidHom = coordinate b j from MonoidHom.ext fun g ↦
        congrArg (fun i ↦ Multiplicative.ofAdd (Multiplicative.toAdd (b g) i))
          (Equiv.symm_apply_apply _ j)] at h
    rw [h, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.symm_apply_apply]
  refine ⟨R.toAlgHom.comp Φ, fun χ ↦ ?_, fun k a m hm ↦ ?_⟩
  · change R (Φ (cohomologyOf _ (classMap p χ _ (ElementaryLocalization.generator p)))) = _
    conv_lhs => rw [character_eq_prod b χ]
    rw [classMap_prod (periodicityDegree_cases p), map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, map_smul, hc, MvPolynomial.smul_eq_C_mul, ZMod.natCast_val,
      ZMod.cast_id']
    rfl
  · change (MvPolynomial.rename ε (Φ (cohomologyOf k a))).coeff m ≠ 0 at hm
    obtain ⟨m', rfl, hm'⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hm
    rw [h₂ k a m' hm', Finsupp.degree_mapDomain]

/-- **The polynomial projection of `H^*(BG; 𝔽_p)`** for a finite elementary abelian `p`-group `G`
with coordinates `G ≅ (ℤ/p)^σ`, on homogeneous classes. -/
def polynomialPart : BorelFormula.PolynomialPart b :=
  let Φ := (exists_coordinate_projection b).choose
  have h := (exists_coordinate_projection b).choose_spec
  { val := fun a ↦ Φ (cohomologyOf a.1 a.2)
    one := map_one Φ
    character := h.1
    mul := fun a c ↦ by
      rw [← map_mul, cohomologyOf_mul (n := a.1 + c.1) rfl]
      rfl
    degree := fun a ha ↦ by
      have hd {m : σ →₀ ℕ} (hm : (Φ (cohomologyOf a.1 a.2)).coeff m ≠ 0) :=
        h.2 a.1 a.2 m hm
      obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 ha
      have hp : 0 < Volovikov.periodicityDegree p := by
        unfold Volovikov.periodicityDegree; split <;> decide
      have : (Φ (cohomologyOf a.1 a.2)).IsHomogeneous m.degree := fun m' hm' ↦ by
        have := Nat.eq_of_mul_eq_mul_left hp ((hd hm').symm.trans (hd hm))
        rw [Finsupp.degree_eq_weight_one] at this ⊢
        exact this
      rw [this.totalDegree ha]
      exact hd hm }

end Coordinates

end TopComb.BorelDimension
