module

public import TopComb.SimonProductTverberg.OddObstruction
public import TopComb.SimonProductTverberg.PrimeClasses
public import TopComb.Cohomology.BorelDimension.CharacterSums

@[expose] public section

/-! # The odd-prime product character criterion
Simon, arXiv:2608.02979v2, Proposition 3.1(b), on products of finite cyclic joins.
-/

noncomputable section

set_option maxHeartbeats 2000000

open CategoryTheory MonoidalCategory TopologicalSpace TauCeti AlgebraicTopology
open Finset Set MvPolynomial TopComb.Volovikov TopComb.BorelDimension

namespace TopComb.SimonProductTverberg

variable {p : ℕ} [Fact p.Prime] {k N : ℕ}

local notation "Fp" => ZMod p
local notation "Cₚ" => PrimeCyclic p
local notation "Gₚ" => PrimeGroup p k

/-- The linear character with coefficients a, as a product of powers of the coordinate
characters. -/
def primeCharacter (a : Fin k → Fp) : Gₚ →* Cₚ :=
  ∏ i, (Pi.evalMonoidHom (fun _ : Fin k => Cₚ) i) ^ (a i).val

theorem primeCharacter_apply (a : Fin k → Fp) (g : Gₚ) :
    Multiplicative.toAdd (primeCharacter a g) =
      ∑ i, a i * Multiplicative.toAdd (g i) := by
  simp only [primeCharacter, MonoidHom.finsetProd_apply, toAdd_prod, MonoidHom.pow_apply,
    toAdd_pow, nsmul_eq_mul, Pi.evalMonoidHom_apply, ZMod.natCast_val, ZMod.cast_id', id_eq]

/-- The degree-two class of a linear character is the corresponding linear combination
of the coordinate characteristic classes. -/
theorem primeCharacter_class (hp : p ≠ 2) (a : Fin k → Fp)
    (t : CohomologyGroup Fp (TopCat.of (classifyingSpace Cₚ)) 2) :
    cohomologyMap (TopCat.ofHom (primeCharacter a).classifyingSpaceMap) 2 t =
      ∑ i, a i • cohomologyMap
        (TopCat.ofHom ((Pi.evalMonoidHom (fun _ : Fin k => Cₚ) i).classifyingSpaceMap)) 2 t := by
  rw [primeCharacter]
  have h := classMap_prod (p := p) (d := 2) (Or.inr ⟨hp, rfl⟩) univ
    (Pi.evalMonoidHom (fun _ : Fin k => Cₚ)) (fun i => (a i).val) t
  simpa only [ZMod.natCast_val, ZMod.cast_id', id_eq] using h

variable (m : Fin k → ℕ)

/-- The product of the cyclic quotient maps. -/
def primeProductCover : C((∀ i, PrimeDomain p (m i)), (∀ i, PrimeBase p (m i))) :=
  ⟨Pi.map (fun i => primeProjection p (m i)), continuous_pi fun i =>
    (primeProjection p (m i)).continuous.comp (continuous_apply i)⟩

theorem primeProductCover_cover : IsQuotientCoveringMap (primeProductCover (p := p) m) Gₚ :=
  IsQuotientCoveringMap.pi fun i => primeProjection_cover p (m i)

/-- Coordinate maps on the Borel constructions. -/
def primeBorelCoordinate (i : Fin k) :
    C(borelSpace Gₚ (∀ j, PrimeDomain p (m j)), borelSpace Cₚ (PrimeDomain p (m i))) :=
  borelChangeOfGroup (Pi.evalMonoidHom (fun _ : Fin k => Cₚ) i)
    (ContinuousMap.eval i) (fun _ _ => rfl)

theorem primeQuotient_coordinate (i : Fin k) :
    (ContinuousMap.eval i : C((∀ j, PrimeBase p (m j)), PrimeBase p (m i))).comp
        (borelQuotientProj (primeProductCover_cover m)) =
      (borelQuotientProj (primeProjection_cover p (m i))).comp (primeBorelCoordinate m i) := by
  ext z
  obtain ⟨e,x,rfl⟩ := borelMk_surjective z
  rfl

/-- The product of the free `ZMod p`-spaces of the factors. -/
abbrev PrimeProductDomain (p : ℕ) [NeZero p] {k : ℕ} (m : Fin k → ℕ) := ∀ i, PrimeDomain p (m i)
/-- The product of the quotient spaces of the factors. -/
abbrev PrimeProductBase (p : ℕ) [Fact p.Prime] {k : ℕ} (m : Fin k → ℕ) := ∀ i, PrimeBase p (m i)
local notation "X" => PrimeProductDomain p m
local notation "B" => PrimeProductBase p m

/-- Coordinate classes on the product of the cyclic quotient bases. -/
def primeProductClass (t : CohomologyGroup Fp (TopCat.of (classifyingSpace Cₚ)) 2) (i : Fin k) :
    EvenCohomology Fp (TopCat.of B) :=
  evenMap (TopCat.ofHom (ContinuousMap.eval i : C(B, PrimeBase p (m i))))
    (evenClass even_two (primeClass p (m i) t))

theorem primeProductClass_top
    {t : CohomologyGroup Fp (TopCat.of (classifyingSpace Cₚ)) 2} (ht : t ≠ 0) :
    ∏ i, primeProductClass m t i ^ m i ≠ 0 := by
  have h (i : Fin k) : (primeProductClass m t i) ^ m i =
      evenMap (TopCat.ofHom (ContinuousMap.eval i : C(B, PrimeBase p (m i))))
        (evenClass (even_two_mul (m i)) (cupProd (TopCat.of (PrimeBase p (m i))) 2 (m i)
          fun _ => primeClass p (m i) t)) := by
    rw [primeProductClass, ← map_pow, evenClass_pow_two]
  simp_rw [h]
  apply even_product_nonzero m
  intro i hi
  have hz := primeClass_top_nonzero p (m i) ht
  rw [evenClass_pow_two, hi, map_zero] at hz
  exact hz rfl

theorem primeProductClass_van (t : CohomologyGroup Fp (TopCat.of (classifyingSpace Cₚ)) 2)
    (i : Fin k) : primeProductClass m t i ^ (m i+1) = 0 := by
  rw [primeProductClass, ← map_pow, primeClass_higher_zero, map_zero]

theorem primeProductClass_pull
    (t : CohomologyGroup Fp (TopCat.of (classifyingSpace Cₚ)) 2) (i : Fin k) :
    evenMap (TopCat.ofHom (borelQuotientProj (primeProductCover_cover m))) (primeProductClass m t i) =
    evenMap (TopCat.ofHom (borelBaseProj Gₚ X))
      (evenClass even_two
        (cohomologyMap (TopCat.ofHom ((Pi.evalMonoidHom (fun _ : Fin k => Cₚ) i).classifyingSpaceMap)) 2 t)) := by
  rw [primeProductClass, ← evenMap_comp]
  have h : TopCat.ofHom (borelQuotientProj (primeProductCover_cover m)) ≫
        TopCat.ofHom (ContinuousMap.eval i) =
      TopCat.ofHom (primeBorelCoordinate m i) ≫
        TopCat.ofHom (borelQuotientProj (primeProjection_cover p (m i))) :=
    congrArg TopCat.ofHom (primeQuotient_coordinate m i)
  rw [h, evenMap_comp, evenMap_evenClass, primeClass_pull, ← evenMap_evenClass, ← evenMap_comp,
    ← evenMap_evenClass, ← evenMap_comp]
  have he : TopCat.ofHom (primeBorelCoordinate m i) ≫
      TopCat.ofHom (borelBaseProj Cₚ (PrimeDomain p (m i))) =
      TopCat.ofHom (borelBaseProj Gₚ X) ≫
        TopCat.ofHom ((Pi.evalMonoidHom (fun _ : Fin k => Cₚ) i).classifyingSpaceMap) :=
    congrArg TopCat.ofHom (borelBaseProj_comp_borelChangeOfGroup
      (Pi.evalMonoidHom (fun _ : Fin k => Cₚ) i) (ContinuousMap.eval i) (fun _ _ => rfl))
  rw [he]

/-- A Cartan–Borel projection of a quotient covering induces an injective map of even rings. -/
theorem evenMap_borelQuotient_injective {H Y Z : Type} [Group H] [TopologicalSpace Y]
    [TopologicalSpace Z] [MulAction H Y] {q : Y → Z} (hq : IsQuotientCoveringMap q H) :
    Function.Injective (evenMap (K := Fp) (TopCat.ofHom (borelQuotientProj hq))) := by
  intro a b h
  have hval := congrArg EvenCohomology.val h
  apply EvenCohomology.val_injective
  ext n
  have hn := congrArg (fun x : CohomologyRing Fp (TopCat.of (borelSpace H Y)) => x n) hval
  simp only [val_evenMap, cohomologyRingMap_apply] at hn
  apply (borelCohomologyFieldEquivOfQuotientCovering hq Fp n).injective
  rw [borelCohomologyFieldEquivOfQuotientCovering_apply,
    borelCohomologyFieldEquivOfQuotientCovering_apply]
  exact hn

omit [Fact p.Prime] in
/-- The product of homogeneous degree-two classes in the even ring agrees with the
iterated singular cup product. -/
theorem prod_evenClass_eq_cupProd {Y : TopCat.{0}} (u : Fin N → CohomologyGroup Fp Y 2) :
    (∏ i, evenClass even_two (u i)) = evenClass (even_two_mul N) (cupProd Y 2 N u) := by
  induction N with
  | zero => rw [Fin.prod_univ_zero]; exact evenClass_one.symm
  | succ N ih =>
    rw [Fin.prod_univ_succ, ih]
    exact evenClass_mul _ _ _ (by ring) _ _

/-- The polynomial criterion on a product of finite cyclic joins: a nonzero coefficient
at the dimension tuple forces a common zero for continuous complex character functions. -/
theorem prime_character_zero (hp : p ≠ 2) (a : Fin N → Fin k → Fp)
    (hdeg : N = ∑ i, m i)
    (hc : (∏ j, ∑ i, C (a j i) * MvPolynomial.X i).coeff
      (Finsupp.equivFunOnFinite.symm m) ≠ 0)
    (φ : Fin N → X → ℂ) (hφ : ∀ j, Continuous (φ j))
    (heq : ∀ j (g : Gₚ) x, φ j (g • x) =
      ζ p ^ (Multiplicative.toAdd (primeCharacter (a j) g)).val * φ j x) :
    ∃ x, ∀ j, φ j x = 0 := by
  classical
  have : Nontrivial (CohomologyGroup Fp (TopCat.of (classifyingSpace Cₚ)) 2) :=
    Module.nontrivial_of_finrank_pos (R := Fp) (by
      change 0 < Module.finrank Fp (CyclicCohomologyRing.Coh p 2)
      rw [CyclicCohomologyRing.finrank_coh]
      exact one_pos)
  obtain ⟨t, ht⟩ := exists_ne (0 : CohomologyGroup Fp (TopCat.of (classifyingSpace Cₚ)) 2)
  let c := primeProductClass m t
  let P : MvPolynomial (Fin k) Fp := ∏ j, ∑ i, C (a j i) * MvPolynomial.X i
  have hP : P.IsHomogeneous (∑ i, m i) := by
    rw [← hdeg]
    simpa [P] using IsHomogeneous.prod (univ : Finset (Fin N))
      (fun j => ∑ i, C (a j i) * MvPolynomial.X i) (fun _ => 1)
      (fun j _ => IsHomogeneous.sum _ _ _ fun i _ =>
        by simpa using (isHomogeneous_C (Fin k) (a j i)).mul (isHomogeneous_X Fp i))
  have hpnonzero := aeval_ne_zero_of_top c (primeProductClass_van m t)
    (primeProductClass_top m ht) P hP hc
  by_contra! hno
  let U (j : Fin N) := nzSet (primeCharacter (a j)) (φ j) (heq j)
  let u (j : Fin N) := cohomologyMap
    (TopCat.ofHom (primeCharacter (a j)).classifyingSpaceMap) 2 t
  have hUo : ∀ j, IsOpen (U j : Set X) := fun j => isOpen_nzSet _ _ _ (hφ j)
  have hcover : ∀ x : X, ∃ j, x ∈ U j := hno
  have hu : ∀ j, TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj Gₚ (U j))) 2
      (u j) = 0 := fun j => by
    exact singularCohomologyMap_borelBaseProj_classifyingSpaceMap_circle_eq_zero
      (primeCharacter (a j)) (toCircleMap _ _ _ (hφ j))
      (toCircleMap_smul _ _ _ (hφ j)) (by decide : 2 ≤ 2) t
  have hz := singularCohomologyMap_borelBaseProj_cupProd_eq_zero u U hUo hcover hu
  apply hpnonzero
  apply evenMap_borelQuotient_injective (primeProductCover_cover m)
  rw [map_zero]
  have hEval : MvPolynomial.aeval c P = ∏ j, ∑ i, a j i • c i := by
    simp only [P, map_prod, map_sum, map_mul, aeval_C, aeval_X, ← Algebra.smul_def]
  rw [hEval, map_prod]
  have he (j : Fin N) : evenMap (TopCat.ofHom (borelQuotientProj (primeProductCover_cover m)))
      (∑ i, a j i • c i) = evenMap (TopCat.ofHom (borelBaseProj Gₚ X)) (evenClass even_two (u j)) := by
    simp only [map_sum, map_smul, c, primeProductClass_pull]
    simp only [u, primeCharacter_class hp, map_sum, map_smul]
  simp_rw [he]
  rw [← map_prod, prod_evenClass_eq_cupProd, evenMap_evenClass]
  change cohomologyMap (TopCat.ofHom (borelBaseProj Gₚ X)) (2*N) (cupProd _ 2 N u) = 0 at hz
  rw [hz, map_zero]

end TopComb.SimonProductTverberg
