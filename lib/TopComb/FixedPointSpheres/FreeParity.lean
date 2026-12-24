module

public import TopComb.FixedPointSpheres.Complexes

/-!
# Actions without fixed points on cohomology spheres, odd primes

For odd `p` a space `X` with an action of `G = ℤ/p` which is of finite type and a cohomology sphere
of dimension `n` has odd dimension (`TopComb.BorelEuler.IsSphere.odd_of_finiteType`).

The orientation of `X` transgresses to a multiple of the unit through the alternating operators
`g - 1`, `N`, `g - 1`, … of the periodic resolution. If `n` is even, the last operator is `g - 1`.
Since `N = (g - 1)^{p-1}` over `𝔽_p`, the same chain, modified by the powers `(g - 1)^{p-2}`, shows
that the orientation transgresses to zero for the operators `N`, `g - 1`, `N`, …
(`TopComb.BorelEuler.transgresses_shift`). As `Hⁿ⁺¹_G(X)` vanishes, the orientation is then of the
form `(g - 1) u` for a class `u`, which is zero in the reduced cohomology of a sphere.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.BorelEuler

open BorelCyclicDegrees Volovikov.Periodicity
open CyclicCohomologyRing (Coh)

/-- Over `𝔽_p` the polynomial `1 + X + … + X^{p-1}` is `(X - 1)^{p-1}`. -/
theorem sum_range_X_pow (p : ℕ) [Fact p.Prime] :
    ∑ i ∈ Finset.range p, (Polynomial.X : Polynomial (ZMod p)) ^ i =
      (Polynomial.X - 1) ^ (p - 1) := by
  have h0 : (Polynomial.X - 1 : Polynomial (ZMod p)) ≠ 0 := by
    simpa using Polynomial.X_sub_C_ne_zero (1 : ZMod p)
  refine mul_right_cancel₀ h0 ?_
  rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le, sub_pow_char,
    one_pow]

variable {p : ℕ} [Fact p.Prime]

section Operators

variable {E : TopCat.{0}} [MulAction (Cg p) E] [ContinuousConstSMul (Cg p) E]

theorem pullC_shift_pow (n k : ℕ) :
    pullC (p := p) (shift E (Multiplicative.ofAdd (1 : ZMod p))) n ^ k =
      pullC (shift E (Multiplicative.ofAdd (k : ZMod p))) n := by
  induction k with
  | zero =>
    refine LinearMap.ext fun x ↦ ?_
    change x = pbC _ x
    rw [Nat.cast_zero, show shift E (Multiplicative.ofAdd (0 : ZMod p)) = 𝟙 E from
      TopCat.ext fun x ↦ one_smul (Cg p) x]
    exact cochain_ext fun σ ↦ by rw [val_pbC, CategoryTheory.Functor.map_id]; rfl
  | succ k ih =>
    refine LinearMap.ext fun x ↦ ?_
    rw [pow_succ, ih]
    change pbC _ (pbC _ x) = pbC _ x
    rw [pbC_comp]
    congr 1
    refine TopCat.ext fun x ↦ ?_
    change (Multiplicative.ofAdd (1 : ZMod p)) • (Multiplicative.ofAdd (k : ZMod p)) • x = _
    rw [smul_smul, ← ofAdd_add, Nat.cast_succ, add_comm]
    rfl

/-- **The norm operator is a power of** `g - 1`, with coefficients in `𝔽_p`. -/
theorem cyclicOp_false_eq_pow (n : ℕ) :
    cyclicOp (p := p) (E := E) false n = cyclicOp true n ^ (p - 1) := by
  let S := pullC (p := p) (shift E (Multiplicative.ofAdd (1 : ZMod p))) n
  have h := congrArg (Polynomial.aeval S) (sum_range_X_pow p)
  rw [map_sum, map_pow, map_sub, Polynomial.aeval_X, map_one] at h
  simp only [map_pow, Polynomial.aeval_X] at h
  refine Eq.trans ?_ h
  change ∑ g : Cg p, pullC (shift E g) n = _
  refine (Finset.sum_nbij' (fun k : ℕ ↦ Multiplicative.ofAdd (k : ZMod p))
    (fun g ↦ (Multiplicative.toAdd g).val) (fun _ _ ↦ Finset.mem_univ _)
    (fun g _ ↦ Finset.mem_range.2 (ZMod.val_lt _))
    (fun k hk ↦ ZMod.val_cast_of_lt (Finset.mem_range.1 hk))
    (fun g _ ↦ congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val _))
    (fun k _ ↦ pullC_shift_pow n k)).symm

/-- The operator `(g - 1)^{p-2}`. -/
def shiftOp (n : ℕ) : Cc p E n →ₗ[ZMod p] Cc p E n := cyclicOp true n ^ (p - 2)

theorem cyclicOp_true_shiftOp {n : ℕ} (x : Cc p E n) :
    cyclicOp true n (shiftOp n x) = cyclicOp false n x := by
  rw [cyclicOp_false_eq_pow, show p - 1 = p - 2 + 1 by have := (Fact.out : p.Prime).two_le; omega,
    pow_succ']
  rfl

theorem shiftOp_cyclicOp_true {n : ℕ} (x : Cc p E n) :
    shiftOp n (cyclicOp true n x) = cyclicOp false n x := by
  rw [cyclicOp_false_eq_pow, show p - 1 = p - 2 + 1 by have := (Fact.out : p.Prime).two_le; omega,
    pow_succ]
  rfl

theorem dC_shiftOp {n : ℕ} (x : Cc p E n) : dC (shiftOp n x) = shiftOp (n + 1) (dC x) := by
  have h (k : ℕ) : dC ((cyclicOp true n ^ k) x) = (cyclicOp true (n + 1) ^ k) (dC x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← cyclicOp_dC, ih]
  exact h _

/-- **Change of the resolution**: if a cochain of even degree transgresses to `z` through the
operators `g - 1`, `N`, … and `(g - 1)^{p-2} z = 0`, it transgresses to zero through the operators
`N`, `g - 1`, …; the second part is the corresponding statement in odd degrees. -/
theorem transgresses_shift (n : ℕ) {z : Cc p E 0} (hz : shiftOp 0 z = 0) :
    (Even n → ∀ x : Cc p E n, transgresses true n x z → transgresses false n x 0) ∧
      (Odd n → ∀ x : Cc p E n, transgresses false n x z → transgresses true n (shiftOp n x) 0) := by
  induction n with
  | zero =>
    refine ⟨fun _ x hx ↦ ?_, fun h ↦ absurd h (by decide)⟩
    change cyclicOp false 0 x = 0
    rw [← shiftOp_cyclicOp_true, show cyclicOp true 0 x = z from hx, hz]
  | succ n ih =>
    constructor
    · rintro hn x ⟨y, hy, h⟩
      refine ⟨shiftOp n y, ?_, ih.2 (Nat.not_even_iff_odd.1 fun h' ↦ ?_) y h⟩
      · rw [dC_shiftOp, hy, shiftOp_cyclicOp_true]
      · exact Nat.not_even_iff_odd.2 h'.add_one hn
    · rintro hn x ⟨y, hy, h⟩
      refine ⟨y, by rw [hy, cyclicOp_true_shiftOp], ih.1 (Nat.not_odd_iff_even.1 fun h' ↦ ?_) y h⟩
      exact Nat.not_even_iff_odd.2 hn h'.add_one

end Operators

section Sphere

variable {X : Type} [TopologicalSpace X] [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X] {n : ℕ}

/-- The projection of the total space `EG × X` onto `X`. -/
def totalProj (p : ℕ) (X : Type) [TopologicalSpace X] :
    Total p X ⟶ TopCat.of X := TopCat.ofHom ContinuousMap.snd

omit [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X] in
/-- The projection `EG × X → X` induces isomorphisms in cohomology. -/
theorem bijective_totalProj (i : ℕ) : Function.Bijective
    (TopCat.singularCohomologyMap (R := Fp p) (k := ZMod p) (M := Fp p) (totalProj p X) i) := by
  exact (projXEquiv p X i).bijective

/-- **Cohomology spheres of finite type have odd dimension**, for odd `p`. In particular this holds
for free actions of `ℤ/p` on finite dimensional complexes. -/
theorem IsSphere.odd_of_finiteType (h : IsSphere p X n) (hp : p ≠ 2) {t : Coh p 2} (ht : t ≠ 0)
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a} X) : Odd n := by
  by_contra hn
  obtain ⟨x, hx⟩ := h.exists_orientation
  obtain ⟨z, hzx, hz⟩ := transgression_spec h x
  have hπ (g : Cg p) : shift (Total p X) g ≫ totalProj p X =
    totalProj p X ≫ shift (TopCat.of X) g := rfl
  let ζ := HomologicalComplex.cyclesMap (TopCat.singularCochainComplexMap (totalProj p X)) n z
  have hζ : (cochains p (Total p X)).iCycles n ζ =
      pbC (totalProj p X) ((cochains p (TopCat.of X)).iCycles n z) := by
    unfold ζ
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
    rfl
  have hc : (cochains p (Total p X)).homologyπ n ζ =
      TopCat.singularCohomologyMap (totalProj p X) n
        ((cochains p (TopCat.of X)).homologyπ n z) := by
    unfold ζ
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      HomologicalComplex.homologyπ_naturality]
  -- the orientation transgresses to zero for the other resolution
  have h0 : shiftOp 0 (pbC (totalProj p X)
      (transgression h x • one (TopCat.of X) : Cc p (TopCat.of X) 0)) = 0 := by
    have e : pbC (totalProj p X) (transgression h x • one (TopCat.of X) : Cc p (TopCat.of X) 0) =
        (transgression h x • one (Total p X) : Cc p (Total p X) 0) :=
      ((pullC (totalProj p X) 0).map_smul _ _).trans (congrArg _ (pbC_one _))
    rw [e, map_smul, shiftOp,
      show p - 2 = p - 3 + 1 by have := (Fact.out : p.Prime).two_le; omega, pow_succ,
      mul_apply_eq_comp, cyclicOp_one, map_zero, smul_zero]
  have h1 := (transgresses_shift n h0).1 (Nat.not_odd_iff_even.1 hn) _
    (hz.pull (totalProj p X) hπ)
  obtain ⟨y, hy, hy'⟩ := strict_of_extendsAcross (isCovering p X) (normC_section p X) false n _
    (transgresses_zero_iff.1 h1)
  obtain ⟨w, rfl⟩ := cyclicOp_exact (isCovering p X) (normC_section p X) true y hy
  -- correct `w` by a cochain of the Borel construction
  have hdw : cyclicOp true (n + 1) (dC w) = 0 := by
    have e := verticalBoundary_dC hy'
    let a : Cc p (TopCat.of X) n := (cochains p (TopCat.of X)).iCycles n z
    have ha : dC a = 0 := (cochains p (TopCat.of X)).moduleCat_d_iCycles_apply n (n + 1) z
    have e' : dC (pbC (totalProj p X) a) = 0 := by rw [← pbC_dC, ha, pbC_zero]
    rw [dC_sub] at e
    have e'' := (congrArg (· - dC (cyclicOp true n w)) e').symm.trans e
    rw [zero_sub, neg_eq_zero] at e''
    rw [cyclicOp_dC, e'']
  obtain ⟨b, hb⟩ := exists_pbC (isCovering p X) (dC w) hdw
  have hdb : dC b = 0 := injective_pbC (isCovering p X) (by rw [pbC_dC, hb, dC_dC, pbC_zero])
  obtain ⟨v, hv⟩ : ∃ v : Cc p (Base p X) n, dC v = b := by
    have := vanishing_of_finiteType h ht hfin
    let c := (cochains p (Base p X)).moduleCatCyclesMk b (n + 1 + 1) (by simp) hdb
    have e : verticalBoundary (n + 1) ((cochains p (Base p X)).iCycles (n + 1) c) :=
      (verticalBoundary_iff c).2 (Subsingleton.elim _ _)
    rw [show (cochains p (Base p X)).iCycles (n + 1) c = b from
      HomologicalComplex.iCycles_moduleCatCyclesMk ..] at e
    exact e
  let u := w - pbC (quotientMap p X) v
  have hu : dC u = 0 := by rw [dC_sub, ← pbC_dC, hv, hb, sub_self]
  let c := (cochains p (Total p X)).moduleCatCyclesMk u (n + 1) (by simp) hu
  have hcu : (cochains p (Total p X)).iCycles n c = u :=
    HomologicalComplex.iCycles_moduleCatCyclesMk ..
  have hou : cyclicOp true n u = cyclicOp true n w := by
    rw [map_sub, cyclicOp_true, cyclicOp_true (pbC _ v), diff_pbC (isCovering p X), sub_zero]
  rw [← hou, ← hcu, ← hζ] at hy'
  have e1 : (cochains p (Total p X)).homologyπ n ζ =
      (cochains p (Total p X)).homologyπ n (correctionZ (Total p X) false n c) := by
    rw [← verticalBoundary_sub_iff, correctionZ_value]
    exact hy'
  -- return to `X`
  obtain ⟨a, ha⟩ := (bijective_totalProj (p := p) (X := X) n).2
    ((cochains p (Total p X)).homologyπ n c)
  let g := Multiplicative.ofAdd (1 : ZMod p)
  have e2 : (cochains p (TopCat.of X)).homologyπ n z =
      ordinaryPull p (translate p X g) n a - a := by
    apply (bijective_totalProj (p := p) (X := X) n).1
    rw [← hc, e1, correctionZ_class, map_sub, ← ha]
    refine congrArg (· - TopCat.singularCohomologyMap (totalProj p X) n a) ?_
    change TopCat.singularCohomologyMap (shift (Total p X) g) n
      (TopCat.singularCohomologyMap (totalProj p X) n a) = TopCat.singularCohomologyMap
        (totalProj p X) n (TopCat.singularCohomologyMap (shift (TopCat.of X) g) n a)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp, hπ]
  apply hx
  rw [← hzx, reducedClass, LinearMap.comp_apply]
  change reduce p X n ((cochains p (TopCat.of X)).homologyπ n z) = 0
  rw [e2, map_sub, ← reducedPull_apply, h.translate_eq, sub_self]

end Sphere

/-- For odd `p` a finite dimensional complex without fixed points which is a cohomology sphere has
odd dimension. -/
theorem odd_of_isEmpty_complex {X : Type} [TopologicalSpace X] [MulAction (Cg p) X]
    [ContinuousSMul (Cg p) X] (K : GCWComplex (Cg p) (Set.univ : Set X)) {d : ℕ}
    (hd : K.skeletonLT d = Set.univ) {n : ℕ} (hX : IsSphere p X n) (hF : IsEmpty (Fixed p X))
    (hp : p ≠ 2) : Odd n :=
  have ⟨_, ht⟩ := exists_class_two_ne_zero p
  hX.odd_of_finiteType hp ht (finiteType_complex_of_isEmpty K hd hF ht)

end TopComb.BorelEuler
