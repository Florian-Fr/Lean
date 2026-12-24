module

public import TopComb.InvolutionPairs.TrivialPairs
public import TopComb.Cohomology.ElementaryRelative

/-!
# The fixed points of a pair with an involution and integral Borel cohomology

Let `G = ℤ/2` act on a space `X` with an invariant subset `A`, and let `R` be a ring with a
reduction to `𝔽₂` as in `TopComb.ResidueTwo`, for example `R = ℤ`. Let
`η : H*(BG; R) → 𝔽₂` be the homomorphism with `η(t) = 1` for the Bockstein class `t ∈ H²(BG; R)`.

* `TopComb.InvolutionPairs.SpecialPair`: the tensor product `H*_G(X, A; R) ⊗ 𝔽₂` along `η`, by
  generators and relations;
* `TopComb.InvolutionPairs.fixedPairEquiv`: if the localization theorem holds for `X` and `A`, this
  tensor product is isomorphic to `H*(X^G, A^G; 𝔽₂)`, and the isomorphism respects the parity of
  degrees (`toFixedPair_component`);
* `TopComb.InvolutionPairs.fixedPairEval`: the isomorphism followed by the bijection `1 + β`; it
  carries products with classes of `X` to products (`fixedPairEval_cup`);
* `TopComb.InvolutionPairs.relative_fixedPair`: the localization theorem for `(X, A)`;
* `TopComb.InvolutionPairs.relative_complex`: it holds for finite dimensional `G`-complexes `X` and
  `A`.

This is a relative form of T. tom Dieck, *Transformation Groups*, III (4.45), Exercise 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology Set
open scoped DirectSum

namespace TopComb.InvolutionPairs

open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing BorelCyclicDegrees ResidueTwo BorelInvolution RelativeDouble
open CyclicPairs (borelPairMap restrictMap fixedPart fixedPartMap fixedPartInv ordinaryProduct
  complementMap isFiniteSType_of_map)

section Tensor

variable {R : Type} [CommRing R] (π : ResidueTwo R) {s : Coh 2 1} (hs : s ≠ 0)
  {X : Type} [TopologicalSpace X] [MulAction (Cg 2) X] [ContinuousConstSMul (Cg 2) X]
  (A : SubMulAction (Cg 2) X)

/-- The action of `H*(BG; R)` on `H*_G(X, A; R)` is associative. -/
theorem pairAction_mul {a b c i j : ℕ} (hab : a + b = c) (hi : c + i = j)
    (u : Coho R (BG 2) a) (v : Coho R (BG 2) b) (x : BorelRel R A i) :
    pairAction A hi (cupH hab u v) x =
      pairAction A (show a + (b + i) = j by omega) u (pairAction A rfl v x) := by
  refine (congrArg (fun w ↦ PairCohomology.cup (P := borelPair A) hi w x)
    (cupH_map (projB 2 X) hab u v)).trans ?_
  exact PairCohomology.cup_assoc (P := borelPair A) hab hi rfl (by omega) _ _ _

/-- The total relative cohomology `H*_G(X, A; R)`. -/
abbrev TotalPairR (R : Type) [CommRing R] (A : SubMulAction (Cg 2) X) : Type :=
  ⨁ i, BorelRel R A i

/-- The relations `u x = r x` for `u ∈ H*(BG; R)`, `x ∈ H*_G(X, A; R)` and `r ∈ R` with
`η(u) = r mod 2`. -/
def pairRelations : AddSubgroup (TotalPairR R A) :=
  AddSubgroup.closure {z | ∃ (a b c : ℕ) (h : a + b = c) (u : Coho R (BG 2) a)
    (x : BorelRel R A b) (r : R), π.red r = evR π hs a u ∧
      z = DirectSum.of (fun i ↦ BorelRel R A i) c (pairAction A h u x) -
        DirectSum.of (fun i ↦ BorelRel R A i) b (r • x)}

/-- **The tensor product `H*_G(X, A; R) ⊗ 𝔽₂`** over `H*(BG; R)` along `η`, by generators and
relations. -/
abbrev SpecialPair : Type := TotalPairR R A ⧸ pairRelations π hs A

/-- The class of `x ⊗ 1` for a homogeneous class `x`. -/
def specialPair (i : ℕ) : BorelRel R A i →+ SpecialPair π hs A :=
  (QuotientAddGroup.mk' _).comp (DirectSum.of (fun i ↦ BorelRel R A i) i)

/-- In the tensor product, `u x ⊗ 1 = r x ⊗ 1` if `η(u)` is the residue class of `r`. -/
theorem specialPair_pairAction {a b c : ℕ} (h : a + b = c) (u : Coho R (BG 2) a)
    (x : BorelRel R A b) (r : R) (hr : π.red r = evR π hs a u) :
    specialPair π hs A c (pairAction A h u x) = specialPair π hs A b (r • x) :=
  (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.subset_closure ⟨a, b, c, h, u, x, r, hr, rfl⟩)

/-- In the tensor product, powers of `t` act trivially. -/
theorem specialPair_powers {u : BorelClass (Cg 2) R} (hu : u ∈ powersT π s) {b c : ℕ}
    (h : u.1 + b = c) (x : BorelRel R A b) :
    specialPair π hs A c (pairAction A h u.2 x) = specialPair π hs A b x := by
  rw [specialPair_pairAction π hs A h u.2 x 1 (by rw [map_one, evR_powers π hs hu]), one_smul]

/-- In the tensor product, `t` acts trivially. -/
theorem specialPair_classT {b c : ℕ} (h : 2 + b = c) (x : BorelRel R A b) :
    specialPair π hs A c (pairAction A h (classT π s) x) = specialPair π hs A b x := by
  rw [specialPair_pairAction π hs A h (classT π s) x 1 (by rw [map_one, evR_classT]), one_smul]

/-- A homomorphism on homogeneous classes that is semilinear along `η` extends to the tensor
product. -/
def liftSpecialPair {N : Type} [AddCommGroup N] (f : ∀ i, BorelRel R A i →+ N)
    (hf : ∀ (a b c : ℕ) (h : a + b = c) (u : Coho R (BG 2) a) (x : BorelRel R A b) (r : R),
      π.red r = evR π hs a u → f c (pairAction A h u x) = f b (r • x)) :
    SpecialPair π hs A →+ N :=
  QuotientAddGroup.lift _ (DirectSum.toAddMonoid f) (by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨a, b, c, h, u, x, r, hr, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, DirectSum.toAddMonoid_of,
      DirectSum.toAddMonoid_of, hf a b c h u x r hr, sub_self])

/-- The value of an extended homomorphism on the class of a homogeneous element. -/
theorem liftSpecialPair_specialPair {N : Type} [AddCommGroup N] (f : ∀ i, BorelRel R A i →+ N)
    (hf) (i : ℕ) (x : BorelRel R A i) :
    liftSpecialPair π hs A f hf (specialPair π hs A i x) = f i x :=
  DirectSum.toAddMonoid_of f i x

/-- Homogeneous classes of the same parity have a common representative of their sum. -/
theorem exists_specialPair_add {i j : ℕ} (hij : Even (i + j)) (x : BorelRel R A i)
    (y : BorelRel R A j) : ∃ (k : ℕ) (z : BorelRel R A k), Even (i + k) ∧
      specialPair π hs A k z = specialPair π hs A i x + specialPair π hs A j y := by
  obtain ⟨u, hu, hu'⟩ := exists_mem_powersT π s j
  obtain ⟨v, hv, hv'⟩ := exists_mem_powersT π s ((i + j) / 2)
  obtain ⟨m, hm⟩ := hij
  have h2 : v.1 + j = u.1 + i := by omega
  refine ⟨u.1 + i, pairAction A rfl u.2 x + pairAction A h2 v.2 y, ⟨j + i, by omega⟩, ?_⟩
  rw [map_add, specialPair_powers π hs A hu, specialPair_powers π hs A hv]

/-- Every element of the tensor product is the sum of the classes of a homogeneous element of even
degree and a homogeneous element of odd degree. -/
theorem exists_specialPair_eq (z : SpecialPair π hs A) :
    ∃ (i j : ℕ) (x : BorelRel R A i) (y : BorelRel R A j), Even i ∧ ¬ Even j ∧
      z = specialPair π hs A i x + specialPair π hs A j y := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, 1, 0, 0, Even.zero, by decide, by simp⟩
  | of i x =>
    by_cases hi : Even i
    · exact ⟨i, 1, x, 0, hi, by decide, by rw [map_zero, add_zero]; rfl⟩
    · exact ⟨0, i, 0, x, Even.zero, hi, by rw [map_zero, zero_add]; rfl⟩
  | add z w hz hw =>
    obtain ⟨i, j, x, y, hi, hj, hz⟩ := hz
    obtain ⟨i', j', x', y', hi', hj', hw⟩ := hw
    obtain ⟨k, v, hk, hv⟩ := exists_specialPair_add π hs A (hi.add hi') x x'
    obtain ⟨l, w, hl, hw'⟩ := exists_specialPair_add π hs A
      (show Even (j + j') by rw [Nat.even_add]; tauto) y y'
    refine ⟨k, l, v, w, ?_, ?_, ?_⟩
    · rw [Nat.even_add] at hk
      tauto
    · rw [Nat.even_add] at hl
      tauto
    · rw [map_add, hz, hw, hv, hw']
      abel

end Tensor

section Fixed

variable {R : Type} [CommRing R] (π : ResidueTwo R) {s : Coh 2 1} (hs : s ≠ 0)
  {X : Type} [TopologicalSpace X] [MulAction (Cg 2) X] [ContinuousConstSMul (Cg 2) X]
  (A : SubMulAction (Cg 2) X)

/-- The inclusion of `(X^G, A^G)` in `(X, A)` on Borel constructions. -/
abbrev fixedPairIncl : borelPair (fixedPart 2 A) ⟶ borelPair A :=
  borelPairMap 2 (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg 2) X)) fun _ h ↦ h

/-- The restriction `H*_G(X, A; R) → H*_G(X^G, A^G; R)`. -/
abbrev resPair (R : Type) [CommRing R] (i : ℕ) :
    BorelRel R A i →ₗ[R] BorelRel R (fixedPart 2 A) i :=
  PairLocalization.rel (ModuleCat.of R R) (fixedPairIncl A) i

/-- The restriction to the fixed points preserves products with classes of `X`. -/
theorem resPair_cup {a b c : ℕ} (h : a + b = c) (u : Coho R (Base 2 X) a) (x : BorelRel R A b) :
    resPair A R c (PairCohomology.cup (P := borelPair A) h u x) =
      PairCohomology.cup (P := borelPair (fixedPart 2 A)) h (resR X R a u) (resPair A R b x) :=
  (TopPair.singularCup_naturality R (fixedPairIncl A) _ _ _ _ _ h u x).symm

/-- The restriction to the fixed points is linear over `H*(BG; R)`. -/
theorem resPair_pairAction {a b c : ℕ} (h : a + b = c) (u : Coho R (BG 2) a)
    (x : BorelRel R A b) : resPair A R c (pairAction A h u x) =
      pairAction (fixedPart 2 A) h u (resPair A R b x) := by
  refine (resPair_cup A h _ x).trans (congrArg (fun v ↦ PairCohomology.cup
    (P := borelPair (fixedPart 2 A)) h v (resPair A R b x)) ?_)
  refine (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp _ _ a) u).symm.trans ?_
  exact congrArg (fun q ↦ TopCat.singularCohomologyMap q a u)
    (congrArg TopCat.ofHom (borelBaseProj_comp_borelMap _))

/-- Restriction to the fixed points, followed by the even part. -/
def fixedPartPair (i : ℕ) : BorelRel R A i →+
    OrdinaryRel (fixedPart 2 A : Set (fixedSetSubMulAction (Cg 2) X)) :=
  (evenPartPair π hs (smul_fixedSet X) (fixedPart 2 A) i).comp (resPair A R i).toAddMonoidHom

theorem fixedPartPair_apply (i : ℕ) (x : BorelRel R A i) : fixedPartPair π hs A i x =
    evenPartPair π hs (smul_fixedSet X) (fixedPart 2 A) i (resPair A R i x) := rfl

/-- **The homomorphism** `H*_G(X, A; R) ⊗ 𝔽₂ → H*(X^G, A^G; 𝔽₂)` given by restriction to the fixed
points and the even part. -/
def toFixedPair : SpecialPair π hs A →+
    OrdinaryRel (fixedPart 2 A : Set (fixedSetSubMulAction (Cg 2) X)) :=
  liftSpecialPair π hs A (fixedPartPair π hs A) fun a b c h u x r hr ↦ by
    rw [fixedPartPair_apply, resPair_pairAction, evenPartPair_pairAction, fixedPartPair_apply,
      map_smul, evenPartPair_smul, hr]

theorem toFixedPair_specialPair (i : ℕ) (x : BorelRel R A i) :
    toFixedPair π hs A (specialPair π hs A i x) = fixedPartPair π hs A i x :=
  liftSpecialPair_specialPair π hs A _ _ i x

/-- The components of the image of a class of degree `i` in degrees of the other parity vanish. -/
theorem toFixedPair_component {b i : ℕ} (h : ¬ Even (b + i)) (x : BorelRel R A i) :
    toFixedPair π hs A (specialPair π hs A i x) b = 0 := by
  rw [toFixedPair_specialPair]
  exact evenPartPair_component π hs (smul_fixedSet X) (fixedPart 2 A) h _

variable (hloc : PairLocalization.Relative (ModuleCat.of R R) (powersT π s) (projB 2 X)
    (P := borelPair A) (fixedPairIncl A))

include hloc in
/-- A homogeneous class with image zero in `H*(X^G, A^G; 𝔽₂)` is zero in the tensor product. -/
theorem specialPair_eq_zero {i : ℕ} (x : BorelRel R A i) (h : fixedPartPair π hs A i x = 0) :
    specialPair π hs A i x = 0 := by
  have h1 : resPair A R (i + 2)
      (pairAction A (show 2 + i = i + 2 by omega) (classT π s) x) = 0 := by
    rw [resPair_pairAction]
    exact classT_pairAction_eq_zero π hs (smul_fixedSet X) (fixedPart 2 A) h
  obtain ⟨u, hu, m, hm, h2⟩ := hloc.1 (i + 2) _ h1
  have h3 := specialPair_powers π hs A hu hm
    (pairAction A (show 2 + i = i + 2 by omega) (classT π s) x)
  rw [show pairAction A hm u.2 (pairAction A (show 2 + i = i + 2 by omega) (classT π s) x) = 0
    from h2, map_zero, specialPair_classT] at h3
  exact h3.symm

/-- The images of classes of even and of odd degree are linearly independent. -/
theorem fixedPartPair_eq_zero_of_add {i j : ℕ} (hi : Even i) (hj : ¬ Even j)
    (x : BorelRel R A i) (y : BorelRel R A j)
    (h : fixedPartPair π hs A i x + fixedPartPair π hs A j y = 0) :
    fixedPartPair π hs A i x = 0 := by
  refine DFinsupp.ext fun b ↦ ?_
  by_cases hb : Even b
  · have h1 := congrArg (fun z : OrdinaryRel (fixedPart 2 A :
      Set (fixedSetSubMulAction (Cg 2) X)) ↦ z b) h
    have h2 : fixedPartPair π hs A j y b = 0 := evenPartPair_component π hs (smul_fixedSet X)
      (fixedPart 2 A) (show ¬ Even (b + j) by rw [Nat.even_add]; tauto) _
    refine Eq.trans ?_ h1
    refine Eq.trans ?_ (DirectSum.add_apply _ _ b).symm
    rw [h2, add_zero]
  · exact evenPartPair_component π hs (smul_fixedSet X) (fixedPart 2 A)
      (show ¬ Even (b + i) by rw [Nat.even_add]; tauto) _

include hloc in
/-- **Injectivity.** -/
theorem injective_toFixedPair : Function.Injective (toFixedPair π hs A) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨i, j, x, y, hi, hj, rfl⟩ := exists_specialPair_eq π hs A z
  rw [map_add, toFixedPair_specialPair, toFixedPair_specialPair] at hz
  have hx := fixedPartPair_eq_zero_of_add π hs A hi hj x y hz
  rw [hx, zero_add] at hz
  rw [specialPair_eq_zero π hs A hloc x hx, specialPair_eq_zero π hs A hloc y hz, add_zero]

include hloc in
/-- **Surjectivity.** -/
theorem surjective_toFixedPair : Function.Surjective (toFixedPair π hs A) := by
  intro z
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of b y =>
    obtain ⟨w, hw⟩ := exists_evenPartPair_eq π hs (smul_fixedSet X) (fixedPart 2 A) b y
    obtain ⟨u, hu, m, hm, x, hx⟩ := hloc.2 _ w
    refine ⟨specialPair π hs A m x, ?_⟩
    rw [toFixedPair_specialPair, fixedPartPair_apply]
    have hx' : resPair A R m x = pairAction (fixedPart 2 A) hm u.2 w :=
      hx.trans (congrArg (fun q ↦ PairCohomology.cup (P := borelPair (fixedPart 2 A)) hm
        (cohomologyMap q u.1 u.2) w)
          (congrArg TopCat.ofHom (borelBaseProj_comp_borelMap _)))
    rw [hx', evenPartPair_pairAction, evR_powers π hs hu, one_smul]
    exact hw
  | add z w hz hw =>
    obtain ⟨z, rfl⟩ := hz
    obtain ⟨w, rfl⟩ := hw
    exact ⟨z + w, map_add _ _ _⟩

/-- **The fixed points of a pair with an involution and integral Borel cohomology**: if the
localization theorem holds for `(X, A)`, then `H*_G(X, A; R) ⊗ 𝔽₂ ≅ H*(X^G, A^G; 𝔽₂)`, the tensor
product being formed along `η`. -/
def fixedPairEquiv : SpecialPair π hs A ≃+
    OrdinaryRel (fixedPart 2 A : Set (fixedSetSubMulAction (Cg 2) X)) :=
  AddEquiv.ofBijective (toFixedPair π hs A)
    ⟨injective_toFixedPair π hs A hloc, surjective_toFixedPair π hs A hloc⟩

/-- **Evaluation at the fixed points**: the map `H*_G(X, A; R) ⊗ 𝔽₂ → H*(X^G, A^G; 𝔽₂)` followed by
`1 + β`, where `β` is the Bockstein operation. -/
def fixedPairEval : SpecialPair π hs A →+
    OrdinaryRel (fixedPart 2 A : Set (fixedSetSubMulAction (Cg 2) X)) :=
  (LinearMap.id + squarePair π _).toAddMonoidHom.comp (toFixedPair π hs A)

/-- The evaluation of the class of `x` is obtained from the reduction modulo two of the restriction
of `x` to the fixed points by setting `s = 1`. -/
theorem fixedPairEval_specialPair (i : ℕ) (x : BorelRel R A i) :
    fixedPairEval π hs A (specialPair π hs A i x) =
      evalPair π hs (smul_fixedSet X) (fixedPart 2 A) i (resPair A R i x) := by
  rw [evalPair_eq, ← fixedPartPair_apply, ← toFixedPair_specialPair]
  rfl

include hloc in
/-- The evaluation at the fixed points is bijective. -/
theorem bijective_fixedPairEval : Function.Bijective (fixedPairEval π hs A) := by
  let B : Set (fixedSetSubMulAction (Cg 2) X) := fixedPart 2 A
  refine Function.Bijective.comp (g := (LinearMap.id + squarePair π B : OrdinaryRel B →ₗ[ZMod 2] _))
    ?_ (fixedPairEquiv π hs A hloc).bijective
  refine Function.Involutive.bijective fun z ↦ ?_
  change (z + squarePair π B z) + squarePair π B (z + squarePair π B z) = z
  rw [map_add, squarePair_squarePair, add_zero, add_assoc]
  have h : squarePair π B z + squarePair π B z = 0 := by
    rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]
  rw [h, add_zero]

/-- **The evaluation at the fixed points preserves products** with classes of `X`. -/
theorem fixedPairEval_cup {i j k : ℕ} (h : i + j = k) (u : Coho R (Base 2 X) i)
    (x : BorelRel R A j) :
    fixedPairEval π hs A (specialPair π hs A k (PairCohomology.cup (P := borelPair A) h u x)) =
      ordinaryProduct 2 (fixedPart 2 A) (fixedPointsEval π hs X (special π hs i u))
        (fixedPairEval π hs A (specialPair π hs A j x)) := by
  rw [fixedPairEval_specialPair, fixedPairEval_specialPair, fixedPointsEval_special, resPair_cup,
    evalPair_cup]
  rfl

/-- The evaluations for `(X, A)` and for `X` are compatible with the passage to absolute
cohomology. -/
theorem forget_fixedPairEval (i : ℕ) (x : BorelRel R A i) :
    PairCohomology.forget (ZMod 2) (pair (fixedPart 2 A : Set (fixedSetSubMulAction (Cg 2) X)))
        (fixedPairEval π hs A (specialPair π hs A i x)) =
      fixedPointsEval π hs X (special π hs i
        (PairLocalization.forget (ModuleCat.of R R) (borelPair A) i x)) := by
  rw [fixedPairEval_specialPair, forget_evalPair]
  exact (congrArg (evalSpace π hs (smul_fixedSet X) i)
    (PairLocalization.pull_forget (M := ModuleCat.of R R) (fixedPairIncl A) x).symm).trans
      (fixedPointsEval_special π hs X i _).symm

end Fixed

/-! ### The localization theorem for the pair -/

section Localization

/-- A local isomorphism stays a local isomorphism after composition with an equivariant
homeomorphism. -/
theorem isBorelLocalIso_comp_equiv {G R : Type} [Group G] [CommRing R] {M : ModuleCat.{0} R}
    {S : Set (BorelClass G R)} {Y Y' Z : Type} [TopologicalSpace Y] [MulAction G Y]
    [TopologicalSpace Y'] [MulAction G Y'] [TopologicalSpace Z] [MulAction G Z]
    {f : EquivariantMap G Y Z} (hf : IsBorelLocalIso M S f) (φ : EquivariantMap G Y' Y)
    (ψ : EquivariantMap G Y Y') (h₁ : ∀ y, φ (ψ y) = y) (h₂ : ∀ y, ψ (φ y) = y)
    (g : EquivariantMap G Y' Z) (hg : ∀ y, f (φ y) = g y) : IsBorelLocalIso M S g := by
  have key {U V W : Type} [TopologicalSpace U] [MulAction G U] [TopologicalSpace V] [MulAction G V]
      [TopologicalSpace W] [MulAction G W] (a : EquivariantMap G V W) (b : EquivariantMap G U V)
      (c : EquivariantMap G U W) (h : ∀ u, a (b u) = c u) (n : ℕ)
      (x : borelCohomology G W (ModuleCat.of R R) R M n) :
      borelCohomologyMap b n (borelCohomologyMap a n x) = borelCohomologyMap c n x := by
    refine (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp _ _ n) x).symm.trans ?_
    refine congrArg (fun q ↦ TopCat.singularCohomologyMap q n x) (TopCat.ext fun z ↦ ?_)
    obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective z
    change borelMap a (borelMap b (borelMk G e w)) = borelMap c (borelMk G e w)
    rw [borelMap_mk, borelMap_mk, borelMap_mk, h]
  have hid {U : Type} [TopologicalSpace U] [MulAction G U] (n : ℕ)
      (x : borelCohomology G U (ModuleCat.of R R) R M n) :
      borelCohomologyMap (.id G U : EquivariantMap G U U) n x = x := by
    refine Eq.trans (congrArg (fun q ↦ TopCat.singularCohomologyMap q n x)
      (TopCat.ext fun z ↦ ?_)) (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ n) x)
    obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective z
    exact borelMap_mk _ e w
  constructor
  · intro n x hx
    refine hf.1 n x ?_
    rw [← hid n (borelCohomologyMap f n x), ← key φ ψ _ h₁, key f φ g hg, hx, map_zero]
  · intro n y
    obtain ⟨s, hs, x, hx⟩ := hf.2 n (borelCohomologyMap ψ n y)
    refine ⟨s, hs, x, ?_⟩
    rw [← key f φ g hg, hx, ← borelCupAction_borelCohomologyMap, key ψ φ (.id G Y') h₂, hid]

variable {R : Type} [CommRing R] (π : ResidueTwo R) (s : Coh 2 1)
  {X : Type} [TopologicalSpace X] [MulAction (Cg 2) X] [ContinuousConstSMul (Cg 2) X]
  (A : SubMulAction (Cg 2) X)

/-- **The localization theorem for a pair**: it follows from the localization theorems for the fixed
point sets of `X` and of `A`. -/
theorem relative_fixedPair
    (hX : IsBorelLocalIso (ModuleCat.of R R) (powersT π s)
      (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg 2) X)))
    (hA : IsBorelLocalIso (ModuleCat.of R R) (powersT π s)
      (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg 2) A))) :
    PairLocalization.Relative (ModuleCat.of R R) (powersT π s) (projB 2 X)
      (P := borelPair A) (fixedPairIncl A) := by
  refine PairLocalization.comparison (BorelClass.isMultiplicative_powers _)
    (PairLocalization.local_borel hX) ?_
  change PairLocalization.Local _ _
    (TopCat.ofHom (borelMap (Volovikov.subMulActionIncl A)) ≫ projB 2 X)
      (TopCat.ofHom (borelMap (restrictMap 2 (Volovikov.subMulActionIncl
        (fixedSetSubMulAction (Cg 2) X)) fun _ h ↦ h)))
  have h : TopCat.ofHom (borelMap (Volovikov.subMulActionIncl A)) ≫ projB 2 X = projB 2 A :=
    congrArg TopCat.ofHom (borelBaseProj_comp_borelMap _)
  rw [h]
  exact PairLocalization.local_borel (isBorelLocalIso_comp_equiv hA (fixedPartMap 2 A)
    (fixedPartInv 2 A) (fun _ ↦ rfl) (fun _ ↦ rfl) _ fun _ ↦ rfl)

/-- The localization theorem for `(X, A)` if `X` is a Hausdorff space, the fixed point sets of `X`
and of `A` are taut and the complement of `X^G` is of finite type. -/
theorem relative_of_taut [T2Space X]
    (hX : IsBorelTaut (ModuleCat.of R R) (fixedSetSubMulAction (Cg 2) X))
    (hA : IsBorelTaut (ModuleCat.of R R) (fixedSetSubMulAction (Cg 2) A))
    (hfin : IsFiniteSType R (powersT π s) (subMulActionCompl (fixedSetSubMulAction (Cg 2) X))) :
    PairLocalization.Relative (ModuleCat.of R R) (powersT π s) (projB 2 X)
      (P := borelPair A) (fixedPairIncl A) :=
  relative_fixedPair π s A
    (borelLocalization _ (BorelClass.isMultiplicative_powers _)
      (isClosed_fixedSetSubMulAction _ _) hX hfin)
    (borelLocalization _ (BorelClass.isMultiplicative_powers _)
      (isClosed_fixedSetSubMulAction _ _) hA (isFiniteSType_of_map (complementMap 2 A) hfin))

/-- **The localization theorem for finite dimensional complexes** `X` and `A ⊆ X` with an action of
the group of order two. -/
theorem relative_complex [ContinuousSMul (Cg 2) X]
    (K : GCWComplex (Cg 2) (univ : Set X)) {d : ℕ} (hd : K.skeletonLT d = univ)
    (L : GCWComplex (Cg 2) (univ : Set A)) {e : ℕ} (he : L.skeletonLT e = univ) :
    PairLocalization.Relative (ModuleCat.of R R) (powersT π s) (projB 2 X)
      (P := borelPair A) (fixedPairIncl A) := by
  have : T2Space X := t2Space_of_univ K
  obtain ⟨h₁, h₂⟩ := taut_and_finiteType π s K hd
  exact relative_of_taut π s A h₁ (taut_and_finiteType π s L he).1 h₂

end Localization

end TopComb.InvolutionPairs
