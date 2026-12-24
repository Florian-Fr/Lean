module

public import TopComb.Algebra.LocalizedIntegers
public import TopComb.Cohomology.BorelInvolution.ClassifyingSpace
public import TopComb.Cohomology.BorelInvolution.FixedPoints

/-!
# The localization theorem for involutions with integral coefficients

We combine the localization theorem (`TopComb.borelLocalization`), with coefficients in a ring `R`
as in `TopComb.ResidueTwo`, with the computation for trivial actions.

* `BorelInvolution.fixedPointsEquiv : H*_G(X; R) ⊗ 𝔽₂ ≅ H*(X^G; 𝔽₂)`;
* `BorelInvolution.fixedPointsEval`: its composition with the bijection `1 + β`, a bijection which
  is evaluation of the reduction modulo two at `s = 1` and preserves cup products; hence
  `fixedPointsEquiv` carries the cup product to the product `a b + β(a) β(b)`
  (`BorelInvolution.toFixedPoints_cup`);
* `BorelInvolution.isFiniteSType_powersT`: the hypothesis on `X ∖ X^G` follows from the
  corresponding hypothesis for the coefficients `𝔽₂`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TauCeti AlgebraicTopology
open scoped DirectSum TensorProduct

namespace TopComb

/-- The integers localized at two, with the reduction modulo two. -/
def localizedResidueTwo : ResidueTwo (LocalizedInt 2) where
  red := localizedReduction 2
  eq_two_mul r h := by
    obtain ⟨y, hy⟩ := exists_eq_nsmul_of_localizedReduction_eq_zero 2 r h
    exact ⟨y, by rw [← hy, two_nsmul, two_mul]⟩
  eq_zero_of_two_mul r h := localizedInt_eq_zero_of_nsmul 2 two_ne_zero r (by
    rw [two_nsmul, ← two_mul, h])

namespace BorelInvolution

open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing BorelCyclicDegrees ResidueTwo

section Ordinary

variable (F : Type) [TopologicalSpace F]

/-- The cup product on total cohomology `H*(F; 𝔽₂)`. -/
def ordinaryCup : TotalOrdinary 2 F →ₗ[ZMod 2] TotalOrdinary 2 F →ₗ[ZMod 2] TotalOrdinary 2 F :=
  DirectSum.toModule (ZMod 2) ℕ _ fun a =>
    (DirectSum.toModule (ZMod 2) ℕ _ fun b =>
      ((cupH (R := ZMod 2) (X := TopCat.of F) (rfl : a + b = a + b)).compr₂
        (inclOrdinary 2 F (a + b))).flip).flip

/-- The cup product of homogeneous classes. -/
theorem ordinaryCup_incl (a b : ℕ) (x : H 2 (TopCat.of F) a) (y : H 2 (TopCat.of F) b) :
    ordinaryCup F (inclOrdinary 2 F a x) (inclOrdinary 2 F b y) =
      inclOrdinary 2 F (a + b) (cupH rfl x y) := by
  rw [ordinaryCup, inclOrdinary, DirectSum.toModule_lof, LinearMap.flip_apply, inclOrdinary,
    DirectSum.toModule_lof]
  rfl

end Ordinary

/-- Cup products are natural. -/
theorem cupH_map {R : Type} [CommRing R] {X Y : TopCat.{0}} (f : X ⟶ Y) {i j n : ℕ}
    (h : i + j = n) (a : Coho R Y i) (b : Coho R Y j) :
    TopCat.singularCohomologyMap f n (cupH h a b) =
      cupH h (TopCat.singularCohomologyMap f i a) (TopCat.singularCohomologyMap f j b) :=
  (TopCat.singularCup_naturality f R (λ_ (𝟙_ (ModuleCat.{0} R))).inv
    (λ_ (𝟙_ (ModuleCat.{0} R))).hom i j n h a b).symm

section Trivial

variable {s : Coh 2 1} (hs : s ≠ 0) {F : Type} [TopologicalSpace F] [MulAction (Cg 2) F]
  (hF : ∀ (g : Cg 2) (x : F), g • x = x)

/-- Products of classes of `BG` and `F` as cross products. -/
theorem action_fromFiber {a b c : ℕ} (h : a + b = c) (x : Coh 2 a) (y : H 2 (TopCat.of F) b) :
    action 2 F x b c h (fromFiber 2 hF b y) =
      TopCat.singularCohomologyMap (borelTrivialIso hF).hom c
        (cupH h (TopCat.singularCohomologyMap (fst (BG 2) (TopCat.of F)) a x)
          (TopCat.singularCohomologyMap (snd (BG 2) (TopCat.of F)) b y)) := by
  rw [← kunneth_pureSummand, borelTrivialKunneth, LinearMap.comp_apply, pureSummand,
    Volovikov.kunnethCup_lof]

/-- **Evaluation at `s = 1` is multiplicative.** -/
theorem contract_cup {b c d : ℕ} (h : b + c = d) (z : H 2 (Base 2 F) b) (w : H 2 (Base 2 F) c) :
    contract 2 hF (ev hs) d (cupH h z w) =
      ordinaryCup F (contract 2 hF (ev hs) b z) (contract 2 hF (ev hs) c w) := by
  have h1 : (cupH (R := ZMod 2) (X := Base 2 F) h).compr₂ (contract 2 hF (ev hs) d) =
      (ordinaryCup F).compl₁₂ (contract 2 hF (ev hs) b) (contract 2 hF (ev hs) c) := by
    refine trivial_ext 2 hF fun i j hij x y => trivial_ext 2 hF fun i' j' hij' x' y' => ?_
    have h2 : cupH h (action 2 F x j b hij (fromFiber 2 hF j y))
        (action 2 F x' j' c hij' (fromFiber 2 hF j' y')) =
          action 2 F (cup 2 i i' (i + i') rfl x x') (j + j') d (by omega)
            (fromFiber 2 hF (j + j') (cupH rfl y y')) := by
      rw [action_fromFiber, action_fromFiber, action_fromFiber]
      refine (cupH_map _ h _ _).symm.trans (congrArg _ ?_)
      refine (TopCat.singularCup_fst_snd_singularCup_fst_snd (BG 2) (TopCat.of F) hij hij' h rfl
        rfl (by omega) x y x' y').trans ?_
      rcases neg_one_pow_eq_or ℤ (j * i') with hh | hh <;> rw [hh]
      · rw [one_smul]
      · rw [neg_smul, one_smul, ZModModule.neg_eq_self]
    change contract 2 hF (ev hs) d (cupH h (action 2 F x j b hij (fromFiber 2 hF j y))
        (action 2 F x' j' c hij' (fromFiber 2 hF j' y'))) =
      ordinaryCup F (contract 2 hF (ev hs) b (action 2 F x j b hij (fromFiber 2 hF j y)))
        (contract 2 hF (ev hs) c (action 2 F x' j' c hij' (fromFiber 2 hF j' y')))
    rw [h2, contract_action, contract_action, contract_action, ev_cup, map_smul, map_smul,
      LinearMap.smul_apply, ordinaryCup_incl, mul_smul, smul_comm]
  exact LinearMap.congr_fun (LinearMap.congr_fun h1 z) w

end Trivial

section Fixed

variable {R : Type} [CommRing R] (π : ResidueTwo R) {s : Coh 2 1} (hs : s ≠ 0)

/-- The class `t` vanishes on the free orbit, so the trivial subgroup belongs to the family of the
localization theorem. -/
theorem bot_mem_borelFamily_powersT (s : Coh 2 1) :
    (⊥ : Subgroup (Cg 2)) ∈ borelFamily R (powersT π s) := by
  refine ⟨⟨2, classT π s⟩, .self, ?_⟩
  have hZ : Subsingleton ((TopCat.of (Quotient (MulAction.orbitRel (Cg 2)
      (DiscreteOrbit (⊥ : Subgroup (Cg 2)))))).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) 1) :=
    ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_point (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
        (𝟙_ (ModuleCat.{0} (ZMod 2))) (TopCat.of (Quotient (MulAction.orbitRel
          (Cg 2) (DiscreteOrbit (⊥ : Subgroup (Cg 2)))))) (n := 1) one_ne_zero)
  have h := Volovikov.singularCohomologyMap_borelBaseProj_eq_zero_of_isQuotientCoveringMap
    isQuotientCoveringMap_discreteOrbit_bot hZ s
  exact (π.bockstein_map _ s).symm.trans ((congrArg _ h).trans (map_zero _))

include hs in
/-- Finite type for the powers of the nonzero class of `H²(BG; 𝔽₂)` implies finite type for the
powers of `t`. -/
theorem isFiniteSType_powersT {Y : Type} [TopologicalSpace Y] [MulAction (Cg 2) Y]
    (h : IsFiniteSType (ZMod 2) {a | BorelClass.Powers ⟨2, cup 2 1 1 2 rfl s s⟩ a} Y) :
    IsFiniteSType R (powersT π s) Y := by
  obtain ⟨r, U, K, hU, hcov, hK, hf⟩ := h
  refine ⟨r, U, K, hU, hcov, fun j => ?_, hf⟩
  rw [(borelFamily_powers_zmod 2 (cup_self_ne_zero hs) (K j)).1 (hK j)]
  exact bot_mem_borelFamily_powersT π s

variable (X : Type) [TopologicalSpace X] [MulAction (Cg 2) X]

local notation "F" => (fixedSetSubMulAction (Cg 2) X)

section Equivalence

variable [T2Space X] [ContinuousConstSMul (Cg 2) X]
  (htaut : IsBorelTaut (ModuleCat.of R R) (fixedSetSubMulAction (Cg 2) X))
  (hfin : IsFiniteSType R (powersT π s) (subMulActionCompl (fixedSetSubMulAction (Cg 2) X)))

/-- **The fixed points of an involution and integral Borel cohomology**: if `X^G` is taut in `X`
and `X ∖ X^G` is of finite type, then `H*_G(X; R) ⊗ 𝔽₂ ≅ H*(X^G; 𝔽₂)`, the tensor product being
formed along `η`. -/
def fixedPointsEquiv : Special π hs X ≃+ TotalOrdinary 2 F :=
  AddEquiv.ofBijective (toFixedPoints π hs X)
    ⟨injective_toFixedPoints π hs X (borelLocalization _ (BorelClass.isMultiplicative_powers _)
        (isClosed_fixedSetSubMulAction _ _) htaut hfin),
      surjective_toFixedPoints π hs X (borelLocalization _
        (BorelClass.isMultiplicative_powers _) (isClosed_fixedSetSubMulAction _ _) htaut hfin)⟩

/-- The isomorphism on the class of a homogeneous element. -/
theorem fixedPointsEquiv_special (i : ℕ) (x : Coho R (Base 2 X) i) :
    fixedPointsEquiv π hs X htaut hfin (special π hs i x) = fixedPart π hs X i x :=
  toFixedPoints_special π hs X i x

/-- The isomorphism respects the parity of degrees. -/
theorem fixedPointsEquiv_component {b i : ℕ} (h : ¬ Even (b + i)) (x : Coho R (Base 2 X) i) :
    DirectSum.component (ZMod 2) ℕ (H 2 (TopCat.of F)) b
      (fixedPointsEquiv π hs X htaut hfin (special π hs i x)) = 0 := by
  rw [fixedPointsEquiv_special]
  exact fixedPart_component π hs X h x

end Equivalence

/-- **Evaluation at the fixed points**: the isomorphism `H*_G(X; R) ⊗ 𝔽₂ ≅ H*(X^G; 𝔽₂)` followed by
`1 + β`, where `β` is the Bockstein operation. -/
def fixedPointsEval : Special π hs X →+ TotalOrdinary 2 F :=
  (LinearMap.id + squareTotal π F).toAddMonoidHom.comp (toFixedPoints π hs X)

/-- The evaluation of the class of `x` is obtained from the reduction modulo two of the restriction
of `x` to the fixed point set by setting `s = 1`. -/
theorem fixedPointsEval_special (i : ℕ) (x : Coho R (Base 2 X) i) :
    fixedPointsEval π hs X (special π hs i x) =
      contract 2 (smul_fixedSet X) (ev hs) i (π.reduce (Base 2 F) i (resR X R i x)) := by
  rw [contract_eta_reduce, ← fixedPart_apply, ← toFixedPoints_special]
  rfl

/-- The evaluation is the composition with `1 + β`. -/
theorem fixedPointsEval_apply (z : Special π hs X) :
    fixedPointsEval π hs X z =
      toFixedPoints π hs X z + squareTotal π F (toFixedPoints π hs X z) := rfl

/-- The map `1 + β` is its own inverse. -/
theorem bijective_id_add_squareTotal (Y : Type) [TopologicalSpace Y] :
    Function.Bijective (LinearMap.id + squareTotal π Y : TotalOrdinary 2 Y →ₗ[ZMod 2] _) := by
  refine Function.Involutive.bijective fun z => ?_
  change (z + squareTotal π Y z) + squareTotal π Y (z + squareTotal π Y z) = z
  rw [map_add, squareTotal_squareTotal, add_zero, add_assoc, ZModModule.add_self, add_zero]

/-- The evaluation at the fixed points is bijective. -/
theorem bijective_fixedPointsEval [T2Space X] [ContinuousConstSMul (Cg 2) X]
    (htaut : IsBorelTaut (ModuleCat.of R R) (fixedSetSubMulAction (Cg 2) X))
    (hfin : IsFiniteSType R (powersT π s) (subMulActionCompl (fixedSetSubMulAction (Cg 2) X))) :
    Function.Bijective (fixedPointsEval π hs X) :=
  (bijective_id_add_squareTotal π F).comp (fixedPointsEquiv π hs X htaut hfin).bijective

/-- **The evaluation at the fixed points preserves cup products.** -/
theorem fixedPointsEval_cup {i j k : ℕ} (h : i + j = k) (x : Coho R (Base 2 X) i)
    (y : Coho R (Base 2 X) j) :
    fixedPointsEval π hs X (special π hs k (cupH h x y)) =
      ordinaryCup F (fixedPointsEval π hs X (special π hs i x))
        (fixedPointsEval π hs X (special π hs j y)) := by
  have h1 : resR X R k (cupH h x y) = cupH h (resR X R i x) (resR X R j y) :=
    cupH_map (TopCat.ofHom (borelMap (Volovikov.subMulActionIncl F))) h x y
  rw [fixedPointsEval_special, fixedPointsEval_special, fixedPointsEval_special, h1, reduce_cup,
    contract_cup]

/-- The Bockstein operation on total cohomology is a derivation. -/
theorem squareTotal_ordinaryCup (Y : Type) [TopologicalSpace Y] (a b : TotalOrdinary 2 Y) :
    squareTotal π Y (ordinaryCup Y a b) =
      ordinaryCup Y (squareTotal π Y a) b + ordinaryCup Y a (squareTotal π Y b) := by
  have h : (ordinaryCup Y).compr₂ (squareTotal π Y) =
      (ordinaryCup Y).comp (squareTotal π Y) + (ordinaryCup Y).compl₂ (squareTotal π Y) := by
    refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x =>
      DirectSum.linearMap_ext _ fun j => LinearMap.ext fun y => ?_
    change squareTotal π Y (ordinaryCup Y (inclOrdinary 2 Y i x) (inclOrdinary 2 Y j y)) =
      ordinaryCup Y (squareTotal π Y (inclOrdinary 2 Y i x)) (inclOrdinary 2 Y j y) +
        ordinaryCup Y (inclOrdinary 2 Y i x) (squareTotal π Y (inclOrdinary 2 Y j y))
    have hc : ∀ {m n k : ℕ} (hk : m + n = k) (u : H 2 (TopCat.of Y) m) (v : H 2 (TopCat.of Y) n),
        inclOrdinary 2 Y k (cupH hk u v) =
          ordinaryCup Y (inclOrdinary 2 Y m u) (inclOrdinary 2 Y n v) := by
      rintro m n _ rfl u v
      exact (ordinaryCup_incl Y m n u v).symm
    rw [ordinaryCup_incl, squareTotal_incl, squareTotal_incl, squareTotal_incl,
      π.square_cup rfl x y, map_add, hc, hc]
  exact LinearMap.congr_fun (LinearMap.congr_fun h a) b

/-- **Products and the even part.** The isomorphism `H*_G(X; R) ⊗ 𝔽₂ → H*(X^G; 𝔽₂)` which respects
the parity of degrees carries the cup product to the product `a b + β(a) β(b)`. -/
theorem toFixedPoints_cup {i j k : ℕ} (h : i + j = k) (x : Coho R (Base 2 X) i)
    (y : Coho R (Base 2 X) j) :
    toFixedPoints π hs X (special π hs k (cupH h x y)) =
      ordinaryCup F (toFixedPoints π hs X (special π hs i x))
          (toFixedPoints π hs X (special π hs j y)) +
        ordinaryCup F (squareTotal π F (toFixedPoints π hs X (special π hs i x)))
          (squareTotal π F (toFixedPoints π hs X (special π hs j y))) := by
  refine (bijective_id_add_squareTotal π F).1 ?_
  refine (fixedPointsEval_cup π hs X h x y).trans ?_
  rw [fixedPointsEval_apply, fixedPointsEval_apply]
  generalize toFixedPoints π hs X (special π hs i x) = a
  generalize toFixedPoints π hs X (special π hs j y) = b
  change _ = (ordinaryCup F a b + ordinaryCup F (squareTotal π F a) (squareTotal π F b)) +
    squareTotal π F (ordinaryCup F a b + ordinaryCup F (squareTotal π F a) (squareTotal π F b))
  rw [map_add (squareTotal π F), squareTotal_ordinaryCup, squareTotal_ordinaryCup,
    squareTotal_squareTotal, squareTotal_squareTotal, map_zero, map_zero, LinearMap.zero_apply,
    map_add, map_add (ordinaryCup F), LinearMap.add_apply, LinearMap.add_apply]
  abel

end Fixed

end BorelInvolution

end TopComb
