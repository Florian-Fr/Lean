module

public import TopComb.Cohomology.PeriodicExtensions.SemidirectSpecialization

/-!
# The grading of the specialization for a semidirect product with cyclic normal factor

Let `N` be cyclic of odd prime order `p`, let `Q` be a finite group of order `n` acting on `N`
through an injective homomorphism `φ : Q → Aut(N)` with multipliers `χ : Q → 𝔽_pˣ`, and let
`G = N ⋊ Q` act on `X`. The homomorphism `η : H^*(BG; 𝔽_p) → 𝔽_p` vanishes outside the degrees
divisible by `2n`, so `H_G^*(X; 𝔽_p) ⊗_{H^*(BG; 𝔽_p)} (𝔽_p)_η` is graded by `ℤ/2n`. Under the
isomorphism with `H^*(X^N; 𝔽_p)` this does not become the grading by the cohomological degree: the
group `Q` acts on `X^N`, and the part of degree `m` consists of the classes `y` whose component
`y_j` is zero for `j ≢ m` modulo `2` and satisfies `χ(h)ᵏ h^* y_j = y_j` for `j + 2k ≡ m` modulo
`2n` (`gradedPart`, `mem_gradedPart_iff_exists`).

This is used for T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercise III.(4.45).3.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology SemidirectProduct

namespace TopComb.PeriodicExtensions

open Volovikov.Periodicity (Cg Fp)
open CyclicCohomologyRing (Coh tPow)
open CyclicSpecialization (fixedSpecialization smul_fixed)
open BorelCyclicDegrees (H eta contract action fromFiber TotalOrdinary inclOrdinary)

/-- A map to a space `Y` which factors through the intermediate space of a model carries the
pullback along a self-map of `Y` to the action. -/
theorem CoverModel.act_pull {p : ℕ} {Q : Type} [Group Q] {C B Y : Type} [TopologicalSpace C]
    [TopologicalSpace B] [TopologicalSpace Y] (D : CoverModel p Q C B) (g : Q) (a : C(C, Y))
    (b : C(D.Orbits, Y)) (k : C(Y, Y)) (h1 : b.comp D.compare = a)
    (h2 : b.comp (D.shift g) = k.comp b) (i : ℕ) (y : H p (TopCat.of Y) i) :
    D.act g i (pull p a i y) = pull p a i (pull p k i y) := by
  subst h1
  rw [pull_comp, pull_comp]
  refine (D.act_equiv g i _).trans (congrArg (pull p D.compare i) ?_)
  rw [← pull_comp, h2, pull_comp]

variable {p : ℕ} {Q : Type} [Group Q] (φ : Q →* MulAut (Cg p)) (X : Type) [TopologicalSpace X]
  [MulAction (Cg p ⋊[φ] Q) X]

/-- The fixed point set of the normal factor. -/
abbrev NormalFixed : Type := fixedSetSubMulAction (Cg p) (Restrict φ X)

section Model

/-- The group `G` acts on the fixed point set of the normal factor. -/
instance : MulAction (Cg p ⋊[φ] Q) (NormalFixed φ X) where
  smul g x := ⟨g • (show X from x.1), fun n => by
    obtain ⟨n', hn'⟩ : ∃ n' : Cg p, (inl n' : Cg p ⋊[φ] Q) = g⁻¹ * inl n * g := by
      have h : g⁻¹ * inl n * g ∈ (inl : Cg p →* Cg p ⋊[φ] Q).range := by
        rw [range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
        simp
      exact h
    have h1 : (inl n' : Cg p ⋊[φ] Q) • (show X from x.1) = x.1 := x.2 n'
    change (inl n : Cg p ⋊[φ] Q) • g • (show X from x.1) = g • (show X from x.1)
    conv_rhs => rw [← h1, hn', ← mul_smul]
    rw [← mul_smul]
    congr 1
    group⟩
  one_smul x := Subtype.ext (one_smul (Cg p ⋊[φ] Q) (show X from x.1))
  mul_smul g h x := Subtype.ext (mul_smul g h (show X from x.1))

variable {φ X}

omit [TopologicalSpace X] in
theorem coe_smul_fixed (g : Cg p ⋊[φ] Q) (x : NormalFixed φ X) :
    (g • x).1 = g • (show X from x.1) := rfl

omit [TopologicalSpace X] in
theorem inl_smul_fixed (n : Cg p) (x : NormalFixed φ X) : (inl n : Cg p ⋊[φ] Q) • x = x :=
  Subtype.ext (x.2 n)

variable [ContinuousConstSMul (Cg p ⋊[φ] Q) X]

instance : ContinuousConstSMul (Cg p ⋊[φ] Q) (NormalFixed φ X) :=
  ⟨fun g => Continuous.subtype_mk
    ((continuous_const_smul (T := X) g).comp continuous_subtype_val) _⟩

variable (φ X)

/-- Translation of the fixed point set by an element of the complement. -/
def fixedTranslate (h : Q) : C(NormalFixed φ X, NormalFixed φ X) :=
  ⟨fun x => (inr h : Cg p ⋊[φ] Q) • x, continuous_const_smul _⟩

variable [Fact p.Prime]

/-- The `N`-map `EN × X^N → EG × X^N`. -/
def fixedInl : EquivariantMap (Cg p) (universalGSpace (Cg p) × NormalFixed φ X)
    (Restrict φ (universalGSpace (Cg p ⋊[φ] Q) × NormalFixed φ X)) where
  toContinuousMap := ((inl : Cg p →* Cg p ⋊[φ] Q).universalGSpaceMap).prodMap
    (ContinuousMap.id (NormalFixed φ X))
  map_smul' n z := Prod.ext ((inl : Cg p →* Cg p ⋊[φ] Q).universalGSpaceMap_smul n z.1) rfl

/-- The model of the restriction to the normal factor for its fixed point set. -/
def fixedModel : CoverModel p Q (borelSpace (Cg p) (NormalFixed φ X))
    (borelSpace (Cg p ⋊[φ] Q) (NormalFixed φ X)) :=
  freeModel p (isQuotientCoveringMap_borelMk (Cg p) (NormalFixed φ X))
    (isQuotientCoveringMap_borelMk (Cg p ⋊[φ] Q) (NormalFixed φ X)) (fixedInl φ X)
    (ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp
      (isWeakHomotopyEquivalence_snd (universalGSpace (Cg p ⋊[φ] Q)) (NormalFixed φ X))
      (isWeakHomotopyEquivalence_snd (universalGSpace (Cg p)) (NormalFixed φ X)))

/-- A continuous map out of `Z/N`. -/
def orbDesc {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y] [MulAction (Cg p ⋊[φ] Q) Z]
    (f : C(Z, Y)) (hf : ∀ (n : Cg p) z, f ((inl n : Cg p ⋊[φ] Q) • z) = f z) :
    C(Orb φ Z, Y) :=
  ⟨Quotient.lift (fun z : Z => f z) (by
      rintro (z : Z) (z' : Z) ⟨n, hn⟩
      exact (congrArg f hn.symm).trans (hf n z')),
    Continuous.quotient_lift f.continuous _⟩

theorem orbDesc_fixedModel {Y : Type} [TopologicalSpace Y]
    (f : C(universalGSpace (Cg p ⋊[φ] Q) × NormalFixed φ X, Y))
    (hf : ∀ (n : Cg p) z, f ((inl n : Cg p ⋊[φ] Q) • z) = f z) (e : universalGSpace (Cg p))
    (x : NormalFixed φ X) :
    orbDesc φ f hf ((fixedModel φ X).compare (borelMk (Cg p) e x)) =
      f ((inl : Cg p →* Cg p ⋊[φ] Q).universalGSpaceMap e, x) :=
  congrArg (orbDesc φ f hf) (freeModel_compare p (isQuotientCoveringMap_borelMk (Cg p) _)
    (isQuotientCoveringMap_borelMk (Cg p ⋊[φ] Q) _) (fixedInl φ X) _ (e, x))

/-- The action on the classes pulled back along a map `a : X^N_N → Y` which is induced by a map
`f : EG × X^N → Y`. -/
theorem fixedModel_act_pull (h : Q) {Y : Type} [TopologicalSpace Y]
    (f : C(universalGSpace (Cg p ⋊[φ] Q) × NormalFixed φ X, Y))
    (hf : ∀ (n : Cg p) z, f ((inl n : Cg p ⋊[φ] Q) • z) = f z)
    (a : C(borelSpace (Cg p) (NormalFixed φ X), Y)) (k : C(Y, Y))
    (h1 : ∀ e x, f ((inl : Cg p →* Cg p ⋊[φ] Q).universalGSpaceMap e, x) =
      a (borelMk (Cg p) e x))
    (h2 : ∀ z, f ((inr h : Cg p ⋊[φ] Q) • z) = k (f z)) (i : ℕ) (y : H p (TopCat.of Y) i) :
    (fixedModel φ X).act h i (pull p a i y) = pull p a i (pull p k i y) := by
  refine (fixedModel φ X).act_pull h a (orbDesc φ f hf) k (ContinuousMap.ext fun z => ?_)
    (ContinuousMap.ext fun z => ?_) i y
  · obtain ⟨e, rfl⟩ := borelMk_surjective z
    exact (orbDesc_fixedModel φ X f hf e.1 e.2).trans (h1 e.1 e.2)
  · obtain ⟨e, rfl⟩ := orbMk_surjective φ z
    exact h2 e

/-- The action on the classes from `BN`. -/
theorem fixedModel_act_base (h : Q) (i : ℕ) (u : Coh p i) :
    (fixedModel φ X).act h i (pull p (borelBaseProj (Cg p) (NormalFixed φ X)) i u) =
      pull p (borelBaseProj (Cg p) (NormalFixed φ X)) i ((baseModel p φ).act h i u) := by
  obtain ⟨u, rfl⟩ := ((baseModel p φ).equiv i).surjective u
  have H := fixedModel_act_pull φ X h
    ((orbProjection φ (universalGSpace (Cg p ⋊[φ] Q))).comp
      (ContinuousMap.fst (α := universalGSpace (Cg p ⋊[φ] Q)) (β := NormalFixed φ X)))
    (fun n z => (orbMk_eq_iff φ).mpr ⟨n, rfl⟩)
    ((baseModel p φ).compare.comp (borelBaseProj (Cg p) (NormalFixed φ X)))
    ((baseModel p φ).shift h)
    (fun e x => ((congrArg (baseModel p φ).compare (borelBaseProj_mk e x)).trans
      (freeModel_compare ..)).symm)
    (fun _ => rfl) i u
  rw [CoverModel.act_equiv, CoverModel.equiv_apply, CoverModel.equiv_apply, ← pull_comp,
    ← pull_comp]
  exact H

/-- The restriction to the fixed point set is compatible with the actions. -/
theorem fixedModel_act_restrict (h : Q) (i : ℕ)
    (x : H p (TopCat.of (borelSpace (Cg p) (Restrict φ X))) i) :
    (fixedModel φ X).act h i
        (pull p (borelMap (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) (Restrict φ X))))
          i x) =
      pull p (borelMap (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) (Restrict φ X)))) i
        ((borelModel p φ X).act h i x) := by
  obtain ⟨u, rfl⟩ := ((borelModel p φ X).equiv i).surjective x
  have H := fixedModel_act_pull φ X h
    ((orbProjection φ (universalGSpace (Cg p ⋊[φ] Q) × X)).comp
      ((ContinuousMap.id (universalGSpace (Cg p ⋊[φ] Q))).prodMap
        (⟨Subtype.val, continuous_subtype_val⟩ : C(NormalFixed φ X, X))))
    (fun n z => (orbMk_eq_iff φ).mpr ⟨n, rfl⟩)
    ((borelModel p φ X).compare.comp
      (borelMap (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) (Restrict φ X)))))
    ((borelModel p φ X).shift h)
    (fun e x => ((congrArg (borelModel p φ X).compare (borelMap_mk
      (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) (Restrict φ X))) e x)).trans
        (freeModel_compare ..)).symm)
    (fun _ => rfl) i u
  rw [CoverModel.act_equiv, CoverModel.equiv_apply, CoverModel.equiv_apply, ← pull_comp,
    ← pull_comp]
  exact H

/-- The action on the classes from the fixed point set. -/
theorem fixedModel_act_fiber (h : Q) (i : ℕ) (y : H p (TopCat.of (NormalFixed φ X)) i) :
    (fixedModel φ X).act h i (fromFiber p (smul_fixed p (Restrict φ X)) i y) =
      fromFiber p (smul_fixed p (Restrict φ X)) i (pull p (fixedTranslate φ X h) i y) :=
  fixedModel_act_pull φ X h
    (ContinuousMap.snd (α := universalGSpace (Cg p ⋊[φ] Q)) (β := NormalFixed φ X))
    (fun n z => inl_smul_fixed n z.2)
    (CyclicSpecialization.toFiber p (smul_fixed p (Restrict φ X))).hom
    (fixedTranslate φ X h)
    (fun e x => (congrArg Prod.snd
      (borelTrivialHomeomorph_mk (smul_fixed p (Restrict φ X)) e x)).symm)
    (fun _ => rfl) i y

end Model

/-! ### The components of the specialization -/

section Components

variable [Fact p.Prime] [ContinuousConstSMul (Cg p ⋊[φ] Q) X] {t : Coh p 2} {s : Coh p 1}
  (ht : t ≠ 0) (hs : s ≠ 0) (hp : p ≠ 2)

theorem eta_act (h : Q) (i : ℕ) (u : Coh p (2 * i)) :
    eta p ht hs (2 * i) ((baseModel p φ).act h (2 * i) u) =
      scalar φ h ^ i * eta p ht hs (2 * i) u := by
  obtain ⟨c, rfl⟩ := CyclicCohomologyRing.exists_smul_tPow p ht i u
  rw [map_smul, act_tPow, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

include hp

omit [ContinuousConstSMul (Cg p ⋊[φ] Q) X] in
/-- The specialization of a class of degree `m` has no component of degree `j` unless
`m - j` is an even natural number. -/
theorem contract_apply_eq_zero {m j : ℕ} (hj : ∀ k, j + 2 * k ≠ m)
    (z : H p (TopCat.of (borelSpace (Cg p) (NormalFixed φ X))) m) :
    contract p (smul_fixed p (Restrict φ X)) (eta p ht hs) m z j = 0 := by
  have H : DirectSum.component (ZMod p) ℕ _ j ∘ₗ
      contract p (smul_fixed p (Restrict φ X)) (eta p ht hs) m = 0 := by
    refine BorelCyclicDegrees.trivial_ext p (smul_fixed p (Restrict φ X)) fun a b hab u y => ?_
    change (contract p (smul_fixed p (Restrict φ X)) (eta p ht hs) m _) j = 0
    rw [BorelCyclicDegrees.contract_action]
    rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
    · refine (DirectSum.smul_apply _ _ _).trans ?_
      rw [show (inclOrdinary p (NormalFixed φ X) b y) j = 0 from
        DirectSum.of_eq_of_ne _ _ _ (by rintro rfl; exact hj k (by omega)), smul_zero]
    · rw [BorelCyclicDegrees.eta_odd p ht hs hp k u, zero_smul]
      rfl
  exact LinearMap.congr_fun H z

/-- The components of the specialization and the action of the complement. -/
theorem contract_act (h : Q) {m j k : ℕ} (hj : j + 2 * k = m)
    (z : H p (TopCat.of (borelSpace (Cg p) (NormalFixed φ X))) m) :
    contract p (smul_fixed p (Restrict φ X)) (eta p ht hs) m ((fixedModel φ X).act h m z) j =
      scalar φ h ^ k • pull p (fixedTranslate φ X h) j
        (contract p (smul_fixed p (Restrict φ X)) (eta p ht hs) m z j) := by
  have H : DirectSum.component (ZMod p) ℕ _ j ∘ₗ
      contract p (smul_fixed p (Restrict φ X)) (eta p ht hs) m ∘ₗ (fixedModel φ X).act h m =
      scalar φ h ^ k • (pull p (fixedTranslate φ X h) j ∘ₗ DirectSum.component (ZMod p) ℕ _ j ∘ₗ
        contract p (smul_fixed p (Restrict φ X)) (eta p ht hs) m) := by
    refine BorelCyclicDegrees.trivial_ext p (smul_fixed p (Restrict φ X)) fun a b hab u y => ?_
    change (contract p (smul_fixed p (Restrict φ X)) (eta p ht hs) m
      ((fixedModel φ X).act h m _)) j = scalar φ h ^ k • pull p (fixedTranslate φ X h) j
        (contract p (smul_fixed p (Restrict φ X)) (eta p ht hs) m _ j)
    have e : (fixedModel φ X).act h m (action p (NormalFixed φ X) u b m hab
        (fromFiber p (smul_fixed p (Restrict φ X)) b y)) =
        action p (NormalFixed φ X) ((baseModel p φ).act h a u) b m hab
          (fromFiber p (smul_fixed p (Restrict φ X)) b (pull p (fixedTranslate φ X h) b y)) := by
      refine ((fixedModel φ X).act_cup h a b m hab _ _).trans ?_
      change cupH p (borelSpace (Cg p) (NormalFixed φ X)) a b m hab ((fixedModel φ X).act h a
        (pull p (borelBaseProj (Cg p) (NormalFixed φ X)) a u)) _ = _
      rw [fixedModel_act_base, fixedModel_act_fiber]
      rfl
    rw [e, BorelCyclicDegrees.contract_action, BorelCyclicDegrees.contract_action,
      DirectSum.smul_apply, DirectSum.smul_apply]
    rcases Nat.even_or_odd' a with ⟨i, rfl | rfl⟩
    · rw [eta_act, map_smul, mul_smul]
      by_cases hb : b = j
      · obtain rfl := hb
        obtain rfl : i = k := by omega
        congr 2
        exact (DirectSum.of_eq_same _ _).trans
          (congrArg (pull p (fixedTranslate φ X h) b) (DirectSum.of_eq_same _ _)).symm
      · rw [show (inclOrdinary p (NormalFixed φ X) b y) j = 0 from
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm hb),
          show (inclOrdinary p (NormalFixed φ X) b (pull p (fixedTranslate φ X h) b y)) j = 0 from
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm hb), map_zero, smul_zero, smul_zero, smul_zero]
    · rw [BorelCyclicDegrees.eta_odd p ht hs hp, BorelCyclicDegrees.eta_odd p ht hs hp, zero_smul,
        zero_smul, map_zero, smul_zero]
  exact LinearMap.congr_fun H z

omit hp in
theorem semidirectSpecialization_of {m : ℕ}
    (x : CohomologyGroup (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) X)) m) :
    semidirectSpecialization φ ht hs X (cohomologyOf m x) =
      contract p (smul_fixed p (Restrict φ X)) (eta p ht hs) m (pull p (borelMap
        (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) (Restrict φ X)))) m
          ((borelModel p φ X).res m x)) := by
  rw [semidirectSpecialization, AlgHom.comp_apply, CoverModel.resRing_of]
  change CyclicSpecialization.evaluation p ht hs (smul_fixed p (Restrict φ X))
    (CyclicSpecialization.restriction p (Restrict φ X) (cohomologyOf m _)) = _
  rw [cohomologyRingMap_of]
  exact DirectSum.toModule_lof (ZMod p) _ _

/-- The components of the image of a class of degree `m`. -/
theorem semidirectSpecialization_component (h : Q) {m j k : ℕ} (hj : j + 2 * k = m)
    (x : CohomologyGroup (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) X)) m) :
    scalar φ h ^ k • pull p (fixedTranslate φ X h) j
      (semidirectSpecialization φ ht hs X (cohomologyOf m x) j) =
        semidirectSpecialization φ ht hs X (cohomologyOf m x) j := by
  rw [semidirectSpecialization_of, ← contract_act φ X ht hs hp h hj, fixedModel_act_restrict,
    CoverModel.act_res]

theorem semidirectSpecialization_component_eq_zero {m j : ℕ} (hj : ∀ k, j + 2 * k ≠ m)
    (x : CohomologyGroup (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) X)) m) :
    semidirectSpecialization φ ht hs X (cohomologyOf m x) j = 0 := by
  rw [semidirectSpecialization_of]
  exact contract_apply_eq_zero φ X ht hs hp hj _

end Components

/-! ### The grading -/

section Grading

variable [Fact p.Prime] [Fintype Q] [ContinuousConstSMul (Cg p ⋊[φ] Q) X]

/-- **The part of degree `m ∈ ℤ/2n`** of `H^*(X^N; 𝔽_p)`, `n = |Q|`: the classes `y` whose
components `y_j` are zero for `j ≢ m` modulo `2` and satisfy `χ(h)ᵏ h^* y_j = y_j` for
`j + 2k ≡ m` modulo `2n`. -/
def gradedPart (m : ℕ) : Submodule (ZMod p) (TotalOrdinary p (NormalFixed φ X)) where
  carrier := {y | ∀ j, (j % 2 ≠ m % 2 → y j = 0) ∧ ∀ h k, j + 2 * k ≡ m [MOD 2 * Fintype.card Q] →
    scalar φ h ^ k • pull p (fixedTranslate φ X h) j (y j) = y j}
  zero_mem' j := ⟨fun _ => rfl, fun h k _ => by
    rw [DirectSum.zero_apply, map_zero, smul_zero]⟩
  add_mem' {x y} hx hy j := ⟨fun hj => by
    rw [DirectSum.add_apply, (hx j).1 hj, (hy j).1 hj, add_zero], fun h k hk => by
    rw [DirectSum.add_apply, map_add, smul_add, (hx j).2 h k hk, (hy j).2 h k hk]⟩
  smul_mem' c x hx j := ⟨fun hj => by
    rw [DirectSum.smul_apply, (hx j).1 hj, smul_zero], fun h k hk => by
    rw [DirectSum.smul_apply, map_smul, smul_comm, (hx j).2 h k hk]⟩

theorem mem_gradedPart_iff (m : ℕ) (y : TotalOrdinary p (NormalFixed φ X)) :
    y ∈ gradedPart φ X m ↔ ∀ j, (j % 2 ≠ m % 2 → y j = 0) ∧
      ∀ h k, j + 2 * k ≡ m [MOD 2 * Fintype.card Q] →
        scalar φ h ^ k • pull p (fixedTranslate φ X h) j (y j) = y j := Iff.rfl

/-- The part of degree `m` depends only on `m` modulo `2n`. -/
theorem gradedPart_congr {m m' : ℕ} (hm : m ≡ m' [MOD 2 * Fintype.card Q]) :
    gradedPart φ X m = gradedPart φ X m' := by
  have h2 : m % 2 = m' % 2 := hm.of_mul_right _
  ext y
  simp only [mem_gradedPart_iff, h2]
  exact forall_congr' fun j => and_congr_right fun _ => forall_congr' fun h =>
    forall_congr' fun k => imp_congr_left ⟨fun h' => h'.trans hm, fun h' => h'.trans hm.symm⟩

variable {φ} in
theorem scalar_pow_congr (h : Q) {k k' : ℕ} (hk : k ≡ k' [MOD Fintype.card Q]) :
    scalar φ h ^ k = scalar φ h ^ k' := by
  rw [pow_eq_pow_mod k (scalar_pow_card φ h), pow_eq_pow_mod k' (scalar_pow_card φ h), hk]

theorem modEq_half {n j k k' : ℕ} (h : j + 2 * k ≡ j + 2 * k' [MOD 2 * n]) : k ≡ k' [MOD n] :=
  Nat.ModEq.mul_left_cancel' two_ne_zero (Nat.ModEq.add_left_cancel' j h)

variable {t : Coh p 2} {s : Coh p 1} (ht : t ≠ 0) (hs : s ≠ 0) (hp : p ≠ 2)

include hp in
/-- The classes of degree `m` are mapped to the part of degree `m`. -/
theorem semidirectSpecialization_mem_gradedPart {m : ℕ}
    (x : CohomologyGroup (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) X)) m) :
    semidirectSpecialization φ ht hs X (cohomologyOf m x) ∈ gradedPart φ X m := by
  refine (mem_gradedPart_iff φ X m _).mpr fun j => ⟨fun hj =>
    semidirectSpecialization_component_eq_zero φ X ht hs hp (fun k hk => hj (by omega)) x,
    fun h k hk => ?_⟩
  by_cases hj : ∃ k, j + 2 * k = m
  · obtain ⟨k', hk'⟩ := hj
    rw [scalar_pow_congr h (modEq_half (hk'.symm ▸ hk))]
    exact semidirectSpecialization_component φ X ht hs hp h hk' x
  · rw [semidirectSpecialization_component_eq_zero φ X ht hs hp (not_exists.mp hj), map_zero,
      smul_zero]

/-- The exponent `k` with `j + 2k ≡ m` modulo `2n`. -/
def gradeExponent (m j : ℕ) : ℕ := (m + (2 * Fintype.card Q - 1) * j) / 2

theorem gradeExponent_spec (m j : ℕ) (h : j % 2 = m % 2) :
    j + 2 * gradeExponent (Q := Q) m j ≡ m [MOD 2 * Fintype.card Q] := by
  have hn : 0 < Fintype.card Q := Fintype.card_pos
  have h1 : (2 * Fintype.card Q - 1) * j + j = 2 * (Fintype.card Q * j) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), mul_assoc]
  have h2 : j + 2 * gradeExponent (Q := Q) m j = m + 2 * Fintype.card Q * j := by
    rw [gradeExponent, mul_assoc]
    omega
  rw [h2]
  rw [Nat.ModEq, Nat.add_mul_mod_self_left]

/-- The projection to the part of degree `m`. -/
def gradeProjection (m : ℕ) :
    TotalOrdinary p (NormalFixed φ X) →ₗ[ZMod p] TotalOrdinary p (NormalFixed φ X) :=
  DirectSum.toModule (ZMod p) ℕ _ fun j => if j % 2 = m % 2 then
    inclOrdinary p (NormalFixed φ X) j ∘ₗ ((Fintype.card Q : ZMod p)⁻¹ •
      ∑ h : Q, scalar φ h ^ gradeExponent (Q := Q) m j • pull p (fixedTranslate φ X h) j) else 0

theorem gradeProjection_apply (m : ℕ) (y : TotalOrdinary p (NormalFixed φ X)) (j : ℕ) :
    gradeProjection φ X m y j = if j % 2 = m % 2 then (Fintype.card Q : ZMod p)⁻¹ •
      ∑ h : Q, scalar φ h ^ gradeExponent (Q := Q) m j • pull p (fixedTranslate φ X h) j (y j)
        else 0 := by
  induction y using DirectSum.induction_on with
  | zero => simp only [map_zero, DirectSum.zero_apply, smul_zero, Finset.sum_const_zero, ite_self]
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply]
    split_ifs
    · simp only [map_add, smul_add, Finset.sum_add_distrib]
    · rw [add_zero]
  | of i y =>
    have h1 : gradeProjection φ X m (DirectSum.of _ i y) = (if i % 2 = m % 2 then
        inclOrdinary p (NormalFixed φ X) i ∘ₗ ((Fintype.card Q : ZMod p)⁻¹ • ∑ h : Q,
          scalar φ h ^ gradeExponent (Q := Q) m i • pull p (fixedTranslate φ X h) i) else 0) y :=
      DirectSum.toModule_lof (ZMod p) i y
    rw [h1]
    by_cases hij : j = i
    · subst hij
      rw [DirectSum.of_eq_same]
      split_ifs
      · refine (DirectSum.of_eq_same _ _).trans ?_
        simp only [LinearMap.smul_apply, LinearMap.sum_apply]
      · rfl
    · rw [DirectSum.of_eq_of_ne _ _ _ hij]
      simp only [map_zero, smul_zero, Finset.sum_const_zero, ite_self]
      split_ifs
      · exact DirectSum.of_eq_of_ne _ _ _ hij
      · rfl

variable (hφ : Function.Injective φ)
include hφ

theorem gradeProjection_of_mem {m : ℕ} {y : TotalOrdinary p (NormalFixed φ X)}
    (hy : y ∈ gradedPart φ X m) : gradeProjection φ X m y = y := by
  refine DFinsupp.ext fun j => (gradeProjection_apply φ X m y j).trans ?_
  have H := (mem_gradedPart_iff φ X m y).mp hy j
  split_ifs with hj
  · rw [Finset.sum_congr rfl fun h _ => H.2 h _ (gradeExponent_spec m j hj), Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul (ZMod p), smul_smul,
      inv_mul_cancel₀ (card_ne_zero_of_injective φ hφ), one_smul]
  · exact (H.1 hj).symm

theorem gradeProjection_eq_zero {m i : ℕ} (hm : ¬ i ≡ m [MOD 2 * Fintype.card Q])
    {y : TotalOrdinary p (NormalFixed φ X)} (hy : y ∈ gradedPart φ X i) :
    gradeProjection φ X m y = 0 := by
  refine DFinsupp.ext fun j => (gradeProjection_apply φ X m y j).trans ?_
  have H := (mem_gradedPart_iff φ X i y).mp hy j
  split_ifs with hj
  swap
  · rfl
  by_cases hi : j % 2 = i % 2
  swap
  · simp only [H.1 hi, map_zero, smul_zero, Finset.sum_const_zero]
    rfl
  let k := gradeExponent (Q := Q) m j
  let k' := gradeExponent (Q := Q) i j
  have hk := gradeExponent_spec (Q := Q) m j hj
  have hk' := gradeExponent_spec (Q := Q) i j hi
  have hn : 0 < Fintype.card Q := Fintype.card_pos
  have h1 (h : Q) : pull p (fixedTranslate φ X h) j (y j) =
      scalar φ h ^ ((Fintype.card Q - 1) * k') • y j := by
    nth_rewrite 2 [← H.2 h k' hk']
    rw [smul_smul, ← pow_add, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn, pow_mul,
      scalar_pow_card, one_pow, one_smul]
  simp only [h1, smul_smul, ← pow_add, ← Finset.sum_smul]
  rw [sum_scalar_pow φ hφ _ fun hd => hm ?_, mul_zero, zero_smul]
  · rfl
  · have h2 : k + (Fintype.card Q - 1) * k' + k' = k + Fintype.card Q * k' := by
      rw [add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
    have h3 : k' ≡ k [MOD Fintype.card Q] := by
      have h4 : k + (Fintype.card Q - 1) * k' + k' ≡ 0 + k' [MOD Fintype.card Q] :=
        ((Nat.modEq_zero_iff_dvd).mpr hd).add_right _
      rw [h2, zero_add] at h4
      exact h4.symm.trans (Nat.add_mul_mod_self_left _ _ _)
    exact hk'.symm.trans (((h3.mul_left' 2).add_left j).trans hk)

include hp in
/-- **The specialization respects the gradings by `ℤ/2n`.** Under the hypotheses of the
localization theorem, the part of degree `m` of `H^*(X^N; 𝔽_p)` is the image of the sum of the
groups `H_Gⁱ(X; 𝔽_p)`, `i ≡ m` modulo `2n`. -/
theorem mem_gradedPart_iff_exists [Invertible (Fintype.card Q : ZMod p)] [T2Space X]
    (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) (Restrict φ X)))
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (subMulActionCompl (fixedSetSubMulAction (Cg p) (Restrict φ X)))) (m : ℕ)
    (y : TotalOrdinary p (NormalFixed φ X)) :
    y ∈ gradedPart φ X m ↔
      ∃ x : CohomologyRing (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) X)),
        (∀ i, ¬ i ≡ m [MOD 2 * Fintype.card Q] → x i = 0) ∧
          semidirectSpecialization φ ht hs X x = y := by
  classical
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := surjective_semidirectSpecialization φ hφ ht hs hp X htaut hfin y
    let q : CohomologyRing (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) X)) →ₗ[ZMod p]
        CohomologyRing (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) X)) :=
      DirectSum.toModule (ZMod p) ℕ _ fun i =>
        if i ≡ m [MOD 2 * Fintype.card Q] then cohomologyOf i else 0
    have hq (i) (x : CohomologyGroup (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) X)) i) :
        q (cohomologyOf i x) =
          (if i ≡ m [MOD 2 * Fintype.card Q] then cohomologyOf i else 0 : _ →ₗ[ZMod p] _) x :=
      DirectSum.toModule_lof (ZMod p) i x
    refine ⟨q x, fun i hi => ?_, ?_⟩
    · clear hy
      induction x using DirectSum.induction_on with
      | zero => rw [map_zero]; rfl
      | add x x' hx hx' => rw [map_add, DirectSum.add_apply, hx, hx', add_zero]
      | of i' x =>
        refine (congrArg (fun z => z i) (hq i' x)).trans ?_
        split_ifs with h
        · exact DirectSum.of_eq_of_ne _ _ _ (by rintro rfl; exact hi h)
        · rfl
    · rw [← gradeProjection_of_mem φ X hφ hy]
      clear hy
      induction x using DirectSum.induction_on with
      | zero => simp only [map_zero]
      | add x x' hx hx' => simp only [map_add, hx, hx']
      | of i x =>
        have hx := semidirectSpecialization_mem_gradedPart φ X ht hs hp x
        change semidirectSpecialization φ ht hs X (q (cohomologyOf i x)) =
          gradeProjection φ X m (semidirectSpecialization φ ht hs X (cohomologyOf i x))
        rw [hq]
        split_ifs with h
        · rw [gradedPart_congr φ X h] at hx
          exact (gradeProjection_of_mem φ X hφ hx).symm
        · rw [gradeProjection_eq_zero φ X hφ h hx]
          exact map_zero _
  · rintro ⟨x, hx, rfl⟩
    rw [← DirectSum.sum_support_of x, map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have h : i ≡ m [MOD 2 * Fintype.card Q] := by
      by_contra h
      exact (DFinsupp.mem_support_iff.mp hi) (hx i h)
    rw [← gradedPart_congr φ X h]
    exact semidirectSpecialization_mem_gradedPart φ X ht hs hp (x i)

end Grading

end TopComb.PeriodicExtensions
