module

public import Mathlib.RingTheory.Localization.BaseChange
public import TopComb.BurnsideRing.Exercises.CyclicFixedPoints
public import TopComb.KTheory.EquivariantPairs.FixedPointTransfer
public import TopComb.KTheory.EquivariantPairs.TrivialActions

/-!
# The ring `E_C⁻¹R(C) ⊗ K(X^C)`

Let `C` be a subgroup of the finite group `G` and let `X` be a `G`-space. The restriction of
`G`-bundles to the `C`-space `X^C`, the isomorphism `K_C(X^C) ≅ R(C) ⊗ K(X^C)` and the localization
of `R(C)` at the set `E_C` of Euler classes of the representations without trivial direct summand
define a ring homomorphism `K_G(X) → E_C⁻¹R(C) ⊗ K(X^C)`
(`TopComb.BurnsideRing.toEulerFixed`). The normalizer of `C` acts on the target
(`TopComb.BurnsideRing.normalizerAction`), and the image consists of invariant elements.

T. tom Dieck, *Transformation Groups* (1987), IV (10.22), Exercise 10, p. 293.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology MulAction TopComb.ExteriorCharacters
open scoped MonoidalCategory TensorProduct Classical

namespace TopComb.BurnsideRing

universe u v

variable {G : Type u} [Group G]

/-! ### Localization at the Euler classes -/

section Localization

variable (C : Type u) [Group C] [Finite C] (Y : Type v) [TopologicalSpace Y]

/-- The ring `E_C⁻¹R(C)`. -/
def EulerRing : Type u := Localization (eulerSubmonoid ℂ C)

instance : CommRing (EulerRing C) := inferInstanceAs (CommRing (Localization (eulerSubmonoid ℂ C)))

instance : Algebra (repRing ℂ C) (EulerRing C) :=
  inferInstanceAs (Algebra (repRing ℂ C) (Localization (eulerSubmonoid ℂ C)))

instance : IsLocalization (eulerSubmonoid ℂ C) (EulerRing C) :=
  inferInstanceAs (IsLocalization (eulerSubmonoid ℂ C) (Localization (eulerSubmonoid ℂ C)))

/-- The ring `E_C⁻¹R(C) ⊗ K(Y)`. -/
abbrev EulerK : Type _ := EulerRing C ⊗[ℤ] ComplexK Y

/-- The homomorphism `R(C) ⊗ K(Y) → E_C⁻¹R(C) ⊗ K(Y)`. -/
def localizeK : repRing ℂ C ⊗[ℤ] ComplexK Y →+* EulerK C Y :=
  (Algebra.TensorProduct.map (algebraMap (repRing ℂ C) (EulerRing C)).toIntAlgHom
    (AlgHom.id ℤ (ComplexK Y))).toRingHom

theorem localizeK_tmul (r : repRing ℂ C) (a : ComplexK Y) :
    localizeK C Y (r ⊗ₜ a) = algebraMap _ _ r ⊗ₜ a := Algebra.TensorProduct.map_tmul _ _ _ _

/-- The homomorphism `K_C(Y) → E_C⁻¹R(C) ⊗ K(Y)` for a space `Y` with trivial action. -/
def eulerK : ContinuousK C (TrivialGSpace C Y) →+* EulerK C Y :=
  (localizeK C Y).comp (trivialActionK C Y).symm.toRingHom

variable {C Y}

theorem eulerK_trivialActionK (t : repRing ℂ C ⊗[ℤ] ComplexK Y) :
    eulerK C Y (trivialActionK C Y t) = localizeK C Y t :=
  congrArg (localizeK C Y) ((trivialActionK C Y).symm_apply_apply t)

theorem eulerK_smul (r : repRing ℂ C) (z : ContinuousK C (TrivialGSpace C Y)) :
    eulerK C Y (r • z) = (algebraMap _ _ r ⊗ₜ 1) * eulerK C Y z := by
  obtain ⟨t, rfl⟩ := (trivialActionK C Y).surjective z
  rw [← trivialActionK_smul]
  change localizeK C Y ((trivialActionK C Y).symm _) =
    _ * localizeK C Y ((trivialActionK C Y).symm _)
  rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, map_mul, localizeK_tmul]

variable (C Y) in
theorem isLocalizedModule_localizeK : IsLocalizedModule (eulerSubmonoid ℂ C)
    (TensorProduct.AlgebraTensorModule.rTensor ℤ (ComplexK Y)
      (Algebra.linearMap (repRing ℂ C) (EulerRing C))) := inferInstance

theorem localizeK_eq (t : repRing ℂ C ⊗[ℤ] ComplexK Y) :
    localizeK C Y t = TensorProduct.AlgebraTensorModule.rTensor ℤ (ComplexK Y)
      (Algebra.linearMap (repRing ℂ C) (EulerRing C)) t := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add, map_add, hs, ht]
  | tmul r a => exact localizeK_tmul C Y r a

omit [Finite C] in
theorem tmul_one_mul_eq_smul (r : repRing ℂ C) (t : repRing ℂ C ⊗[ℤ] ComplexK Y) :
    (r ⊗ₜ 1) * t = r • t := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [mul_add, smul_add, hs, ht]
  | tmul r' a => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul',
      smul_eq_mul]

theorem algebraMap_tmul_one_mul_eq_smul (r : repRing ℂ C) (t : EulerK C Y) :
    (algebraMap _ _ r ⊗ₜ 1) * t = r • t := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [mul_add, smul_add, hs, ht]
  | tmul r' a => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul',
      Algebra.smul_def]

/-- The kernel of `K_C(Y) → E_C⁻¹R(C) ⊗ K(Y)` consists of the elements which are annihilated by an
Euler class. -/
theorem exists_smul_eq_zero_of_eulerK {z : ContinuousK C (TrivialGSpace C Y)}
    (h : eulerK C Y z = 0) : ∃ e ∈ eulerSubmonoid ℂ C, e • z = 0 := by
  obtain ⟨t, rfl⟩ := (trivialActionK C Y).surjective z
  have h1 : localizeK C Y t = 0 := by
    refine Eq.trans (congrArg (localizeK C Y) ?_) h
    exact ((trivialActionK C Y).symm_apply_apply t).symm
  rw [localizeK_eq] at h1
  have := isLocalizedModule_localizeK C Y
  obtain ⟨e, he⟩ := (IsLocalizedModule.eq_zero_iff (eulerSubmonoid ℂ C) _).1 h1
  refine ⟨e, e.2, ?_⟩
  rw [← trivialActionK_smul, ← map_zero (trivialActionK C Y)]
  exact congrArg _ ((tmul_one_mul_eq_smul _ _).trans he)

theorem eulerK_eq_zero_of_smul {z : ContinuousK C (TrivialGSpace C Y)} {e : repRing ℂ C}
    (he : e ∈ eulerSubmonoid ℂ C) (h : e • z = 0) : eulerK C Y z = 0 := by
  have h1 := eulerK_smul e z
  rw [h, map_zero] at h1
  obtain ⟨b, hb⟩ := (IsLocalization.map_units (EulerRing C)
    (⟨e, he⟩ : eulerSubmonoid ℂ C)).exists_left_inv
  have h2 : ((b ⊗ₜ 1 : EulerK C Y) * (algebraMap _ _ e ⊗ₜ 1)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, hb, mul_one, Algebra.TensorProduct.one_def]
  rw [← one_mul (eulerK C Y z), ← h2, mul_assoc, ← h1, mul_zero]

/-- Each element of `E_C⁻¹R(C) ⊗ K(Y)` has a multiple by an Euler class which comes from
`K_C(Y)`. -/
theorem exists_eulerK_eq (y : EulerK C Y) : ∃ e ∈ eulerSubmonoid ℂ C,
    ∃ z : ContinuousK C (TrivialGSpace C Y), eulerK C Y z = (algebraMap _ _ e ⊗ₜ 1) * y := by
  have := isLocalizedModule_localizeK C Y
  obtain ⟨⟨t, e⟩, h⟩ := IsLocalizedModule.surj (eulerSubmonoid ℂ C)
    (TensorProduct.AlgebraTensorModule.rTensor ℤ (ComplexK Y)
      (Algebra.linearMap (repRing ℂ C) (EulerRing C))) y
  refine ⟨e, e.2, trivialActionK C Y t, ?_⟩
  refine (congrArg (localizeK C Y) ((trivialActionK C Y).symm_apply_apply t)).trans ?_
  rw [localizeK_eq, ← h]
  exact (algebraMap_tmul_one_mul_eq_smul _ _).symm

end Localization

/-! ### The action of the normalizer -/

section Normalizer

variable [Finite G] (C : Subgroup G) (X : Type v) [TopologicalSpace X] [MulAction G X]

/-- The inclusion of the fixed point set of a subgroup `C`, as a map which is equivariant for the
inclusion of `C`. -/
def fixedIncl : TrivialGSpace C (fixedPointsSet C X) →ₑ[C.subtype] X where
  toFun x := x.1
  map_smul' c x := (BurnsideOver.mem_fixedPointsSet_iff'.1 x.2 c c.2).symm

omit [Finite G] in
theorem continuous_fixedIncl : Continuous (fixedIncl C X) := continuous_subtype_val

/-- The restriction `K_G(X) → K_C(X^C)`. -/
def fixedK : ContinuousK G X →+* ContinuousK C (TrivialGSpace C (fixedPointsSet C X)) :=
  resK (fixedIncl C X) (continuous_fixedIncl C X)

variable {C X} in
/-- The translation of `X^C` by the inverse of an element of the normalizer of `C`. -/
def normalizerTranslation (n : Subgroup.normalizer (C : Set G)) (x : fixedPointsSet C X) :
    fixedPointsSet C X :=
  ⟨(n : G)⁻¹ • (x : X), BurnsideOver.mem_fixedPointsSet_iff'.2 fun h hh ↦ by
    have h1 := (Subgroup.mem_normalizer_iff.1 n.2 h).1 hh
    have h2 := BurnsideOver.mem_fixedPointsSet_iff'.1 x.2 _ h1
    rw [← mul_smul, eq_inv_smul_iff, ← mul_smul]
    refine Eq.trans ?_ h2
    congr 1
    group⟩

variable {C X}

omit [Finite G] in
theorem continuous_normalizerTranslation [ContinuousConstSMul G X]
    (n : Subgroup.normalizer (C : Set G)) : Continuous (normalizerTranslation (X := X) n) :=
  ((continuous_const_smul (n : G)⁻¹).comp continuous_subtype_val).subtype_mk _

/-- The action of an element of the normalizer on `E_C⁻¹R(C)`. -/
def conjEulerRing (n : Subgroup.normalizer (C : Set G)) : EulerRing C →+* EulerRing C := conjEuler n

theorem conjEulerRing_algebraMap (n : Subgroup.normalizer (C : Set G)) (r : repRing ℂ C) :
    conjEulerRing n (algebraMap _ _ r) = algebraMap _ _ (conjRepRing n r) :=
  conjEuler_algebraMap n r

variable [ContinuousConstSMul G X]

variable (X) in
/-- The action of an element `n` of the normalizer of `C` on `E_C⁻¹R(C) ⊗ K(X^C)`: the action by
conjugation on the first factor, and the pullback along the translation with `n⁻¹` on the second
factor. -/
def normalizerAction (n : Subgroup.normalizer (C : Set G)) :
    EulerK C (fixedPointsSet C X) →+* EulerK C (fixedPointsSet C X) :=
  (Algebra.TensorProduct.map (conjEulerRing n).toIntAlgHom
    (complexKMap _ (continuous_normalizerTranslation n)).toIntAlgHom).toRingHom

theorem normalizerAction_tmul (n : Subgroup.normalizer (C : Set G)) (r : EulerRing C)
    (a : ComplexK (fixedPointsSet C X)) : normalizerAction X n (r ⊗ₜ a) =
      conjEulerRing n r ⊗ₜ complexKMap _ (continuous_normalizerTranslation n) a :=
  Algebra.TensorProduct.map_tmul _ _ _ _

/-- The action of an element of the normalizer on `K_C(X^C)`. -/
def normalizerK (n : Subgroup.normalizer (C : Set G)) :
    ContinuousK C (TrivialGSpace C (fixedPointsSet C X)) →+*
      ContinuousK C (TrivialGSpace C (fixedPointsSet C X)) :=
  resK (trivialMap (Subgroup.normalizerMonoidHom C n⁻¹).toMonoidHom (normalizerTranslation n))
    (continuous_trivialMap _ (continuous_normalizerTranslation n))

theorem eulerK_normalizerK (n : Subgroup.normalizer (C : Set G))
    (z : ContinuousK C (TrivialGSpace C (fixedPointsSet C X))) :
    eulerK C _ (normalizerK n z) = normalizerAction X n (eulerK C _ z) := by
  obtain ⟨t, rfl⟩ := (trivialActionK C (fixedPointsSet C X)).surjective z
  let ν := (Subgroup.normalizerMonoidHom C n⁻¹).toMonoidHom
  have h1 : normalizerK n (trivialActionK C (fixedPointsSet C X) t) = trivialActionK C _
      (TensorProduct.map (repRingRes ℂ ν).toAddMonoidHom.toIntLinearMap
        (complexKMap _ (continuous_normalizerTranslation n)).toAddMonoidHom.toIntLinearMap t) :=
    resK_trivialActionK ν (normalizerTranslation n) (continuous_normalizerTranslation n) t
  rw [h1, eulerK_trivialActionK, eulerK_trivialActionK]
  clear h1
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul r a =>
    rw [TensorProduct.map_tmul, localizeK_tmul, localizeK_tmul, normalizerAction_tmul,
      conjEulerRing_algebraMap, conjRepRing, repRingResEquiv_apply]
    rfl

variable (X) in
/-- The elements of `C` act trivially on `E_C⁻¹R(C) ⊗ K(X^C)`, so that the action of the normalizer
is an action of `WC = NC/C`. -/
theorem normalizerAction_of_mem {n : Subgroup.normalizer (C : Set G)} (hn : (n : G) ∈ C)
    (y : EulerK C (fixedPointsSet C X)) : normalizerAction X n y = y := by
  have h1 (r : repRing ℂ C) : conjRepRing n r = r := by
    refine repRingCharacter_injective (funext fun h ↦ ?_)
    rw [character_conjRepRing]
    have h2 : Subgroup.normalizerMonoidHom C n⁻¹ h = ⟨n, hn⟩⁻¹ * h * (⟨n, hn⟩⁻¹)⁻¹ :=
      Subtype.ext ((coe_normalizerMonoidHom_inv n h).trans (by simp))
    rw [h2, repRingCharacter_conj]
  have h2 : (conjEulerRing n : EulerRing C →+* EulerRing C) = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (eulerSubmonoid ℂ C) (RingHom.ext fun r ↦ ?_)
    exact (conjEulerRing_algebraMap n r).trans (congrArg _ (h1 r))
  have h3 (a : ComplexK (fixedPointsSet C X)) :
      complexKMap _ (continuous_normalizerTranslation n) a = a := by
    refine resK_eq_self _ _ (fun x ↦ Subtype.ext ?_) a
    exact BurnsideOver.mem_fixedPointsSet_iff'.1 x.2 _ (C.inv_mem hn)
  induction y using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add, hs, ht]
  | tmul r a => rw [normalizerAction_tmul, h2, h3, RingHom.id_apply]

omit [Finite G] in
/-- The restrictions of `G`-bundles to `X^C` are invariant under the normalizer. -/
theorem normalizerK_fixedK (n : Subgroup.normalizer (C : Set G)) (x : ContinuousK G X) :
    normalizerK n (fixedK C X x) = fixedK C X x := by
  let ν := (Subgroup.normalizerMonoidHom C n⁻¹).toMonoidHom
  let c : G →* G := (MulAut.conj (n : G)⁻¹).toMonoidHom
  let f : X →ₑ[c] X := ⟨fun x ↦ (n : G)⁻¹ • x, fun g x ↦ by
    change (n : G)⁻¹ • g • x = ((n : G)⁻¹ * g * (n : G)⁻¹⁻¹) • (n : G)⁻¹ • x
    rw [← mul_smul, ← mul_smul, inv_mul_cancel_right]⟩
  have hf : Continuous f := continuous_const_smul (n : G)⁻¹
  let k : TrivialGSpace C (fixedPointsSet C X) →ₑ[c.comp C.subtype] X :=
    ⟨fun x ↦ (n : G)⁻¹ • (x.1 : X), fun g x ↦
      (congrArg f ((fixedIncl C X).map_smul' g x)).trans (f.map_smul' _ _)⟩
  have hk : Continuous k := hf.comp (continuous_fixedIncl C X)
  have h1 : resK f hf x = x := resK_conj (n : G)⁻¹ (fun _ ↦ rfl) f hf (fun _ ↦ rfl) x
  have h2 : fixedK C X x = resK k hk x := by
    conv_lhs => rw [← h1]
    exact resK_resK f hf (fixedIncl C X) _ k hk (fun _ ↦ rfl) (fun _ ↦ rfl) x
  rw [h2]
  conv_lhs => rw [← h2]
  exact resK_resK (fixedIncl C X) (continuous_fixedIncl C X) _ _ k hk (fun _ ↦ rfl)
    (fun _ ↦ rfl) x

variable (C X) in
/-- The invariants of `E_C⁻¹R(C) ⊗ K(X^C)` under the action of the normalizer of `C`, that is, the
ring `(E_C⁻¹R(C) ⊗ K(X^C))^{WC}`. -/
def eulerInvariants : Subring (EulerK C (fixedPointsSet C X)) where
  carrier := {y | ∀ n, normalizerAction X n y = y}
  zero_mem' n := map_zero _
  one_mem' n := map_one _
  add_mem' h h' n := by rw [map_add, h n, h' n]
  mul_mem' h h' n := by rw [map_mul, h n, h' n]
  neg_mem' h n := by rw [map_neg, h n]

variable (C X) in
/-- **The comparison homomorphism** `K_G(X) → (E_C⁻¹R(C) ⊗ K(X^C))^{WC}`. -/
def toEulerFixed : ContinuousK G X →+* eulerInvariants C X :=
  ((eulerK C _).comp (fixedK C X)).codRestrict _ fun x n ↦ by
    rw [RingHom.comp_apply, ← eulerK_normalizerK, normalizerK_fixedK]

theorem coe_toEulerFixed (x : ContinuousK G X) :
    (toEulerFixed C X x : EulerK C _) = eulerK C _ (fixedK C X x) := rfl

end Normalizer

end TopComb.BurnsideRing
