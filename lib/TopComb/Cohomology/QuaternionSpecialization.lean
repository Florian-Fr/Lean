module

public import TopComb.Cohomology.QuaternionLocalization
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Specialization at a degree-four class

The homogeneous balancing construction of `BorelSpecializationBaseChange`
works for a general discrete group and degree-four periodicity class. Here
we use an evaluation of the coefficient ring supported in degrees divisible
by four. The localization theorem supplies a common denominator, giving an
inverse to restriction on the specialized groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology
open scoped DirectSum TensorProduct

namespace TopComb.QuaternionAction.Specialization

open Volovikov.Periodicity (Fp)
open BorelCyclicDegrees (H)

variable (G : Type) [Group G]

abbrev BG := TopCat.of (classifyingSpace G)
abbrev Coh (a : ℕ) := H 2 (BG G) a

abbrev cup (a b n : ℕ) (h : a + b = n) : Coh G a →ₗ[ZMod 2] Coh G b →ₗ[ZMod 2] Coh G n :=
  (BG G).singularCup (ZMod 2) (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom a b n h

/-- The coefficient-ring input to the specialization of III(4.34).
The degree-four class goes to one and the other residue classes to zero. -/
structure Evaluation (t : DegreeFour G) where
  value : ∀ a, Coh G a →ₗ[ZMod 2] ZMod 2
  unit : value 0 (BG G).singularCohomologyZeroOne = 1
  period : value 4 t = 1
  mul : ∀ {a b c} (h : a + b = c) (x : Coh G a) (y : Coh G b),
    value c (cup G a b c h x y) = value a x * value b y
  off : ∀ {a}, ¬ 4 ∣ a → ∀ x, value a x = 0

variable {t : DegreeFour G} (η : Evaluation G t)

theorem eta_powers {u : BorelClass G (ZMod 2)} (hu : BorelClass.Powers ⟨4, t⟩ u) :
    η.value u.1 u.2 = 1 := by
  induction hu with
  | one => exact η.unit
  | self => exact η.period
  | mul a b c h _ _ iha ihb =>
    change η.value c (cup G _ _ c h a.2 b.2) = 1
    rw [η.mul, iha, ihb, one_mul]

/-- Graded commutativity: `y ⌣ x = (-1)^(ab) x ⌣ y`. -/
theorem cup_comm {a b n : ℕ} (h : a + b = n) (h' : b + a = n) (x : Coh G a) (y : Coh G b) :
    cup G b a n h' y x = ((-1 : ℤ) ^ (a * b)) • cup G a b n h x y :=
  (BG G).singularCup_gradedComm_tensorUnit (ZMod 2) (μ := (λ_ _).hom)
    (IsCommMonObj.mul_comm _) h x y

/-- Classes of even degree commute with all classes. -/
theorem cup_comm_of_even {a b n : ℕ} (ha : Even a) (h : a + b = n) (h' : b + a = n) (x : Coh G a)
    (y : Coh G b) : cup G b a n h' y x = cup G a b n h x y := by
  rw [cup_comm G h h', (ha.mul_right b).neg_one_pow, one_zsmul]

variable (X : Type) [TopologicalSpace X] [MulAction G X]

abbrev Base := TopCat.of (borelSpace G X)

/-- The action of a homogeneous class from `BG` on the Borel construction. -/
abbrev action {d : ℕ} (u : Coh G d) (i j : ℕ) (h : d + i = j) :
    H 2 (Base G X) i →ₗ[ZMod 2] H 2 (Base G X) j :=
  (Base G X).singularCup (ZMod 2) (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom d i j h
    (TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G X)) d u)

lemma action_one (i : ℕ) :
    action G X ((BG G).singularCohomologyZeroOne) i i (zero_add i) = LinearMap.id := by
  ext x
  unfold action
  rw [singularCohomologyMap_singularCohomologyZeroOne]
  exact (Base G X).singularCup_singularCohomologyZeroOne_left _ x

lemma action_mul {a b c i j : ℕ} (hab : a + b = c) (hi : c + i = j)
    (x : Coh G a) (y : Coh G b) :
    action G X (cup G a b c hab x y) i j hi =
      (action G X x (b + i) j (by omega)).comp (action G X y i (b + i) rfl) := by
  ext z
  unfold action cup
  rw [LinearMap.comp_apply, ← TopCat.singularCup_naturality]
  exact (Base G X).singularCup_assoc_unit (ZMod 2) hab hi rfl (by omega) _ _ _

/-- Total Borel cohomology, with finite support in degree. -/
abbrev TotalBorel := ⨁ i, H 2 (Base G X) i

/-- The summand of cohomological degree `i`. -/
abbrev inclB (i : ℕ) := DirectSum.lof (ZMod 2) ℕ (H 2 (Base G X)) i

/-- The relations `(u ⌣ x) ⊗ 1 = x ⊗ η(u)`. -/
def balancing : Submodule (ZMod 2) (TotalBorel G X) :=
  Submodule.span (ZMod 2) {z | ∃ (a b c : ℕ) (h : a + b = c) (u : Coh G a)
    (x : H 2 (Base G X) b), z =
      inclB G X c (action G X u b c h x) - η.value a u • inclB G X b x}

/-- The specialization `H*_G(X) ⊗_η 𝔽₂`, in generators and relations. -/
abbrev Specialized := TotalBorel G X ⧸ balancing G η X

/-- Send a class `x` of degree `i` to `x ⊗ 1`. -/
def specialize (i : ℕ) : H 2 (Base G X) i →ₗ[ZMod 2] Specialized G η X :=
  (balancing G η X).mkQ.comp (inclB G X i)

theorem specialize_action {a b c : ℕ} (h : a + b = c) (u : Coh G a) (x : H 2 (Base G X) b) :
    specialize G η X c (action G X u b c h x) =
      η.value a u • specialize G η X b x := by
  rw [specialize, specialize, LinearMap.comp_apply, LinearMap.comp_apply, ← map_smul]
  exact (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨a, b, c, h, u, x, rfl⟩)

theorem specialize_powers {u : BorelClass G (ZMod 2)} (hu : BorelClass.Powers ⟨4, t⟩ u)
    {i j : ℕ} (h : u.1 + i = j) (x : H 2 (Base G X) i) :
    specialize G η X j (action G X u.2 i j h x) = specialize G η X i x := by
  rw [specialize_action, eta_powers G η hu, one_smul]

section Universal

variable {N : Type} [AddCommGroup N] [Module (ZMod 2) N]
  (f : ∀ i, H 2 (Base G X) i →ₗ[ZMod 2] N)
  (hf : ∀ (a b c : ℕ) (h : a + b = c) (u : Coh G a) (x : H 2 (Base G X) b),
    f c (action G X u b c h x) = η.value a u • f b x)

/-- The map induced on the specialization by any balanced family of homogeneous maps. -/
def liftSpecialized : Specialized G η X →ₗ[ZMod 2] N :=
  (balancing G η X).liftQ (DirectSum.toModule _ _ _ f) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, b, c, h, u, x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, inclB, inclB,
      DirectSum.toModule_lof, DirectSum.toModule_lof, hf a b c h, sub_self])

theorem liftSpecialized_apply (i : ℕ) (x : H 2 (Base G X) i) :
    liftSpecialized G η X f hf (specialize G η X i x) = f i x := by
  change (balancing G η X).liftQ (DirectSum.toModule _ _ _ f) _
    (Submodule.Quotient.mk (inclB G X i x)) = _
  rw [Submodule.liftQ_apply, inclB, DirectSum.toModule_lof]

theorem specialized_ext {g g' : Specialized G η X →ₗ[ZMod 2] N}
    (h : ∀ i x, g (specialize G η X i x) = g' (specialize G η X i x)) : g = g' := by
  have he : g.comp (balancing G η X).mkQ = g'.comp (balancing G η X).mkQ :=
    DirectSum.linearMap_ext _ fun i => LinearMap.ext (h i)
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := (balancing G η X).mkQ_surjective z
  exact LinearMap.congr_fun he y

end Universal

lemma even_powers {u : BorelClass G (ZMod 2)} (hu : BorelClass.Powers ⟨4, t⟩ u) :
    Even u.1 := by
  induction hu with
  | one => exact ⟨0, rfl⟩
  | self => exact ⟨2,rfl⟩
  | mul a b c h _ _ iha ihb =>
    change Even c
    rw [← h]
    exact iha.add ihb

lemma action_comm {a b i j : ℕ} (ha : Even a) (h : a + (b + i) = j)
    (u : Coh G a) (v : Coh G b) (x : H 2 (Base G X) i) :
    action G X u (b + i) j h (action G X v i (b + i) rfl x) =
      action G X v (a + i) j (by omega) (action G X u i (a + i) rfl x) := by
  rw [← LinearMap.comp_apply, ← action_mul G X rfl (by omega),
    ← LinearMap.comp_apply, ← action_mul G X (add_comm b a) (by omega),
    cup_comm_of_even G ha rfl (add_comm b a) u v]

section Fixed

variable (F : SubMulAction G X)

/-- Fixed point restriction in the notation for absolute cohomology. -/
def resF (i : ℕ) : H 2 (Base G X) i →ₗ[ZMod 2] H 2 (Base G F) i :=
  (borelCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2)
    (Volovikov.subMulActionIncl F) i).hom

lemma fixedRestriction_action {a b c : ℕ} (h : a + b = c) (u : Coh G a)
    (x : H 2 (Base G X) b) :
    resF G X F c (action G X u b c h x) =
      action G F u b c h (resF G X F b x) :=
  (borelCupAction_borelCohomologyMap (ZMod 2) (Fp 2)
    (Volovikov.subMulActionIncl F) a b c h u x).symm

/-- Restriction to the fixed set after tensoring with the residue field. -/
def restrictSpecialized : Specialized G η X →ₗ[ZMod 2] Specialized G η F :=
  liftSpecialized G η X
    (fun i => (specialize G η F i).comp (resF G X F i)) (by
      intro a b c h u x
      rw [LinearMap.comp_apply, fixedRestriction_action, specialize_action, LinearMap.comp_apply])

theorem restrictSpecialized_apply (i : ℕ) (x : H 2 (Base G X) i) :
    restrictSpecialized G η X F (specialize G η X i x) =
      specialize G η F i (resF G X F i x) := by
  rw [restrictSpecialized, liftSpecialized_apply, LinearMap.comp_apply]

variable (hR : IsBorelLocalIso (Fp 2) {a | BorelClass.Powers ⟨4, t⟩ a}
    (Volovikov.subMulActionIncl F))

include hR in
lemma specialize_of_fixed_eq {i : ℕ} {x y : H 2 (Base G X) i}
    (h : resF G X F i x = resF G X F i y) :
    specialize G η X i x = specialize G η X i y := by
  obtain ⟨u, hu, he⟩ := hR.1 i (x - y) (by
    change resF G X F i (x - y) = 0
    rw [map_sub, h, sub_self])
  rw [← sub_eq_zero, ← map_sub, ← specialize_powers G η X hu rfl]
  exact (congrArg (specialize G η X (u.1 + i)) he).trans (map_zero _)

include hR in
lemma exists_resF (i : ℕ) (y : H 2 (Base G F) i) :
    ∃ (u : BorelClass G (ZMod 2)), BorelClass.Powers ⟨4, t⟩ u ∧
      ∃ x : H 2 (Base G X) (u.1 + i), resF G X F _ x = action G F u.2 i _ rfl y :=
  hR.2 i y

include hR in
/-- Clearing denominators in a lift of `y` defines a class independent of all choices. -/
lemma exists_lift_fixed (i : ℕ) (y : H 2 (Base G F) i) :
    ∃ z : Specialized G η X, ∀ (u : BorelClass G (ZMod 2)),
      BorelClass.Powers ⟨4, t⟩ u → ∀ x : H 2 (Base G X) (u.1 + i),
        resF G X F _ x = action G F u.2 i _ rfl y →
          z = specialize G η X (u.1 + i) x := by
  obtain ⟨v, hv, w, hw⟩ := exists_resF G X F hR i y
  refine ⟨specialize G η X (v.1 + i) w, fun u hu x hx => ?_⟩
  rw [← specialize_powers G η X hu (show u.1 + (v.1 + i) = u.1 + (v.1 + i) from rfl),
    ← specialize_powers G η X hv (show v.1 + (u.1 + i) = u.1 + (v.1 + i) by omega)]
  apply specialize_of_fixed_eq G η X F hR
  rw [fixedRestriction_action, fixedRestriction_action, hw, hx, action_comm G F (even_powers G hu)]

/-- Lift from the fixed set and specialize. -/
def liftFixed (i : ℕ) : H 2 (Base G F) i →ₗ[ZMod 2] Specialized G η X where
  toFun y := (exists_lift_fixed G η X F hR i y).choose
  map_add' y z := by
    obtain ⟨u, hu, x, hx⟩ := exists_resF G X F hR i y
    obtain ⟨v, hv, w, hw⟩ := exists_resF G X F hR i z
    rw [(exists_lift_fixed G η X F hR i y).choose_spec u hu x hx,
      (exists_lift_fixed G η X F hR i z).choose_spec v hv w hw,
      ← specialize_powers G η X hv (show v.1 + (u.1 + i) = (u.1 + v.1) + i by omega),
      ← specialize_powers G η X hu (show u.1 + (v.1 + i) = (u.1 + v.1) + i by omega),
      ← map_add]
    refine (exists_lift_fixed G η X F hR i (y + z)).choose_spec _
      (.mul u v _ rfl hu hv) _ ?_
    change resF G X F _ _ = action G F (cup G _ _ _ rfl u.2 v.2) i _ rfl (y + z)
    rw [map_add, fixedRestriction_action, fixedRestriction_action, hx, hw, action_mul,
      map_add, LinearMap.comp_apply, LinearMap.comp_apply, action_comm G F (even_powers G hv)]
  map_smul' c y := by
    obtain ⟨u, hu, x, hx⟩ := exists_resF G X F hR i y
    rw [(exists_lift_fixed G η X F hR i y).choose_spec u hu x hx,
      RingHom.id_apply, ← map_smul]
    exact (exists_lift_fixed G η X F hR i (c • y)).choose_spec u hu _
      (by rw [map_smul, hx, map_smul])

lemma liftFixed_apply {i : ℕ} {y : H 2 (Base G F) i} {u : BorelClass G (ZMod 2)}
    (hu : BorelClass.Powers ⟨4, t⟩ u) {x : H 2 (Base G X) (u.1 + i)}
    (hx : resF G X F _ x = action G F u.2 i _ rfl y) :
    liftFixed G η X F hR i y = specialize G η X _ x :=
  (exists_lift_fixed G η X F hR i y).choose_spec u hu x hx

lemma liftFixed_action (a b c : ℕ) (h : a + b = c) (v : Coh G a) (y : H 2 (Base G F) b) :
    liftFixed G η X F hR c (action G F v b c h y) =
      η.value a v • liftFixed G η X F hR b y := by
  subst c
  obtain ⟨u, hu, x, hx⟩ := exists_resF G X F hR b y
  have hw : resF G X F (u.1 + (a + b)) (action G X v (u.1 + b) _ (by omega) x) =
      action G F u.2 (a + b) _ rfl (action G F v b _ rfl y) := by
    rw [fixedRestriction_action, hx, action_comm G F (even_powers G hu) rfl]
  rw [liftFixed_apply G η X F hR hu hw, specialize_action, liftFixed_apply G η X F hR hu hx]

include hR in
/-- Specialization carries an isomorphism after localization at `t` to an isomorphism. -/
theorem bijective_restrictSpecialized : Function.Bijective (restrictSpecialized G η X F) := by
  let g := liftSpecialized G η F (liftFixed G η X F hR) (liftFixed_action G η X F hR)
  have h₁ : g.comp (restrictSpecialized G η X F) = LinearMap.id := by
    refine specialized_ext G η X fun i x => ?_
    rw [LinearMap.comp_apply, restrictSpecialized_apply, LinearMap.id_apply]
    unfold g
    rw [liftSpecialized_apply]
    have hu : BorelClass.Powers (G := G) (k := ZMod 2) ⟨4, t⟩ ⟨4, t⟩ := .self
    exact (liftFixed_apply G η X F hR hu (fixedRestriction_action G X F rfl t x)).trans
      (specialize_powers G η X hu rfl x)
  have h₂ : (restrictSpecialized G η X F).comp g = LinearMap.id := by
    refine specialized_ext G η F fun i y => ?_
    obtain ⟨u, hu, x, hx⟩ := exists_resF G X F hR i y
    unfold g
    rw [LinearMap.comp_apply, liftSpecialized_apply, liftFixed_apply G η X F hR hu hx,
      restrictSpecialized_apply, hx, specialize_powers G η F hu, LinearMap.id_apply]
  exact ⟨Function.LeftInverse.injective (g := g) fun x => LinearMap.congr_fun h₁ x,
    Function.RightInverse.surjective (g := g) fun y => LinearMap.congr_fun h₂ y⟩

end Fixed

end TopComb.QuaternionAction.Specialization
