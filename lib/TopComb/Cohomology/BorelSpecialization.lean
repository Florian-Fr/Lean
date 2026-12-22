module

public import TopComb.Cohomology.BorelCyclicLocalization

/-!
# Specializing the coefficient ring of a cyclic group of prime order

Work with the direct sum of the homogeneous pieces. Evaluation sends the degree-two generator
to 1. It kills the degree-one generator at odd primes and sends it to 1 at the prime 2.
The map is multiplicative, kills odd degrees at odd primes, and descends to the direct limits
representing homogeneous fractions with denominators powers of the degree-two generator.
This gives the cyclic cases of tom Dieck, *Transformation Groups*, III.(4.13)–(4.14).
-/

@[expose] public section

noncomputable section

open scoped DirectSum

namespace TopComb.BorelCyclicDegrees

open CyclicCohomologyRing

variable (p : ℕ) [Fact p.Prime]

/-- Coordinates along a generator of one homogeneous piece of the coefficient ring. -/
def coordinate {i : ℕ} {x : Coh p i} (hx : x ≠ 0) : ZMod p ≃ₗ[ZMod p] Coh p i :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton (ZMod p) _ x)
    ⟨smul_left_injective (ZMod p) hx, exists_smul_eq_of_ne_zero p hx⟩

lemma coordinate_self {i : ℕ} {x : Coh p i} (hx : x ≠ 0) :
    (coordinate p hx).symm x = 1 := by
  apply (coordinate p hx).symm_apply_eq.mpr
  exact (one_smul (ZMod p) x).symm

variable {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1} (hs : s ≠ 0)

/-- Specialization in degree `i`, defined by periodicity from degrees zero and one. -/
def eta : (i : ℕ) → Coh p i →ₗ[ZMod p] ZMod p
  | 0 => (coordinate p (one_ne_zero p)).symm.toLinearMap
  | 1 => if p = 2 then (coordinate p hs).symm.toLinearMap else 0
  | i + 2 => (eta i).comp
      (LinearEquiv.ofBijective _ (bijective_cup_of_ne_zero_two p ht (add_comm 2 i))).symm.toLinearMap

theorem eta_one : eta p ht hs 0 (one p) = 1 := coordinate_self p (one_ne_zero p)

theorem eta_s : eta p ht hs 1 s = if p = 2 then 1 else 0 := by
  by_cases hp : p = 2
  · rw [eta, ite_eq_left hp, ite_eq_left hp]
    exact coordinate_self p hs
  · rw [eta, ite_eq_right hp, ite_eq_right hp, LinearMap.zero_apply]

theorem eta_cup_t {i j : ℕ} (h : 2 + i = j) (x : Coh p i) :
    eta p ht hs j (cup p 2 i j h t x) = eta p ht hs i x := by
  obtain rfl : j = i + 2 := h.symm.trans (add_comm _ _)
  rw [eta, LinearMap.comp_apply]
  exact congrArg (eta p ht hs i) ((LinearEquiv.ofBijective _
    (bijective_cup_of_ne_zero_two p ht h)).symm_apply_apply x)

theorem eta_t : eta p ht hs 2 t = 1 := by
  have h := eta_cup_t p ht hs (add_zero 2) (one p)
  rwa [cup_one, eta_one] at h

theorem eta_odd (hp : p ≠ 2) (i : ℕ) (x : Coh p (2 * i + 1)) :
    eta p ht hs _ x = 0 := by
  induction i with
  | zero => change eta p ht hs 1 x = 0; rw [eta, ite_eq_right hp, LinearMap.zero_apply]
  | succ i ih =>
    obtain ⟨z, rfl⟩ := (bijective_cup_of_ne_zero_two p ht
      (show 2 + (2 * i + 1) = 2 * (i + 1) + 1 by omega)).2 x
    rw [eta_cup_t, ih]

/-- In characteristic two the two generators satisfy `s² = t`. -/
theorem cup_self_two {s : Coh 2 1} (hs : s ≠ 0) {t : Coh 2 2} (ht : t ≠ 0) :
    cup 2 1 1 2 rfl s s = t := by
  obtain ⟨c, hc⟩ := exists_smul_eq_of_ne_zero 2 ht (cup 2 1 1 2 rfl s s)
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_smul] at hc
    exact hs ((bijective_cup_of_ne_zero_one hs rfl).1 (hc.symm.trans (map_zero _).symm))
  have hc1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) c hc0
  rwa [hc1, one_smul, eq_comm] at hc

lemma eta_s_square :
    eta p ht hs 2 (cup p 1 1 2 rfl s s) = eta p ht hs 1 s * eta p ht hs 1 s := by
  by_cases hp : p = 2
  · subst p
    rw [cup_self_two hs ht, eta_t, eta_s, ite_eq_left rfl, one_mul]
  · rw [cup_self_eq_zero_of_odd p hp, map_zero, eta_s, ite_eq_right hp, zero_mul]

lemma eta_s_cup {b c : ℕ} (h : 1 + b = c) (y : Coh p b) :
    eta p ht hs c (cup p 1 b c h s y) = eta p ht hs 1 s * eta p ht hs b y := by
  induction b using Nat.twoStepInduction generalizing c with
  | zero =>
    subst c
    obtain ⟨u, rfl⟩ := exists_smul_eq_of_ne_zero p (one_ne_zero p) y
    rw [map_smul, map_smul, map_smul, cup_one, eta_one, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  | one =>
    subst c
    obtain ⟨u, rfl⟩ := exists_smul_eq_of_ne_zero p hs y
    rw [map_smul, map_smul, map_smul, eta_s_square, mul_smul_comm]
  | more b ih _ =>
    obtain ⟨z, rfl⟩ := (bijective_cup_of_ne_zero_two p ht (add_comm 2 b)).2 y
    rw [← cup_assoc p rfl (by omega), cup_comm_of_even p even_two (show 2 + 1 = 3 from rfl) rfl t s,
      cup_assoc p _ _ (show 1 + b = 1 + b from rfl) (by omega), eta_cup_t, eta_cup_t, ih]

/-- Evaluation respects cup products in all bidegrees. -/
theorem eta_cup {a b c : ℕ} (h : a + b = c) (x : Coh p a) (y : Coh p b) :
    eta p ht hs c (cup p a b c h x y) = eta p ht hs a x * eta p ht hs b y := by
  induction a using Nat.twoStepInduction generalizing c with
  | zero =>
    obtain rfl : c = b := h.symm.trans (zero_add b)
    obtain ⟨u, rfl⟩ := exists_smul_eq_of_ne_zero p (one_ne_zero p) x
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, one_cup, eta_one, smul_mul_assoc, one_mul]
  | one =>
    obtain ⟨u, rfl⟩ := exists_smul_eq_of_ne_zero p hs x
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, eta_s_cup, smul_mul_assoc]
  | more a ih _ =>
    obtain ⟨z, rfl⟩ := (bijective_cup_of_ne_zero_two p ht (add_comm 2 a)).2 x
    rw [cup_assoc p _ _ (show a + b = a + b from rfl) (by omega), eta_cup_t, ih, eta_cup_t]

/-- Evaluation on finite inhomogeneous sums. -/
def etaTotal : (⨁ i, Coh p i) →ₗ[ZMod p] ZMod p :=
  DirectSum.toModule (ZMod p) _ _ (eta p ht hs)

theorem etaTotal_lof (i : ℕ) (x : Coh p i) :
    etaTotal p ht hs (DirectSum.lof (ZMod p) ℕ (Coh p) i x) = eta p ht hs i x :=
  DirectSum.toModule_lof _ _ _

/-- The cup product on arbitrary finite sums, using the homogeneous cup products. -/
def cupTotal : (⨁ i, Coh p i) →ₗ[ZMod p] (⨁ i, Coh p i) →ₗ[ZMod p] (⨁ i, Coh p i) :=
  DirectSum.toModule (ZMod p) ℕ _ fun a =>
    (DirectSum.toModule (ZMod p) ℕ _ fun b =>
      (LinearMap.llcomp (R := ZMod p) (R₂ := ZMod p) (ZMod p) (Coh p a) _ _
        (σ₁₂ := RingHom.id _) (σ₁₃ := RingHom.id _) (DirectSum.lof (ZMod p) ℕ (Coh p) (a + b))).comp
        (cup p a b (a + b) rfl).flip).flip

theorem cupTotal_lof (a b : ℕ) (x : Coh p a) (y : Coh p b) :
    cupTotal p (DirectSum.lof (ZMod p) ℕ (Coh p) a x) (DirectSum.lof (ZMod p) ℕ (Coh p) b y) =
      DirectSum.lof (ZMod p) ℕ (Coh p) (a + b) (cup p a b (a + b) rfl x y) := by
  rw [cupTotal, DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof]
  rfl

/-- Multiplicativity on the total cohomology of the classifying space. -/
theorem etaTotal_mul (x y : ⨁ i, Coh p i) :
    etaTotal p ht hs (cupTotal p x y) = etaTotal p ht hs x * etaTotal p ht hs y := by
  have h : (LinearMap.llcomp (R := ZMod p) (R₂ := ZMod p) (ZMod p) (⨁ a, Coh p a) _ _
      (σ₁₂ := RingHom.id _) (σ₁₃ := RingHom.id _) (etaTotal p ht hs)).comp (cupTotal p) =
      (LinearMap.lsmul (ZMod p) (ZMod p)).compl₁₂ (etaTotal p ht hs) (etaTotal p ht hs) := by
    refine DirectSum.linearMap_ext _ fun a => LinearMap.ext fun u =>
      DirectSum.linearMap_ext _ fun b => LinearMap.ext fun v => ?_
    change etaTotal p ht hs (cupTotal p (DirectSum.lof _ _ _ a u) (DirectSum.lof _ _ _ b v)) =
      etaTotal p ht hs (DirectSum.lof _ _ _ a u) * etaTotal p ht hs (DirectSum.lof _ _ _ b v)
    rw [cupTotal_lof, etaTotal_lof, etaTotal_lof, etaTotal_lof, eta_cup]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

open Volovikov.Periodicity (Cg)

omit [Fact p.Prime] in
lemma zeroOne_eq_one : (BZ p).singularCohomologyZeroOne (k := ZMod p) = one p :=
  (cup_one p rfl (n := 0) (BZ p).singularCohomologyZeroOne).symm.trans
    ((BZ p).singularCup_singularCohomologyZeroOne_left rfl (one p))

theorem eta_powers {u : BorelClass (Cg p) (ZMod p)} (hu : BorelClass.Powers ⟨2, t⟩ u) :
    eta p ht hs u.1 u.2 = 1 := by
  induction hu with
  | one =>
    change eta p ht hs 0 (BZ p).singularCohomologyZeroOne = 1
    rw [zeroOne_eq_one, eta_one]
  | self => exact eta_t p ht hs
  | mul a b c h _ _ iha ihb =>
    change eta p ht hs c (cup p _ _ c h a.2 b.2) = 1
    rw [eta_cup, iha, ihb, one_mul]

/-- Transition on numerators upon enlarging denominators from `tⁱ` to `tʲ`. -/
def coeffTransition (t : Coh p 2) (i j : ℕ) (h : i ≤ j) :
    (⨁ a, Coh p a) →ₗ[ZMod p] (⨁ a, Coh p a) :=
  transition (fun _ => ⨁ a, Coh p a)
    (fun _ => cupTotal p (DirectSum.lof (ZMod p) ℕ (Coh p) 2 t)) i j h

/-- Total cohomology of `BG` with `t` inverted, as the direct limit under multiplication by `t`. -/
abbrev LocalizedCoeff (t : Coh p 2) : Type :=
  Module.DirectLimit (fun _ => ⨁ a, Coh p a) (coeffTransition p t)

/-- The fraction `x/tⁱ`. -/
def fraction (t : Coh p 2) (i : ℕ) : (⨁ a, Coh p a) →ₗ[ZMod p] LocalizedCoeff p t :=
  Module.DirectLimit.of (ZMod p) ℕ (fun _ => ⨁ a, Coh p a) (coeffTransition p t) i

/-- The unique linear extension evaluating the numerator of every fraction. -/
def etaLocalized : LocalizedCoeff p t →ₗ[ZMod p] ZMod p :=
  Module.DirectLimit.lift _ _ _ _ (fun _ => etaTotal p ht hs) (by
    intro i j h x
    unfold coeffTransition
    induction j, h using Nat.le_induction with
    | base => rw [transition_self]; rfl
    | succ j hj ih =>
      rw [transition_succ _ _ _ _ hj, LinearMap.comp_apply, etaTotal_mul, etaTotal_lof,
        eta_t, one_mul, ih])

theorem etaLocalized_fraction (i : ℕ) (x : ⨁ a, Coh p a) :
    etaLocalized p ht hs (fraction p t i x) = etaTotal p ht hs x :=
  by rw [etaLocalized, fraction, Module.DirectLimit.lift_of]

/-- Multiplicativity on fractions, including inhomogeneous numerators. -/
theorem etaLocalized_mul (i j : ℕ) (x y : ⨁ a, Coh p a) :
    etaLocalized p ht hs (fraction p t (i + j) (cupTotal p x y)) =
      etaLocalized p ht hs (fraction p t i x) * etaLocalized p ht hs (fraction p t j y) := by
  rw [etaLocalized_fraction, etaLocalized_fraction, etaLocalized_fraction, etaTotal_mul]

end TopComb.BorelCyclicDegrees
