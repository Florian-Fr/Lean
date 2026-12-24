module

public import TopComb.Cohomology.BorelInvolution.Reduction
public import TopComb.Cohomology.BorelSpecializationFixed
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Prod

/-!
# Integral Borel cohomology of trivial actions of the group of order two

Let `G = ℤ/2`, let `s ∈ H¹(BG; 𝔽₂)` be the nonzero class and let `R` be the ring of integers, or
another ring with a reduction to `𝔽₂` as in `TopComb.ResidueTwo`. Let `t ∈ H²(BG; R)` be the
Bockstein class of `s`, a class of order two with reduction `s²`.

Let `F` be a space with trivial action. The Künneth formula describes `H*_G(F; 𝔽₂)` by classes
`sᵃ × y`. We evaluate `s` at one, on the summands with `a` even: this gives
`evenPart : H*_G(F; R) → H*(F; 𝔽₂)`. A class of `H*_G(F; R)` with even part zero is annihilated by
`t` (`BorelInvolution.classT_action_eq_zero`), and every class `y` of `F` is the even part of the
Bockstein class of `s × y` (`BorelInvolution.evenPart_bockstein`). Evaluation at `s = 1` on all
summands is the even part followed by `1 + β`, where `β` is the Bockstein operation of `F`
(`BorelInvolution.contract_eta_reduce`).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TauCeti AlgebraicTopology
open scoped DirectSum TensorProduct

namespace TopComb.BorelInvolution

open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing BorelCyclicDegrees ResidueTwo

variable {R : Type} [CommRing R] (π : ResidueTwo R)

section Base

variable {s : Coh 2 1} (hs : s ≠ 0)

/-- The Bockstein class `t ∈ H²(BG; R)` of a class `s ∈ H¹(BG; 𝔽₂)`, `G = ℤ/2`. -/
def classT (s : Coh 2 1) : Coho R (BG 2) 2 := π.bockstein (BG 2) 1 s

/-- The reduction of `t` is `s²`. -/
theorem reduce_classT (s : Coh 2 1) : π.reduce (BG 2) 2 (classT π s) = cup 2 1 1 2 rfl s s :=
  π.square_one s

/-- The class `t` has order two. -/
theorem two_nsmul_classT (s : Coh 2 1) : 2 • classT π s = 0 :=
  π.two_nsmul_bockstein s

include hs in
/-- The square of the nonzero class `s` is not zero. -/
theorem cup_self_ne_zero : cup 2 1 1 2 rfl s s ≠ 0 := fun h =>
  hs ((bijective_cup_of_ne_zero_one hs rfl).1 (h.trans (map_zero _).symm))

/-- Evaluation of `H*(BG; 𝔽₂) = 𝔽₂[s]` at `s = 1`. -/
abbrev ev (a : ℕ) : Coh 2 a →ₗ[ZMod 2] ZMod 2 := eta 2 (cup_self_ne_zero hs) hs a

/-- The value of the evaluation on `s` is one. -/
theorem ev_s : ev hs 1 s = 1 := (eta_s 2 (cup_self_ne_zero hs) hs).trans (ite_eq_left rfl)

/-- The evaluation at `s = 1` is multiplicative. -/
theorem ev_cup {a b c : ℕ} (h : a + b = c) (x : Coh 2 a) (y : Coh 2 b) :
    ev hs c (cup 2 a b c h x y) = ev hs a x * ev hs b y :=
  eta_cup 2 (cup_self_ne_zero hs) hs h x y

/-- The value of the evaluation on a power of `s` is one. -/
theorem ev_sPow (a : ℕ) : ev hs a (sPow 2 s a) = 1 := by
  induction a with
  | zero => exact eta_one 2 (cup_self_ne_zero hs) hs
  | succ a ih =>
    rw [sPow, ev_cup, ih, ev_s]
    exact one_mul 1

/-- A class of degree `a` is the multiple of `sᵃ` by its evaluation. -/
theorem eq_ev_smul {a : ℕ} (x : Coh 2 a) : x = ev hs a x • sPow 2 s a := by
  obtain ⟨c, rfl⟩ := exists_smul_sPow hs a x
  rw [map_smul, ev_sPow, smul_eq_mul, mul_one]

/-- The Bockstein operation of `BG` sends `sᵃ` to `a sᵃ⁺¹`. -/
theorem ev_square {a : ℕ} (x : Coh 2 a) :
    ev hs (a + 1) (π.square (BG 2) a x) = a * ev hs a x := by
  induction a with
  | zero =>
    have h1 : π.reduce (BG 2) 0 (cls (values.symm fun _ => 1) (ext_values fun σ => by
        rw [values_d, AddEquiv.apply_symm_apply, map_zero, Fin.sum_univ_two]
        simp)) = one 2 := by
      rw [reduce_cls]
      refine congrArg _ (HomologicalComplex.moduleCat_iCycles_injective _ _ ?_)
      rw [HomologicalComplex.iCycles_moduleCatCyclesMk, TopCat.iCycles_constSingularCocycle]
      refine ext_values fun σ => ?_
      rw [values_redC, AddEquiv.apply_symm_apply, map_one]
      exact (Volovikov.Periodicity.val_one (p := 2) σ).symm
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_ne_zero 2 (one_ne_zero 2) x
    have h2 : π.square (BG 2) 0 (c • one 2) = 0 := by
      have h3 := map_nsmul (π.square (BG 2) 0) c.val (one 2)
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_zmod_val] at h3
      rw [h3, ← h1, square_reduce, smul_zero]
    rw [h2, map_zero, Nat.cast_zero, zero_mul]
  | succ a ih =>
    obtain ⟨y, rfl⟩ := (bijective_cup_of_ne_zero_one hs (add_comm 1 a)).2 x
    refine (congrArg (ev hs _) (π.square_cup (add_comm 1 a) s y)).trans ?_
    refine (map_add _ _ _).trans ?_
    refine (congrArg₂ (· + ·) (ev_cup hs _ _ _) (ev_cup hs _ _ _)).trans ?_
    have h4 : π.square (BG 2) 1 s = cup 2 1 1 2 rfl s s := π.square_one s
    rw [ih, h4, ev_cup, ev_cup, ev_s, Nat.cast_add, Nat.cast_one]
    ring

/-- Evaluation of the powers of `s` with even exponent at `s = 1`. -/
def evEven (a : ℕ) : Coh 2 a →ₗ[ZMod 2] ZMod 2 := if Even a then ev hs a else 0

/-- Evaluation of the powers of `s` with odd exponent at `s = 1`. -/
def evOdd (a : ℕ) : Coh 2 a →ₗ[ZMod 2] ZMod 2 := if Even a then 0 else ev hs a

/-- The Bockstein operation of `BG` interchanges the evaluations on odd and on even powers. -/
theorem evEven_square {a : ℕ} (x : Coh 2 a) :
    evEven hs (a + 1) (π.square (BG 2) a x) = evOdd hs a x := by
  by_cases ha : Even a
  · rw [evEven, evOdd, ite_eq_right (by rw [Nat.even_add_one]; exact not_not.2 ha),
      ite_eq_left ha, LinearMap.zero_apply, LinearMap.zero_apply]
  · rw [evEven, evOdd, ite_eq_left (Nat.even_add_one.2 ha), ite_eq_right ha, ev_square,
      (ZMod.natCast_eq_one_iff_odd).2 (Nat.not_even_iff_odd.1 ha), one_mul]

include hs in
/-- Classes of odd degree have reduction zero in `H*(BG; 𝔽₂)`. -/
theorem reduce_eq_zero_of_odd {a : ℕ} (ha : ¬ Even a) (u : Coho R (BG 2) a) :
    π.reduce (BG 2) a u = 0 := by
  have h := ev_square π hs (π.reduce (BG 2) a u)
  rw [square_reduce, map_zero, (ZMod.natCast_eq_one_iff_odd).2 (Nat.not_even_iff_odd.1 ha),
    one_mul] at h
  exact (eq_ev_smul hs _).trans (by rw [← h, zero_smul])

/-- **The homomorphism `η`** on `H*(BG; R)`: reduction modulo two, then evaluation at `s = 1`. -/
def evR (a : ℕ) : Coho R (BG 2) a →+ ZMod 2 :=
  (ev hs a).toAddMonoidHom.comp (π.reduce (BG 2) a)

/-- The homomorphism `η` is the evaluation of the reduction. -/
theorem evR_apply (a : ℕ) (u : Coho R (BG 2) a) : evR π hs a u = ev hs a (π.reduce (BG 2) a u) :=
  rfl

/-- `η(t) = 1`. -/
theorem evR_classT : evR π hs 2 (classT π s) = 1 := by
  rw [evR_apply, reduce_classT, ev_cup, ev_s, one_mul]

/-- `η` is zero in odd degrees. -/
theorem evR_of_odd {a : ℕ} (ha : ¬ Even a) (u : Coho R (BG 2) a) : evR π hs a u = 0 := by
  rw [evR_apply, reduce_eq_zero_of_odd π hs ha, map_zero]

/-- `η` is multiplicative. -/
theorem evR_cup {a b c : ℕ} (h : a + b = c) (u : Coho R (BG 2) a) (v : Coho R (BG 2) b) :
    evR π hs c (cupH h u v) = evR π hs a u * evR π hs b v := by
  rw [evR_apply, reduce_cup]
  exact ev_cup hs h _ _

/-- The reduction of a class `u` with `η(u) = 0` is zero. -/
theorem reduce_eq_zero_of_evR {a : ℕ} {u : Coho R (BG 2) a} (h : evR π hs a u = 0) :
    π.reduce (BG 2) a u = 0 := by
  rw [evR_apply] at h
  exact (eq_ev_smul hs _).trans (by rw [h, zero_smul])

end Base

section Trivial

variable {s : Coh 2 1} (hs : s ≠ 0) {F : Type} [TopologicalSpace F] [MulAction (Cg 2) F]
  (hF : ∀ (g : Cg 2) (x : F), g • x = x)

/-- The action of `H*(BG; R)` on `H*_G(F; R)`. -/
abbrev actionR (F : Type) [TopologicalSpace F] [MulAction (Cg 2) F] {a b c : ℕ} (h : a + b = c)
    (u : Coho R (BG 2) a) : Coho R (Base 2 F) b →ₗ[R] Coho R (Base 2 F) c :=
  cupH h (TopCat.singularCohomologyMap (projB 2 F) a u)

omit π in
/-- The reduction respects the actions of `H*(BG)`. -/
theorem reduce_actionR (π : ResidueTwo R) {a b c : ℕ} (h : a + b = c) (u : Coho R (BG 2) a)
    (x : Coho R (Base 2 F) b) :
    π.reduce (Base 2 F) c (actionR F h u x) =
      action 2 F (π.reduce (BG 2) a u) b c h (π.reduce (Base 2 F) b x) := by
  rw [reduce_cup, reduce_map]

/-- The Bockstein operation on total cohomology. -/
def squareTotal (F : Type) [TopologicalSpace F] : TotalOrdinary 2 F →ₗ[ZMod 2] TotalOrdinary 2 F :=
  DirectSum.toModule (ZMod 2) ℕ _ fun i =>
    (inclOrdinary 2 F (i + 1)).comp ((π.square (TopCat.of F) i).toZModLinearMap 2)

omit [MulAction (Cg 2) F] in
/-- The total Bockstein operation on a homogeneous class. -/
theorem squareTotal_incl (i : ℕ) (y : H 2 (TopCat.of F) i) :
    squareTotal π F (inclOrdinary 2 F i y) =
      inclOrdinary 2 F (i + 1) (π.square (TopCat.of F) i y) := by
  rw [squareTotal, inclOrdinary, DirectSum.toModule_lof]
  rfl

omit [MulAction (Cg 2) F] in
/-- The composition of the total Bockstein operation with itself is zero. -/
theorem squareTotal_squareTotal (z : TotalOrdinary 2 F) :
    squareTotal π F (squareTotal π F z) = 0 := by
  have h : (squareTotal π F).comp (squareTotal π F) = 0 :=
    DirectSum.linearMap_ext _ fun i => LinearMap.ext fun y => by
      change squareTotal π F (squareTotal π F (inclOrdinary 2 F i y)) = 0
      rw [squareTotal_incl, squareTotal_incl, square_square, map_zero]
  exact LinearMap.congr_fun h z

/-- The Bockstein operation and evaluation of the first Künneth factor. -/
theorem contract_square (c : ℕ) (z : H 2 (Base 2 F) c) :
    contract 2 hF (evEven hs) (c + 1) (π.square (Base 2 F) c z) =
      contract 2 hF (evOdd hs) c z + squareTotal π F (contract 2 hF (evEven hs) c z) := by
  have h : (contract 2 hF (evEven hs) (c + 1)).comp ((π.square (Base 2 F) c).toZModLinearMap 2) =
      contract 2 hF (evOdd hs) c + (squareTotal π F).comp (contract 2 hF (evEven hs) c) := by
    refine trivial_ext 2 hF fun a b hab x y => ?_
    have h1 : π.square (Base 2 F) c (action 2 F x b c hab (fromFiber 2 hF b y)) =
        action 2 F (π.square (BG 2) a x) b (c + 1) (by omega) (fromFiber 2 hF b y) +
          action 2 F x (b + 1) (c + 1) (by omega)
            (fromFiber 2 hF (b + 1) (π.square (TopCat.of F) b y)) :=
      (π.square_cup hab _ _).trans (congrArg₂ (· + ·)
        (congrArg (fun w => cupH _ w (fromFiber 2 hF b y)) (π.square_map (projB 2 F) x))
        (congrArg (fun w => cupH _ (TopCat.singularCohomologyMap (projB 2 F) a x) w)
          (π.square_map _ y)))
    change contract 2 hF (evEven hs) (c + 1)
      (π.square (Base 2 F) c (action 2 F x b c hab (fromFiber 2 hF b y))) =
      contract 2 hF (evOdd hs) c (action 2 F x b c hab (fromFiber 2 hF b y)) +
        squareTotal π F (contract 2 hF (evEven hs) c (action 2 F x b c hab (fromFiber 2 hF b y)))
    rw [h1, map_add, contract_action, contract_action, contract_action, contract_action,
      evEven_square, map_smul, squareTotal_incl]
  exact LinearMap.congr_fun h z

/-- Evaluation on all summands is the sum of the evaluations on the even and the odd summands. -/
theorem contract_ev (c : ℕ) (z : H 2 (Base 2 F) c) :
    contract 2 hF (ev hs) c z =
      contract 2 hF (evEven hs) c z + contract 2 hF (evOdd hs) c z := by
  have h : contract 2 hF (ev hs) c =
      contract 2 hF (evEven hs) c + contract 2 hF (evOdd hs) c := by
    refine trivial_ext 2 hF fun a b hab x y => ?_
    rw [LinearMap.add_apply, contract_action, contract_action, contract_action, ← add_smul]
    congr 1
    by_cases ha : Even a
    · rw [evEven, evOdd, ite_eq_left ha, ite_eq_left ha, LinearMap.zero_apply, add_zero]
    · rw [evEven, evOdd, ite_eq_right ha, ite_eq_right ha, LinearMap.zero_apply, zero_add]
  exact LinearMap.congr_fun h z

/-- Evaluation at `s = 1` is injective in each degree. -/
theorem injective_contract_ev (c : ℕ) : Function.Injective (contract 2 hF (ev hs) c) := by
  let back : TotalOrdinary 2 F →ₗ[ZMod 2] H 2 (Base 2 F) c :=
    DirectSum.toModule (ZMod 2) ℕ _ fun b =>
      if h : b ≤ c then (action 2 F (sPow 2 s (c - b)) b c (by omega)).comp (fromFiber 2 hF b)
      else 0
  have hb : back.comp (contract 2 hF (ev hs) c) = LinearMap.id := by
    refine trivial_ext 2 hF fun a b hab x y => ?_
    rw [LinearMap.comp_apply, contract_action, map_smul, inclOrdinary, DirectSum.toModule_lof,
      dite_eq_left (by omega), LinearMap.id_apply, LinearMap.comp_apply]
    have hac : ∀ a' (h' : a' + b = c), action 2 F (sPow 2 s a') b c h' (fromFiber 2 hF b y) =
        action 2 F (sPow 2 s a) b c hab (fromFiber 2 hF b y) := fun a' h' => by
      obtain rfl : a' = a := by omega
      rfl
    rw [hac]
    conv_rhs => rw [eq_ev_smul hs x]
    unfold action
    rw [map_smul, map_smul, LinearMap.smul_apply]
  exact Function.LeftInverse.injective (g := back) fun z => LinearMap.congr_fun hb z

/-- **The even part** `Hᶜ_G(F; R) → H*(F; 𝔽₂)`: reduction modulo two, then evaluation at `s = 1`
of the Künneth summands with even exponent of `s`. -/
def evenPart (c : ℕ) : Coho R (Base 2 F) c →+ TotalOrdinary 2 F :=
  (contract 2 hF (evEven hs) c).toAddMonoidHom.comp (π.reduce (Base 2 F) c)

/-- The even part is the evaluation of the reduction on the even summands. -/
theorem evenPart_apply (c : ℕ) (x : Coho R (Base 2 F) c) :
    evenPart π hs hF c x = contract 2 hF (evEven hs) c (π.reduce (Base 2 F) c x) := rfl

/-- The evaluation on the odd summands is the Bockstein operation of the even part. -/
theorem contract_evOdd_reduce (c : ℕ) (x : Coho R (Base 2 F) c) :
    contract 2 hF (evOdd hs) c (π.reduce (Base 2 F) c x) =
      squareTotal π F (evenPart π hs hF c x) := by
  have h := contract_square π hs hF c (π.reduce (Base 2 F) c x)
  rw [square_reduce, map_zero, eq_comm, add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self] at h
  exact h

/-- Evaluation at `s = 1` is the even part followed by `1 + β`. -/
theorem contract_eta_reduce (c : ℕ) (x : Coho R (Base 2 F) c) :
    contract 2 hF (ev hs) c (π.reduce (Base 2 F) c x) =
      evenPart π hs hF c x + squareTotal π F (evenPart π hs hF c x) := by
  rw [contract_ev, contract_evOdd_reduce, evenPart_apply]

/-- **The kernel of the even part** is annihilated by `t`. -/
theorem classT_action_eq_zero {c : ℕ} {x : Coho R (Base 2 F) c} (h : evenPart π hs hF c x = 0) :
    actionR F (show 2 + c = c + 2 by omega) (classT π s) x = 0 := by
  have h1 := contract_eta_reduce π hs hF c x
  rw [h, map_zero, add_zero] at h1
  obtain ⟨w, rfl⟩ := π.exists_eq_two_nsmul x
    (injective_contract_ev hs hF c (h1.trans (map_zero _).symm))
  have h2 : 2 • TopCat.singularCohomologyMap (projB 2 F) 2 (classT π s) = 0 := by
    have := map_nsmul (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} R)) (k := R)
      (M := 𝟙_ (ModuleCat.{0} R)) (projB 2 F) 2).hom 2 (classT π s)
    rw [two_nsmul_classT, map_zero] at this
    exact this.symm
  rw [map_nsmul, ← LinearMap.smul_apply, ← map_nsmul, h2, map_zero, LinearMap.zero_apply]

/-- **Every class of `F` is an even part.** -/
theorem evenPart_bockstein (b : ℕ) (y : H 2 (TopCat.of F) b) :
    evenPart π hs hF (b + 1 + 1) (π.bockstein (Base 2 F) (b + 1)
      (action 2 F s b (b + 1) (add_comm 1 b) (fromFiber 2 hF b y))) = inclOrdinary 2 F b y := by
  refine (contract_square π hs hF (b + 1) _).trans ?_
  rw [contract_action, contract_action, evEven, evOdd, ite_eq_right (by decide),
    ite_eq_right (by decide), ev_s, one_smul, LinearMap.zero_apply, zero_smul, map_zero, add_zero]

/-- The even part is semilinear along `η`. -/
theorem evenPart_actionR {a b c : ℕ} (h : a + b = c) (u : Coho R (BG 2) a)
    (x : Coho R (Base 2 F) b) :
    evenPart π hs hF c (actionR F h u x) = evR π hs a u • evenPart π hs hF b x := by
  rw [evenPart_apply, reduce_actionR, evenPart_apply]
  by_cases ha : Even a
  · have h1 : (contract 2 hF (evEven hs) c).comp (action 2 F (π.reduce (BG 2) a u) b c h) =
        evR π hs a u • contract 2 hF (evEven hs) b := by
      refine trivial_ext 2 hF fun i j hij v y => ?_
      subst b
      rw [LinearMap.comp_apply, ← LinearMap.comp_apply (action 2 F _ _ _ h),
        ← action_mul 2 F rfl (by omega), contract_action, LinearMap.smul_apply, contract_action,
        ← mul_smul]
      congr 1
      rw [evR_apply, evEven, evEven]
      by_cases hi : Even i
      · rw [ite_eq_left (ha.add hi), ite_eq_left hi, ev_cup]
      · rw [ite_eq_right (by rw [Nat.even_add]; tauto), ite_eq_right hi, LinearMap.zero_apply,
          LinearMap.zero_apply, mul_zero]
    exact LinearMap.congr_fun h1 _
  · rw [evR_of_odd π hs ha, zero_smul, reduce_eq_zero_of_odd π hs ha]
    unfold action
    rw [map_zero, map_zero, LinearMap.zero_apply, map_zero]

/-- The even part of a class of degree `c` has components in the degrees congruent to `c` modulo
two only. -/
theorem evenPart_component {b c : ℕ} (h : ¬ Even (b + c)) (x : Coho R (Base 2 F) c) :
    DirectSum.component (ZMod 2) ℕ (H 2 (TopCat.of F)) b (evenPart π hs hF c x) = 0 := by
  have h1 : (DirectSum.component (ZMod 2) ℕ (H 2 (TopCat.of F)) b).comp
      (contract 2 hF (evEven hs) c) = 0 := by
    refine trivial_ext 2 hF fun i j hij v y => ?_
    rw [LinearMap.comp_apply, contract_action, map_smul, LinearMap.zero_apply, inclOrdinary,
      DirectSum.component.of]
    by_cases hj : j = b
    · subst hj
      rw [evEven, ite_eq_right (fun hi => h (by
        rw [← hij, show j + (i + j) = i + (j + j) by omega]
        exact hi.add ⟨j, rfl⟩)), LinearMap.zero_apply, zero_smul]
    · rw [dite_eq_right hj, smul_zero]
  exact LinearMap.congr_fun h1 _

end Trivial

end TopComb.BorelInvolution
