module

public import Mathlib.Algebra.Polynomial.Laurent
public import TopComb.Cohomology.BorelInvolution.TrivialAction

/-!
# Integral cohomology of the classifying space of the group of order two

Let `G = ℤ/2`, let `R` be the ring of integers or another ring with a reduction to `𝔽₂` as in
`TopComb.ResidueTwo`, and let `t ∈ H²(BG; R)` be the Bockstein class of the nonzero class
`s ∈ H¹(BG; 𝔽₂)`.

* `BorelInvolution.two_nsmul_eq_zero`: `Hⁱ(BG; R)` is annihilated by two for `i > 0`, by a transfer
  argument for `EG → BG`; hence `t` is the only nonzero element of `H²(BG; R)`
  (`BorelInvolution.eq_zero_or_eq_classT`).
* `BorelInvolution.toLaurent : H*(BG; R) → 𝔽₂[t, t⁻¹]` is multiplicative and maps `t` to `t`. Its
  kernel consists of the classes annihilated by `t`, and every Laurent polynomial becomes a value
  after multiplication by a power of `t`. So `𝔽₂[t, t⁻¹]` is the localization of `H*(BG; R)` at the
  powers of `t`.

This is a part of T. tom Dieck, *Transformation Groups*, III (4.45), Exercise 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite TauCeti
open scoped DirectSum LaurentPolynomial

namespace TopComb.BorelInvolution

open Volovikov.Periodicity (Cg BG EG proj gmap liftS proj_liftS exists_smul_of_proj_eq
  smul_simplex_def proj_smul_simplex)
open CyclicCohomologyRing BorelCyclicDegrees ResidueTwo
open scoped Volovikov.Periodicity

section Transfer

variable {R : Type} [CommRing R] {n : ℕ}

/-- The transfer of cochains along the double cover `EG → BG`: the sum of the values on the two
lifts of a simplex. -/
def transferC (c : (Cochains R (EG 2)).X n) : (Cochains R (BG 2)).X n :=
  values.symm fun σ => ∑ g : Cg 2, values c (g • liftS σ)

/-- The transfer computed with any lift. -/
theorem values_transferC (c : (Cochains R (EG 2)).X n) (τ : (TopCat.toSSet.obj (EG 2)) _⦋n⦌) :
    values (transferC c) ((TopCat.toSSet.map (proj 2)).app _ τ) =
      ∑ g : Cg 2, values c (g • τ) := by
  rw [transferC, AddEquiv.apply_symm_apply]
  obtain ⟨h, hh⟩ := exists_smul_of_proj_eq
    (liftS ((TopCat.toSSet.map (proj 2)).app (op ⦋n⦌) τ)) τ (proj_liftS _)
  rw [← hh]
  simp only [← mul_smul]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun _ => rfl

/-- The transfer commutes with the coboundary. -/
theorem transferC_d (c : (Cochains R (EG 2)).X n) :
    transferC ((Cochains R (EG 2)).d n (n + 1) c) =
      (Cochains R (BG 2)).d n (n + 1) (transferC c) := by
  refine ext_values fun σ => ?_
  rw [← proj_liftS σ, values_transferC, values_d]
  simp only [values_d]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (TopCat.toSSet.obj (BG 2)).δ i ((TopCat.toSSet.map (proj 2)).app _ (liftS σ)) =
      (TopCat.toSSet.map (proj 2)).app _ ((TopCat.toSSet.obj (EG 2)).δ i (liftS σ)) :=
    (ConcreteCategory.congr_hom ((TopCat.toSSet.map (proj 2)).naturality
      (SimplexCategory.δ i).op) (liftS σ)).symm
  rw [h1, values_transferC, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  refine congrArg (fun τ => (-1 : ℤ) ^ i.val • values c τ) ?_
  exact (ConcreteCategory.congr_hom ((TopCat.toSSet.map (gmap 2 g)).naturality
    (SimplexCategory.δ i).op) (liftS σ)).symm

/-- The transfer of a pullback is twice the cochain. -/
theorem transferC_pullC (c : (Cochains R (BG 2)).X n) :
    transferC (pullC (proj 2) c) = 2 • c := by
  refine ext_values fun σ => ?_
  rw [← proj_liftS σ, values_transferC, map_nsmul, Pi.smul_apply]
  simp only [values_pullC, proj_smul_simplex]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_multiplicative, ZMod.card]

/-- **The cohomology of `BG` in positive degrees is annihilated by the order of `G = ℤ/2`.** -/
theorem two_nsmul_eq_zero (z : Coho R (BG 2) (n + 1)) : 2 • z = 0 := by
  obtain ⟨c, hc, rfl⟩ := exists_cls z
  have hZ := TauCeti.isZero_singularCohomology_of_contractibleSpace (𝟙_ (ModuleCat.{0} R)) R
    (𝟙_ (ModuleCat.{0} R)) (EG 2) (Nat.succ_ne_zero n)
  have : Subsingleton (Coho R (EG 2) (n + 1)) := ModuleCat.subsingleton_of_isZero hZ
  have h1 : cls (pullC (proj 2) c) (by rw [d_pullC, hc, pullC_zero]) =
    cls (0 : (Cochains R (EG 2)).X (n + 1)) (map_zero _) := Subsingleton.elim _ _
  rw [cls_eq_iff, CochainComplex.prev_nat_succ] at h1
  obtain ⟨y, hy⟩ := h1
  rw [sub_zero] at hy
  rw [two_nsmul, cls_add, ← cls_eq_zero (map_zero _) rfl, cls_eq_iff,
    CochainComplex.prev_nat_succ]
  exact ⟨transferC y, by rw [← transferC_d, hy, transferC_pullC, sub_zero, two_nsmul]⟩

end Transfer

section Laurent

variable {R : Type} [CommRing R] (π : ResidueTwo R) {s : Coh 2 1} (hs : s ≠ 0)

include hs in
/-- **`t` is the only nonzero element of `H²(BG; R)`.** -/
theorem eq_zero_or_eq_classT (z : Coho R (BG 2) 2) : z = 0 ∨ z = classT π s := by
  obtain ⟨c, hc, rfl⟩ := exists_cls z
  have h1 : cls (c + c) (by rw [map_add, hc, add_zero]) =
      cls (0 : (Cochains R (BG 2)).X 2) (map_zero _) := by
    rw [← cls_add hc hc, ← two_nsmul, two_nsmul_eq_zero]
    exact (cls_eq_zero _ rfl).symm
  rw [cls_eq_iff, CochainComplex.prev_nat_succ] at h1
  obtain ⟨y, hy⟩ := h1
  have he : 2 • c = (Cochains R (BG 2)).d 1 2 y := by rw [hy, two_nsmul, sub_zero]
  have h2 := π.bockstein_cls he
  obtain ⟨a, ha⟩ := exists_smul_eq_of_ne_zero 2 hs (cls (π.redC y) (π.d_redC_of_half he))
  have h3 : cls c hc = π.bockstein (BG 2) 1 (a • s) := by
    rw [ha]
    exact h2.symm
  have ha' := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a
  rcases ha' with rfl | rfl
  · exact Or.inl (h3.trans (by rw [zero_smul, map_zero]))
  · exact Or.inr (h3.trans (by rw [one_smul]; rfl))

include hs in
/-- The class `t` is not zero. -/
theorem classT_ne_zero : classT π s ≠ 0 := fun h => by
  have h1 := evR_classT π hs
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- Classes `u` with `η(u) = 0` are annihilated by `t`. -/
theorem classT_cup_eq_zero {i j : ℕ} (h : 2 + i = j) {u : Coho R (BG 2) i}
    (hu : evR π hs i u = 0) : cupH h (classT π s) u = 0 := by
  obtain ⟨w, rfl⟩ := π.exists_eq_two_nsmul u (reduce_eq_zero_of_evR π hs hu)
  rw [map_nsmul, ← LinearMap.smul_apply, ← map_nsmul, two_nsmul_classT, map_zero,
    LinearMap.zero_apply]

/-- Total cohomology `H*(BG; R)`. -/
abbrev TotalBase (R : Type) [CommRing R] : Type := ⨁ i, Coho R (BG 2) i

/-- The summand of degree `i` of `H*(BG; R)`. -/
abbrev inclBase (i : ℕ) : Coho R (BG 2) i →+ TotalBase R :=
  DirectSum.of (fun i => Coho R (BG 2) i) i

/-- **The homomorphism `H*(BG; R) → 𝔽₂[t, t⁻¹]`** which is multiplicative and maps `t` to `t`. -/
def toLaurent : TotalBase R →+ (ZMod 2)[T;T⁻¹] :=
  DirectSum.toAddMonoid fun i =>
    ((LinearMap.toSpanSingleton (ZMod 2) (ZMod 2)[T;T⁻¹]
      (LaurentPolynomial.T ((i / 2 : ℕ) : ℤ))).toAddMonoidHom).comp (evR π hs i)

/-- The image of a homogeneous class `u` of degree `i` is `η(u) t^{i/2}`. -/
theorem toLaurent_incl (i : ℕ) (u : Coho R (BG 2) i) :
    toLaurent π hs (inclBase i u) =
      evR π hs i u • LaurentPolynomial.T ((i / 2 : ℕ) : ℤ) := by
  rw [toLaurent, DirectSum.toAddMonoid_of]
  rfl

/-- The homomorphism is multiplicative. -/
theorem toLaurent_cup {i j k : ℕ} (h : i + j = k) (u : Coho R (BG 2) i) (v : Coho R (BG 2) j) :
    toLaurent π hs (inclBase k (cupH h u v)) =
      toLaurent π hs (inclBase i u) * toLaurent π hs (inclBase j v) := by
  rw [toLaurent_incl, toLaurent_incl, toLaurent_incl, evR_cup, smul_mul_smul_comm,
    ← LaurentPolynomial.T_add]
  by_cases hi : Even i
  · congr 2
    obtain ⟨m, rfl⟩ := hi
    omega
  · rw [evR_of_odd π hs hi, zero_mul, zero_smul, zero_smul]

/-- The homomorphism maps `t` to the variable. -/
theorem toLaurent_classT : toLaurent π hs (inclBase 2 (classT π s)) = LaurentPolynomial.T 1 := by
  rw [toLaurent_incl, evR_classT, one_smul]
  rfl

/-- Multiplication by `t` on `H*(BG; R)`. -/
def mulT (s : Coh 2 1) : TotalBase R →+ TotalBase R :=
  DirectSum.toAddMonoid fun i =>
    (inclBase (2 + i)).comp (cupH rfl (classT π s)).toAddMonoidHom

/-- Multiplication by `t` on a homogeneous class. -/
theorem mulT_incl (i : ℕ) (u : Coho R (BG 2) i) :
    mulT π s (inclBase i u) = inclBase (2 + i) (cupH rfl (classT π s) u) := by
  rw [mulT, DirectSum.toAddMonoid_of]
  rfl

/-- The homomorphism carries multiplication by `t` to multiplication by the variable. -/
theorem toLaurent_mulT (x : TotalBase R) :
    toLaurent π hs (mulT π s x) = LaurentPolynomial.T 1 * toLaurent π hs x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, mul_zero]
  | of i u =>
    refine (congrArg (toLaurent π hs) (mulT_incl π i u)).trans ?_
    exact (toLaurent_cup π hs rfl _ u).trans (by rw [toLaurent_classT])
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, mul_add]

/-- The coefficients of a multiple of a power of the variable. -/
theorem coeff_smul_T (a : ZMod 2) (m k : ℤ) :
    (a • LaurentPolynomial.T m : (ZMod 2)[T;T⁻¹]).coeff k = if m = k then a else 0 := by
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
  unfold LaurentPolynomial.T
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, smul_ite, smul_eq_mul, mul_one,
    smul_zero]

/-- **The kernel** consists of the classes annihilated by `t`. -/
theorem toLaurent_eq_zero_iff (x : TotalBase R) : toLaurent π hs x = 0 ↔ mulT π s x = 0 := by
  classical
  constructor
  · intro h
    have key : ∀ i, evR π hs i (x i) = 0 := fun i => by
      by_cases hi : Even i
      · have h1 : ∀ y : TotalBase R, (toLaurent π hs y : (ZMod 2)[T;T⁻¹]).coeff ((i / 2 : ℕ) : ℤ) =
            evR π hs i (y i) := fun y => by
          induction y using DirectSum.induction_on with
          | zero => rw [map_zero, DirectSum.zero_apply, map_zero]; rfl
          | of j u =>
            refine (congrArg (fun f : (ZMod 2)[T;T⁻¹] => f.coeff _)
              (toLaurent_incl π hs j u)).trans ((coeff_smul_T _ _ _).trans ?_)
            by_cases hj : j = i
            · subst hj
              rw [DirectSum.of_eq_same, ite_eq_left rfl]
            · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj), map_zero]
              by_cases hj' : Even j
              · have : ((j / 2 : ℕ) : ℤ) ≠ ((i / 2 : ℕ) : ℤ) := by
                  obtain ⟨a, rfl⟩ := hi
                  obtain ⟨b, rfl⟩ := hj'
                  omega
                rw [ite_eq_right this]
              · rw [evR_of_odd π hs hj', ite_self]
          | add y z hy hz =>
            rw [map_add, DirectSum.add_apply, map_add, ← hy, ← hz]
            rfl
        rw [← h1, h]
        rfl
      · exact evR_of_odd π hs hi _
    rw [← DirectSum.sum_support_of x, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact (mulT_incl π i (x i)).trans (by rw [classT_cup_eq_zero π hs rfl (key i), map_zero])
  · intro h
    have h1 := toLaurent_mulT π hs x
    rw [h, map_zero] at h1
    have h2 := congrArg (LaurentPolynomial.T (-1) * ·) h1
    simp only [mul_zero, ← mul_assoc, ← LaurentPolynomial.T_add] at h2
    simpa using h2.symm

/-- In every even degree there is a class with `η(u) = 1`. -/
theorem exists_evR_eq (k : ℕ) : ∃ u : Coho R (BG 2) (2 * k), evR π hs (2 * k) u = 1 := by
  induction k with
  | zero =>
    refine ⟨(BG 2).singularCohomologyZeroOne, ?_⟩
    have h := evR_cup π hs (zero_add 2) (BG 2).singularCohomologyZeroOne (classT π s)
    have h1 : cupH (zero_add 2) (BG 2).singularCohomologyZeroOne (classT π s) = classT π s :=
      (BG 2).singularCup_singularCohomologyZeroOne_left _ _
    rw [h1, evR_classT, mul_one] at h
    exact h.symm
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨cupH (show 2 + 2 * k = 2 * (k + 1) by omega) (classT π s) u, by
      rw [evR_cup, hu, evR_classT, one_mul]⟩

/-- **Every Laurent polynomial is a fraction**: after multiplication by a power of `t` it is the
image of a class. -/
theorem exists_toLaurent_eq (f : (ZMod 2)[T;T⁻¹]) :
    ∃ (k : ℕ) (x : TotalBase R), toLaurent π hs x = LaurentPolynomial.T k * f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨k, x, hx⟩ := hf
    obtain ⟨l, y, hy⟩ := hg
    have hpow : ∀ (m : ℕ) (z : TotalBase R),
        toLaurent π hs ((mulT π s)^[m] z) = LaurentPolynomial.T m * toLaurent π hs z := by
      intro m z
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', toLaurent_mulT, ih, ← mul_assoc,
          ← LaurentPolynomial.T_add, add_comm, Nat.cast_succ]
    refine ⟨k + l, (mulT π s)^[l] x + (mulT π s)^[k] y, ?_⟩
    rw [map_add, hpow, hpow, hx, hy, ← mul_assoc, ← mul_assoc, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.T_add, mul_add, Nat.cast_add, add_comm (l : ℤ)]
  | C_mul_T n a =>
    obtain ⟨u, hu⟩ := exists_evR_eq π hs (n + n.natAbs).toNat
    have ha := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a
    rcases ha with rfl | rfl
    · exact ⟨0, 0, by simp⟩
    · refine ⟨n.natAbs, inclBase _ u, ?_⟩
      rw [toLaurent_incl, hu, one_smul, map_one, one_mul, ← LaurentPolynomial.T_add]
      congr 1
      omega

end Laurent

end TopComb.BorelInvolution
