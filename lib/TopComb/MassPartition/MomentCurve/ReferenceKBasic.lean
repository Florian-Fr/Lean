module

public import TopComb.MassPartition.MomentCurve.GrayCount
public import TopComb.Index.Hyperoctahedral.Reference
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.Sequence

/-!
# The binomial moment curve and the reference test map for `k` hyperplanes

The binomial moment curve of arXiv:1509.02959, Section 3.4, is
`γ̂(t) = (t, C(t, 2), …, C(t, d))` (`binomialCurve d`), with the binomial polynomials
`binPoly m = C(X, m) = X (X − 1) ⋯ (X − m + 1)/m!`. The paper writes an oriented hyperplane as a
vector `c = (c₀, …, c_d)` with value `⟨c, γ(t)⟩ = ∑ c_m C(t, m)` at the curve point, where
`γ(t) = (1, γ̂(t))`; the library encodes it as `p = (u, a)` with value `⟪u, y⟫ − a`
(`TopComb.MassPartition.hypValue`). `libCoord d` is the change of coordinates
`(c₀, …, c_d) ↦ (c₁, …, c_d, −c₀)`, a linear isometry, and `binSph` is the induced isometry of
`S^d`. In the paper's coordinates the value of `c` along the curve is the polynomial
`binVal c = ∑ c_m C(X, m)` (`hypValue_binSph_point`).

The reference map `refMapK a b` is the test map of the interval masses `[a_l, b_l]` on the
binomial curve, read in the paper's coordinates: `refMapK a b x = testMap μ (binSph ∘ x)`. It is a
strictly shielded `W_k`-map (`isWkMapOn_refMapK`, `isStrictShieldedK_refMapK`).

* `eval_binVal_natCast_of_lt`: the triangularity of the binomial basis: if `c_m = 0` for
  `m < n`, the value at `γ(n)` is `c_n`; `forall_eval_binVal_eq_zero_iff`: `γ(0), …, γ(ℓ − 1)`
  lie on the hyperplane `c` exactly when `c₀ = ⋯ = c_{ℓ−1} = 0`;
* `mem_thetaK_iff` (**Lemma 3.13** of arXiv:1509.02959): `x` lies in the cell
  `θ_{k,ℓ} = {0 <_{ℓ+1} x₀ <_1 x₁ <_1 ⋯ <_1 x_k}` exactly when `γ(0), …, γ(ℓ − 1) ∈ H₀`,
  `γ(ℓ)` lies on the positive side of `H₀`, `γ(0)` lies on the positive side of the other
  hyperplanes, and the values `⟨x_r, γ(0)⟩` increase.
-/

@[expose] public section

noncomputable section

open Finset Polynomial MeasureTheory
open TopComb.Products TopComb.Hyperoctahedral

namespace TopComb.MassPartition

variable {d j k : ℕ}

/-! ### Binomial polynomials and the binomial moment curve -/

/-- The binomial polynomial `C(X, m) = X (X − 1) ⋯ (X − m + 1)/m!`. -/
def binPoly (m : ℕ) : ℝ[X] := C ((m.factorial : ℝ)⁻¹) * descPochhammer ℝ m

theorem binPoly_ne_zero (m : ℕ) : binPoly m ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr (inv_ne_zero (by positivity))) (monic_descPochhammer ℝ m).ne_zero

theorem natDegree_binPoly (m : ℕ) : (binPoly m).natDegree = m := by
  rw [binPoly, natDegree_C_mul (inv_ne_zero (by positivity)), descPochhammer_natDegree]

theorem binPoly_zero : binPoly 0 = 1 := by simp [binPoly]

/-- `C(n, m)` at a natural number `n`. -/
theorem eval_binPoly_natCast (m n : ℕ) : (binPoly m).eval (n : ℝ) = (n.choose m : ℝ) := by
  rw [binPoly, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

/-- The binomial polynomials as a polynomial sequence (degree of the `m`-th is `m`). -/
def binSeq : Polynomial.Sequence ℝ where
  elems' := binPoly
  degree_eq' m := by rw [degree_eq_natDegree (binPoly_ne_zero m), natDegree_binPoly]

/-- **The binomial moment curve** `t ↦ (t, C(t, 2), …, C(t, d))` of arXiv:1509.02959,
Section 3.4. -/
def binomialCurve (d : ℕ) : PolyCurve d where
  poly i := binPoly (i.val + 1)
  natDegree_le i := by rw [natDegree_binPoly]; exact i.isLt
  linearIndependent := by
    have : (Fin.cons 1 (fun i : Fin d => binPoly (i.val + 1)) : Fin (d + 1) → ℝ[X]) =
        fun m : Fin (d + 1) => binSeq (m : ℕ) := by
      funext m
      refine Fin.cases ?_ (fun i => ?_) m
      · simp [binSeq, binPoly_zero]
      · simp [binSeq]
    rw [this]
    exact binSeq.linearIndependent.comp _ Fin.val_injective

/-! ### The paper's coordinates of a hyperplane -/

/-- **The change from the paper's coordinates** `(c₀, …, c_d)` of an oriented affine hyperplane
(value `c₀ + c₁ ξ₁ + ⋯ + c_d ξ_d`, arXiv:1509.02959, Section 3.4) **to the library's encoding**
`(u, a)` (value `⟪u, ξ⟫ − a`): `(c₀, …, c_d) ↦ (c₁, …, c_d, −c₀)`. -/
def libCoord (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun c := WithLp.toLp 2 (Fin.snoc (fun i : Fin d => c i.succ) (-c 0))
  invFun p := WithLp.toLp 2 (Fin.cons (-p (Fin.last d)) (fun i : Fin d => p i.castSucc))
  map_add' c c' := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [add_comm]
  map_smul' r c := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  left_inv c := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  right_inv p := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  norm_map' c := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
      Fin.snoc_castSucc, Fin.snoc_last, norm_neg]
    ring

theorem libCoord_apply_castSucc (c : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    libCoord d c i.castSucc = c i.succ := by
  simp [libCoord]

theorem libCoord_apply_last (c : EuclideanSpace ℝ (Fin (d + 1))) :
    libCoord d c (Fin.last d) = -c 0 := by
  simp [libCoord]

/-- The change of coordinates `libCoord` on the unit sphere `S^d`. -/
def binSph (v : Examples.Sphere d) : Examples.Sphere d :=
  ⟨libCoord d v, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp v.2⟩

/-- The inverse change of coordinates on `S^d`. -/
def binSphInv (v : Examples.Sphere d) : Examples.Sphere d :=
  ⟨(libCoord d).symm v, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp v.2⟩

@[simp] theorem coe_binSph (v : Examples.Sphere d) :
    (binSph v : EuclideanSpace ℝ (Fin (d + 1))) = libCoord d v := rfl

theorem binSph_binSphInv (v : Examples.Sphere d) : binSph (binSphInv v) = v :=
  Subtype.ext (by simp [binSphInv])

theorem binSphInv_binSph (v : Examples.Sphere d) : binSphInv (binSph v) = v :=
  Subtype.ext (by simp [binSphInv])

theorem binSph_injective : Function.Injective (binSph (d := d)) := fun v w h => by
  rw [← binSphInv_binSph v, h, binSphInv_binSph]

theorem continuous_binSph : Continuous (binSph (d := d)) :=
  ((libCoord d).continuous.comp continuous_subtype_val).subtype_mk _

theorem binSph_neg (v : Examples.Sphere d) : binSph (-v) = -binSph v :=
  Subtype.ext (by simp)

theorem binSph_signFlip (b : ZMod 2) (v : Examples.Sphere d) :
    binSph (signFlip b v) = signFlip b (binSph v) := by
  rcases zmod_two_eq_zero_or_one b with rfl | rfl
  · simp
  · simp [binSph_neg]

/-- A `k`-tuple of hyperplanes in the paper's coordinates, read in the library's encoding. -/
def binTuple (x : Fin k → Examples.Sphere d) : Fin k → Examples.Sphere d := fun i => binSph (x i)

theorem binTuple_injective : Function.Injective (binTuple (d := d) (k := k)) := fun _ _ h =>
  funext fun i => binSph_injective (congrFun h i)

theorem continuous_binTuple : Continuous (binTuple (d := d) (k := k)) :=
  continuous_pi fun i => continuous_binSph.comp (continuous_apply i)

theorem binTuple_wkAct (g : Wk k) (x : Fin k → Examples.Sphere d) :
    binTuple (wkAct g x) = wkAct g (binTuple x) := by
  funext i
  simp only [binTuple, wkAct, binSph_signFlip]

/-! ### The value polynomial in the paper's coordinates -/

/-- The polynomial `∑ c_m C(X, m)` of the hyperplane `c` in the paper's coordinates: its value at
`t` is `⟨c, γ(t)⟩`. -/
def binVal (c : EuclideanSpace ℝ (Fin (d + 1))) : ℝ[X] := ∑ m : Fin (d + 1), c m • binPoly m

theorem valPoly_libCoord (c : EuclideanSpace ℝ (Fin (d + 1))) :
    (binomialCurve d).valPoly (libCoord d c) = binVal c := by
  rw [PolyCurve.valPoly_def, binVal, Fin.sum_univ_succ]
  simp only [libCoord_apply_castSucc, libCoord_apply_last, binomialCurve, neg_smul, sub_neg_eq_add,
    Fin.val_zero, binPoly_zero, Fin.val_succ]
  ring

/-- The value of the hyperplane `binSph v` at the curve point `γ̂(t)` is `(binVal v)(t)`. -/
theorem hypValue_binSph_point (v : Examples.Sphere d) (t : ℝ) :
    hypValue (binSph v : EuclideanSpace ℝ (Fin (d + 1))) ((binomialCurve d).point t) =
      (binVal (v : EuclideanSpace ℝ (Fin (d + 1)))).eval t := by
  rw [PolyCurve.hypValue_point, coe_binSph, valPoly_libCoord]

theorem binVal_injective : Function.Injective (binVal (d := d)) := fun c c' h => by
  have h' : (binomialCurve d).valPoly (libCoord d c) =
      (binomialCurve d).valPoly (libCoord d c') := by
    rw [valPoly_libCoord, valPoly_libCoord, h]
  exact (libCoord d).injective ((binomialCurve d).valPoly_injective h')

theorem binVal_smul (r : ℝ) (c : EuclideanSpace ℝ (Fin (d + 1))) :
    binVal (r • c) = r • binVal c := by
  simp only [binVal, PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem binVal_neg (c : EuclideanSpace ℝ (Fin (d + 1))) : binVal (-c) = -binVal c := by
  simpa using binVal_smul (-1) c

theorem natDegree_binVal_le (c : EuclideanSpace ℝ (Fin (d + 1))) : (binVal c).natDegree ≤ d := by
  rw [← valPoly_libCoord]
  exact (binomialCurve d).natDegree_valPoly_le _

theorem binVal_ne_zero (v : Examples.Sphere d) :
    binVal (v : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := by
  rw [← valPoly_libCoord]
  exact (binomialCurve d).valPoly_ne_zero (by simpa using sphere_ne_zero v)

/-- Every polynomial of degree at most `d` is `binVal c` for some `c`. -/
theorem exists_binVal_eq {P : ℝ[X]} (hP : P.natDegree ≤ d) :
    ∃ c : EuclideanSpace ℝ (Fin (d + 1)), binVal c = P := by
  obtain ⟨p, hp⟩ := (binomialCurve d).exists_valPoly_eq hP
  exact ⟨(libCoord d).symm p, by rw [← valPoly_libCoord, LinearIsometryEquiv.apply_symm_apply, hp]⟩

theorem continuous_eval_binVal (t : ℝ) :
    Continuous fun c : EuclideanSpace ℝ (Fin (d + 1)) => (binVal c).eval t := by
  simp only [binVal, eval_finsetSum, eval_smul, smul_eq_mul]
  fun_prop

/-- The value at a natural number `n`: `∑ c_m C(n, m)`. -/
theorem eval_binVal_natCast (c : EuclideanSpace ℝ (Fin (d + 1))) (n : ℕ) :
    (binVal c).eval (n : ℝ) = ∑ m : Fin (d + 1), c m * (n.choose m : ℝ) := by
  simp [binVal, eval_finsetSum, eval_binPoly_natCast]

/-- **Triangularity of the binomial basis**: if `c_m = 0` for `m < n`, then `⟨c, γ(n)⟩ = c_n`. -/
theorem eval_binVal_natCast_of_lt (c : EuclideanSpace ℝ (Fin (d + 1))) {n : ℕ} (hn : n < d + 1)
    (h : ∀ m : Fin (d + 1), (m : ℕ) < n → c m = 0) : (binVal c).eval (n : ℝ) = c ⟨n, hn⟩ := by
  rw [eval_binVal_natCast, Finset.sum_eq_single ⟨n, hn⟩]
  · simp
  · intro m _ hm
    rcases lt_or_gt_of_ne (fun e : (m : ℕ) = n => hm (Fin.ext e)) with hlt | hgt
    · rw [h m hlt, zero_mul]
    · rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
  · simp

theorem eval_binVal_zero (c : EuclideanSpace ℝ (Fin (d + 1))) : (binVal c).eval 0 = c 0 := by
  have := eval_binVal_natCast_of_lt c (n := 0) (by omega) (fun m hm => absurd hm (by omega))
  simpa using this

/-- `γ(0), …, γ(ℓ − 1)` lie on the hyperplane `c` exactly when `c₀ = ⋯ = c_{ℓ−1} = 0`. -/
theorem forall_eval_binVal_eq_zero_iff (c : EuclideanSpace ℝ (Fin (d + 1))) {ℓ : ℕ}
    (hℓ : ℓ ≤ d + 1) :
    (∀ n : ℕ, n < ℓ → (binVal c).eval (n : ℝ) = 0) ↔ ∀ m : Fin (d + 1), (m : ℕ) < ℓ → c m = 0 := by
  constructor
  · intro h
    suffices ∀ n : ℕ, ∀ m : Fin (d + 1), (m : ℕ) = n → (m : ℕ) < ℓ → c m = 0 from
      fun m => this m m rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro m hmn hm
      rw [← h m hm, eval_binVal_natCast_of_lt c m.isLt fun m' hm' =>
        ih m' (hmn ▸ hm') m' rfl (hm'.trans hm)]
  · intro h n hn
    rw [eval_binVal_natCast_of_lt c (by omega) fun m hm => h m (hm.trans hn)]
    exact h _ hn

/-! ### The reference map -/

/-- The interval masses on the binomial curve. -/
def refMass (a b : Fin j → ℝ) (l : Fin j) : Measure (E d) :=
  (binomialCurve d).intervalMass (a l) (b l)

theorem isMass_refMass (a b : Fin j → ℝ) (l : Fin j) : IsMass (refMass (d := d) a b l) :=
  (binomialCurve d).isMass_intervalMass _ _

theorem PolyCurve.measureReal_univ_intervalMass (γ : PolyCurve d) {s t : ℝ} (hst : s < t) :
    (γ.intervalMass s t).real Set.univ = 1 := by
  have : Fact (s < t) := ⟨hst⟩
  simp

theorem measureReal_univ_refMass {a b : Fin j → ℝ} (hab : ∀ l, a l < b l) (l : Fin j) :
    (refMass (d := d) a b l).real Set.univ = 1 :=
  (binomialCurve d).measureReal_univ_intervalMass (hab l)

/-- **The reference map**: the test map of the interval masses `[a_l, b_l]` on the binomial curve,
with the hyperplanes in the paper's coordinates. -/
def refMapK (a b : Fin j → ℝ) (x : Fin k → Examples.Sphere d) : WkTarget j k :=
  testMap (refMass a b) (binTuple x)

/-- The reference map is a `W_k`-map. -/
theorem isWkMapOn_refMapK (a b : Fin j → ℝ) :
    IsWkMapOn Set.univ (refMapK (d := d) (k := k) a b) := by
  have h := isWkMapOn_testMap (k := k) (isMass_refMass (d := d) a b)
  refine ⟨(h.continuousOn.comp_continuous continuous_binTuple fun _ => Set.mem_univ _
    ).continuousOn, fun x _ l => h.sum_eq_zero _ (Set.mem_univ _) l, fun g x _ => ?_⟩
  simp only [refMapK, binTuple_wkAct]
  exact h.equivariant g _ (Set.mem_univ _)

/-- The reference map is strictly shielded. -/
theorem isStrictShieldedK_refMapK {a b : Fin j → ℝ} (hab : ∀ l, a l < b l) :
    IsStrictShieldedK (refMapK (d := d) (k := k) a b) := fun x r s hrs e l =>
  isStrictShieldedK_testMap (isMass_refMass a b) (measureReal_univ_refMass hab) (binTuple x) r s
    hrs (by simp [binTuple, e]) l

/-! ### Lemma 3.13 -/

/-- **Lemma 3.13 of arXiv:1509.02959** (parametrization of the cell `θ`). For the binomial curve
`γ`, with `H_r` the oriented hyperplane `binSph (x r)` and `⟨x_r, γ(t)⟩` its value at `γ̂(t)`, the
configuration `x` lies in `θ_{k,ℓ}` exactly when
* `γ(0), …, γ(ℓ − 1)` lie on `H₀`,
* `γ(ℓ)` lies on the positive side of `H₀`,
* `γ(0)` lies on the positive side of `H₁, …, H_k`, and
* the values `⟨x_r, γ(0)⟩` increase with `r`. -/
theorem mem_thetaK_iff {ℓ : Fin d} (x : Fin (k + 1) → Examples.Sphere d) :
    x ∈ thetaK ℓ ↔
      (∀ n : ℕ, n < ℓ → hypValue (binSph (x 0) : EuclideanSpace ℝ (Fin (d + 1)))
        ((binomialCurve d).point n) = 0) ∧
      0 < hypValue (binSph (x 0) : EuclideanSpace ℝ (Fin (d + 1)))
        ((binomialCurve d).point (ℓ : ℕ)) ∧
      (∀ r : Fin (k + 1), r ≠ 0 → 0 < hypValue (binSph (x r) : EuclideanSpace ℝ (Fin (d + 1)))
        ((binomialCurve d).point 0)) ∧
      ∀ r : Fin k, hypValue (binSph (x r.castSucc) : EuclideanSpace ℝ (Fin (d + 1)))
          ((binomialCurve d).point 0) <
        hypValue (binSph (x r.succ) : EuclideanSpace ℝ (Fin (d + 1)))
          ((binomialCurve d).point 0) := by
  simp only [hypValue_binSph_point, eval_binVal_zero]
  have hslice : x ∈ sliceK ℓ ↔ ∀ n : ℕ, n < ℓ →
      (binVal (x 0 : EuclideanSpace ℝ (Fin (d + 1)))).eval (n : ℝ) = 0 := by
    rw [forall_eval_binVal_eq_zero_iff _ (by have := ℓ.isLt; omega)]
    exact ⟨fun h m hm => h m (Fin.lt_def.mpr hm), fun h m hm => h m (Fin.lt_def.mp hm)⟩
  have hval : x ∈ sliceK ℓ → (binVal (x 0 : EuclideanSpace ℝ (Fin (d + 1)))).eval ((ℓ : ℕ) : ℝ) =
      (x 0 : EuclideanSpace ℝ (Fin (d + 1))) ℓ.castSucc := fun h =>
    eval_binVal_natCast_of_lt _ _ fun m hm => h m (Fin.lt_def.mpr hm)
  constructor
  · rintro ⟨hs, hpos, hmono⟩
    refine ⟨hslice.mp hs, (hval hs).symm ▸ hpos, fun r hr => ?_, hmono⟩
    have hsm : StrictMono fun r : Fin (k + 1) => (x r : EuclideanSpace ℝ (Fin (d + 1))) 0 :=
      Fin.strictMono_iff_lt_succ.mpr hmono
    have h0 : 0 ≤ (x 0 : EuclideanSpace ℝ (Fin (d + 1))) 0 := by
      rcases Nat.eq_zero_or_pos (ℓ : ℕ) with h | h
      · have : ℓ.castSucc = (0 : Fin (d + 1)) := Fin.ext (by simp [h])
        rw [this] at hpos; exact hpos.le
      · exact (hs 0 (Fin.lt_def.mpr (by simpa using h))).ge
    exact h0.trans_lt (hsm (Fin.pos_iff_ne_zero.mpr hr))
  · rintro ⟨hs, hpos, -, hmono⟩
    have hs' := hslice.mpr hs
    exact ⟨hs', (hval hs') ▸ hpos, hmono⟩

end TopComb.MassPartition
