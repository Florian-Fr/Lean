module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The Jacobian of the map from roots to normalized coefficients

At a zero of the reference map for `ℓ = 1` (arXiv:1509.02959, Section 4), the inverse of the
chart sends the roots of the two polynomials to their coefficients, normalized as on the slice
`p(0) = 0`. This file treats the root-to-coefficient part.

* `prodRoots O ρ = ∏_{p ∈ O} (X − ρ_p)`. The derivative of its `k`-th coefficient in `ρ` is
  `coefDeriv`, the `k`-th coefficient of `dProdRoots O ρ δ = −∑_p δ_p ∏_{q ≠ p} (X − ρ_q)`
  (`hasFDerivAt_coeff_prodRoots`). For distinct roots it is injective on the lower
  coefficients (`injective_coefDerivs`): evaluate at the roots.
* `slc d r`: the coefficients `1, …, d` of the unit vector `(−1)^d (p₀, …, p_d) / |p|` of
  `p = ∏ᵢ (X − rᵢ)`. On the chamber `rootChamber d` of increasing positive roots `p₀` has the
  sign `(−1)^d`, and `nrmTail` has the differentiable left inverse `tailInv`; so the derivative of
  `slc d` is invertible there (`det_fderiv_slc_ne_zero`), and its determinant has a constant
  sign on the convex chamber (`sign_det_fderiv_slc_eq`).
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace TopComb.MassPartition

/-! ### Coefficients of products of linear factors -/

section ProdRoots

variable {ι : Type*} [DecidableEq ι]

/-- `∏_{p ∈ O} (X − ρ_p)`. -/
def prodRoots (O : Finset ι) (ρ : ι → ℝ) : ℝ[X] := ∏ p ∈ O, (X - C (ρ p))

/-- The derivative `−∑_{p ∈ O} δ_p ∏_{q ∈ O, q ≠ p} (X − ρ_q)` of `prodRoots O` at `ρ`. -/
def dProdRoots (O : Finset ι) (ρ δ : ι → ℝ) : ℝ[X] :=
  -∑ p ∈ O, C (δ p) * prodRoots (O.erase p) ρ

/-- The derivative of the `k`-th coefficient of `prodRoots O` at `ρ`. -/
def coefDeriv [Fintype ι] (O : Finset ι) (ρ : ι → ℝ) (k : ℕ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ p ∈ O, (-(prodRoots (O.erase p) ρ).coeff k) • ContinuousLinearMap.proj p

theorem coefDeriv_apply [Fintype ι] (O : Finset ι) (ρ δ : ι → ℝ) (k : ℕ) :
    coefDeriv O ρ k δ = (dProdRoots O ρ δ).coeff k := by
  simp only [coefDeriv, dProdRoots, _root_.sum_apply,
    _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, coeff_neg,
    finsetSum_coeff, coeff_C_mul, ← sum_neg_distrib]
  exact sum_congr rfl fun p _ => by ring

theorem coeff_X_sub_C_mul (t : ℝ) (D : ℝ[X]) (k : ℕ) :
    ((X - C t) * D).coeff k = (if k = 0 then 0 else D.coeff (k - 1)) - t * D.coeff k := by
  rw [sub_mul, coeff_sub, coeff_C_mul]
  rcases k with _ | k
  · simp
  · simp [coeff_X_mul]

theorem prodRoots_insert {O : Finset ι} {a : ι} (ha : a ∉ O) (ρ : ι → ℝ) :
    prodRoots (insert a O) ρ = (X - C (ρ a)) * prodRoots O ρ := by
  rw [prodRoots, prod_insert ha, prodRoots]

theorem dProdRoots_insert {O : Finset ι} {a : ι} (ha : a ∉ O) (ρ δ : ι → ℝ) :
    dProdRoots (insert a O) ρ δ =
      -(C (δ a) * prodRoots O ρ) + (X - C (ρ a)) * dProdRoots O ρ δ := by
  have he : (insert a O).erase a = O := erase_insert ha
  have hp : ∀ p ∈ O, prodRoots ((insert a O).erase p) ρ =
      (X - C (ρ a)) * prodRoots (O.erase p) ρ := fun p hp => by
    have hpa : p ≠ a := fun h => ha (h ▸ hp)
    rw [erase_insert_of_ne hpa.symm, prodRoots_insert (fun h => ha (mem_of_mem_erase h))]
  rw [dProdRoots, sum_insert ha, he, dProdRoots, sum_congr rfl fun p hp' => by rw [hp p hp'],
    neg_add, mul_neg, mul_sum]
  congr 2
  exact sum_congr rfl fun p _ => by ring

/-- **The derivative of a coefficient of `∏ (X − ρ_p)`.** -/
theorem hasFDerivAt_coeff_prodRoots [Fintype ι] (O : Finset ι) (ρ : ι → ℝ) (k : ℕ) :
    HasFDerivAt (fun ρ => (prodRoots O ρ).coeff k) (coefDeriv O ρ k) ρ := by
  induction O using Finset.induction_on generalizing k with
  | empty =>
    simp only [prodRoots, prod_empty, coefDeriv, sum_empty]
    exact hasFDerivAt_const _ _
  | insert a O ha ih =>
    have h1 : HasFDerivAt (fun ρ' : ι → ℝ => if k = 0 then 0 else (prodRoots O ρ').coeff (k - 1))
        (if k = 0 then 0 else coefDeriv O ρ (k - 1)) ρ := by
      split_ifs
      · exact hasFDerivAt_const _ _
      · exact ih (k - 1)
    have h2 := (hasFDerivAt_apply (𝕜 := ℝ) a ρ).mul (ih k)
    convert h1.sub h2 using 1
    · funext ρ'
      rw [prodRoots_insert ha, coeff_X_sub_C_mul, Pi.sub_apply, Pi.mul_apply]
    · refine ContinuousLinearMap.ext fun δ => ?_
      rw [coefDeriv_apply, dProdRoots_insert ha, coeff_add, coeff_neg, coeff_C_mul,
        coeff_X_sub_C_mul]
      simp only [_root_.sub_apply, _root_.add_apply,
        _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        coefDeriv_apply]
      split_ifs
      · simp; ring
      · rw [coefDeriv_apply]; ring

theorem contDiff_coeff_prodRoots [Fintype ι] (O : Finset ι) (k : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun ρ : ι → ℝ => (prodRoots O ρ).coeff k := by
  induction O using Finset.induction_on generalizing k with
  | empty =>
    simp only [prodRoots, prod_empty]
    exact contDiff_const
  | insert a O ha ih =>
    simp only [prodRoots_insert ha, coeff_X_sub_C_mul]
    refine ContDiff.sub ?_ ((contDiff_apply ℝ (fun _ : ι => ℝ) a).mul (ih k))
    split_ifs
    · exact contDiff_const
    · exact ih (k - 1)

omit [DecidableEq ι] in
theorem natDegree_prodRoots (O : Finset ι) (ρ : ι → ℝ) : (prodRoots O ρ).natDegree = O.card := by
  rw [prodRoots, natDegree_prod_of_monic _ _ fun p _ => monic_X_sub_C (ρ p)]
  simp

omit [DecidableEq ι] in
theorem prodRoots_monic (O : Finset ι) (ρ : ι → ℝ) : (prodRoots O ρ).Monic :=
  monic_prod_of_monic _ _ fun p _ => monic_X_sub_C (ρ p)

/-- **Injectivity on the lower coefficients.** For roots distinct on `O`, a direction `δ`
supported... with all coefficients `k < |O|` of `dProdRoots O ρ δ` zero vanishes on `O`. -/
theorem eq_zero_of_coeff_dProdRoots {O : Finset ι} {ρ : ι → ℝ} (hρ : Set.InjOn ρ O)
    {δ : ι → ℝ} (h : ∀ k < O.card, (dProdRoots O ρ δ).coeff k = 0) : ∀ q ∈ O, δ q = 0 := by
  have hD : dProdRoots O ρ δ = 0 := by
    ext k
    rw [coeff_zero]
    rcases lt_or_ge k O.card with hk | hk
    · exact h k hk
    · rw [dProdRoots, coeff_neg, finsetSum_coeff, neg_eq_zero]
      refine sum_eq_zero fun p hp => ?_
      rw [coeff_C_mul]
      refine mul_eq_zero_of_right _ (coeff_eq_zero_of_natDegree_lt ?_)
      rw [natDegree_prodRoots, card_erase_of_mem hp]
      have := card_pos.mpr ⟨p, hp⟩
      omega
  intro q hq
  have he := congrArg (eval (ρ q)) hD
  rw [dProdRoots, eval_neg, eval_finsetSum, sum_eq_single q, eval_mul, eval_C, eval_zero,
    neg_eq_zero, prodRoots, eval_prod] at he
  · refine (mul_eq_zero.mp he).resolve_right ?_
    refine prod_ne_zero_iff.mpr fun p hp => ?_
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun h' => (ne_of_mem_erase hp) (hρ (mem_of_mem_erase hp) hq h'.symm)
  · intro p hp hpq
    rw [eval_mul, prodRoots, eval_prod, prod_eq_zero (i := q) (mem_erase.mpr ⟨hpq.symm, hq⟩)
      (by simp), mul_zero]
  · exact fun h' => absurd hq h'

end ProdRoots

/-! ### Normalized coefficients -/

section Normalize

variable {d : ℕ}

/-- The coefficients `p₀, …, p_{d−1}, 1, 0, 0, …` of the monic polynomial of degree `d` with
lower coefficients `p`. -/
def hatP (p : Fin d → ℝ) (i : ℕ) : ℝ := if h : i < d then p ⟨i, h⟩ else if i = d then 1 else 0

/-- `p₀² + ⋯ + p_{d−1}² + 1`. -/
def hatSq (p : Fin d → ℝ) : ℝ := ∑ i : Fin (d + 1), hatP p i ^ 2

theorem one_le_hatSq (p : Fin d → ℝ) : 1 ≤ hatSq p :=
  calc (1 : ℝ) = hatP p (Fin.last d : ℕ) ^ 2 := by simp [hatP]
    _ ≤ hatSq p := single_le_sum (f := fun i : Fin (d + 1) => hatP p i ^ 2)
      (fun i _ => sq_nonneg _) (mem_univ _)

theorem hatSq_pos (p : Fin d → ℝ) : 0 < hatSq p := lt_of_lt_of_le one_pos (one_le_hatSq p)

/-- The coefficients `1, …, d` of the unit vector `(−1)^d p̂ / |p̂|`. -/
def nrmTail (d : ℕ) (p : Fin d → ℝ) (j : Fin d) : ℝ := (-1) ^ d * hatP p (j + 1) / √(hatSq p)

theorem contDiff_hatP (i : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n fun p : Fin d → ℝ => hatP p i := by
  unfold hatP
  split_ifs
  · exact contDiff_apply ℝ (fun _ : Fin d => ℝ) _
  · exact contDiff_const
  · exact contDiff_const

theorem contDiff_hatSq {n : WithTop ℕ∞} : ContDiff ℝ n (hatSq (d := d)) :=
  ContDiff.sum fun i _ => (contDiff_hatP i).pow 2

theorem contDiff_nrmTail {n : WithTop ℕ∞} : ContDiff ℝ n (nrmTail d) := by
  refine contDiff_pi.2 fun j => ?_
  exact (contDiff_const.mul (contDiff_hatP _)).div (contDiff_hatSq.sqrt fun p => (hatSq_pos p).ne')
    fun p => (Real.sqrt_pos.2 (hatSq_pos p)).ne'

/-- The left inverse of `nrmTail` on `(−1)^d p₀ > 0`: from `v = (−1)^d (p̂₁, …, p̂_d) / |p̂|`,
`p̂₀ / |p̂|` is `(−1)^d √(1 − |v|²)`, and `p̂_d = 1`. -/
def tailInv (hd : 0 < d) (v : Fin d → ℝ) (k : Fin d) : ℝ :=
  (if h : (k : ℕ) = 0 then √(1 - ∑ j, v j ^ 2) else v ⟨k - 1, by omega⟩) / v ⟨d - 1, by omega⟩

theorem hatSq_eq (hd : 0 < d) (p : Fin d → ℝ) :
    hatSq p = p ⟨0, hd⟩ ^ 2 + ∑ j : Fin d, hatP p (j + 1) ^ 2 := by
  rw [hatSq, Fin.sum_univ_succ]
  simp [hatP, hd]

theorem nrmTail_facts (hd : 0 < d) {p : Fin d → ℝ} (hp : 0 < (-1) ^ d * p ⟨0, hd⟩) :
    √(1 - ∑ j, nrmTail d p j ^ 2) = (-1) ^ d * p ⟨0, hd⟩ / √(hatSq p) ∧
      nrmTail d p ⟨d - 1, by omega⟩ = (-1) ^ d / √(hatSq p) := by
  have hN := hatSq_pos p
  have hσ : ((-1 : ℝ) ^ d) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  constructor
  · have hsum : 1 - ∑ j, nrmTail d p j ^ 2 = ((-1) ^ d * p ⟨0, hd⟩ / √(hatSq p)) ^ 2 := by
      have e1 : ∑ j, nrmTail d p j ^ 2 = (∑ j : Fin d, hatP p (j + 1) ^ 2) / hatSq p := by
        rw [Finset.sum_div]
        refine sum_congr rfl fun j _ => ?_
        rw [nrmTail, div_pow, mul_pow, hσ, one_mul, Real.sq_sqrt hN.le]
      rw [e1, div_pow, mul_pow, hσ, one_mul, Real.sq_sqrt hN.le, eq_div_iff hN.ne', sub_mul,
        div_mul_cancel₀ _ hN.ne', one_mul, hatSq_eq hd]
      ring
    rw [hsum, Real.sqrt_sq (div_pos hp (Real.sqrt_pos.2 hN)).le]
  · have e : hatP p (((⟨d - 1, by omega⟩ : Fin d) : ℕ) + 1) = 1 := by
      simp only [hatP]
      split_ifs <;> first | rfl | omega
    rw [nrmTail, e, mul_one]

theorem tailInv_nrmTail (hd : 0 < d) {p : Fin d → ℝ} (hp : 0 < (-1) ^ d * p ⟨0, hd⟩) :
    tailInv hd (nrmTail d p) = p := by
  obtain ⟨h0, hl⟩ := nrmTail_facts hd hp
  have hN := Real.sqrt_pos.2 (hatSq_pos p)
  have hσ : ((-1 : ℝ) ^ d) ≠ 0 := pow_ne_zero _ (by norm_num)
  funext k
  simp only [tailInv, hl]
  split_ifs with hk
  · rw [h0]
    have : k = ⟨0, hd⟩ := Fin.ext hk
    subst this
    field_simp
  · have e : hatP p (((⟨(k : ℕ) - 1, by omega⟩ : Fin d) : ℕ) + 1) = p k := by
      have := k.isLt
      simp only [hatP]
      split_ifs <;> first | exact congrArg p (Fin.ext (by simp only; omega)) | omega
    rw [nrmTail, e]
    field_simp

theorem differentiableAt_tailInv (hd : 0 < d) {v : Fin d → ℝ} (h1 : ∑ j, v j ^ 2 < 1)
    (hl : v ⟨d - 1, by omega⟩ ≠ 0) : DifferentiableAt ℝ (tailInv hd) v := by
  refine differentiableAt_pi.2 fun k => ?_
  simp only [tailInv, div_eq_mul_inv]
  refine DifferentiableAt.mul ?_ ((differentiableAt_apply (𝕜 := ℝ) _ _).inv hl)
  split_ifs
  · refine DifferentiableAt.sqrt ?_ (by linarith)
    have hs : DifferentiableAt ℝ (fun x : Fin d → ℝ => ∑ j, x j ^ 2) v := by
      have := DifferentiableAt.sum (u := univ) (A := fun j (x : Fin d → ℝ) => x j ^ 2) (x := v)
        fun j _ => (differentiableAt_apply (𝕜 := ℝ) _ _).pow 2
      convert this using 1
      funext x
      simp
    exact (differentiableAt_const _).sub hs
  · exact differentiableAt_apply _ _

/-- **The normalization is a local diffeomorphism** where `(−1)^d p₀ > 0`. -/
theorem injective_fderiv_nrmTail (hd : 0 < d) {p : Fin d → ℝ} (hp : 0 < (-1) ^ d * p ⟨0, hd⟩) :
    Function.Injective (fderiv ℝ (nrmTail d) p) := by
  obtain ⟨h0, hl⟩ := nrmTail_facts hd hp
  have hN := Real.sqrt_pos.2 (hatSq_pos p)
  have h1 : ∑ j, nrmTail d p j ^ 2 < 1 := by
    have : 0 < √(1 - ∑ j, nrmTail d p j ^ 2) := by rw [h0]; exact div_pos hp hN
    have := Real.sqrt_pos.1 this
    linarith
  have hl' : nrmTail d p ⟨d - 1, by omega⟩ ≠ 0 := by
    rw [hl]; exact div_ne_zero (pow_ne_zero _ (by norm_num)) hN.ne'
  have hT := (differentiableAt_tailInv hd h1 hl').hasFDerivAt
  have hn := (contDiff_nrmTail (d := d) (n := 1)).differentiable (by norm_num) p
  have hcomp := hT.comp p hn.hasFDerivAt
  have hU : IsOpen {q : Fin d → ℝ | 0 < (-1) ^ d * q ⟨0, hd⟩} :=
    isOpen_lt continuous_const (continuous_const.mul (continuous_apply _))
  have hev : (tailInv hd ∘ nrmTail d) =ᶠ[nhds p] id :=
    Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => tailInv_nrmTail hd hq
  have hid := (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id p)
  intro x y hxy
  have := congrArg (fderiv ℝ (tailInv hd) (nrmTail d p)) hxy
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hid] at this
  exact this

/-- The lower coefficients of `∏ᵢ (X − rᵢ)`. -/
def lowCoef (d : ℕ) (r : Fin d → ℝ) (k : Fin d) : ℝ := (prodRoots univ r).coeff k

/-- The slice coordinates of the roots `r`: the normalized coefficients `1, …, d` of
`∏ᵢ (X − rᵢ)`. -/
def slc (d : ℕ) (r : Fin d → ℝ) : Fin d → ℝ := nrmTail d (lowCoef d r)

theorem hatP_lowCoef (r : Fin d → ℝ) (i : ℕ) :
    hatP (lowCoef d r) i = (prodRoots univ r).coeff i := by
  have hdeg : (prodRoots univ r).natDegree = d := by rw [natDegree_prodRoots, card_univ,
    Fintype.card_fin]
  unfold hatP lowCoef
  split_ifs with h h'
  · rfl
  · have h1 := (prodRoots_monic univ r).coeff_natDegree
    rw [hdeg] at h1
    rw [h', h1]
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem contDiff_lowCoef {n : WithTop ℕ∞} : ContDiff ℝ n (lowCoef d) :=
  contDiff_pi.2 fun k => contDiff_coeff_prodRoots univ k

theorem contDiff_slc {n : WithTop ℕ∞} : ContDiff ℝ n (slc d) :=
  contDiff_nrmTail.comp contDiff_lowCoef

theorem hasFDerivAt_lowCoef (r : Fin d → ℝ) :
    HasFDerivAt (lowCoef d) (ContinuousLinearMap.pi fun k : Fin d => coefDeriv univ r k) r :=
  hasFDerivAt_pi.2 fun k => hasFDerivAt_coeff_prodRoots univ r k

theorem injective_coefDerivs {r : Fin d → ℝ} (hr : Function.Injective r) :
    Function.Injective (ContinuousLinearMap.pi fun k : Fin d => coefDeriv univ r k) := by
  refine (injective_iff_map_eq_zero _).2 fun δ hδ => funext fun q => ?_
  refine eq_zero_of_coeff_dProdRoots hr.injOn (fun k hk => ?_) q (mem_univ q)
  rw [card_univ, Fintype.card_fin] at hk
  have := congrFun hδ ⟨k, hk⟩
  rwa [ContinuousLinearMap.pi_apply, coefDeriv_apply] at this

/-- The chamber of increasing positive roots. -/
def rootChamber (d : ℕ) : Set (Fin d → ℝ) := {r | StrictMono r ∧ ∀ i, 0 < r i}

theorem convex_rootChamber : Convex ℝ (rootChamber d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have h1 := sub_pos.2 (hx.1 hij)
    have h2 := sub_pos.2 (hy.1 hij)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [mul_pos ha' h1, mul_nonneg hb h2.le]
    · subst ha'
      nlinarith
  · have h1 := hx.2 i
    have h2 := hy.2 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [mul_pos ha' h1, mul_nonneg hb h2.le]
    · subst ha'
      nlinarith

theorem lowCoef_zero_mul_pos (hd : 0 < d) {r : Fin d → ℝ} (hr : r ∈ rootChamber d) :
    0 < (-1) ^ d * lowCoef d r ⟨0, hd⟩ := by
  have h : lowCoef d r ⟨0, hd⟩ = ∏ i, (-r i) := by
    simp only [lowCoef, coeff_zero_eq_eval_zero, prodRoots, eval_prod, eval_sub, eval_X, eval_C,
      zero_sub]
  have hc : ((-1 : ℝ) ^ d) = ∏ _i : Fin d, (-1 : ℝ) := by simp
  rw [h, hc, ← prod_mul_distrib]
  exact prod_pos fun i _ => by have := hr.2 i; linarith

theorem fderiv_slc (r : Fin d → ℝ) : fderiv ℝ (slc d) r =
    (fderiv ℝ (nrmTail d) (lowCoef d r)).comp
      (ContinuousLinearMap.pi fun k : Fin d => coefDeriv univ r k) := by
  rw [show slc d = nrmTail d ∘ lowCoef d from rfl,
    fderiv_comp r ((contDiff_nrmTail (n := 1)).differentiable (by norm_num) _)
      (hasFDerivAt_lowCoef r).differentiableAt, (hasFDerivAt_lowCoef r).fderiv]

/-- **The derivative of `slc` is invertible on the chamber.** -/
theorem det_fderiv_slc_ne_zero (hd : 0 < d) {r : Fin d → ℝ} (hr : r ∈ rootChamber d) :
    (fderiv ℝ (slc d) r).det ≠ 0 := by
  intro h
  rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot] at h
  apply h
  rw [LinearMap.ker_eq_bot, ContinuousLinearMap.coe_coe, fderiv_slc, ContinuousLinearMap.coe_comp]
  exact (injective_fderiv_nrmTail hd (lowCoef_zero_mul_pos hd hr)).comp
    (injective_coefDerivs hr.1.injective)

/-- **The sign of the Jacobian of `slc` is constant on the chamber.** -/
theorem sign_det_fderiv_slc_eq (hd : 0 < d) {r r' : Fin d → ℝ} (hr : r ∈ rootChamber d)
    (hr' : r' ∈ rootChamber d) :
    SignType.sign (fderiv ℝ (slc d) r).det = SignType.sign (fderiv ℝ (slc d) r').det := by
  set f : (Fin d → ℝ) → ℝ := fun r => (fderiv ℝ (slc d) r).det
  have hf : Continuous f := ContinuousLinearMap.continuous_det.comp
    ((contDiff_slc (n := 1)).continuous_fderiv (by norm_num))
  have hpc := (convex_rootChamber (d := d)).isPreconnected
  have hne : ∀ z ∈ rootChamber d, f z ≠ 0 := fun z hz => det_fderiv_slc_ne_zero hd hz
  have key : ∀ x y, x ∈ rootChamber d → y ∈ rootChamber d → f x < 0 → 0 < f y → False :=
    fun x y hx hy hfx hfy => by
      obtain ⟨z, hz, hz0⟩ := hpc.intermediate_value hx hy hf.continuousOn
        ⟨hfx.le, hfy.le⟩
      exact hne z hz hz0
  change SignType.sign (f r) = SignType.sign (f r')
  rcases (hne r hr).lt_or_gt with h1 | h1 <;> rcases (hne r' hr').lt_or_gt with h2 | h2
  · rw [sign_neg h1, sign_neg h2]
  · exact (key r r' hr hr' h1 h2).elim
  · exact (key r' r hr' hr h2 h1).elim
  · rw [sign_pos h1, sign_pos h2]

end Normalize

end TopComb.MassPartition
