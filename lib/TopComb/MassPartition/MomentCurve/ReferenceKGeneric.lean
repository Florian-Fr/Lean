module

public import TopComb.MassPartition.MomentCurve.ReferenceKLocal

/-!
# Generic intervals for the reference map

The intervals `[a_l, b_l]` are *generic* (`RefGenericK`) if at every zero of the reference map
`refMapK a b` in the slice `sliceK ℓ` the hyperplanes have pairwise distinct values `|x_{r,0}|`.
Scaling given intervals by a suitable factor `κ ≥ 1` makes them generic (`exists_refGenericK`):

* at a zero, the polynomial of `x_r` (`r ≠ 0` or `ℓ = 0`) has its `d` roots in `κ D`, where `D`
  is the finite set of the dyadic points of the intervals (`dyadicAll`); if `A ⊆ D` is the set of
  these roots divided by `κ`, then `|x_{r,0}| ‖binW A κ⁻¹‖ = 1`, where `binW A u` is the
  coefficient vector of `∏_{z ∈ A} (1 − u X/z)` in the binomial basis
  (`exists_abs_coord_zero_mul_norm_binW`);
* `‖binW A u‖²` is the value at `u` of a polynomial `normPoly A`, and distinct sets `A ≠ B` of at
  most `d` positive numbers give distinct polynomials (`normPoly_ne`): the lowest coefficient
  in which `∏ (1 − X/z)` differs for `A` and `B` reappears, multiplied by the nonzero
  coefficient of `X` of the sum of the two products, in `normPoly A − normPoly B`;
* so `κ⁻¹` only has to avoid the finitely many roots of the polynomials `normPoly A − normPoly B`.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open TopComb.Products TopComb.GrayCode TopComb.Hyperoctahedral

namespace TopComb.MassPartition

variable {d j k : ℕ}

/-! ### The binomial coordinates of the monomials -/

theorem binPoly_one : binPoly 1 = X := by simp [binPoly]

theorem binVal_single (i : Fin (d + 1)) (r : ℝ) :
    binVal (EuclideanSpace.single i r) = r • binPoly i := by
  rw [binVal, Finset.sum_eq_single i]
  · simp
  · intro m _ hm
    simp [hm]
  · simp

theorem binVal_add (c c' : EuclideanSpace ℝ (Fin (d + 1))) :
    binVal (c + c') = binVal c + binVal c' := by
  simp only [binVal, PiLp.add_apply, add_smul, Finset.sum_add_distrib]

/-- `binVal` as a linear map. -/
def binValLin : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] ℝ[X] where
  toFun := binVal
  map_add' := binVal_add
  map_smul' := binVal_smul

theorem binVal_sum {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin (d + 1))) :
    binVal (∑ i ∈ s, f i) = ∑ i ∈ s, binVal (f i) :=
  map_sum binValLin f s

/-- The value at `1`: `c₀ + c₁`. -/
theorem eval_binVal_one (hd : 1 ≤ d) (c : EuclideanSpace ℝ (Fin (d + 1))) :
    (binVal c).eval 1 = c 0 + c ⟨1, by omega⟩ := by
  have h := eval_binVal_natCast c 1
  rw [Nat.cast_one] at h
  rw [h, Fintype.sum_eq_add 0 ⟨1, by omega⟩ (by simp [Fin.ext_iff])]
  · simp
  · intro m hm
    have h0 : (m : ℕ) ≠ 0 := fun h => hm.1 (Fin.ext h)
    have h1 : (m : ℕ) ≠ 1 := fun h => hm.2 (Fin.ext h)
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

theorem natDegree_X_pow_fin_le (n : Fin (d + 1)) : (X ^ (n : ℕ) : ℝ[X]).natDegree ≤ d := by
  rw [natDegree_X_pow]
  have := n.isLt
  omega

/-- The binomial coordinates of the monomial `Xⁿ`, `n ≤ d`. -/
def binMono (n : Fin (d + 1)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  (exists_binVal_eq (natDegree_X_pow_fin_le n)).choose

theorem binVal_binMono (n : Fin (d + 1)) : binVal (binMono n) = X ^ (n : ℕ) :=
  (exists_binVal_eq (natDegree_X_pow_fin_le n)).choose_spec

theorem binMono_apply_zero (n : Fin (d + 1)) : binMono n 0 = 0 ^ (n : ℕ) := by
  rw [← eval_binVal_zero, binVal_binMono, eval_pow, eval_X]

theorem binMono_apply_one (hd : 1 ≤ d) (n : Fin (d + 1)) :
    binMono n ⟨1, by omega⟩ = 1 - 0 ^ (n : ℕ) := by
  have h := eval_binVal_one hd (binMono n)
  rw [binVal_binMono, eval_pow, eval_X, one_pow, binMono_apply_zero] at h
  linarith

theorem binMono_zero : binMono (0 : Fin (d + 1)) = EuclideanSpace.single 0 1 :=
  binVal_injective (by rw [binVal_binMono, binVal_single]; simp [binPoly_zero])

theorem binMono_one (hd : 1 ≤ d) :
    binMono (⟨1, by omega⟩ : Fin (d + 1)) = EuclideanSpace.single ⟨1, by omega⟩ 1 :=
  binVal_injective (by rw [binVal_binMono, binVal_single]; simp [binPoly_one])

/-! ### Polynomials with given roots and constant term `1` -/

/-- `∏_{z ∈ A} (1 − X/z)`: the polynomial with the roots `A` and constant term `1`. -/
def invRootPoly (A : Finset ℝ) : ℝ[X] := ∏ z ∈ A, (1 - C z⁻¹ * X)

theorem eval_invRootPoly (A : Finset ℝ) (v : ℝ) :
    (invRootPoly A).eval v = ∏ z ∈ A, (1 - z⁻¹ * v) := by
  simp [invRootPoly, eval_prod]

theorem coeff_zero_invRootPoly (A : Finset ℝ) : (invRootPoly A).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_invRootPoly]
  simp

theorem coeff_one_invRootPoly (A : Finset ℝ) : (invRootPoly A).coeff 1 = -∑ z ∈ A, z⁻¹ := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [invRootPoly, coeff_one]
  | insert z A hz ih =>
    rw [invRootPoly, Finset.prod_insert hz, ← invRootPoly, Finset.sum_insert hz, sub_mul,
      one_mul, coeff_sub, mul_assoc, coeff_C_mul, ih]
    have : (X * invRootPoly A).coeff 1 = (invRootPoly A).coeff 0 := coeff_X_mul (invRootPoly A) 0
    rw [this, coeff_zero_invRootPoly]
    ring

theorem natDegree_invRootPoly_le (A : Finset ℝ) : (invRootPoly A).natDegree ≤ A.card := by
  have hf : ∀ z : ℝ, (1 - C z⁻¹ * X : ℝ[X]).natDegree ≤ 1 := fun z =>
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  exact (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun z _ => hf z).trans (by simp))

theorem eval_invRootPoly_eq_zero_iff {A : Finset ℝ} (hA : ∀ z ∈ A, z ≠ 0) (v : ℝ) :
    (invRootPoly A).eval v = 0 ↔ v ∈ A := by
  rw [eval_invRootPoly, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨z, hz, h⟩
    have : z⁻¹ * v = 1 := by linarith
    rwa [← (inv_mul_eq_one₀ (hA z hz)).mp this]
  · intro hv
    exact ⟨v, hv, by rw [inv_mul_cancel₀ (hA v hv), sub_self]⟩

theorem eq_of_invRootPoly_eq {A B : Finset ℝ} (hA : ∀ z ∈ A, z ≠ 0) (hB : ∀ z ∈ B, z ≠ 0)
    (h : invRootPoly A = invRootPoly B) : A = B := by
  ext v
  rw [← eval_invRootPoly_eq_zero_iff hA, ← eval_invRootPoly_eq_zero_iff hB, h]

/-! ### The norm as a polynomial -/

/-- The binomial coordinates of `∏_{z ∈ A} (1 − u X/z)`. -/
def binW (A : Finset ℝ) (u : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  ∑ n : Fin (d + 1), ((invRootPoly A).coeff n * u ^ (n : ℕ)) • binMono n

theorem eval_binVal_binW {A : Finset ℝ} (hA : A.card ≤ d) (u v : ℝ) :
    (binVal (binW (d := d) A u)).eval v = (invRootPoly A).eval (u * v) := by
  rw [binW, binVal_sum]
  simp only [binVal_smul, binVal_binMono, eval_finsetSum, eval_smul, eval_pow, eval_X,
    smul_eq_mul]
  rw [eval_eq_sum_range' (n := d + 1) (by have := natDegree_invRootPoly_le A; omega),
    ← Fin.sum_univ_eq_sum_range (fun i => (invRootPoly A).coeff i * (u * v) ^ i) (d + 1)]
  exact Finset.sum_congr rfl fun n _ => by ring

theorem binW_apply_zero {A : Finset ℝ} (hA : A.card ≤ d) (u : ℝ) : binW (d := d) A u 0 = 1 := by
  rw [← eval_binVal_zero, eval_binVal_binW hA, mul_zero, ← coeff_zero_eq_eval_zero,
    coeff_zero_invRootPoly]

/-- The coordinate `m` of `binW A u`, as a polynomial in `u`. -/
def binWPoly (A : Finset ℝ) (m : Fin (d + 1)) : ℝ[X] :=
  ∑ n : Fin (d + 1), C ((invRootPoly A).coeff n * binMono n m) * X ^ (n : ℕ)

theorem eval_binWPoly (A : Finset ℝ) (m : Fin (d + 1)) (u : ℝ) :
    (binWPoly A m).eval u = binW A u m := by
  simp only [binWPoly, binW, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun n _ => by ring

theorem coeff_binWPoly (A : Finset ℝ) (m : Fin (d + 1)) {n : ℕ} (hn : n < d + 1) :
    (binWPoly A m).coeff n = (invRootPoly A).coeff n * binMono ⟨n, hn⟩ m := by
  rw [binWPoly, finsetSum_coeff, Finset.sum_eq_single ⟨n, hn⟩]
  · rw [coeff_C_mul_X_pow]
    simp
  · intro b _ hb
    rw [coeff_C_mul_X_pow, ite_eq_right_iff]
    intro h
    exact absurd (Fin.ext h.symm) hb
  · simp

theorem binWPoly_zero (A : Finset ℝ) : binWPoly (d := d) A 0 = 1 := by
  rw [binWPoly, Finset.sum_eq_single 0]
  · simp [binMono_apply_zero, coeff_zero_invRootPoly]
  · intro n _ hn
    rw [binMono_apply_zero, zero_pow (fun h => hn (Fin.ext h)), mul_zero, C_0, zero_mul]
  · simp

/-- `‖binW A u‖²` as a polynomial in `u`. -/
def normPoly (A : Finset ℝ) : ℝ[X] := ∑ m : Fin (d + 1), binWPoly (d := d) A m ^ 2

theorem eval_normPoly (A : Finset ℝ) (u : ℝ) :
    (normPoly (d := d) A).eval u = ‖binW (d := d) A u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, normPoly, eval_finsetSum]
  simp [eval_pow, eval_binWPoly]

theorem coeff_mul_add_of_X_pow_dvd {f g : ℝ[X]} {a b : ℕ} (hf : X ^ a ∣ f) (hg : X ^ b ∣ g) :
    (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
  obtain ⟨f', rfl⟩ := hf
  obtain ⟨g', rfl⟩ := hg
  have e : X ^ a * f' * (X ^ b * g') = X ^ (a + b) * (f' * g') := by ring
  have h1 := coeff_X_pow_mul (f' * g') (a + b) 0
  have h2 := coeff_X_pow_mul f' a 0
  have h3 := coeff_X_pow_mul g' b 0
  simp only [zero_add] at h1 h2 h3
  rw [e, h1, h2, h3, mul_coeff_zero]

theorem coeff_mul_eq_zero_of_X_pow_dvd {f g : ℝ[X]} {a b p : ℕ} (hf : X ^ a ∣ f)
    (hg : X ^ b ∣ g) (hp : p < a + b) : (f * g).coeff p = 0 :=
  X_pow_dvd_iff.mp (by rw [pow_add]; exact mul_dvd_mul hf hg) p hp

/-- **Distinct root sets give distinct norm polynomials.** -/
theorem normPoly_ne (hd : 1 ≤ d) {A B : Finset ℝ} (hA : ∀ z ∈ A, 0 < z) (hB : ∀ z ∈ B, 0 < z)
    (hAc : A.card ≤ d) (hBc : B.card ≤ d) (hAB : A ≠ B) :
    normPoly (d := d) A ≠ normPoly (d := d) B := by
  classical
  set PA := invRootPoly A with hPA
  set PB := invRootPoly B with hPB
  have hP : PA ≠ PB := fun h =>
    hAB (eq_of_invRootPoly_eq (fun z hz => (hA z hz).ne') (fun z hz => (hB z hz).ne') h)
  have hex : ∃ n, PA.coeff n ≠ PB.coeff n := by
    by_contra h
    push Not at h
    apply hP
    ext n
    exact h n
  set q := Nat.find hex with hq
  have hqne : PA.coeff q ≠ PB.coeff q := Nat.find_spec hex
  have hlt : ∀ n < q, PA.coeff n = PB.coeff n := fun n hn => by
    by_contra h
    exact Nat.find_min hex hn h
  have hq0 : 1 ≤ q := by
    by_contra h0
    have e : q = 0 := by omega
    rw [e, coeff_zero_invRootPoly, coeff_zero_invRootPoly] at hqne
    exact hqne rfl
  have hqd : q ≤ d := by
    by_contra hqd
    apply hqne
    rw [coeff_eq_zero_of_natDegree_lt ((natDegree_invRootPoly_le A).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((natDegree_invRootPoly_le B).trans_lt (by omega))]
  have hsum : PA.coeff 1 + PB.coeff 1 ≠ 0 := by
    rw [coeff_one_invRootPoly, coeff_one_invRootPoly]
    have hsA : 0 ≤ ∑ z ∈ A, z⁻¹ := Finset.sum_nonneg fun z hz => (inv_pos.mpr (hA z hz)).le
    have hsB : 0 ≤ ∑ z ∈ B, z⁻¹ := Finset.sum_nonneg fun z hz => (inv_pos.mpr (hB z hz)).le
    have : 0 < ∑ z ∈ A, z⁻¹ ∨ 0 < ∑ z ∈ B, z⁻¹ := by
      by_cases hAe : A.Nonempty
      · exact Or.inl (Finset.sum_pos (fun z hz => inv_pos.mpr (hA z hz)) hAe)
      · have hBe : B.Nonempty := by
          rw [Finset.not_nonempty_iff_eq_empty] at hAe
          rw [Finset.nonempty_iff_ne_empty]
          intro hBe
          exact hAB (hAe.trans hBe.symm)
        exact Or.inr (Finset.sum_pos (fun z hz => inv_pos.mpr (hB z hz)) hBe)
    intro h0
    rcases this with h | h <;> linarith
  have hdiff : ∀ m, X ^ q ∣ binWPoly (d := d) A m - binWPoly B m := fun m =>
    X_pow_dvd_iff.mpr fun n hn => by
      rw [coeff_sub, coeff_binWPoly A m (show n < d + 1 by omega),
        coeff_binWPoly B m (show n < d + 1 by omega), hlt n hn, sub_self]
  set i₁ : Fin (d + 1) := ⟨1, by omega⟩ with hi₁
  intro hN
  have key : (normPoly (d := d) A - normPoly (d := d) B).coeff (q + 1) =
      (PA.coeff q - PB.coeff q) * (PA.coeff 1 + PB.coeff 1) := by
    have e : normPoly (d := d) A - normPoly (d := d) B = ∑ m : Fin (d + 1),
        (binWPoly A m - binWPoly B m) * (binWPoly A m + binWPoly B m) := by
      rw [normPoly, normPoly, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [e, finsetSum_coeff, Finset.sum_eq_single i₁]
    · have h2 : X ^ 1 ∣ binWPoly (d := d) A i₁ + binWPoly B i₁ := X_pow_dvd_iff.mpr fun n hn => by
        have hn0 : n = 0 := by omega
        subst hn0
        rw [coeff_add, coeff_binWPoly A i₁ (show 0 < d + 1 by omega),
          coeff_binWPoly B i₁ (show 0 < d + 1 by omega)]
        have : binMono (⟨0, by omega⟩ : Fin (d + 1)) i₁ = 0 := by
          rw [show (⟨0, by omega⟩ : Fin (d + 1)) = 0 from rfl, binMono_zero]
          simp [hi₁, Fin.ext_iff]
        rw [this]
        ring
      rw [coeff_mul_add_of_X_pow_dvd (hdiff i₁) h2, coeff_sub, coeff_add,
        coeff_binWPoly A i₁ (show q < d + 1 by omega),
        coeff_binWPoly B i₁ (show q < d + 1 by omega),
        coeff_binWPoly A i₁ (show 1 < d + 1 by omega),
        coeff_binWPoly B i₁ (show 1 < d + 1 by omega),
        hi₁, binMono_apply_one hd, binMono_apply_one hd]
      simp only [zero_pow (show q ≠ 0 by omega), zero_pow one_ne_zero, sub_zero, mul_one]
      rfl
    · intro m _ hm
      by_cases hm0 : m = 0
      · subst hm0
        rw [binWPoly_zero, binWPoly_zero, sub_self, zero_mul, coeff_zero]
      · have h2 : X ^ 2 ∣ binWPoly (d := d) A m + binWPoly B m := X_pow_dvd_iff.mpr fun n hn => by
          rw [coeff_add, coeff_binWPoly A m (show n < d + 1 by omega),
            coeff_binWPoly B m (show n < d + 1 by omega)]
          have : binMono (⟨n, by omega⟩ : Fin (d + 1)) m = 0 := by
            rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
            · rw [show (⟨0, by omega⟩ : Fin (d + 1)) = 0 from rfl, binMono_zero]
              simp [hm0]
            · rw [binMono_one hd]
              simp only [PiLp.single_apply, ite_eq_right_iff]
              intro h
              exact absurd (h.trans hi₁.symm) hm
          rw [this]
          ring
        exact coeff_mul_eq_zero_of_X_pow_dvd (hdiff m) h2 (by omega)
    · simp
  rw [hN, sub_self, coeff_zero] at key
  exact mul_ne_zero (sub_ne_zero.mpr hqne) hsum key.symm

/-! ### The values `|x_{r,0}|` at the zeros -/

/-- Two nonzero polynomials of degree at most `d` with the same `d` distinct roots are
proportional. -/
theorem exists_eq_smul_of_eval_eq_zero_iff {P P' : ℝ[X]} (hP : P ≠ 0) (hP' : P' ≠ 0)
    (hPd : P.natDegree ≤ d) (hP'd : P'.natDegree ≤ d) (h : ∀ z, P.eval z = 0 ↔ P'.eval z = 0)
    (hcard : P.roots.toFinset.card = d) : ∃ c : ℝ, P = c • P' := by
  have hR : P.roots.toFinset = P'.roots.toFinset := by
    ext z
    rw [Multiset.mem_toFinset, Multiset.mem_toFinset, mem_roots hP, mem_roots hP', IsRoot.def,
      IsRoot.def, h z]
  have hfac : ∀ R : ℝ[X], R ≠ 0 → R.natDegree ≤ d → R.roots.toFinset.card = d →
      ∃ c : ℝ, c ≠ 0 ∧ R = C c * rootPoly R.roots.toFinset := fun R hR0 hRd hRc => by
    have h1 := Multiset.toFinset_card_le R.roots
    have h2 := card_roots' R
    exact ⟨_, leadingCoeff_ne_zero.mpr hR0, eq_C_mul_rootPoly (by omega) (by omega)⟩
  obtain ⟨c, -, e₁⟩ := hfac P hP hPd hcard
  obtain ⟨c', hc', e₂⟩ := hfac P' hP' hP'd (hR ▸ hcard)
  rw [← hR] at e₂
  refine ⟨c / c', ?_⟩
  rw [e₁, smul_eq_C_mul, e₂, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ hc']

/-- The dyadic points of all the intervals. -/
def dyadicAll (a b : Fin j → ℝ) (k : ℕ) : Finset ℝ :=
  univ.biUnion fun l => dyadicSet (a l) (b l) k

theorem dyadicPt_mul (κ s t : ℝ) (k c : ℕ) :
    dyadicPt (κ * s) (κ * t) k c = κ * dyadicPt s t k c := by
  simp only [dyadicPt]
  ring

theorem pos_of_mem_dyadicAll {a b : Fin j → ℝ} (hI : Intervals a b) (ha : ∀ l, 0 ≤ a l) {z : ℝ}
    (hz : z ∈ dyadicAll a b k) : 0 < z := by
  obtain ⟨l, -, hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨c, h0, hc, rfl⟩ := mem_dyadicSet.mp hz
  exact (ha l).trans_lt (dyadicPt_mem_Ioo (hI.lt l) h0 hc).1

theorem intervals_mul {a b : Fin j → ℝ} (hI : Intervals a b) {κ : ℝ} (hκ : 0 < κ) :
    Intervals (fun l => κ * a l) (fun l => κ * b l) :=
  ⟨fun l => mul_lt_mul_of_pos_left (hI.lt l) hκ,
    fun l l' h => mul_le_mul_of_nonneg_left (hI.ord l l' h) hκ.le⟩

variable {ℓ : Fin d} {a b : Fin j → ℝ}

/-- **The value `|x_{r,0}|` at a zero.** At a zero of the reference map for the intervals scaled
by `κ ≥ 1`, the roots of the polynomial of `x_r` (`r ≠ 0` or `ℓ = 0`) are `κ A` for a set `A` of
`d` dyadic points of the intervals, and `|x_{r,0}| ‖binW A κ⁻¹‖ = 1`. -/
theorem exists_abs_coord_zero_mul_norm_binW (hI : Intervals a b)
    (ha : ∀ l, ((ℓ : ℕ) : ℝ) < a l) (hd : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ) {κ : ℝ}
    (hκ : 1 ≤ κ) {x : Fin (k + 1) → Examples.Sphere d} (hx : x ∈ sliceK ℓ)
    (h0 : refMapK (fun l => κ * a l) (fun l => κ * b l) x = 0) {r : Fin (k + 1)}
    (hr : r ≠ 0 ∨ (ℓ : ℕ) = 0) :
    ∃ A ⊆ dyadicAll a b (k + 1), A.card = d ∧
      (∀ z, z ∈ A ↔ (binPolys x r).eval (κ * z) = 0) ∧
      |(x r : EuclideanSpace ℝ (Fin (d + 1))) 0| * ‖binW (d := d) A κ⁻¹‖ = 1 := by
  classical
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hIκ := intervals_mul hI hκ0
  have haκ : ∀ l, ((ℓ : ℕ) : ℝ) < κ * a l := fun l =>
    (ha l).trans_le (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans (ha l).le) hκ)
  have hG := (grayZeros_of_refMapK_eq_zero hIκ haκ hd hx h0).1
  set P := binPolys x r with hP
  set A := P.roots.toFinset.image (κ⁻¹ * ·) with hA
  have hmem : ∀ z, z ∈ A ↔ P.eval (κ * z) = 0 := by
    intro z
    rw [hA, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mul_inv_cancel_left₀ hκ0.ne']
      exact (mem_roots (hG.ne_zero r)).mp (Multiset.mem_toFinset.mp hw)
    · intro hz
      exact ⟨κ * z, Multiset.mem_toFinset.mpr ((mem_roots (hG.ne_zero r)).mpr hz),
        inv_mul_cancel_left₀ hκ0.ne' z⟩
  have hcard : A.card = d := by
    rw [hA, Finset.card_image_of_injective _ (mul_right_injective₀ (inv_ne_zero hκ0.ne'))]
    exact hG.card_roots r
  have hsub : A ⊆ dyadicAll a b (k + 1) := by
    intro z hz
    rcases hG.root_cases r _ ((hmem z).mp hz) with ⟨l, c, hc0, hc, he⟩ | ⟨hr0, hQ⟩
    · rw [dyadicPt_mul] at he
      have hz' : z = dyadicPt (a l) (b l) (k + 1) c := mul_left_cancel₀ hκ0.ne' he
      exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, mem_dyadicSet.mpr ⟨c, hc0, hc, hz'.symm⟩⟩
    · rcases hr with hr | hr
      · exact absurd hr0 hr
      · obtain ⟨n, hn, -⟩ := mem_natPtSet.mp hQ
        omega
  have hAd : A.card ≤ d := hcard.le
  have hApos : ∀ z ∈ A, 0 < z := fun z hz =>
    pos_of_mem_dyadicAll hI (fun l => (Nat.cast_nonneg _).trans (ha l).le) (hsub hz)
  set W := binW (d := d) A κ⁻¹ with hW
  have hW1 : W 0 = 1 := binW_apply_zero hAd _
  have hWroots : ∀ v, P.eval v = 0 ↔ (binVal W).eval v = 0 := by
    intro v
    rw [hW, eval_binVal_binW hAd, eval_invRootPoly_eq_zero_iff (fun z hz => (hApos z hz).ne'),
      hmem, mul_inv_cancel_left₀ hκ0.ne']
  have hW0 : binVal W ≠ 0 := fun h => by
    rw [← eval_binVal_zero, h, eval_zero] at hW1
    exact zero_ne_one hW1
  obtain ⟨c, hc⟩ := exists_eq_smul_of_eval_eq_zero_iff (hG.ne_zero r) hW0
    (natDegree_binVal_le _) (natDegree_binVal_le _) hWroots (hG.card_roots r)
  have hxr : (x r : EuclideanSpace ℝ (Fin (d + 1))) = c • W :=
    binVal_injective (by rw [binVal_smul]; exact hc)
  have hcoord : (x r : EuclideanSpace ℝ (Fin (d + 1))) 0 = c := by
    rw [hxr, PiLp.smul_apply, hW1, smul_eq_mul, mul_one]
  refine ⟨A, hsub, hcard, hmem, ?_⟩
  rw [hcoord, ← Real.norm_eq_abs, ← norm_smul, ← hxr, norm_eq_of_mem_sphere]

/-- **Generic intervals exist**: scaling ordered intervals right of `ℓ` by a suitable factor
`κ ≥ 1` makes them generic. -/
theorem exists_refGenericK (hI : Intervals a b) (ha : ∀ l, ((ℓ : ℕ) : ℝ) < a l)
    (hd : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ) :
    ∃ κ : ℝ, 1 ≤ κ ∧ RefGenericK k ℓ (fun l => κ * a l) (fun l => κ * b l) := by
  classical
  have hd1 : 1 ≤ d := by have := ℓ.isLt; omega
  have ha0 : ∀ l, 0 ≤ a l := fun l => (Nat.cast_nonneg _).trans (ha l).le
  set D := dyadicAll a b (k + 1) with hD
  have hDpos : ∀ z ∈ D, 0 < z := fun z hz => pos_of_mem_dyadicAll hI ha0 hz
  set pairs := (D.powerset ×ˢ D.powerset).filter
    fun p : Finset ℝ × Finset ℝ => p.1 ≠ p.2 ∧ p.1.card ≤ d ∧ p.2.card ≤ d with hpairs
  set bad : Finset ℝ := pairs.biUnion
    fun p => (normPoly (d := d) p.1 - normPoly (d := d) p.2).roots.toFinset with hbad
  obtain ⟨u, hu, hubad⟩ := (Set.Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finset bad
  have hu1 : 1 ≤ u⁻¹ := (one_le_inv₀ hu.1).mpr hu.2.le
  refine ⟨u⁻¹, hu1, ?_⟩
  intro x hx h0 r s hrs habs
  have hIκ := intervals_mul hI (zero_lt_one.trans_le hu1)
  have haκ : ∀ l, ((ℓ : ℕ) : ℝ) < u⁻¹ * a l := fun l =>
    (ha l).trans_le (le_mul_of_one_le_left (ha0 l) hu1)
  have hG := (grayZeros_of_refMapK_eq_zero hIκ haκ hd hx h0).1
  have hx00 : (ℓ : ℕ) ≠ 0 → (x 0 : EuclideanSpace ℝ (Fin (d + 1))) 0 = 0 := by
    intro hℓ
    have := eval_natPtSet_of_mem_sliceK hx 0
      (mem_natPtSet.mpr ⟨0, Nat.pos_of_ne_zero hℓ, by simp⟩)
    rwa [binPolys, eval_binVal_zero] at this
  by_cases hr : r ≠ 0 ∨ (ℓ : ℕ) = 0
  · by_cases hs : s ≠ 0 ∨ (ℓ : ℕ) = 0
    · obtain ⟨A, hAD, hAc, hAm, hAn⟩ :=
        exists_abs_coord_zero_mul_norm_binW hI ha hd hu1 hx h0 hr
      obtain ⟨B, hBD, hBc, hBm, hBn⟩ :=
        exists_abs_coord_zero_mul_norm_binW hI ha hd hu1 hx h0 hs
      rw [inv_inv] at hAn hBn
      have hAB : A ≠ B := by
        intro e
        obtain ⟨z, hz⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
        have h1 := (hAm z).mp hz
        have h2 := (hBm z).mp (e ▸ hz)
        exact hrs (hG.root_unique r s _ h1 h2)
      have hne : |(x r : EuclideanSpace ℝ (Fin (d + 1))) 0| ≠ 0 := fun h => by
        rw [h, zero_mul] at hAn
        exact zero_ne_one hAn
      have hnorm : ‖binW (d := d) A u‖ = ‖binW (d := d) B u‖ := by
        refine mul_left_cancel₀ hne ?_
        rw [hAn, habs, hBn]
      have hev : (normPoly (d := d) A - normPoly (d := d) B).eval u = 0 := by
        rw [eval_sub, eval_normPoly, eval_normPoly, hnorm, sub_self]
      have hpoly := normPoly_ne hd1 (fun z hz => hDpos z (hAD hz)) (fun z hz => hDpos z (hBD hz))
        hAc.le hBc.le hAB
      apply hubad
      rw [hbad, Finset.mem_biUnion]
      refine ⟨(A, B), ?_, ?_⟩
      · rw [hpairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
          Finset.mem_powerset]
        exact ⟨⟨hAD, hBD⟩, hAB, hAc.le, hBc.le⟩
      · exact Multiset.mem_toFinset.mpr ((mem_roots (sub_ne_zero.mpr hpoly)).mpr hev)
    · push Not at hs
      obtain ⟨rfl, hℓ⟩ := hs
      have := coord_zero_ne_zero_of_refMapK_eq_zero hIκ haκ hd hx h0 hr
      rw [hx00 hℓ, abs_zero, abs_eq_zero] at habs
      exact this habs
  · push Not at hr
    obtain ⟨rfl, hℓ⟩ := hr
    have hs : s ≠ 0 := fun h => hrs h.symm
    have := coord_zero_ne_zero_of_refMapK_eq_zero hIκ haκ hd hx h0 (Or.inl hs)
    rw [hx00 hℓ, abs_zero, eq_comm, abs_eq_zero] at habs
    exact this habs

end TopComb.MassPartition
