module

public import TopComb.MassPartition.MomentCurve.RootLinear
public import TopComb.MassPartition.MomentCurve.SliceZeros
public import TopComb.Index.Dihedral.Slice

/-!
# The inverse chart of the reference map on the slice

For `ℓ = 1` (arXiv:1509.02959, Section 4) the reference map is read on the graph chart
`slice₁ : Sl (c + e) → (S^{c+e+1})²` of the region `x₀ = 0, x₁ > 0, y₀ > 0`. The reference map
lives on `(S^{(c+1)+e})²`, so the points are reindexed along `c + e + 1 = (c + 1) + e`
(`castPt`); reindexing preserves the `D₄`-structure, the shield and the diagonal.

Near the zero of a set `S` with `2|S| = m + 1`, the first polynomial is `X` times a polynomial
with the `c` roots of `own S`, the second has the `c + 1` roots of `own Sᶜ`. From Walsh
coordinates `y`, the roots `sliceRoots y` (`chartRoots` with the signs `(-1)^c`, `(-1)^{c+1}`)
give the polynomials and so the slice coordinates `sliceInv y`. On the slice points whose
polynomials have the signs of the reference at the test points, `sliceInv` inverts the reference
map in Walsh coordinates (`sliceInv_coordMap`).
-/

@[expose] public section

noncomputable section

open Finset Polynomial Topology
open TopComb.Dihedral TopComb.Products

namespace TopComb.MassPartition

/-! ### Reindexing points -/

section Cast

variable {N N' : ℕ}

/-- Reindexing `ℝ^{N+1}` along `N = N'`. -/
def castVec (h : N = N') :
    EuclideanSpace ℝ (Fin (N + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N' + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by rw [h]))

theorem castVec_apply (h : N = N') (u : EuclideanSpace ℝ (Fin (N + 1))) (k : Fin (N' + 1)) :
    castVec h u k = u ⟨k, by omega⟩ := by
  simp [castVec, Equiv.piCongrLeft'_apply]
  rfl

/-- Reindexing points of `(S^N)²` along `N = N'`. -/
def castPt (h : N = N') (x : Pt N) : Pt N' := fun i =>
  ⟨castVec h (x i), by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp (x i).2⟩

theorem castPt_apply (h : N = N') (x : Pt N) (i : Fin 2) (k : Fin (N' + 1)) :
    (castPt h x i : EuclideanSpace ℝ (Fin (N' + 1))) k =
      (x i : EuclideanSpace ℝ (Fin (N + 1))) ⟨k, by omega⟩ :=
  castVec_apply h _ k

@[simp] theorem castPt_rfl (x : Pt N) : castPt rfl x = x := by
  funext i
  apply Subtype.ext
  ext k
  rw [castPt_apply]

theorem continuous_castPt (h : N = N') : Continuous (castPt h) := by
  refine continuous_pi fun i => Continuous.subtype_mk ?_ _
  exact (castVec h).continuous.comp (continuous_subtype_val.comp (continuous_apply i))

variable {m e : ℕ}

theorem isD4Map_castPt (h : N = N') {F : Pt N' → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt N' → Fin 2 → Fin e → ℝ} (hD : IsD4Map F G) :
    IsD4Map (fun x => F (castPt h x)) (fun x => G (castPt h x)) := by
  subst h
  simpa using hD

theorem isShielded_castPt (h : N = N') {F : Pt N' → Fin m → (Fin 2 → ZMod 2) → ℝ}
    (hF : IsShielded F) : IsShielded fun x => F (castPt h x) := by
  subst h
  simpa using hF

theorem castPt_diag (h : N = N') {x : Pt N} (hx : x 1 = x 0) : castPt h x 1 = castPt h x 0 := by
  simp only [castPt, hx]

end Cast

/-! ### The graph chart -/

section Slice

variable {n : ℕ}

theorem continuous_sqv {k : ℕ} : Continuous (sqv (k := k)) := by
  unfold sqv
  fun_prop

theorem sliceVec_ne_zero (v : Sl n) (i : Fin 2) : sliceVec v i ≠ 0 := by
  have h0 : sliceVec v 0 ≠ 0 := by
    intro h
    have hc : ∀ k, sliceVec v 0 k = 0 := fun k => by rw [h]; rfl
    have h2 : ∀ j : Fin n, v.1 j = 0 := fun j => by
      simpa [sliceVec, col_succ] using hc j.succ.succ
    have hs : sqv v.1 = 0 := by simp [sqv, h2]
    have e : sliceVec v 0 1 = √(1 - sqv v.1) := by
      have := col_succ (0 : ℝ) (Fin.cons (√(1 - sqv v.1)) v.1 : Fin (n + 1) → ℝ) 0
      simpa [sliceVec] using this
    have := hc 1
    rw [e, hs] at this
    norm_num at this
  have h1 : sliceVec v 1 ≠ 0 := by
    intro h
    have hc : ∀ k, sliceVec v 1 k = 0 := fun k => by rw [h]; rfl
    have h2 : ∀ j : Fin (n + 1), v.2 j = 0 := fun j => by
      simpa [sliceVec, col_succ] using hc j.succ
    have hs : sqv v.2 = 0 := by simp [sqv, h2]
    have := hc 0
    simp [sliceVec, col_zero, hs] at this
  fin_cases i
  exacts [h0, h1]

theorem continuous_sliceVec : Continuous (sliceVec (n := n)) := by
  refine continuous_pi fun i => ?_
  have hs : ∀ k (f : Sl n → Fin k → ℝ), Continuous f →
      Continuous fun v => √(1 - sqv (f v)) := fun k f hf =>
    (continuous_const.sub (continuous_sqv.comp hf)).sqrt
  fin_cases i
  · exact continuous_col.comp (Continuous.prodMk continuous_const
      ((hs n Prod.fst continuous_fst).finCons continuous_fst))
  · exact continuous_col.comp ((hs (n + 1) Prod.snd continuous_snd).prodMk continuous_snd)

theorem continuous_slice₁ : Continuous (slice₁ (n := n)) :=
  continuous_iff_continuousAt.2 fun v =>
    (continuous_ptOf_at (sliceVec_ne_zero v 0) (sliceVec_ne_zero v 1)).comp
      continuous_sliceVec.continuousAt

theorem isOpen_sliceDom₁ : IsOpen (sliceDom₁ n) :=
  (isOpen_lt (continuous_sqv.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_sqv.comp continuous_snd) continuous_const)

theorem slice₁_zero_succ_succ {v : Sl n} (h₁ : sqv v.1 ≤ 1) (h₂ : sqv v.2 ≤ 1) (j : Fin n) :
    (slice₁ v 0 : EuclideanSpace ℝ (Fin (n + 2))) j.succ.succ = v.1 j := by
  rw [slice₁_coe h₁ h₂]
  simp [sliceVec, col_succ]

theorem slice₁_one_succ {v : Sl n} (h₁ : sqv v.1 ≤ 1) (h₂ : sqv v.2 ≤ 1) (j : Fin (n + 1)) :
    (slice₁ v 1 : EuclideanSpace ℝ (Fin (n + 2))) j.succ = v.2 j := by
  rw [slice₁_coe h₁ h₂]
  simp [sliceVec, col_succ]

end Slice

/-! ### Slice points of the reference map -/

variable {c e m : ℕ}

theorem slice_dim (c e : ℕ) : c + e + 1 = c + 1 + e := Nat.add_right_comm c e 1

/-- The point of `(S^{(c+1)+e})²` of the graph chart. -/
def slicePt (c e : ℕ) (v : Sl (c + e)) : Pt (c + 1 + e) := castPt (slice_dim c e) (slice₁ v)

theorem continuous_slicePt : Continuous (slicePt c e) :=
  (continuous_castPt _).comp continuous_slice₁

theorem slicePt_coords {v : Sl (c + e)} (h₁ : sqv v.1 ≤ 1) (h₂ : sqv v.2 ≤ 1) :
    (slicePt c e v 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) 0 = 0 ∧
      (slicePt c e v 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) 1 = √(1 - sqv v.1) ∧
      (slicePt c e v 1 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) 0 = √(1 - sqv v.2) ∧
      (∀ j : Fin (c + e), (slicePt c e v 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1)))
        ⟨j + 2, by omega⟩ = v.1 j) ∧
      ∀ j : Fin (c + e + 1), (slicePt c e v 1 : EuclideanSpace ℝ (Fin (c + 1 + e + 1)))
        ⟨j + 1, by omega⟩ = v.2 j := by
  obtain ⟨e0, e1, e2⟩ := slice₁_coords h₁ h₂
  simp only [slicePt, castPt_apply]
  refine ⟨?_, ?_, ?_, fun j => ?_, fun j => ?_⟩
  · convert e0 using 2
    ext; simp
  · convert e1 using 2
    ext; simp
  · convert e2 using 2
    ext; simp
  · rw [← slice₁_zero_succ_succ h₁ h₂ j]
    rfl
  · rw [← slice₁_one_succ h₁ h₂ j]
    rfl

/-! ### Charts of polynomials with the factor `X` -/

theorem Intervals.testPt_pos {a b : Fin m → ℝ} (hI : Intervals a b) (ha : ∀ l, 0 ≤ a l)
    (l : Fin m) (k : ℕ) : 0 < testPt a b l k := by
  have := sub_pos.2 (hI.lt l)
  simp only [testPt]
  have := ha l
  positivity

theorem InChart.of_X_mul {a b : Fin m → ℝ} (hI : Intervals a b) (ha : ∀ l, 0 ≤ a l)
    {S : Finset (Fin m)} {σ : ℝ} {P : ℝ[X]} (h : InChart a b S σ (X * P)) :
    InChart a b S σ P := fun l k => by
  have h1 := h l k
  have ht := hI.testPt_pos ha l k
  rw [eval_mul, eval_X] at h1
  have : σ * (rootsPoly (quarterRoots a b) (own S)).eval (testPt a b l k) *
      (testPt a b l k * P.eval (testPt a b l k)) = testPt a b l k *
        (σ * (rootsPoly (quarterRoots a b) (own S)).eval (testPt a b l k) *
          P.eval (testPt a b l k)) := by ring
  rw [this] at h1
  exact pos_of_mul_pos_right h1 ht.le

theorem InChart.X_mul {a b : Fin m → ℝ} (hI : Intervals a b) (ha : ∀ l, 0 ≤ a l)
    {S : Finset (Fin m)} {σ : ℝ} {P : ℝ[X]} (h : InChart a b S σ P) :
    InChart a b S σ (X * P) := fun l k => by
  have h1 := h l k
  have ht := hI.testPt_pos ha l k
  rw [eval_mul, eval_X]
  have : σ * (rootsPoly (quarterRoots a b) (own S)).eval (testPt a b l k) *
      (testPt a b l k * P.eval (testPt a b l k)) = testPt a b l k *
        (σ * (rootsPoly (quarterRoots a b) (own S)).eval (testPt a b l k) *
          P.eval (testPt a b l k)) := by ring
  rw [this]
  exact mul_pos ht h1

/-- For `2(c + 1) = 3m + 1` and `2|S| = m + 1`, the set `own S` has `c` roots and `own Sᶜ` has
`c + 1`. -/
theorem Intervals.card_own₁ {a b : Fin m → ℝ} (hI : Intervals a b) (hc : 2 * (c + 1) = 3 * m + 1)
    {S : Finset (Fin m)} (hS : 2 * S.card = m + 1) : (own S).card = c ∧ (own Sᶜ).card = c + 1 := by
  have h := hI.card_cutSet S
  have h' := hI.card_cutSet Sᶜ
  rw [cutSet_eq_image, card_image_of_injective _ hI.quarterRoots_injective] at h h'
  rw [compl_compl] at h'
  have := Finset.card_compl_add_card S
  simp only [Fintype.card_fin] at this
  constructor <;> omega

theorem leadingCoeff_X_mul' (P : ℝ[X]) : (X * P).leadingCoeff = P.leadingCoeff := by
  rw [mul_comm, leadingCoeff_mul_X]

/-! ### Roots from Walsh coordinates on the slice -/

/-- On a root family of `(p₁, q)` with `p = X p₁`, `refF` is `|u₀| |u₁|` times the normalized gap
lengths minus `1/4`. -/
theorem refF_refPat₁ {a b : Fin m → ℝ} (hI : Intervals a b) (ha : ∀ l, 0 ≤ a l)
    {S : Finset (Fin m)} {σ₀ σ₁ : ℝ} {x : Pt (c + 1 + e)} {ρ : Fin m → Fin 3 → ℝ}
    (hX : refPoly (c + 1) e (x 0) = X * (refPoly (c + 1) e (x 0)).divX)
    (h : RootFamily a b S (refPoly (c + 1) e (x 0)).divX (refPoly (c + 1) e (x 1)) ρ)
    (h₀ : 0 < (refPoly (c + 1) e (x 0)).divX.leadingCoeff * σ₀)
    (h₁ : 0 < (refPoly (c + 1) e (x 1)).leadingCoeff * σ₁) (l : Fin m) (k : Fin 4) :
    refF (c + 1) e a b x l (refPat a b S σ₀ σ₁ l k) =
      uNorm (c + 1) e (x 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) *
        uNorm (c + 1) e (x 1 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) *
          (lenOf a b l (ρ l) k / (b l - a l) - 1 / 4) := by
  rw [refF, hX, refRegion_X_mul ha, h.measureReal_refRegion hI h₀ h₁ l k]
  rfl

/-- From the Walsh coordinates of a slice point near the zero of `S`, `chartRoots` recovers its
roots. -/
theorem chartRoots_coordMap₁ {a b : Fin m → ℝ} (hI : Intervals a b) (ha : ∀ l, 0 ≤ a l)
    {S : Finset (Fin m)} {σ₀ σ₁ : ℝ} {x : Pt (c + 1 + e)} {ρ : Fin m → Fin 3 → ℝ}
    (hX : refPoly (c + 1) e (x 0) = X * (refPoly (c + 1) e (x 0)).divX)
    (h : RootFamily a b S (refPoly (c + 1) e (x 0)).divX (refPoly (c + 1) e (x 1)) ρ)
    (h₀ : 0 < (refPoly (c + 1) e (x 0)).divX.leadingCoeff * σ₀)
    (h₁ : 0 < (refPoly (c + 1) e (x 1)).leadingCoeff * σ₁) :
    chartRoots a b S σ₀ σ₁ (coordMap (refF (c + 1) e a b) (refG (c + 1) e) x).1
      (sNorm (coordMap (refF (c + 1) e a b) (refG (c + 1) e) x).2) = ρ := by
  have hP : refPoly (c + 1) e (x 0) ≠ 0 := fun h0 => h.lc_P (by
    rw [hX, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact absurd h0 X_ne_zero
    · rw [h0, leadingCoeff_zero])
  have hQ : refPoly (c + 1) e (x 1) ≠ 0 := fun h0 => h.lc_Q (by rw [h0, leadingCoeff_zero])
  have hs : 0 < uNorm (c + 1) e (x 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) *
      uNorm (c + 1) e (x 1 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) :=
    mul_pos (uNorm_pos_of_refPoly_ne_zero hP) (uNorm_pos_of_refPoly_ne_zero hQ)
  funext l
  simp only [coordMap, chartRoots, sNorm_refG]
  set s := uNorm (c + 1) e (x 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) *
    uNorm (c + 1) e (x 1 : EuclideanSpace ℝ (Fin (c + 1 + e + 1)))
  have hy : (fun j => walsh (refF (c + 1) e a b x l) (walshSet j) / s) =
      fun j => walsh (s⁻¹ • refF (c + 1) e a b x l) (walshSet j) := by
    funext j; rw [walsh_smul]; field_simp
  have hsum : ∑ β, (s⁻¹ • refF (c + 1) e a b x l) β = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, sum_refF a b hI.lt x l, mul_zero]
  rw [hy, invW_walsh hsum]
  conv_rhs => rw [← rootsOfLen_lenOf a b l (ρ l)]
  congr 1
  funext k
  rw [Pi.smul_apply, refF_refPat₁ hI ha hX h h₀ h₁ l k, smul_eq_mul]
  have hL := sub_pos.mpr (hI.lt l)
  field_simp
  ring

/-! ### The inverse chart -/

/-- The roots with Walsh coordinates `y` near the zero of `S`, with the signs `(-1)^c` and
`(-1)^{c+1}` of the leading coefficients on the slice. -/
def sliceRoots (c : ℕ) (a b : Fin m → ℝ) (S : Finset (Fin m)) (y : Crd m e) :
    Fin m → Fin 3 → ℝ :=
  chartRoots a b S ((-1) ^ c) ((-1) ^ (c + 1)) y.1 (sNorm y.2)

/-- **The inverse chart on the slice**: the slice coordinates of the points with polynomials
`X ∏_{own S} (X − ρ)` and `∏_{own Sᶜ} (X − ρ)` for `ρ = sliceRoots y`, and parts `y.2`. -/
def sliceInv (c : ℕ) (a b : Fin m → ℝ) (S : Finset (Fin m)) (y : Crd m e) : Sl (c + e) :=
  (fun j => liftPt (c + 1) e ((-1) ^ c) (X * rootsPoly (sliceRoots c a b S y) (own S)) (y.2 0)
      ⟨j + 2, by omega⟩,
    fun j => liftPt (c + 1) e ((-1) ^ (c + 1)) (rootsPoly (sliceRoots c a b S y) (own Sᶜ))
      (y.2 1) ⟨j + 1, by omega⟩)

theorem neg_one_pow_eq_one_or (k : ℕ) : (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 :=
  _root_.neg_one_pow_eq_or ℝ k

/-- **Left inverse on the slice.** -/
theorem sliceInv_coordMap {a b : Fin m → ℝ} (hI : Intervals a b) (hm : 0 < m) (ha : ∀ l, 0 ≤ a l)
    (hc : 2 * (c + 1) = 3 * m + 1) {S : Finset (Fin m)} (hS : 2 * S.card = m + 1)
    {v : Sl (c + e)} (hv : v ∈ sliceDom₁ (c + e))
    (hsrc : slicePt c e v ∈ chartSrc (c + 1) e a b S ((-1) ^ c) ((-1) ^ (c + 1))) :
    sliceInv c a b S (coordMap (refF (c + 1) e a b) (refG (c + 1) e) (slicePt c e v)) = v := by
  set x := slicePt c e v
  obtain ⟨c0, -, -, cv0, cv1⟩ := slicePt_coords (c := c) (e := e) hv.1.le hv.2.le
  have hX : refPoly (c + 1) e (x 0) = X * (refPoly (c + 1) e (x 0)).divX :=
    eq_X_mul_divX (by rw [coeff_zero_refPoly]; exact c0)
  obtain ⟨hcS, hcS'⟩ := hI.card_own₁ hc hS
  have hP₁ := InChart.of_X_mul hI ha (hX ▸ hsrc.1)
  obtain ⟨ρ, hF, h₀, h₁⟩ := hI.rootFamily_of_inChart_card hm hP₁ hsrc.2
    (by rw [hcS]; exact natDegree_divX_le (natDegree_refPoly_le _))
    (by rw [hcS']; exact natDegree_refPoly_le _)
  have hρ : sliceRoots c a b S (coordMap (refF (c + 1) e a b) (refG (c + 1) e) x) = ρ :=
    chartRoots_coordMap₁ hI ha hX hF h₀ h₁
  have h0 : liftPt (c + 1) e ((-1) ^ c) (X * rootsPoly ρ (own S))
      (vPart (c + 1) e (x 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1)))) = x 0 := by
    refine liftPt_eq_self (neg_one_pow_eq_one_or c) (by simp) (mul_ne_zero X_ne_zero
      (rootsPoly_monic ρ (own S)).ne_zero) ?_ (by rw [hX, leadingCoeff_X_mul']; exact h₀)
    rw [hX, leadingCoeff_X_mul']
    conv_lhs => rw [hF.eq_P]
    ring
  have h1 : liftPt (c + 1) e ((-1) ^ (c + 1)) (rootsPoly ρ (own Sᶜ))
      (vPart (c + 1) e (x 1 : EuclideanSpace ℝ (Fin (c + 1 + e + 1)))) = x 1 :=
    liftPt_eq_self (neg_one_pow_eq_one_or (c + 1)) (by simp) (rootsPoly_monic ρ (own Sᶜ)).ne_zero
      hF.eq_Q h₁
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · simp only [sliceInv, hρ]
    rw [← cv0 j]
    exact congrFun (congrArg (⇑) h0) _
  · simp only [sliceInv, hρ]
    rw [← cv1 j]
    exact congrFun (congrArg (⇑) h1) _

/-! ### Points of the slice from their coordinates -/

section Free

variable {n : ℕ}

theorem norm_sq_split (u : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + ∑ j : Fin n, u j.succ.succ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.succ_zero_eq_one]
  ring

/-- The free coordinates `(x₂, …, x_{n+1}; y₁, …, y_{n+1})` of a point of `(S^{n+1})²`. -/
def freeCoords (q : Pt (n + 1)) : Sl n :=
  (fun j => (q 0 : EuclideanSpace ℝ (Fin (n + 2))) j.succ.succ,
    fun j => (q 1 : EuclideanSpace ℝ (Fin (n + 2))) j.succ)

theorem sqv_freeCoords (q : Pt (n + 1)) (h0 : (q 0 : EuclideanSpace ℝ (Fin (n + 2))) 0 = 0) :
    sqv (freeCoords q).1 = 1 - (q 0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ^ 2 ∧
      sqv (freeCoords q).2 = 1 - (q 1 : EuclideanSpace ℝ (Fin (n + 2))) 0 ^ 2 := by
  have n0 : ‖(q 0 : EuclideanSpace ℝ (Fin (n + 2)))‖ ^ 2 = 1 := by simp
  have n1 : ‖(q 1 : EuclideanSpace ℝ (Fin (n + 2)))‖ ^ 2 = 1 := by simp
  rw [norm_sq_split, h0] at n0
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] at n1
  simp only [sqv, freeCoords]
  constructor <;> linarith

/-- A point of the closed region `x₀ = 0`, `x₁ ≥ 0`, `y₀ ≥ 0` is the graph chart of its free
coordinates. -/
theorem slice₁_freeCoords (q : Pt (n + 1)) (h0 : (q 0 : EuclideanSpace ℝ (Fin (n + 2))) 0 = 0)
    (h1 : 0 ≤ (q 0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
    (h2 : 0 ≤ (q 1 : EuclideanSpace ℝ (Fin (n + 2))) 0) : slice₁ (freeCoords q) = q := by
  obtain ⟨s1, s2⟩ := sqv_freeCoords q h0
  have l1 : sqv (freeCoords q).1 ≤ 1 := by rw [s1]; nlinarith
  have l2 : sqv (freeCoords q).2 ≤ 1 := by rw [s2]; nlinarith
  funext i
  apply Subtype.ext
  rw [slice₁_coe l1 l2]
  fin_cases i
  · ext k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
    · simp [sliceVec, col_zero, h0]
    · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · simp only [Fin.zero_eta, sliceVec, Matrix.cons_val_zero, s1,
          sub_sub_cancel, Fin.succ_zero_eq_one]
        exact Real.sqrt_sq h1
      · simp [sliceVec, col_succ, freeCoords]
  · ext k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
    · simp [sliceVec, col_zero, s2, Real.sqrt_sq h2]
    · simp [sliceVec, col_succ, freeCoords]

end Free

theorem castPt_castPt {N N' : ℕ} (h : N = N') (h' : N' = N) (x : Pt N') :
    castPt h (castPt h' x) = x := by
  subst h
  simp

/-- The slice coordinates of a point of `(S^{(c+1)+e})²`. -/
def sliceCoords (p : Pt (c + 1 + e)) : Sl (c + e) := freeCoords (castPt (slice_dim c e).symm p)

theorem sliceCoords_apply (p : Pt (c + 1 + e)) :
    (∀ j : Fin (c + e), (sliceCoords p).1 j =
      (p 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) ⟨j + 2, by omega⟩) ∧
    ∀ j : Fin (c + e + 1), (sliceCoords p).2 j =
      (p 1 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) ⟨j + 1, by omega⟩ :=
  ⟨fun _ => castPt_apply (slice_dim c e).symm p 0 _,
    fun _ => castPt_apply (slice_dim c e).symm p 1 _⟩

theorem sliceCoords_facts (p : Pt (c + 1 + e))
    (h0 : (p 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) 0 = 0)
    (h1 : 0 ≤ (p 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) 1)
    (h2 : 0 ≤ (p 1 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) 0) :
    slicePt c e (sliceCoords p) = p ∧
      sqv (sliceCoords p).1 = 1 - (p 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) 1 ^ 2 ∧
      sqv (sliceCoords p).2 = 1 - (p 1 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) 0 ^ 2 := by
  set q := castPt (slice_dim c e).symm p
  have e0 : (q 0 : EuclideanSpace ℝ (Fin (c + e + 2))) 0 =
      (p 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) 0 := castPt_apply _ _ _ _
  have e1 : (q 0 : EuclideanSpace ℝ (Fin (c + e + 2))) 1 =
      (p 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) 1 := by
    rw [castPt_apply]
    exact congrArg (fun k => (p 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) k) (Fin.ext (by
      simp only [Fin.val_one, Fin.val_one']; exact (Nat.one_mod_eq_one.mpr (by omega)).symm))
  have e2 : (q 1 : EuclideanSpace ℝ (Fin (c + e + 2))) 0 =
      (p 1 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) 0 := castPt_apply _ _ _ _
  obtain ⟨s1, s2⟩ := sqv_freeCoords q (by rw [e0, h0])
  refine ⟨?_, by rw [sliceCoords, s1, e1], by rw [sliceCoords, s2, e2]⟩
  rw [slicePt, sliceCoords, slice₁_freeCoords q (by rw [e0, h0]) (by rw [e1]; exact h1)
    (by rw [e2]; exact h2), castPt_castPt]

/-! ### The zeros on the slice -/

theorem neg_one_pow_mul_eval_zero_pos {ρ : Fin m → Fin 3 → ℝ} {O : Finset (Fin m × Fin 3)}
    (h : ∀ p ∈ O, 0 < ρ p.1 p.2) : 0 < (-1) ^ O.card * (rootsPoly ρ O).eval 0 := by
  rw [eval_rootsPoly]
  have : ∏ p ∈ O, (0 - ρ p.1 p.2) = ∏ p ∈ O, ((-1) * ρ p.1 p.2) :=
    prod_congr rfl fun _ _ => by ring
  rw [this, prod_mul_distrib, prod_const, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num
  exact prod_pos h

theorem Intervals.quarterRoots_pos {a b : Fin m → ℝ} (hI : Intervals a b) (ha : ∀ l, 0 ≤ a l)
    (l : Fin m) (j : Fin 3) : 0 < quarterRoots a b l j :=
  (ha l).trans_lt (hI.quarter_mem l (k := j + 1) (by omega) (by omega)).1

theorem mul_pos_of_signs {A B s : ℝ} (h1 : 0 < A * B) (h2 : 0 < s * B) : 0 < A * s := by
  have := mul_pos h1 h2
  have e : A * B * (s * B) = B ^ 2 * (A * s) := by ring
  rw [e] at this
  exact pos_of_mul_pos_right this (sq_nonneg B)

/-- **A zero in the graph chart lies in the chart of its set `S`**, with the signs `(-1)^c` and
`(-1)^{c+1}` of the leading coefficients. -/
theorem slicePt_mem_chartSrc {a b : Fin m → ℝ} (hI : Intervals a b) (ha : ∀ l, 0 ≤ a l)
    (hc : 2 * (c + 1) = 3 * m + 1) {v : Sl (c + e)} (hv : v ∈ sliceDom₁ (c + e))
    (hx : slicePt c e v ∈ zeroSet (refF (c + 1) e a b) (refG (c + 1) e)) :
    2 * (midSet a b (refPoly (c + 1) e (slicePt c e v 0)).divX).card = m + 1 ∧
      slicePt c e v ∈ chartSrc (c + 1) e a b
        (midSet a b (refPoly (c + 1) e (slicePt c e v 0)).divX) ((-1) ^ c) ((-1) ^ (c + 1)) := by
  set x := slicePt c e v
  obtain ⟨c0, c1, c2, -, -⟩ := slicePt_coords (c := c) (e := e) hv.1.le hv.2.le
  obtain ⟨hcard, hPX, -, -, hPe, hQe⟩ := zero_normalForm₁ hI ha hc hx c0
  set P₁ := (refPoly (c + 1) e (x 0)).divX
  set Q := refPoly (c + 1) e (x 1)
  set S := midSet a b P₁
  refine ⟨hcard, ?_⟩
  obtain ⟨hcS, hcS'⟩ := hI.card_own₁ hc hcard
  rw [hI.rootPoly_cutSet] at hPe hQe
  have hP : refPoly (c + 1) e (x 0) ≠ 0 := refPoly_ne_zero (by rw [zeroSet_uNorm hx]; norm_num)
  have hQ : Q ≠ 0 := refPoly_ne_zero (by rw [zeroSet_uNorm hx]; norm_num)
  have hP₁ : P₁ ≠ 0 := fun h => hP (by rw [hPX, h, mul_zero])
  have hF : RootFamily a b S P₁ Q (quarterRoots a b) :=
    ⟨hI.quarterRoots_mem, leadingCoeff_ne_zero.mpr hP₁, leadingCoeff_ne_zero.mpr hQ, hPe, hQe⟩
  have hpos : ∀ O : Finset (Fin m × Fin 3),
      0 < (-1) ^ O.card * (rootsPoly (quarterRoots a b) O).eval 0 := fun O =>
    neg_one_pow_mul_eval_zero_pos fun p _ => hI.quarterRoots_pos ha p.1 p.2
  have hs1 : 0 < √(1 - sqv v.1) := Real.sqrt_pos.2 (by linarith [hv.1])
  have hs2 : 0 < √(1 - sqv v.2) := Real.sqrt_pos.2 (by linarith [hv.2])
  have hP0 : 0 < P₁.leadingCoeff * (rootsPoly (quarterRoots a b) (own S)).eval 0 := by
    have := eval_zero_divX_refPoly (c := c) (e := e) (x 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1)))
    rw [c1] at this
    rw [← eval_C (a := P₁.leadingCoeff) (x := 0), ← eval_mul, ← hPe]
    rw [this]; exact hs1
  have hQ0 : 0 < Q.leadingCoeff * (rootsPoly (quarterRoots a b) (own Sᶜ)).eval 0 := by
    rw [← eval_C (a := Q.leadingCoeff) (x := 0), ← eval_mul, ← hQe, ← coeff_zero_eq_eval_zero,
      coeff_zero_refPoly, c2]
    exact hs2
  have h₀ : 0 < P₁.leadingCoeff * (-1) ^ c := mul_pos_of_signs hP0 (hcS ▸ hpos (own S))
  have h₁ : 0 < Q.leadingCoeff * (-1) ^ (c + 1) := mul_pos_of_signs hQ0 (hcS' ▸ hpos (own Sᶜ))
  refine ⟨?_, hF.inChart_Q hI h₁⟩
  rw [show refPoly (c + 1) e (x 0) = X * P₁ from hPX]
  exact (hF.inChart_P hI h₀).X_mul hI ha

theorem divX_C_mul_X_mul (r : ℝ) (R : ℝ[X]) : (C r * (X * R)).divX = C r * R := by
  ext k
  simp [coeff_divX, coeff_C_mul, coeff_X_mul]

/-- The zero of the reference map in the graph chart given by the set `S`. -/
def sliceZero (c e : ℕ) (a b : Fin m → ℝ) (S : Finset (Fin m)) : Pt (c + 1 + e) :=
  ![toSphere (liftPt (c + 1) e ((-1) ^ c) (X * rootsPoly (quarterRoots a b) (own S)) 0),
    toSphere (liftPt (c + 1) e ((-1) ^ (c + 1)) (rootsPoly (quarterRoots a b) (own Sᶜ)) 0)]

theorem sliceRoots_zero (a b : Fin m → ℝ) (S : Finset (Fin m)) :
    sliceRoots c a b S (0 : Crd m e) = quarterRoots a b := by
  rw [sliceRoots, chartRoots_eq]
  simp

/-- **The zero of `S`.** For `2|S| = m + 1`, `sliceZero S` is a zero of the reference map in the
region `x₀ = 0, x₁ > 0, y₀ > 0`, with set `S`, and its slice coordinates are `sliceInv S 0`. -/
theorem sliceZero_spec {a b : Fin m → ℝ} (hI : Intervals a b) (ha : ∀ l, 0 ≤ a l)
    (hc : 2 * (c + 1) = 3 * m + 1) {S : Finset (Fin m)} (hS : 2 * S.card = m + 1) :
    sliceZero c e a b S ∈ zeroSet (refF (c + 1) e a b) (refG (c + 1) e) ∧
      (sliceZero c e a b S 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) 0 = 0 ∧
      0 < (sliceZero c e a b S 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) 1 ∧
      0 < (sliceZero c e a b S 1 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) 0 ∧
      midSet a b (refPoly (c + 1) e (sliceZero c e a b S 0)).divX = S ∧
      sliceInv c a b S (0 : Crd m e) = sliceCoords (sliceZero c e a b S) := by
  obtain ⟨hcS, hcS'⟩ := hI.card_own₁ hc hS
  set R := rootsPoly (quarterRoots a b) (own S)
  set R' := rootsPoly (quarterRoots a b) (own Sᶜ)
  have hR := rootsPoly_monic (quarterRoots a b) (own S)
  have hR' := rootsPoly_monic (quarterRoots a b) (own Sᶜ)
  have hXR : (X * R).Monic := monic_X.mul hR
  have hdR : (X * R).natDegree ≤ c + 1 := by
    rw [natDegree_X_mul hR.ne_zero, natDegree_rootsPoly, hcS]
  have hdR' : R'.natDegree ≤ c + 1 := by rw [natDegree_rootsPoly, hcS']
  have hg : gNormSq (0 : Fin e → ℝ) < 1 := by simp [gNormSq]
  obtain ⟨n0, e0, p0⟩ := liftPt_facts (c := c + 1) (neg_one_pow_eq_one_or c) hXR hdR hg
  obtain ⟨n1, e1, p1⟩ := liftPt_facts (c := c + 1) (neg_one_pow_eq_one_or (c + 1)) hR' hdR' hg
  set x0 := liftPt (c + 1) e ((-1) ^ c) (X * R) 0
  set x1 := liftPt (c + 1) e ((-1) ^ (c + 1)) R' 0
  have hx0 : (sliceZero c e a b S 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) = x0 := by
    simp only [sliceZero, Matrix.cons_val_zero]; exact toSphere_val n0
  have hx1 : (sliceZero c e a b S 1 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) = x1 := by
    simp only [sliceZero, Matrix.cons_val_one, Matrix.cons_val_zero]; exact toSphere_val n1
  set l0 := (refPoly (c + 1) e x0).leadingCoeff
  set l1 := (refPoly (c + 1) e x1).leadingCoeff
  have hl0 : l0 ≠ 0 := sigma_ne_zero_of_pos (by rw [mul_comm]; exact p0)
  have hl1 : l1 ≠ 0 := sigma_ne_zero_of_pos (by rw [mul_comm]; exact p1)
  have hpos : ∀ O : Finset (Fin m × Fin 3),
      0 < (-1) ^ O.card * (rootsPoly (quarterRoots a b) O).eval 0 := fun O =>
    neg_one_pow_mul_eval_zero_pos fun p _ => hI.quarterRoots_pos ha p.1 p.2
  have hdiv : (refPoly (c + 1) e x0).divX = C l0 * rootPoly (cutSet a b S) := by
    rw [e0, divX_C_mul_X_mul, hI.rootPoly_cutSet]
  have hq : refPoly (c + 1) e x1 = C l1 * rootPoly (cutSet a b Sᶜ) := by
    rw [e1, hI.rootPoly_cutSet]
  have hsg : ∀ {A s B : ℝ}, 0 < A * s → 0 < s * B → (s = 1 ∨ s = -1) → 0 < A * B :=
    fun {A s B} h1 h2 hs => by
      have := mul_pos h1 h2
      rcases hs with rfl | rfl <;> nlinarith
  refine ⟨⟨funext fun l => funext fun β => ?_, funext fun i => funext fun k => ?_⟩, ?_, ?_, ?_,
    ?_, ?_⟩
  · simp only [refF, Pi.zero_apply]
    rw [hx0, hx1, e0, show C l0 * (X * R) = X * (C l0 * R) by ring, refRegion_X_mul ha,
      show R = rootPoly (cutSet a b S) from (hI.rootPoly_cutSet S).symm, hq,
      measureReal_refRegion_cutSet hI S hl0 hl1 l β]
    have := sub_pos.2 (hI.lt l)
    field_simp
    ring
  · simp only [refG, Pi.zero_apply]
    fin_cases i
    · simp only [Fin.zero_eta, hx0]
      exact congrFun (vPart_liftPt (c := c + 1) _ _ (0 : Fin e → ℝ)) k
    · simp only [Fin.mk_one, hx1]
      exact congrFun (vPart_liftPt (c := c + 1) _ _ (0 : Fin e → ℝ)) k
  · rw [hx0, ← coeff_zero_refPoly, e0, coeff_C_mul, coeff_X_mul_zero, mul_zero]
  · rw [hx0, ← eval_zero_divX_refPoly, e0, divX_C_mul_X_mul, eval_mul, eval_C]
    exact hsg p0 (hcS ▸ hpos (own S)) (neg_one_pow_eq_one_or c)
  · rw [hx1, ← coeff_zero_refPoly, e1, coeff_zero_eq_eval_zero, eval_mul, eval_C]
    exact hsg p1 (hcS' ▸ hpos (own Sᶜ)) (neg_one_pow_eq_one_or (c + 1))
  · rw [hx0, hdiv, midSet_C_mul_rootPoly hI S hl0]
  · obtain ⟨a0, a1⟩ := sliceCoords_apply (sliceZero c e a b S)
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · rw [a0, hx0]
      simp only [sliceInv, sliceRoots_zero]
      rfl
    · rw [a1, hx1]
      simp only [sliceInv, sliceRoots_zero]
      rfl

end TopComb.MassPartition
