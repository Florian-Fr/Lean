module

public import TopComb.ChernClasses.EvenSpheres
public import TopComb.CliffordClasses.ClassProducts
public import TopComb.CliffordClasses.LineModules
public import TopComb.CliffordClasses.MatrixBundles

/-!
# The normalized class of a complex line bundle

Let `L` be a complex line bundle over `B` with the first Chern class `x`, and let `Λ(L) = ℂ ⊕ L` be
its Clifford bundle. On `S(L ⊕ ℝ)` the bundle `(s Γ + c(v))⁺` is a line bundle; let `y` be its first
Chern class. From the two decompositions of `ℂ ⊕ L` we obtain `y² = x y`, and hence
`ch(σ) = e^{y t} - e^{x t} = (y - x) t · (e^{x t} - 1)/(x t)`.

* `expSeries K`: the power series `(e^x - 1)/x`;
* `CliffordBundle.isClass_lineModule`: **the normalized class of `Λ(L)`** is `(e^{x t} - 1)/(x t)`.
-/

@[expose] public section

noncomputable section

open Matrix Module CategoryTheory PowerSeries
open scoped ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

namespace TopComb

open KTheory ProjectionBundle

/-! ### The power series -/

/-- **The power series** `(e^x - 1)/x = ∑ x^k/(k+1)!`. -/
def expSeries (K : Type) [Field K] [CharZero K] : K⟦X⟧ :=
  .mk fun k ↦ algebraMap ℚ K ((k + 1).factorial : ℚ)⁻¹

theorem coeff_expSeries (K : Type) [Field K] [CharZero K] (k : ℕ) :
    coeff k (expSeries K) = algebraMap ℚ K ((k + 1).factorial : ℚ)⁻¹ := coeff_mk _ _

theorem constantCoeff_expSeries (K : Type) [Field K] [CharZero K] :
    constantCoeff (expSeries K) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_expSeries]
  simp

theorem X_mul_expSeries (K : Type) [Field K] [CharZero K] :
    PowerSeries.X * expSeries K = exp K - 1 := by
  ext k
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_expSeries, map_sub, coeff_exp, coeff_one,
      ite_eq_right (Nat.succ_ne_zero k), sub_zero, one_div]

namespace CliffordBundle

variable {K : Type} [Field K] [CharZero K]

/-! ### Self-adjointness -/

section SelfAdjoint

variable {B V X ι : Type} [TopologicalSpace B] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ν : ProjectionBundle B V} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  (H : CliffordBundle ℂ ν ι) {g : C(X, B)} {v : C(X, V)} {p : C(X, ℝ)}
  (hp : ∀ x, 0 < p x ^ 2 + ‖ν.pr (g x) (v x)‖ ^ 2)

omit [DecidableEq ι] in
theorem inv_conjTranspose (x : X) :
    ((H.oddFamily g v p hp).inv x)ᴴ = (H.oddFamily g v p hp).inv x := by
  rw [OddFamily.inv, conjTranspose_smul, conjTranspose_add, conjTranspose_smul]
  exact congrArg (_ • ·) (congrArg₂ (_ • · + ·) (H.gr_conjTranspose _) (H.cl_conjTranspose _ _))

omit [Fintype ι] [DecidableEq ι] in
theorem half_conjTranspose {A C : Matrix ι ι ℂ} (hA : Aᴴ = A) (hC : Cᴴ = C) :
    ((2⁻¹ : ℝ) • (A + C))ᴴ = (2⁻¹ : ℝ) • (A + C) := by
  rw [conjTranspose_smul, conjTranspose_add, hA, hC, star_trivial]

theorem plus_conjTranspose (x : X) :
    ((H.oddFamily g v p hp).plus x)ᴴ = (H.oddFamily g v p hp).plus x :=
  half_conjTranspose (H.pr_conjTranspose _) (H.inv_conjTranspose hp x)

theorem neg_plus_conjTranspose (x : X) :
    ((H.oddFamily g v p hp).neg.plus x)ᴴ = (H.oddFamily g v p hp).neg.plus x := by
  rw [OddFamily.plus_apply, OddFamily.inv_neg']
  exact half_conjTranspose (H.pr_conjTranspose _)
    (by rw [conjTranspose_neg, H.inv_conjTranspose hp x])

theorem minus_conjTranspose (x : X) :
    ((H.oddFamily g v p hp).minus x)ᴴ = (H.oddFamily g v p hp).minus x :=
  half_conjTranspose (H.pr_conjTranspose _)
    ((conjTranspose_neg _).trans (congrArg Neg.neg (H.gr_conjTranspose _)))

theorem neg_minus_conjTranspose (x : X) :
    ((H.oddFamily g v p hp).neg.minus x)ᴴ = (H.oddFamily g v p hp).neg.minus x :=
  half_conjTranspose (H.pr_conjTranspose _) (by
    rw [conjTranspose_neg]
    refine congrArg Neg.neg ?_
    change (-(H.gr (g x)))ᴴ = -(H.gr (g x))
    rw [conjTranspose_neg, H.gr_conjTranspose])

end SelfAdjoint

/-! ### The Chern classes -/

section Line

variable {B X V κ : Type} [TopologicalSpace B] [TopologicalSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℂ V)
  (L : ComplexProjectionBundle B V) (hL : L.HasRank 1) {g : C(X, B)} {v : C(X, V)} {p : C(X, ℝ)}
  (hp : ∀ x, 0 < p x ^ 2 + ‖L.realify.pr (g x) (v x)‖ ^ 2)

/-- The data of `Λ(L)` for maps `g`, `v`, `p`. -/
abbrev lineFamily : OddFamily X (Unit ⊕ κ) := (lineModule b L hL).oddFamily g v p hp

omit [DecidableEq κ] in
theorem trace_blocks (A : Matrix Unit Unit ℂ) (C : Matrix Unit κ ℂ) (C' : Matrix κ Unit ℂ)
    (D : Matrix κ κ ℂ) : (fromBlocks A C C' D).trace = A.trace + D.trace :=
  Fintype.sum_sum_type _

omit [DecidableEq κ] in
theorem trace_prMat {L : ComplexProjectionBundle B V} (hL : L.HasRank 1) (x : B) :
    (prMat b L x).trace = 1 := by
  obtain ⟨e, he, h⟩ := hL.exists_unit x
  rw [prMat_eq_of_unit b h, Matrix.trace_mul_comm, conjTranspose_colMat_mul,
    inner_self_eq_norm_sq_to_K, he]
  simp

omit [DecidableEq κ] in
theorem trace_lineModule_pr (x : B) : ((lineModule b L hL).pr x).trace = 2 := by
  change (fromBlocks _ _ _ _).trace = _
  rw [trace_blocks, trace_prMat b hL, trace_one, Fintype.card_unit]
  norm_num

omit [DecidableEq κ] in
theorem trace_lineModule_gr (x : B) : ((lineModule b L hL).gr x).trace = 0 := by
  change (fromBlocks _ _ _ _).trace = _
  rw [trace_blocks, trace_neg, trace_prMat b hL, trace_one, Fintype.card_unit]
  norm_num

omit [DecidableEq κ] in
theorem trace_lineModule_cl (x : B) (w : V) : ((lineModule b L hL).cl x w).trace = 0 := by
  change (fromBlocks _ _ _ _).trace = _
  rw [trace_blocks, trace_zero, trace_zero, add_zero]

omit [DecidableEq κ] in
theorem trace_inv (x : X) : ((lineFamily b L hL hp).inv x).trace = 0 := by
  rw [OddFamily.inv, trace_smul, trace_add, trace_smul]
  have h₁ : ((lineFamily b L hL hp).gr x).trace = 0 := trace_lineModule_gr b L hL (g x)
  have h₂ : ((lineFamily b L hL hp).op x).trace = 0 := trace_lineModule_cl b L hL (g x) (v x)
  rw [h₁, h₂, smul_zero, add_zero, smul_zero]

omit [DecidableEq κ] in
theorem trace_half {A C : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℂ} (hA : A.trace = 2) (hC : C.trace = 0) :
    ((2⁻¹ : ℝ) • (A + C)).trace = (1 : ℕ) := by
  rw [trace_smul, trace_add, hA, hC, add_zero, Complex.real_smul]
  norm_num

/-- The bundle `(p Γ + c(v))⁺`. -/
abbrev plusBundle : ComplexProjectionBundle X (EuclideanSpace ℂ (Unit ⊕ κ)) :=
  (lineFamily b L hL hp).plus.toBundle ((lineModule b L hL).plus_conjTranspose hp)

/-- The bundle `Λ(L)⁻ = L`. -/
abbrev minusBundle : ComplexProjectionBundle X (EuclideanSpace ℂ (Unit ⊕ κ)) :=
  (lineFamily b L hL hp).minus.toBundle ((lineModule b L hL).minus_conjTranspose hp)

theorem hasRank_plusBundle : (plusBundle b L hL hp).HasRank 1 :=
  IdemFamily.hasRank_toBundle _ _ fun x ↦
    trace_half (trace_lineModule_pr b L hL (g x)) (trace_inv b L hL hp x)

theorem hasRank_minusBundle : (minusBundle b L hL hp).HasRank 1 :=
  IdemFamily.hasRank_toBundle _ _ fun x ↦
    trace_half (trace_lineModule_pr b L hL (g x))
      (by rw [trace_neg]; exact neg_eq_zero.2 (trace_lineModule_gr b L hL (g x)))

/-- The class `e^{y t}` for the first Chern class `y`. -/
theorem chernCharacter_lineFamily [ConnectedSpace X] (k : ℕ) :
    coeff k (chernCharacter X K (lineFamily b L hL hp).toK) =
      algebraMap ℚ K (k.factorial : ℚ)⁻¹ • ((hasRank_plusBundle b L hL hp).evenChern K 1 ^ k -
        (hasRank_minusBundle b L hL hp).evenChern K 1 ^ k) := by
  rw [OddFamily.toK, map_sub, IdemFamily.chernCharacter_toK _ K _ (hasRank_plusBundle b L hL hp),
    IdemFamily.chernCharacter_toK _ K _ (hasRank_minusBundle b L hL hp), map_sub,
    ComplexProjectionBundle.HasRank.character_of_line,
    ComplexProjectionBundle.HasRank.character_of_line,
    ComplexProjectionBundle.coeff_rescale_exp, ComplexProjectionBundle.coeff_rescale_exp, smul_sub]

/-- The bundle `Λ(L)⁺ = ℂ`. -/
abbrev evenBundle : ComplexProjectionBundle X (EuclideanSpace ℂ (Unit ⊕ κ)) :=
  (lineFamily b L hL hp).neg.minus.toBundle ((lineModule b L hL).neg_minus_conjTranspose hp)

theorem hasRank_evenBundle : (evenBundle b L hL hp).HasRank 1 :=
  IdemFamily.hasRank_toBundle _ _ fun x ↦
    trace_half (trace_lineModule_pr b L hL (g x))
      ((trace_neg _).trans (neg_eq_zero.2 ((trace_neg _).trans
        (neg_eq_zero.2 (trace_lineModule_gr b L hL (g x))))))

theorem minus_eq (x : X) : (lineFamily b L hL hp).minus x = fromBlocks 0 0 0 (prMat b L (g x)) := by
  change (2⁻¹ : ℝ) • (fromBlocks 1 0 0 (prMat b L (g x)) + -fromBlocks 1 0 0 (-prMat b L (g x))) = _
  rw [fromBlocks_neg, fromBlocks_add, fromBlocks_smul]
  simp only [neg_zero, add_zero, smul_zero, neg_neg, add_neg_cancel]
  congr 1
  module

theorem evenBundle_eq (x : X) : (lineFamily b L hL hp).neg.minus x = fromBlocks 1 0 0 0 := by
  change (2⁻¹ : ℝ) • (fromBlocks 1 0 0 (prMat b L (g x)) +
    -(-fromBlocks 1 0 0 (-prMat b L (g x)))) = _
  rw [neg_neg, fromBlocks_add, fromBlocks_smul]
  simp only [add_zero, smul_zero, add_neg_cancel]
  congr 1
  module

omit [CharZero K] in
/-- The bundle `Λ(L)⁺` is trivial. -/
theorem evenChern_evenBundle : (hasRank_evenBundle b L hL hp).evenChern K 1 = 0 := by
  let φ : ComplexProjectionBundle.FiberMap (.id X) (evenBundle b L hL hp)
      (ComplexProjectionBundle.trivial X ℂ) :=
    .toTrivial _ (.const X (EuclideanSpace.proj (Sum.inl ()))) fun x w hw h ↦ by
      have h₁ := congrArg WithLp.ofLp ((ComplexProjectionBundle.mem_fiber _).1 hw)
      change (lineFamily b L hL hp).neg.minus x *ᵥ WithLp.ofLp w = WithLp.ofLp w at h₁
      rw [evenBundle_eq] at h₁
      refine WithLp.ofLp_injective 2 (h₁.symm.trans ?_)
      ext i
      rcases i with i | i
      · refine Eq.trans ?_ h
        simp [mulVec, dotProduct, Fintype.sum_sum_type]
      · simp [mulVec, dotProduct, Fintype.sum_sum_type]
  rw [ComplexProjectionBundle.HasRank.evenChern,
    ComplexProjectionBundle.HasRank.chernClass_of_trivialization K _ φ (finrank_self ℂ) one_ne_zero,
    map_zero]

/-- The vector of `V` with the coordinates in the second summand of `ℂ ⊕ ℂ^κ`. -/
def sndOp : EuclideanSpace ℂ (Unit ⊕ κ) →L[ℂ] V :=
  ∑ k, (EuclideanSpace.proj (Sum.inr k)).smulRight (b k)

omit [DecidableEq κ] in
theorem sndOp_apply (w : EuclideanSpace ℂ (Unit ⊕ κ)) : sndOp b w = ∑ k, w (.inr k) • b k := by
  rw [sndOp, _root_.sum_apply]
  rfl

omit [DecidableEq κ] in
theorem inner_sndOp (w : EuclideanSpace ℂ (Unit ⊕ κ)) (k : κ) :
    inner ℂ (b k) (sndOp b w) = w (.inr k) := by
  classical
  rw [sndOp_apply, inner_sum, Finset.sum_eq_single k, inner_smul_right, b.inner_eq_one, mul_one]
  · intro j _ hj
    rw [inner_smul_right, b.inner_eq_zero hj.symm, mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ k)).elim

omit [CharZero K] in
/-- The bundle `Λ(L)⁻` is the pullback of `L`. -/
theorem evenChern_minusBundle [FiniteDimensional ℂ V] :
    (hasRank_minusBundle b L hL hp).evenChern K 1 = evenPull g (hL.evenChern K 1) := by
  have key {x : X} {w : EuclideanSpace ℂ (Unit ⊕ κ)} (hw : w ∈ (minusBundle b L hL hp).fiber x) :
      fromBlocks 0 0 0 (prMat b L (g x)) *ᵥ WithLp.ofLp w = WithLp.ofLp w := by
    rw [← minus_eq b L hL hp]
    exact congrArg WithLp.ofLp ((ComplexProjectionBundle.mem_fiber _).1 hw)
  let φ : ComplexProjectionBundle.FiberMap g (minusBundle b L hL hp) L :=
    { op := .const X (sndOp b)
      mem := fun x w hw ↦ by
        refine (L.mem_fiber).2 (b.repr.injective (PiLp.ext fun k ↦ ?_))
        rw [b.repr_apply_apply, b.repr_apply_apply]
        have h := congrFun (key hw) (.inr k)
        change inner ℂ (b k) (L.pr (g x) (sndOp b w)) = inner ℂ (b k) (sndOp b w)
        rw [inner_sndOp, ← L.symm, sndOp_apply, inner_sum]
        refine Eq.trans ?_ h
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₂₁,
          fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_right, mul_comm, L.symm]
        rfl
      inj := fun x w hw h ↦ by
        have h₁ (k) : w (.inr k) = 0 := by
          rw [← inner_sndOp b, show sndOp b w = 0 from h, inner_zero_right]
        refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
        rcases i with i | i
        · rw [← key hw]
          simp [mulVec, dotProduct, Fintype.sum_sum_type]
        · exact h₁ i }
  rw [ComplexProjectionBundle.HasRank.evenChern, φ.chernClass_eq K _ hL]
  exact (evenMap_evenClass (TopCat.ofHom g) (even_two_mul 1) _).symm

omit [CharZero K] in
/-- The first Chern class `y` of `(p Γ + c(v))⁺` satisfies `y (y - x) = 0`. -/
theorem evenChern_mul_sub : (hasRank_plusBundle b L hL hp).evenChern K 1 *
    ((hasRank_plusBundle b L hL hp).evenChern K 1 -
      (hasRank_minusBundle b L hL hp).evenChern K 1) = 0 := by
  let F := lineFamily b L hL hp
  have hF : ∀ x, (F.bundle x)ᴴ = F.bundle x := fun x ↦ (lineModule b L hL).pr_conjTranspose _
  have hr : (F.bundle.toBundle hF).HasRank 2 :=
    IdemFamily.hasRank_toBundle _ _ fun x ↦ trace_lineModule_pr b L hL (g x)
  have hrn : (F.neg.plus.toBundle ((lineModule b L hL).neg_plus_conjTranspose hp)).HasRank 1 :=
    IdemFamily.hasRank_toBundle _ _ fun x ↦ by
      rw [OddFamily.plus_apply, F.inv_neg']
      exact trace_half (trace_lineModule_pr b L hL (g x))
        ((trace_neg _).trans (neg_eq_zero.2 (trace_inv b L hL hp x)))
  have h₁ := IdemFamily.chernPoly_eq_mul K hF ((lineModule b L hL).plus_conjTranspose hp)
    ((lineModule b L hL).neg_plus_conjTranspose hp) F.plus_add F.plus_mul F.mul_plus hr
    (hasRank_plusBundle b L hL hp) hrn
  have h₂ := IdemFamily.chernPoly_eq_mul K hF ((lineModule b L hL).neg_minus_conjTranspose hp)
    ((lineModule b L hL).minus_conjTranspose hp) F.minus_add F.minus_mul F.mul_minus hr
    (hasRank_evenBundle b L hL hp) (hasRank_minusBundle b L hL hp)
  rw [h₁, evenChern_evenBundle, map_zero, add_zero] at h₂
  have h₃ := congrArg (Polynomial.eval 0) h₂
  have h₄ := congrArg (Polynomial.eval 1) h₂
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    zero_add, zero_mul, one_mul] at h₃ h₄
  linear_combination (hasRank_plusBundle b L hL hp).evenChern K 1 * h₄ -
    (1 + (hasRank_plusBundle b L hL hp).evenChern K 1) * h₃

/-- The powers of `y` and `x` for `y (y - x) = 0`. -/
theorem pow_succ_sub_pow {R : Type*} [CommRing R] {x y : R} (h : y * (y - x) = 0) (k : ℕ) :
    y ^ (k + 1) - x ^ (k + 1) = (y - x) * x ^ k := by
  have h₁ (k : ℕ) : y ^ (k + 1) = y * x ^ k := by
    induction k with
    | zero => rw [pow_one, pow_zero, mul_one]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      linear_combination x ^ k * h
  rw [h₁, pow_succ]
  ring

variable (K) in
/-- The class `u = y - x`, the difference of the first Chern classes of `(p Γ + c(v))⁺` and
`Λ(L)⁻`. -/
def lineFibreClass : EvenCohomology K (TopCat.of X) :=
  (hasRank_plusBundle b L hL hp).evenChern K 1 - (hasRank_minusBundle b L hL hp).evenChern K 1

/-- **The normalized class** `(e^{x t} - 1)/(x t)` of a line bundle with the first Chern class
`x`. -/
def lineSeries (x : EvenCohomology K (TopCat.of B)) : (EvenCohomology K (TopCat.of B))⟦X⟧ :=
  rescale x (PowerSeries.map (algebraMap K _) (expSeries K))

theorem coeff_lineSeries (x : EvenCohomology K (TopCat.of B)) (k : ℕ) :
    coeff k (lineSeries x) = algebraMap ℚ K ((k + 1).factorial : ℚ)⁻¹ • x ^ k := by
  rw [lineSeries, coeff_rescale, coeff_map, coeff_expSeries, mul_comm, Algebra.smul_def]

/-- The Chern character of the class of the data `(Λ(L), v, p)`. -/
theorem coeff_succ_chernCharacter [ConnectedSpace X] [FiniteDimensional ℂ V]
    (k : ℕ) : coeff (k + 1) (chernCharacter X K (lineFamily b L hL hp).toK) =
      lineFibreClass K b L hL hp * evenPull g (coeff k (lineSeries (hL.evenChern K 1))) := by
  rw [chernCharacter_lineFamily, pow_succ_sub_pow (evenChern_mul_sub b L hL hp), coeff_lineSeries,
    map_smul, map_pow, ← evenChern_minusBundle b L hL hp, mul_smul_comm]
  rfl

end Line

section Class

variable {B V κ : Type} [TopologicalSpace B] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℂ V)

theorem _root_.TopComb.ComplexProjectionBundle.HasRank.connectedSpace_cap [ConnectedSpace B]
    {E : ComplexProjectionBundle B V} {n : ℕ} (hE : E.HasRank n) (hn : 0 < n) :
    ConnectedSpace E.realify.Cap := by
  have : FiniteDimensional ℝ V := .complexToReal V
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ProjectionBundle.HasRank.connectedSpace_cap (r := 2 * m + 1) hE.realify

/-- The row `(1, 0)`. -/
def rowZero : Matrix Unit (Fin 2) ℂ := !![1, 0].submatrix (fun _ ↦ 0) id

/-- The row `(0, 1)`. -/
def rowOne : Matrix Unit (Fin 2) ℂ := !![0, 1].submatrix (fun _ ↦ 0) id

/-- The isometry `(z, w) ↦ (z, w e)` of `ℂ²` onto a subspace of `ℂ ⊕ ℂ^κ`. -/
def unitMat (e : V) : Matrix (Unit ⊕ κ) (Fin 2) ℂ :=
  fromRows rowZero (colMat b e * rowOne)

omit [FiniteDimensional ℂ V] [DecidableEq κ] in
theorem conjTranspose_unitMat_mul {e : V} (he : ‖e‖ = 1) : (unitMat b e)ᴴ * unitMat b e = 1 := by
  rw [unitMat, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
    conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ rowOne, conjTranspose_colMat_mul,
    inner_self_eq_norm_sq_to_K, he]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rowZero, rowOne, Matrix.mul_apply]

omit [FiniteDimensional ℂ V] [DecidableEq κ] in
/-- The projection onto the line of `(w₀, w₁)` as an eigenprojection of `p Γ + c(v)` for
`p = |w₀|² - |w₁|²` and `v = 2 w₁ w̄₀ e`. -/
theorem half_mul_unitMat {L : ComplexProjectionBundle B V} (hL : L.HasRank 1) (x : B) {e : V}
    (he : ‖e‖ = 1) (h : L.pr x e = e) (w : Fin 2 → ℂ) {p : ℝ}
    (hp : p = Complex.normSq (w 0) - Complex.normSq (w 1))
    (hw : Complex.normSq (w 0) + Complex.normSq (w 1) = 1) :
    ((2⁻¹ : ℝ) • ((lineModule b L hL).pr x + (p • (lineModule b L hL).gr x +
      (lineModule b L hL).cl x ((2 * (w 1 * star (w 0))) • e)))) * unitMat b e =
        unitMat b e * rankOne w := by
  have hz : L.pr x ((2 * (w 1 * star (w 0))) • e) = (2 * (w 1 * star (w 0))) • e := by
    rw [map_smul, h]
  have h₁ : (colMat b e)ᴴ * (colMat b e * rowOne) = rowOne := by
    rw [← Matrix.mul_assoc, conjTranspose_colMat_mul, inner_self_eq_norm_sq_to_K, he]
    simp
  have h₂ : prMat b L x * (colMat b e * rowOne) = colMat b e * rowOne := by
    rw [← Matrix.mul_assoc, prMat_mul_colMat, h]
  have h₀ (z : ℂ) : z * star z = Complex.normSq z := Complex.mul_conj z
  have h₃ : w 0 * star (w 0) = ((2⁻¹ * (1 + p) : ℝ) : ℂ) := by
    rw [h₀, hp]
    exact congrArg _ (by linear_combination (2⁻¹ : ℝ) * hw)
  have h₄ : w 1 * star (w 1) = ((2⁻¹ * (1 - p) : ℝ) : ℂ) := by
    rw [h₀, hp]
    exact congrArg _ (by linear_combination (2⁻¹ : ℝ) * hw)
  have h₅ : rowZero * rankOne w = (2⁻¹ : ℝ) • ((1 + p) • rowZero +
      (star (2 * (w 1 * star (w 0)))) • rowOne) := by
    ext i j
    fin_cases j
    · simp [rowZero, rowOne, Matrix.mul_apply, rankOne_apply] at h₃ ⊢
      linear_combination h₃
    · simp [rowZero, rowOne, Matrix.mul_apply, rankOne_apply]
      ring
  have h₆ : rowOne * rankOne w = (2⁻¹ : ℝ) • ((1 - p) • rowOne +
      (2 * (w 1 * star (w 0))) • rowZero) := by
    ext i j
    fin_cases j
    · simp [rowZero, rowOne, Matrix.mul_apply, rankOne_apply]
    · simp [rowZero, rowOne, Matrix.mul_apply, rankOne_apply] at h₄ ⊢
      linear_combination h₄
  rw [unitMat, fromRows_mul, Matrix.mul_assoc, h₅, h₆]
  change ((2⁻¹ : ℝ) • (fromBlocks 1 0 0 (prMat b L x) + (p • fromBlocks 1 0 0 (-prMat b L x) +
    fromBlocks 0 (colMat b (L.pr x _))ᴴ (colMat b (L.pr x _)) 0))) * _ = _
  rw [hz, map_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.add_mul,
    Matrix.smul_mul, fromBlocks_mul_fromRows, fromBlocks_mul_fromRows, fromBlocks_mul_fromRows]
  simp only [Matrix.zero_mul, Matrix.one_mul, Matrix.neg_mul, add_zero, zero_add, h₁, h₂,
    Matrix.smul_mul]
  rw [OddFamily.smul_fromRows', OddFamily.fromRows_add', OddFamily.fromRows_add',
    OddFamily.smul_fromRows', Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  refine congrArg₂ fromRows (congrArg _ ?_) (congrArg _ ?_)
  · module
  · module

/-- The class of `Λ(L)` is nonzero on every fibre. -/
theorem nondeg_lineModule {L : ComplexProjectionBundle PUnit V} (hL : L.HasRank 1)
    [ConnectedSpace L.realify.Cap] :
    coeff 1 (chernCharacter L.realify.Cap K (lineModule b L hL).symbol) ≠ 0 := by
  intro h₀
  have : FiniteDimensional ℝ V := .complexToReal V
  obtain ⟨e, he, h⟩ := hL.exists_unit PUnit.unit
  have h' : L.pr PUnit.unit e = e := by rw [h, inner_self_eq_norm_sq_to_K, he]; simp
  let P := cpLine 1
  let g : C(TauCeti.ComplexProjectiveSpace 1, PUnit) := .const _ PUnit.unit
  let v : C(TauCeti.ComplexProjectiveSpace 1, V) := ⟨fun q ↦ (2 * P q 1 0) • e, by
    have := P.continuous
    fun_prop⟩
  let p : C(TauCeti.ComplexProjectiveSpace 1, ℝ) := ⟨fun q ↦ (P q 0 0).re - (P q 1 1).re, by
    have := P.continuous
    fun_prop⟩
  have hv (q) : L.realify.pr (g q) (v q) = v q := by
    change L.pr _ ((2 * P q 1 0) • e) = (2 * P q 1 0) • e
    rw [map_smul]
    exact congrArg _ h'
  have key (q : TauCeti.ComplexProjectiveSpace 1) : ∃ w : Fin 2 → ℂ, P q = rankOne w ∧
      Complex.normSq (w 0) + Complex.normSq (w 1) = 1 ∧
      p q = Complex.normSq (w 0) - Complex.normSq (w 1) ∧ v q = (2 * (w 1 * star (w 0))) • e := by
    obtain ⟨z, rfl⟩ :=
      TauCeti.ComplexProjectiveSpace.mk_surjective 1 q
    have hz := dotProduct_star_of_mem_sphere z
    have hq : P (TauCeti.ComplexProjectiveSpace.mk 1 z) = rankOne (WithLp.ofLp z.1) := cpLine_mk 1 z
    refine ⟨WithLp.ofLp z.1, hq, ?_, ?_, ?_⟩
    · rw [dotProduct, Fin.sum_univ_two] at hz
      have h₁ := congrArg Complex.re hz
      simpa [Complex.normSq_apply] using h₁
    · change (P (TauCeti.ComplexProjectiveSpace.mk 1 z) 0 0).re -
        (P (TauCeti.ComplexProjectiveSpace.mk 1 z) 1 1).re = _
      rw [hq, rankOne_apply, rankOne_apply]
      simp [Complex.normSq_apply]
    · change (2 * P (TauCeti.ComplexProjectiveSpace.mk 1 z) 1 0) • e = _
      rw [hq, rankOne_apply]
  have hp (q) : p q ^ 2 + ‖v q‖ ^ 2 = 1 := by
    obtain ⟨w, -, h₁, h₂, h₃⟩ := key q
    have h₄ : ‖(2 : ℂ)‖ = 2 := Complex.norm_ofNat 2
    rw [h₂, h₃, norm_smul, he, mul_one, norm_mul, norm_mul, norm_star, mul_pow, mul_pow, h₄,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    linear_combination (Complex.normSq (w 0) + Complex.normSq (w 1) + 1) * h₁
  have hp₁ (q) : 0 < p q ^ 2 + ‖v q‖ ^ 2 := by rw [hp]; exact one_pos
  have hp₂ (q) : 0 < p q ^ 2 + ‖L.realify.pr (g q) (v q)‖ ^ 2 := by rw [hv]; exact hp₁ q
  have h₁ : coeff 1 (chernCharacter _ K (lineFamily b L hL hp₂).toK) = 0 := by
    rw [lineFamily, (lineModule b L hL).toK_oddFamily hv hp₁ hp₂, chernCharacter_pull]
    exact (coeff_seriesPull _ _ _).trans (by rw [h₀, map_zero])
  have h₂ : hL.evenChern K 1 = 0 := by
    have h₃ : evenComp 1 (hL.evenChern K 1) = hL.evenChern K 1 := evenComp_evenClass 1 _
    rw [← h₃, evenComp_point one_ne_zero]
  rw [chernCharacter_lineFamily, evenChern_minusBundle, h₂, map_zero, pow_one, pow_one, sub_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_smul] at h₁
  let φ : ComplexProjectionBundle.FiberMap (.id _) P.toBundle (plusBundle b L hL hp₂) :=
    { op := .const _ (matrixOp (unitMat b e))
      mem := fun q w hw ↦ by
        obtain ⟨z, h₃, h₄, h₅, h₆⟩ := key q
        refine (ComplexProjectionBundle.mem_fiber _).2 ?_
        change matrixOp ((lineFamily b L hL hp₂).plus q) (matrixOp (unitMat b e) w) =
          matrixOp (unitMat b e) w
        have h₇ : (lineFamily b L hL hp₂).len q = 1 := by
          change √(p q ^ 2 + ‖L.realify.pr (g q) (v q)‖ ^ 2) = 1
          rw [hv, hp, Real.sqrt_one]
        have h₈ := half_mul_unitMat b hL PUnit.unit he h' z h₅ h₄
        rw [← matrixOp_mul, OddFamily.plus_apply, OddFamily.inv, h₇, inv_one, one_smul]
        refine (congrArg (fun A ↦ matrixOp A w) ((congrArg (fun u ↦ ((2⁻¹ : ℝ) •
          ((lineModule b L hL).pr PUnit.unit + (p q • (lineModule b L hL).gr PUnit.unit +
            (lineModule b L hL).cl PUnit.unit u))) * unitMat b e) h₆).trans h₈)).trans ?_
        rw [matrixOp_mul, ← h₃, P.mem_fiber_toBundle.1 hw]
      inj := fun q w _ h₃ ↦ by
        have h₄ : matrixOp (1 : Matrix (Fin 2) (Fin 2) ℂ) w = 0 := by
          rw [← conjTranspose_unitMat_mul b he, matrixOp_mul,
            show matrixOp (unitMat b e) w = 0 from h₃, map_zero]
        exact (WithLp.ofLp_injective 2 (Matrix.one_mulVec _).symm).trans h₄ }
  have h₃ := smul_evenChern_cpLine_pow_ne_zero 1 K one_ne_zero
  refine h₃ ?_
  rw [one_smul, pow_one, ComplexProjectionBundle.HasRank.evenChern,
    φ.chernClass_eq K (hasRank_cpLine 1) (hasRank_plusBundle b L hL hp₂)]
  refine (evenMap_evenClass (TopCat.ofHom (.id _)) (even_two_mul 1) _).symm.trans ?_
  exact (congrArg _ h₁).trans (map_zero _)

/-- **The normalized class of the Clifford bundle `Λ(L)`** of a complex line bundle is
`(e^{x t} - 1)/(x t)`, where `x` is the first Chern class of `L`. -/
theorem isClass_lineModule [CompactSpace B] [ConnectedSpace B] (L : ComplexProjectionBundle B V)
    (hL : L.HasRank 1) [ConnectedSpace L.realify.Cap] :
    IsClass (lineModule b L hL) 1 (lineSeries (hL.evenChern K 1)) := by
  have : FiniteDimensional ℝ V := .complexToReal V
  have h₀ (k : ℕ) : coeff (k + 1) (chernCharacter L.realify.Cap K (lineModule b L hL).symbol) =
      _ := coeff_succ_chernCharacter b L hL cap_pos k
  have h₁ : coeff 0 (lineSeries (hL.evenChern K 1)) = 1 := by
    rw [coeff_lineSeries]
    simp
  have h₂ := h₀ 0
  rw [h₁, map_one, mul_one, zero_add] at h₂
  refine ⟨(coeff_zero_eq_constantCoeff_apply _).symm.trans h₁, _,
    ⟨⟨_, evenClass_chernPart K 1 _⟩, evenPull_south_chernCharacter (H := lineModule b L hL) 1,
      fun b₀ ↦ ?_⟩, PowerSeries.ext fun k ↦ ?_⟩
  · have := (hL.pullback (.const PUnit b₀)).connectedSpace_cap one_pos
    have : ConnectedSpace (L.realify.pullback (.const PUnit b₀)).Cap := this
    have h₃ : coeff 1 (chernCharacter _ K (pull (Cap.pullMap (.const PUnit b₀))
        (lineModule b L hL).symbol)) ≠ 0 := by
      rw [← symbol_pullback]
      exact nondeg_lineModule (K := K) b (hL.pullback (.const PUnit b₀))
    rw [chernCharacter_pull] at h₃
    intro h₅
    exact h₃ ((coeff_seriesPull _ _ _).trans h₅)
  · rcases k with _ | k
    · rw [classProduct, pow_one, coeff_zero_mul_X]
      refine (chernCharacter_lineFamily b L hL cap_pos 0).trans ?_
      rw [pow_zero, pow_zero, sub_self, smul_zero]
    · rw [add_comm k 1, coeff_classProduct, add_comm 1 k, h₀, h₂]

end Class

end CliffordBundle

end TopComb
