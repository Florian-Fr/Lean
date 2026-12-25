module

public import TopComb.WreathSquare.TotalClass
public import TopComb.WreathSquare.TowerAlgebra
public import TopComb.WreathSquare.TowerClasses

/-!
# Reduction of the Stiefel–Whitney classes of the bundles over the iterated spaces

Let `k ≥ 1` and let `ξ = bundle k m` be the bundle of rank `2^m` over `Q_m = WreathTower k m`. The
classes of `ξ` lie in the stable subalgebra `R` of `H*(Q_m; 𝔽₂)`, on which the reduction
`R → 𝔽₂[V_1, …, V_m]/(V_1^{k+1}, …, V_m^{k+1})` is a homomorphism of rings with kernel `R ∩ I`
(`WreathTower.stableReduction`). This file computes the image of `w(ξ)^c` for all `c ≥ 0`.

* `totalSW_pow_mem_stableSubalgebra`: `w(ξ)^c ∈ R`;
* `reduction_totalSW_pow`: the image of `w(ξ)^c` is the class of the polynomial `powPoly c m`;
* `coeff_powPoly`: the coefficient of `V_1^{e_1} ⋯ V_m^{e_m}` in this polynomial is the product of
  the binomial coefficients `C(c 2^{m-i} - ∑_{j > i} 2^{j-i-1} e_j, e_i)`, `i = 1, …, m`;
* `totalSW_pow_apply_ne_zero`: if this number is odd and `e_i ≤ k` for all `i`, then the component
  of `w(ξ)^c` of degree `∑ 2^{i-1} e_i` is not zero.

For `c = 1` the polynomial `powPoly 1 m` is the image of the total class `1 + D_{m,m-1} + ⋯ +
D_{m,0}` of the regular representation in terms of the invariants `V_i` of the unitriangular group.
The computations modulo `I` in Section 5 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück
and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350,
use this polynomial.
-/

@[expose] public section

noncomputable section

open MvPolynomial Module
open TopComb.Height TopComb.ProjectionBundle TopComb.WreathSquare

namespace TopComb.WreathTower

/-! ### The polynomials -/

/-- The weight `∑ 2^{i-1} e_i` of the exponent vector of a monomial `V_1^{e_1} ⋯ V_m^{e_m}`, which
is the degree of the monomial. -/
def weight {m : ℕ} (e : Fin m → ℕ) : ℕ := ∑ i, e i * 2 ^ (i : ℕ)

theorem weight_succ {m : ℕ} (e : Fin (m + 1) → ℕ) :
    weight e = e 0 + 2 * weight (Fin.tail e) := by
  rw [weight, Fin.sum_univ_succ, weight, Finset.mul_sum]
  congr 1
  · exact mul_one _
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.val_succ, pow_succ, Fin.tail]; ring

theorem weight_eq {m : ℕ} (e : Fin m →₀ ℕ) :
    Finsupp.weight (fun r : Fin m ↦ 2 ^ (r : ℕ)) e = weight ⇑e := Finsupp.weight_eq_sum _ _

/-- The component of weight `n` of a polynomial in `V_1, …, V_m`, where `V_r` has weight `2^{r-1}`.
-/
def component (m n : ℕ) : MvPolynomial (Fin m) F →ₗ[F] MvPolynomial (Fin m) F :=
  weightedHomogeneousComponent (fun r : Fin m ↦ 2 ^ (r : ℕ)) n

theorem coeff_component {m : ℕ} (n : ℕ) (p : MvPolynomial (Fin m) F) (e : Fin m →₀ ℕ) :
    (component m n p).coeff e = if weight ⇑e = n then p.coeff e else 0 := by
  classical
  rw [component, coeff_weightedHomogeneousComponent, weight_eq]

/-- The polynomial `∑_r p_r(V_2, …, V_{m+1}) (1 + V_1)^{n-r}`, where `p_r` is the component of `p`
of weight `r`. If `p` is the reduction of the total class of a bundle of rank `n`, then this is the
reduction of the total class of its wreath square. -/
def wreathPoly (n : ℕ) {m : ℕ} (p : MvPolynomial (Fin m) F) : MvPolynomial (Fin (m + 1)) F :=
  ∑ r ∈ Finset.range (n + 1), rename Fin.succ (component m r p) * (1 + MvPolynomial.X 0) ^ (n - r)

theorem coeff_rename_mul (n : ℕ) {m : ℕ} (p : MvPolynomial (Fin m) F) (e : Fin (m + 1) →₀ ℕ) :
    (rename Fin.succ p * (1 + MvPolynomial.X 0) ^ n).coeff e =
      p.coeff e.tail * (n.choose (e 0) : F) := by
  have h1 : MvPolynomial.finSuccEquiv F m (rename Fin.succ p) = Polynomial.C p := by
    have h := MvPolynomial.algHom_ext (A := Polynomial (MvPolynomial (Fin m) F))
      (f := (MvPolynomial.finSuccEquiv F m).toAlgHom.comp (rename Fin.succ))
      (g := Polynomial.CAlgHom.comp (AlgHom.id F _)) fun i ↦ by
        change MvPolynomial.finSuccEquiv F m (rename Fin.succ (MvPolynomial.X i)) =
          Polynomial.C (MvPolynomial.X i)
        rw [rename_X, finSuccEquiv_X_succ]
    exact DFunLike.congr_fun h p
  have h2 : MvPolynomial.finSuccEquiv F m ((1 + MvPolynomial.X 0) ^ n) =
      (1 + Polynomial.X) ^ n := by
    rw [map_pow, map_add, map_one, finSuccEquiv_X_zero]
  rw [← Finsupp.cons_tail e, ← finSuccEquiv_coeff_coeff, map_mul, h1, h2, Polynomial.coeff_C_mul,
    Polynomial.coeff_one_add_X_pow, Finsupp.cons_tail]
  have h3 : ((n.choose (e 0) : ℕ) : MvPolynomial (Fin m) F) = C (n.choose (e 0) : F) :=
    (map_natCast C _).symm
  rw [h3, mul_comm, coeff_C_mul, mul_comm]

/-- The coefficients of `wreathPoly n p`. -/
theorem coeff_wreathPoly (n : ℕ) {m : ℕ} (p : MvPolynomial (Fin m) F) (e : Fin (m + 1) →₀ ℕ) :
    (wreathPoly n p).coeff e = if weight ⇑e.tail ≤ n then
      p.coeff e.tail * ((n - weight ⇑e.tail).choose (e 0) : F) else 0 := by
  rw [wreathPoly, coeff_sum]
  simp only [coeff_rename_mul, coeff_component, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- The polynomials with `powPoly c 0 = 1` and
`powPoly c (m + 1) = ∑_r (powPoly c m)_r(V_2, …, V_{m+1}) (1 + V_1)^{c 2^m - r}`. They are the
reductions of the classes `w(ξ)^c` (`reduction_totalSW_pow`). -/
def powPoly (c : ℕ) : ∀ m, MvPolynomial (Fin m) F
  | 0 => 1
  | m + 1 => wreathPoly (c * 2 ^ m) (powPoly c m)

/-- The product of the binomial coefficients `C(c 2^{m-i} - ∑_{j > i} 2^{j-i-1} e_j, e_i)`,
`i = 1, …, m`; it is zero if one of the numbers `c 2^{m-i} - ∑_{j > i} 2^{j-i-1} e_j` is negative.
-/
def chooseProd (c : ℕ) : ∀ m, (Fin m → ℕ) → ℕ
  | 0, _ => 1
  | m + 1, e => if weight (Fin.tail e) ≤ c * 2 ^ m then
      chooseProd c m (Fin.tail e) * (c * 2 ^ m - weight (Fin.tail e)).choose (e 0) else 0

/-- **The coefficients of the reduction of `w(ξ)^c`.** -/
theorem coeff_powPoly (c m : ℕ) (e : Fin m →₀ ℕ) :
    (powPoly c m).coeff e = (chooseProd c m ⇑e : F) := by
  induction m with
  | zero =>
    rw [Subsingleton.elim e 0]
    change (1 : MvPolynomial (Fin 0) F).coeff 0 = ((1 : ℕ) : F)
    simp
  | succ m ih =>
    rw [powPoly, coeff_wreathPoly, ih, chooseProd]
    change (if weight (Fin.tail ⇑e) ≤ c * 2 ^ m then _ else 0) = _
    split_ifs
    · push_cast
      rfl
    · exact Nat.cast_zero.symm

/-! ### Reduction of classes -/

section Reduction

variable {k : ℕ} (hk : 1 ≤ k) (m : ℕ)

/-- The reduction of the component of degree `n` of a class is the component of weight `n` of its
reduction. -/
theorem reduction_component {x : HRing (WreathTower k m)} {p : MvPolynomial (Fin m) F}
    (hx : reduction hk m x = Ideal.Quotient.mk _ p) (n : ℕ) :
    reduction hk m (cls n (x n)) = Ideal.Quotient.mk _ (component m n p) := by
  have h1 : x - aeval (gen k m) p ∈ complement hk m := by
    rw [← reduction_eq_zero_iff, map_sub, reduction_aeval, hx, sub_self]
  have h2 := component_mem_complement hk m h1 n
  have h3 : cls n ((x - aeval (gen k m) p : HRing (WreathTower k m)) n) =
      cls n (x n) - aeval (gen k m) (component m n p) := by
    rw [component, ← component_aeval_gen]
    exact map_sub (cls n) _ _
  rw [h3, ← reduction_eq_zero_iff, map_sub, reduction_aeval, sub_eq_zero] at h2
  exact h2

/-- The homogeneous components of the elements of `R` lie in `R`. -/
theorem component_mem_stableSubalgebra {x : HRing (WreathTower k m)}
    (hx : x ∈ stableSubalgebra hk m) (n : ℕ) : cls n (x n) ∈ stableSubalgebra hk m :=
  (towerBasis hk m).component_mem_spanOf hx n

/-- The reduction of `P(x) (1 + f)^j`. -/
theorem reduction_powerOp_mul {x : HRing (WreathTower k m)} {y : HRing (WreathTower k (m + 1))}
    (hxy : IsPowerOf k x y) {p : MvPolynomial (Fin m) F}
    (hx : reduction hk m x = Ideal.Quotient.mk _ p) (j : ℕ) :
    reduction hk (m + 1) (y * (1 + gen k (m + 1) 0) ^ j) =
      Ideal.Quotient.mk _ (rename Fin.succ p * (1 + MvPolynomial.X 0) ^ j) := by
  have h1 : aeval (gen k (m + 1)) (((1 : MvPolynomial (Fin (m + 1)) F) + MvPolynomial.X 0) ^ j) =
      (1 + gen k (m + 1) 0) ^ j := by rw [map_pow, map_add, map_one, aeval_X]
  have h2 : (1 + gen k (m + 1) 0) ^ j ∈ monomialSubalgebra k (m + 1) :=
    Subalgebra.pow_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _)
      (gen_mem_monomialSubalgebra (m + 1) 0)) j
  have h3 := (isMonomialBasis_towerBasis hk (m + 1)).reduction_mul_left
    (isMultiplicative_towerBasis hk (m + 1)) h2 y
  have h4 : reduction hk (m + 1) y =
      TruncatedPolynomialRing.shift F (k + 1) m (reduction hk m x) := by
    obtain ⟨n, a, rfl, rfl⟩ := hxy
    exact (isMonomialBasis_towerBasis hk m).reduction_powerOp hk (finite_cohomology k m)
      (isMonomialBasis_towerBasis hk (m + 1)) (isPowerOf_gen k m) a
  have h5 : TruncatedPolynomialRing.shift F (k + 1) m (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (rename Fin.succ p) := by
    have h := MvPolynomial.algHom_ext
      (f := (TruncatedPolynomialRing.shift F (k + 1) m).comp (Ideal.Quotient.mkₐ F _))
      (g := (Ideal.Quotient.mkₐ F _).comp (rename Fin.succ)) fun i ↦ by
        change TruncatedPolynomialRing.shift F (k + 1) m (TruncatedPolynomialRing.gen F (k + 1) i) =
          Ideal.Quotient.mk _ (rename Fin.succ (MvPolynomial.X i))
        rw [TruncatedPolynomialRing.shift_gen, rename_X]
        rfl
    exact DFunLike.congr_fun h p
  rw [mul_comm]
  refine h3.trans ?_
  change reduction hk (m + 1) _ * reduction hk (m + 1) _ = _
  rw [h4, hx, h5, ← h1, reduction_aeval, ← map_mul, mul_comm]

/-- **The total class of a wreath square.** If the total class of a bundle `E` of rank `n` over
`WreathTower k m` lies in `R` and its reduction is the class of the polynomial `p`, then the total
class of `S²E` lies in `R` and its reduction is the class of `wreathPoly n p`. -/
theorem reduction_totalSW_wreath {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {E : ProjectionBundle (WreathTower k m) V} {n : ℕ} (hr : E.HasRank n)
    {p : MvPolynomial (Fin m) F} (h : hr.totalSW ∈ stableSubalgebra hk m)
    (hp : reduction hk m hr.totalSW = Ideal.Quotient.mk _ p) :
    (hr.wreath k).totalSW ∈ stableSubalgebra hk (m + 1) ∧
      reduction hk (m + 1) (hr.wreath k).totalSW = Ideal.Quotient.mk _ (wreathPoly n p) := by
  have h1 (r : ℕ) : cls r (hr.sw r) ∈ stableSubalgebra hk m := by
    rw [← HasRank.totalSW_apply]
    exact component_mem_stableSubalgebra hk m h r
  have h2 (r : ℕ) : reduction hk m (cls r (hr.sw r)) = Ideal.Quotient.mk _ (component m r p) := by
    rw [← HasRank.totalSW_apply]
    exact reduction_component hk m hp r
  -- the two parts of the formula for `w(S²E)`
  let u : ℕ → ℕ → HRing (WreathTower k (m + 1)) := fun s r ↦
    transferProd (WreathTower k m) k (crossRing (cls r (hr.sw r)) (cls s (hr.sw s)))
  let y : ℕ → HRing (WreathTower k (m + 1)) := fun r ↦ cls (2 * r) (powerOp k (hr.sw r))
  have h3 : @Eq (HRing (WreathTower k (m + 1))) (hr.wreath k).totalSW
      (∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.range s, u s r +
        ∑ r ∈ Finset.range (n + 1), y r * (1 + gen k (m + 1) 0) ^ (n - r)) := hr.totalSW_wreath k
  have hu (s r : ℕ) : u s r ∈ stableSubalgebra hk (m + 1) :=
    SplitBasis.spanOf_mono _ Set.sdiff_subset
      (SplitBasis.IsMultiplicative.transferProd_mem_stable hk (finite_cohomology k m) (h1 r) (h1 s))
  have hy (r : ℕ) : y r ∈ stableSubalgebra hk (m + 1) := by
    have h4 := SplitBasis.IsMultiplicative.powerOp_mem_stable hk (finite_cohomology k m) 0 (h1 r)
    rw [pow_zero, mul_one] at h4
    exact h4
  have hu' (s r : ℕ) : reduction hk (m + 1) (u s r) = 0 :=
    (reduction_eq_zero_iff hk (m + 1)).mpr
      (SplitBasis.IsMultiplicative.transferProd_mem_compl hk (finite_cohomology k m) _ _)
  constructor
  · have h4 : 1 + gen k (m + 1) 0 ∈ stableSubalgebra hk (m + 1) :=
      Subalgebra.add_mem _ (Subalgebra.one_mem _) (monomialSubalgebra_le_stableSubalgebra hk (m + 1)
        (gen_mem_monomialSubalgebra (m + 1) 0))
    have h5 := Subalgebra.add_mem (stableSubalgebra hk (m + 1))
      (Subalgebra.sum_mem (stableSubalgebra hk (m + 1)) (t := Finset.range (n + 1)) fun s _ ↦
        Subalgebra.sum_mem (stableSubalgebra hk (m + 1)) (t := Finset.range s) fun r _ ↦ hu s r)
      (Subalgebra.sum_mem (stableSubalgebra hk (m + 1)) (t := Finset.range (n + 1)) fun r _ ↦
        Subalgebra.mul_mem _ (hy r) (Subalgebra.pow_mem _ h4 (n - r)))
    exact (congrArg (· ∈ stableSubalgebra hk (m + 1)) h3).mpr h5
  · refine (congrArg (reduction hk (m + 1)) h3).trans ?_
    rw [map_add, map_sum, map_sum, wreathPoly, map_sum, Finset.sum_eq_zero, zero_add]
    · exact Finset.sum_congr rfl fun r _ ↦
        reduction_powerOp_mul hk m ⟨r, hr.sw r, rfl, rfl⟩ (h2 r) (n - r)
    · intro s _
      rw [map_sum]
      exact Finset.sum_eq_zero fun r _ ↦ hu' s r

theorem totalSW_pow_mem_and_reduction (c : ℕ) :
    (hasRank_bundle k m).totalSW ^ c ∈ stableSubalgebra hk m ∧
      reduction hk m ((hasRank_bundle k m).totalSW ^ c) = Ideal.Quotient.mk _ (powPoly c m) := by
  induction m with
  | zero =>
    rw [totalSW_bundle_zero, one_pow]
    exact ⟨Subalgebra.one_mem _, (reduction_one hk 0).trans (map_one _).symm⟩
  | succ m ih =>
    obtain ⟨V, _, _, _, E, hr, h1, h2⟩ := ((hasRank_bundle k m).isWreathPair k).pow c
    rw [← h1] at ih
    have h3 := reduction_totalSW_wreath hk m hr ih.1 ih.2
    rw [h2] at h3
    rw [totalSW_bundle_succ]
    exact h3

/-- **The classes of the multiples of `ξ = bundle k m` lie in the stable subalgebra.** -/
theorem totalSW_pow_mem_stableSubalgebra (c : ℕ) :
    (hasRank_bundle k m).totalSW ^ c ∈ stableSubalgebra hk m :=
  (totalSW_pow_mem_and_reduction hk m c).1

/-- **The reduction of `w(ξ)^c` modulo `I`** is the class of the polynomial `powPoly c m`, whose
coefficients are products of binomial coefficients (`coeff_powPoly`). -/
theorem reduction_totalSW_pow (c : ℕ) :
    reduction hk m ((hasRank_bundle k m).totalSW ^ c) = Ideal.Quotient.mk _ (powPoly c m) :=
  (totalSW_pow_mem_and_reduction hk m c).2

include hk in
/-- **Nonzero components.** If `e_i ≤ k` for all `i` and the product `chooseProd c m e` of binomial
coefficients is odd, then the component of `w(ξ)^c` of degree `∑ 2^{i-1} e_i` is not zero: its
reduction contains the monomial `V_1^{e_1} ⋯ V_m^{e_m}`. -/
theorem totalSW_pow_apply_ne_zero {c : ℕ} {e : Fin m → ℕ} (he : ∀ i, e i ≤ k)
    (hodd : Odd (chooseProd c m e)) :
    ((hasRank_bundle k m).totalSW ^ c : HRing (WreathTower k m)) (weight e) ≠ 0 := by
  intro h0
  have h1 := reduction_component hk m (reduction_totalSW_pow hk m c) (weight e)
  rw [h0, map_zero, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem,
    TruncatedPolynomialRing.mem_span_iff] at h1
  obtain ⟨i, hi⟩ := h1 (Finsupp.equivFunOnFinite.symm e) (mem_support_iff.mpr (by
    rw [coeff_component, coeff_powPoly]
    exact (ite_eq_left rfl).trans_ne
      ((ZMod.natCast_eq_one_iff_odd.2 hodd).trans_ne _root_.one_ne_zero)))
  exact absurd (he i) (not_le.mpr hi)

end Reduction

end TopComb.WreathTower
