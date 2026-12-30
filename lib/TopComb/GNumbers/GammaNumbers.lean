module

public import TopComb.FaceNumbers.VertexLinks
public import TopComb.GNumbers.StressDimension
public import TopComb.LinkInequalities.GammaVectors

/-!
# The γ-numbers of the links of the vertices

* `TopComb.GNumbers.gammaNumber K n j`: the numbers `γ_j` of a complex `K` whose facets have `n`
  vertices, computed recursively from the h-numbers. If the h-numbers are symmetric, then
  `h(K, t) = ∑ j, γ_j t ^ j (1 + t) ^ (n - 2 j)` by `TopComb.GNumbers.isGammaVector_gammaNumber`.
* `TopComb.GNumbers.gammaNumber_zero`, `gammaNumber_one`, `gammaNumber_two`: the formulas for `γ_0`,
  `γ_1` and `γ_2` in terms of the face numbers.
* `TopComb.GNumbers.sum_hPolynomial_link`: the sum of the h-polynomials of the links of the vertices
  is `(1 - t) h'(t) + n h(t)`.
* `TopComb.GNumbers.sum_gammaNumber_link`: **the sum over the links of the vertices**,
  `∑ v, γ_i (link v) = (i + 1) γ_(i+1) + (2 n - 4 i) γ_i`.
* `TopComb.GNumbers.gammaNumber_nonneg_of_forall`: if `γ_k ≥ 0` for flag homology spheres of
  dimension `2 k - 1`, then `γ_k ≥ 0` for flag homology spheres of dimension `2 k`.
* `TopComb.GNumbers.three_mul_gammaNumber_add_nonneg_of_forall`: if `γ_2 ≥ 0` for flag homology
  spheres of dimension three, then `3 γ_3 + 4 γ_2 ≥ 0` for flag homology spheres of dimension five.

## References

* S. R. Gal, *Real root conjecture fails for five- and higher-dimensional spheres*, Discrete
  Comput. Geom. 34 (2005), 269–284.
* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex
  TopComb.FaceNumbers TopComb.LinkInequalities TopComb.Rigidity
open Polynomial (derivative)

namespace TopComb.GNumbers

/-! ### The γ-vector of a symmetric sequence -/

/-- The numbers `γ_j` with `∑ i ≤ j, γ_i * (n - 2 i).choose (j - i) = a j` for `2 j ≤ n`, and
`γ_j = 0` for `2 j > n`. If `a i = a (n - i)` for `i ≤ n` and `a i = 0` for `i > n`, this is the
γ-vector of the polynomial `∑ i, a i * X ^ i`. -/
def gammaCoeff (n : ℕ) (a : ℕ → ℤ) (j : ℕ) : ℤ :=
  if 2 * j ≤ n then
    a j - ∑ i : Fin j, gammaCoeff n a i * ((n - 2 * (i : ℕ)).choose (j - i) : ℕ)
  else 0
termination_by j
decreasing_by exact i.2

theorem gammaCoeff_of_le {n j : ℕ} (a : ℕ → ℤ) (hj : 2 * j ≤ n) : gammaCoeff n a j =
    a j - ∑ i ∈ range j, gammaCoeff n a i * ((n - 2 * i).choose (j - i) : ℕ) := by
  rw [gammaCoeff, ite_eq_left hj,
    Fin.sum_univ_eq_sum_range fun i => gammaCoeff n a i * ((n - 2 * i).choose (j - i) : ℕ)]

theorem gammaCoeff_of_lt {n j : ℕ} (a : ℕ → ℤ) (hj : n < 2 * j) : gammaCoeff n a j = 0 := by
  rw [gammaCoeff, ite_eq_right (by omega)]

theorem gammaCoeff_sum {κ : Type*} (s : Finset κ) (n : ℕ) (a : κ → ℕ → ℤ) (j : ℕ) :
    gammaCoeff n (fun i => ∑ v ∈ s, a v i) j = ∑ v ∈ s, gammaCoeff n (a v) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : 2 * j ≤ n
    · rw [gammaCoeff_of_le _ hj, sum_congr rfl fun v _ => gammaCoeff_of_le (a v) hj,
        sum_sub_distrib, sum_comm (s := s)]
      congr 1
      exact sum_congr rfl fun i hi => by rw [ih i (mem_range.1 hi), sum_mul]
    · rw [gammaCoeff_of_lt _ (by omega), sum_eq_zero fun v _ => gammaCoeff_of_lt _ (by omega)]

/-- The coefficients of `∑ j, γ j * X ^ j * (1 + X) ^ (n - 2 j)`. -/
theorem coeff_gammaSum (n m : ℕ) (γ : ℕ → ℤ) : (∑ i ∈ range (n + 1), Polynomial.C (γ i) *
    Polynomial.X ^ i * (1 + Polynomial.X) ^ (n - 2 * i)).coeff m =
      ∑ i ∈ range (n + 1), if i ≤ m then γ i * ((n - 2 * i).choose (m - i) : ℕ) else 0 := by
  rw [Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', mul_ite, mul_zero,
    Polynomial.coeff_one_add_X_pow]

theorem coeff_gammaSum_of_le {n m : ℕ} (hm : 2 * m ≤ n) (γ : ℕ → ℤ) :
    (∑ i ∈ range (n + 1), Polynomial.C (γ i) *
      Polynomial.X ^ i * (1 + Polynomial.X) ^ (n - 2 * i)).coeff m =
      ∑ i ∈ range m, γ i * ((n - 2 * i).choose (m - i) : ℕ) + γ m := by
  rw [coeff_gammaSum, ← sum_filter,
    show (range (n + 1)).filter (fun i => i ≤ m) = range (m + 1) by ext i; simp; omega,
    sum_range_succ, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]

/-- The recursion computes the γ-vector whenever there is one. -/
theorem gammaCoeff_eq_of_isGammaVector {n : ℕ} {p : Polynomial ℤ} {γ : ℕ → ℤ}
    (h : IsGammaVector n p γ) : gammaCoeff n p.coeff = γ := by
  funext j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : 2 * j ≤ n
    · rw [gammaCoeff_of_le _ hj, sum_congr rfl fun i hi => by rw [ih i (mem_range.1 hi)], h.2,
        coeff_gammaSum_of_le hj]
      ring
    · rw [gammaCoeff_of_lt _ (by omega), h.1 j (by omega)]

/-- **Symmetric polynomials have a γ-vector.** If the coefficients of `p` satisfy `a (n - i) = a i`
for `i ≤ n` and `a i = 0` for `i > n`, then `p = ∑ j, γ j * X ^ j * (1 + X) ^ (n - 2 j)` for the
numbers `γ j = gammaCoeff n a j`. -/
theorem isGammaVector_gammaCoeff {n : ℕ} {p : Polynomial ℤ} (h0 : ∀ i, n < i → p.coeff i = 0)
    (hsymm : ∀ i ≤ n, p.coeff (n - i) = p.coeff i) : IsGammaVector n p (gammaCoeff n p.coeff) := by
  refine ⟨fun j hj => gammaCoeff_of_lt _ hj, ?_⟩
  ext m
  have low : ∀ m, 2 * m ≤ n → p.coeff m = (∑ i ∈ range (n + 1),
      Polynomial.C (gammaCoeff n p.coeff i) * Polynomial.X ^ i *
        (1 + Polynomial.X) ^ (n - 2 * i)).coeff m := fun m hm => by
    rw [coeff_gammaSum_of_le hm, gammaCoeff_of_le _ hm]
    ring
  by_cases hm : 2 * m ≤ n
  · exact low m hm
  by_cases hmn : m ≤ n
  · rw [← hsymm m hmn, low (n - m) (by omega), coeff_gammaSum, coeff_gammaSum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : 2 * i ≤ n
    · rw [ite_eq_left (by omega : i ≤ m)]
      split_ifs with hi'
      · rw [Nat.choose_symm_of_eq_add (by omega : n - 2 * i = n - m - i + (m - i))]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    · rw [gammaCoeff_of_lt _ (by omega), zero_mul, zero_mul, ite_self, ite_self]
  · rw [h0 m (by omega), coeff_gammaSum]
    refine (sum_eq_zero fun i _ => ?_).symm
    by_cases hi : 2 * i ≤ n
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, ite_self]
    · rw [gammaCoeff_of_lt _ (by omega), zero_mul, ite_self]

/-- The γ-vector of `(1 - X) p' + (n + 1) p`. -/
theorem isGammaVector_derivative {n : ℕ} {p : Polynomial ℤ} {γ : ℕ → ℤ}
    (h : IsGammaVector (n + 1) p γ) :
    IsGammaVector n ((1 - Polynomial.X) * derivative p + Polynomial.C (n + 1 : ℤ) * p)
      fun j => (j + 1) * γ (j + 1) + (2 * (n + 1) - 4 * j) * γ j := by
  refine ⟨fun j hj => ?_, ?_⟩
  · beta_reduce
    rw [h.1 (j + 1) (by omega), mul_zero, zero_add]
    rcases Nat.lt_or_ge (n + 1) (2 * j) with hj' | hj'
    · rw [h.1 j hj', mul_zero]
    · have h1 : (n : ℤ) + 1 = 2 * j := by exact_mod_cast (by omega : n + 1 = 2 * j)
      rw [h1]
      ring
  have key : ∀ j ∈ range (n + 1 + 1), (1 - Polynomial.X) * derivative (Polynomial.C (γ j) *
      Polynomial.X ^ j * (1 + Polynomial.X) ^ (n + 1 - 2 * j)) + Polynomial.C (n + 1 : ℤ) *
      (Polynomial.C (γ j) * Polynomial.X ^ j * (1 + Polynomial.X) ^ (n + 1 - 2 * j)) =
      Polynomial.C (j * γ j) * Polynomial.X ^ (j - 1) * (1 + Polynomial.X) ^ (n - 2 * (j - 1)) +
      Polynomial.C ((2 * (n + 1) - 4 * j) * γ j) * Polynomial.X ^ j *
        (1 + Polynomial.X) ^ (n - 2 * j) := by
    intro j _
    rcases Nat.lt_or_ge (n + 1) (2 * j) with hj | hj
    · simp [h.1 j hj]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
    have h1 : (n : ℤ) = 2 * j + m - 1 := by omega
    rw [h1, show n + 1 - 2 * j = m by omega]
    rcases j with _ | j
    · obtain ⟨m, rfl⟩ : ∃ e, m = e + 1 := ⟨m - 1, by omega⟩
      rw [show n - 2 * 0 = m by omega]
      simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
      ring
    · rw [Nat.add_sub_cancel, show n - 2 * j = m + 1 by omega]
      rcases m with _ | m
      · simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
        ring
      · rw [show n - 2 * (j + 1) = m by omega]
        simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
        ring
  conv_lhs => rw [h.2]
  rw [Polynomial.derivative_sum, mul_sum, mul_sum, ← sum_add_distrib, sum_congr rfl key,
    sum_add_distrib, sum_range_succ' _ (n + 1), sum_range_succ _ (n + 1), h.1 (n + 1) (by omega)]
  simp only [Nat.cast_zero, zero_mul, mul_zero, map_zero, add_zero, Nat.add_sub_cancel]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [map_add]
  push_cast
  ring

/-! ### The γ-numbers of complexes -/

section Complexes

variable {ι : Type*}

/-- The **γ-numbers** of a complex whose facets have `n` vertices: `γ_j = 0` for `2 j > n`, and
`h_j = ∑ i ≤ j, γ_i * (n - 2 i).choose (j - i)` for `2 j ≤ n`. If the h-numbers are symmetric, then
`h(K, t) = ∑ j, γ_j t ^ j (1 + t) ^ (n - 2 j)`, see `isGammaVector_gammaNumber`. -/
noncomputable def gammaNumber (K : PreAbstractSimplicialComplex ι) (n : ℕ) : ℕ → ℤ :=
  gammaCoeff n (K.hNumber n)

variable {K : PreAbstractSimplicialComplex ι} {n : ℕ}

/-- The γ-numbers of a complex with symmetric h-numbers are the γ-vector of its h-polynomial. -/
theorem isGammaVector_gammaNumber (h : ∀ i ≤ n, K.hNumber n (n - i) = K.hNumber n i) :
    IsGammaVector n (K.hPolynomial n) (gammaNumber K n) := by
  have h1 : ⇑(K.hPolynomial n).coeff = K.hNumber n := funext (coeff_hPolynomial K n)
  rw [gammaNumber, ← h1]
  exact isGammaVector_gammaCoeff
    (fun i hi => (coeff_hPolynomial K n i).trans (hNumber_eq_zero_of_lt hi)) (by simpa using h)

theorem gammaNumber_of_lt {j : ℕ} (hj : n < 2 * j) : gammaNumber K n j = 0 :=
  gammaCoeff_of_lt _ hj

theorem gammaNumber_zero (K : PreAbstractSimplicialComplex ι) (n : ℕ) : gammaNumber K n 0 = 1 := by
  rw [gammaNumber, gammaCoeff_of_le _ (Nat.zero_le _), range_zero, sum_empty, sub_zero,
    hNumber_zero]

/-- `γ_1 = f_0 - 2 n`. -/
theorem gammaNumber_one (hn : 2 ≤ n) : gammaNumber K n 1 = K.faceCount 0 - 2 * n := by
  have h0 := gammaNumber_zero K n
  rw [gammaNumber] at h0 ⊢
  rw [gammaCoeff_of_le _ hn, sum_range_one, h0, hNumber_one (by omega)]
  simp
  ring

/-- `γ_2 = f_1 - (2 n - 3) f_0 + 2 n (n - 2)`. -/
theorem gammaNumber_two (hn : 4 ≤ n) : gammaNumber K n 2 =
    K.faceCount 1 - (2 * n - 3) * K.faceCount 0 + 2 * n * (n - 2) := by
  have h0 := gammaNumber_zero K n
  have h1 := gammaNumber_one (K := K) (n := n) (by omega)
  rw [gammaNumber] at h0 h1 ⊢
  rw [gammaCoeff_of_le _ hn, sum_range_succ, sum_range_one, h0, h1, hNumber_two (by omega)]
  simp only [mul_zero, Nat.sub_zero, one_mul, mul_one, Nat.choose_one_right, Nat.reduceSub]
  push_cast [Nat.cast_sub (by omega : 2 ≤ n)]
  ring

variable [DecidableEq ι]

/-- **The h-polynomials of the links of the vertices**: for a finite complex `K` with the
h-polynomial `h` of a complex of dimension `n` one has
`∑ v, h(link v, t) = (1 - t) h'(t) + (n + 1) h(t)`. -/
theorem sum_hPolynomial_link (hfin : K.faces.Finite) (n : ℕ) :
    ∑ v ∈ (Rigidity.finite_vertices hfin).toFinset, (link K {v}).hPolynomial n =
      (1 - Polynomial.X) * derivative (K.hPolynomial (n + 1)) +
        Polynomial.C (n + 1 : ℤ) * K.hPolynomial (n + 1) := by
  ext k
  rw [Polynomial.finsetSum_coeff, sum_congr rfl fun v _ => coeff_hPolynomial _ _ _,
    sum_hNumber_link hfin n k, sub_mul (1 : Polynomial ℤ), one_mul, Polynomial.coeff_add,
    Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_derivative, coeff_hPolynomial,
    coeff_hPolynomial]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero]
    push_cast
    ring
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, coeff_hPolynomial]
    push_cast
    ring

/-- **The γ-numbers of the links of the vertices.** Let `K` be a finite complex with symmetric
h-numbers `h_i = h_(n+1-i)`. Then `∑ v, γ_i (link v) = (i + 1) γ_(i+1) + (2 (n + 1) - 4 i) γ_i` for
all `i`, where the sum is over the vertices of `K` and the γ-numbers of the links are computed for
facets with `n` vertices. This is the identity of Lemma 2.9 of arXiv:2604.16905; see
`sum_gammaNumber_link_of_isGorensteinStar` for homology spheres. -/
theorem sum_gammaNumber_link (hfin : K.faces.Finite)
    (h : ∀ i ≤ n + 1, K.hNumber (n + 1) (n + 1 - i) = K.hNumber (n + 1) i) (i : ℕ) :
    ∑ v ∈ (Rigidity.finite_vertices hfin).toFinset, gammaNumber (link K {v}) n i =
      (i + 1) * gammaNumber K (n + 1) (i + 1) +
        (2 * (n + 1) - 4 * i) * gammaNumber K (n + 1) i := by
  have h1 := isGammaVector_derivative (isGammaVector_gammaNumber h)
  rw [← sum_hPolynomial_link hfin n] at h1
  have h2 := congrFun (gammaCoeff_eq_of_isGammaVector h1) i
  refine Eq.trans ?_ h2
  simp only [gammaNumber]
  rw [← gammaCoeff_sum]
  congr 1
  funext j
  rw [Polynomial.finsetSum_coeff]
  exact sum_congr rfl fun v _ => (coeff_hPolynomial _ _ _).symm

end Complexes

/-! ### Homology spheres -/

section Spheres

variable {F ι : Type*} [Field F] [DecidableEq ι] [Finite ι] {L : PreAbstractSimplicialComplex ι}

/-- The γ-numbers of a homology sphere of dimension `d` are the γ-vector of its h-polynomial. -/
theorem isGammaVector_gammaNumber_of_isGorensteinStar {d : ℕ} (hL : IsGorensteinStar F L d) :
    IsGammaVector (d + 1) (L.hPolynomial (d + 1)) (gammaNumber L (d + 1)) :=
  isGammaVector_gammaNumber fun _ hi => hL.hNumber_sub_eq hi

/-- **Lemma 2.9 of arXiv:2604.16905.** For a homology sphere `L` of dimension `d` over a field and
all `i ≥ 0` one has `∑ v, γ_i (link v) = (i + 1) γ_(i+1) + (2 (d + 1) - 4 i) γ_i`, where the sum is
over the vertices of `L`. For `2 i > d` both sides are zero. -/
theorem sum_gammaNumber_link_of_isGorensteinStar {d : ℕ} (hL : IsGorensteinStar F L d) (i : ℕ) :
    ∑ v ∈ (Rigidity.finite_vertices (Set.toFinite L.faces)).toFinset, gammaNumber (link L {v}) d i =
      (i + 1) * gammaNumber L (d + 1) (i + 1) +
        (2 * (d + 1) - 4 * i) * gammaNumber L (d + 1) i :=
  sum_gammaNumber_link (Set.toFinite _) (fun _ hi => hL.hNumber_sub_eq hi) i

/-- **From flag spheres of dimension `2 k - 1` to flag spheres of dimension `2 k`** (Corollary 2.10
of arXiv:2604.16905; S. R. Gal). If `γ_k ≥ 0` for all flag homology spheres of dimension `2 k - 1`
with vertices in `ι`, then `γ_k ≥ 0` for all flag homology spheres of dimension `2 k` with vertices
in `ι`. -/
theorem gammaNumber_nonneg_of_forall {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ M : PreAbstractSimplicialComplex ι, IsSphereInClass F 1 (2 * k - 1) M →
      0 ≤ gammaNumber M (2 * k) k)
    (hL : IsSphereInClass F 1 (2 * k) L) : 0 ≤ gammaNumber L (2 * k + 1) k := by
  have h1 := sum_gammaNumber_link_of_isGorensteinStar hL.isGorensteinStar k
  have h2 : 0 ≤ ∑ v ∈ (Rigidity.finite_vertices (Set.toFinite L.faces)).toFinset,
      gammaNumber (link L {v}) (2 * k) k := sum_nonneg fun v hv =>
    h _ (IsSphereInClass.link_vertex (by rwa [Nat.sub_add_cancel (by omega)])
      (Rigidity.mem_vertices.1 ((Set.Finite.mem_toFinset _).1 hv)))
  rw [h1, gammaNumber_of_lt (by omega)] at h2
  push_cast at h2
  linarith

/-- **Flag spheres of dimension five** (Corollary 2.10 of arXiv:2604.16905). If `γ_2 ≥ 0` for all
flag homology spheres of dimension three with vertices in `ι`, then `3 γ_3 + 4 γ_2 ≥ 0` for all flag
homology spheres of dimension five with vertices in `ι`. -/
theorem three_mul_gammaNumber_add_nonneg_of_forall
    (h : ∀ M : PreAbstractSimplicialComplex ι, IsSphereInClass F 1 3 M → 0 ≤ gammaNumber M 4 2)
    (hL : IsSphereInClass F 1 5 L) : 0 ≤ 3 * gammaNumber L 6 3 + 4 * gammaNumber L 6 2 := by
  have h1 := sum_gammaNumber_link_of_isGorensteinStar hL.isGorensteinStar 2
  have h2 : 0 ≤ ∑ v ∈ (Rigidity.finite_vertices (Set.toFinite L.faces)).toFinset,
      gammaNumber (link L {v}) 5 2 := sum_nonneg fun v hv =>
    gammaNumber_nonneg_of_forall (k := 2) one_le_two h
      (IsSphereInClass.link_vertex hL (Rigidity.mem_vertices.1 ((Set.Finite.mem_toFinset _).1 hv)))
  rw [h1] at h2
  push_cast at h2
  linarith

end Spheres

end TopComb.GNumbers
