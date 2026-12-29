module

public import TopComb.LinAlg.SylvesterMatrices
public import TopComb.Polytopes.CsNeighborly
public import Mathlib.Analysis.Real.Sqrt

/-!
# Neighborly centrally symmetric polytopes from Hadamard matrices

Let `H` be a Hadamard matrix of order `d` with the columns `h_1, …, h_d`, and let `α > 0`. The
polytope `hadamardPolytope H α` is the convex hull of the `4 d` points `± e_i` and `± α h_j` in
`ℝᵈ`.

* `TopComb.Polytopes.isCsNeighborly_hadamardPolytope`: **if `d ≥ 4`, `k = ⌊√d / 2⌋` and
  `α = 1 / (2 k)`, then the polytope is centrally symmetric of dimension `d` with `4 d` vertices,
  and it is `k`-neighborly**; it is also `j`-neighborly for all `j ≤ k`. The same holds for all `α`
  with `2 k / d ≤ α ≤ 1 / (2 k)`, for example for `α = 1 / √d`.
* `TopComb.Polytopes.exists_isCsNeighborly_two_pow`: such polytopes exist for all `d = 2 ^ e`,
  `e ≥ 2`.
* `TopComb.Polytopes.isCsNeighborly_hadamardPolytope_sqrt`: for `α = 1 / √d` the polytope is
  `k`-neighborly for all `k < (1 + √d) / 2`.

For a linear dependence `(y, z)` of the vectors `e_i` and `α h_j` every `|y i|` is at most
`α ∑ j, |z j|`, and every `α d |z j|` is at most `∑ i, |y i|`, because `H` is orthogonal up to a
factor. So no small set of coordinates can have one half of the sum of the absolute values, and the
criterion `isCsNeighborly_csHull_iff` applies.

## References

* J. Pfeifle, *An explicit construction for neighborly centrally symmetric polytopes*,
  arXiv:math/0606748.
-/

@[expose] public section

noncomputable section

open scoped Pointwise

open Set Convex Matrix Module TopComb.VectorConfiguration

namespace TopComb.Polytopes

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ} {α : ℝ} {k : ℕ}

/-- The columns of the matrix `(I | α H)`: the unit vectors `e_i` and the vectors `α h_j` for the
columns `h_j` of `H`. -/
def hadamardVectors (H : Matrix n n ℝ) (α : ℝ) : n ⊕ n → n → ℝ :=
  Sum.elim (fun i => Pi.single i 1) fun j i => α * H i j

/-- The convex hull of the points `± e_i` and `± α h_j` for the columns `h_j` of the matrix `H`. -/
def hadamardPolytope (H : Matrix n n ℝ) (α : ℝ) : Set (n → ℝ) := csHull (hadamardVectors H α)

/-- The columns of `(I | α H)` span the space. -/
theorem span_hadamardVectors (H : Matrix n n ℝ) (α : ℝ) :
    Submodule.span ℝ (range (hadamardVectors H α)) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℝ n).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨Sum.inl i, by simp [hadamardVectors]⟩

theorem mem_dependences_hadamardVectors {x : n ⊕ n → ℝ} :
    x ∈ dependences ℝ (hadamardVectors H α) ↔
      ∀ i, x (Sum.inl i) + α * ∑ j, H i j * x (Sum.inr j) = 0 := by
  rw [mem_dependences, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_eq_single i (fun j _ hj => by simp [hadamardVectors, hj.symm]) (by simp),
    Finset.mul_sum, Pi.zero_apply]
  have h : ∀ j, (x (Sum.inr j) • hadamardVectors H α (Sum.inr j)) i =
      α * (H i j * x (Sum.inr j)) := fun j => by
    simp only [hadamardVectors, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [h]
  simp [hadamardVectors]

theorem abs_apply_of_isHadamard (hH : H.IsHadamard) (i j : n) : |H i j| = 1 := by
  have h := (Unitary.mem_iff.1 (hH.apply_mem i j)).1
  rw [star_trivial, ← abs_mul_abs_self] at h
  exact (mul_self_eq_one_iff.1 h).resolve_right fun h' => by linarith [abs_nonneg (H i j)]

/-- **The coordinates of a linear dependence** `x = (y, z)` of the vectors `e_i` and `α h_j`:
`|y i| ≤ α ∑ j, |z j|` and `α d |z j| ≤ ∑ i, |y i|`. -/
theorem abs_le_of_mem_dependences (hH : H.IsHadamard) (hα : 0 < α) {x : n ⊕ n → ℝ}
    (hx : x ∈ dependences ℝ (hadamardVectors H α)) :
    (∀ i, |x (Sum.inl i)| ≤ α * ∑ j, |x (Sum.inr j)|) ∧
      ∀ j, α * Fintype.card n * |x (Sum.inr j)| ≤ ∑ i, |x (Sum.inl i)| := by
  rw [mem_dependences_hadamardVectors] at hx
  have hy : ∀ i, x (Sum.inl i) = -(α * ∑ j, H i j * x (Sum.inr j)) := fun i => by linarith [hx i]
  constructor
  · intro i
    rw [hy, abs_neg, abs_mul, abs_of_pos hα]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) hα.le
    exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_apply_of_isHadamard hH, one_mul]
  · intro j
    have h1 : ∑ i, H i j * x (Sum.inl i) = -(α * (Fintype.card n * x (Sum.inr j))) := by
      have h2 : Hᵀ *ᵥ (H *ᵥ fun j => x (Sum.inr j)) =
          (Fintype.card n : ℝ) • fun j => x (Sum.inr j) := by
        rw [mulVec_mulVec, ← conjTranspose_eq_transpose_of_trivial, hH.conjTranspose_mul,
          smul_mulVec, one_mulVec]
      have h3 := congrFun h2 j
      simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul] at h3
      rw [← h3, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hy]
      ring
    calc α * Fintype.card n * |x (Sum.inr j)| = |∑ i, H i j * x (Sum.inl i)| := by
          rw [h1, abs_neg, abs_mul, abs_mul, abs_of_pos hα, Nat.abs_cast, mul_assoc]
      _ ≤ ∑ i, |H i j * x (Sum.inl i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |x (Sum.inl i)| :=
        Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_apply_of_isHadamard hH, one_mul]

/-- In a linear dependence `(y, z) ≠ 0` of the vectors `e_i` and `α h_j` both parts are not zero. -/
theorem sum_abs_pos_of_mem_dependences (hH : H.IsHadamard) (hα : 0 < α) {x : n ⊕ n → ℝ}
    (hx : x ∈ dependences ℝ (hadamardVectors H α)) (hx0 : x ≠ 0) :
    0 < ∑ i, |x (Sum.inl i)| ∧ 0 < ∑ j, |x (Sum.inr j)| := by
  obtain ⟨h1, h2⟩ := abs_le_of_mem_dependences hH hα hx
  have hne : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hx0 (Subsingleton.elim _ _)
  have hd : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hY : 0 ≤ ∑ i, |x (Sum.inl i)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hZ : 0 ≤ ∑ j, |x (Sum.inr j)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have key : ∑ i, |x (Sum.inl i)| = 0 ∨ ∑ j, |x (Sum.inr j)| = 0 → x = 0 := by
    have hz : ∑ i, |x (Sum.inl i)| = 0 → ∑ j, |x (Sum.inr j)| = 0 := fun h =>
      Finset.sum_eq_zero fun j _ => by
        have h3 := h2 j
        rw [h] at h3
        exact le_antisymm (nonpos_of_mul_nonpos_right h3 (mul_pos hα hd)) (abs_nonneg _)
    intro h
    have hZ0 := h.elim hz id
    funext t
    rcases t with i | j
    · have h3 := h1 i
      rw [hZ0, mul_zero] at h3
      exact abs_nonpos_iff.1 h3
    · exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _).1 hZ0 j
        (Finset.mem_univ j))
  exact ⟨lt_of_le_of_ne hY fun h => hx0 (key (Or.inl h.symm)),
    lt_of_le_of_ne hZ fun h => hx0 (key (Or.inr h.symm))⟩

/-- For `2 k / d ≤ α ≤ 1 / (2 k)` the linear dependences of the vectors `e_i` and `α h_j` have no
dominant sets of `k` coordinates. -/
theorem isSpread_hadamardVectors (hH : H.IsHadamard) (hα : 0 < α)
    (h1 : 2 * k ≤ α * Fintype.card n) (h2 : 2 * k * α ≤ 1) :
    IsSpread (dependences ℝ (hadamardVectors H α)) k := by
  intro x hx hx0 I hI
  obtain ⟨hy, hz⟩ := abs_le_of_mem_dependences hH hα hx
  obtain ⟨hY, hZ⟩ := sum_abs_pos_of_mem_dependences hH hα hx hx0
  rw [Fintype.sum_sum_type]
  set Y := ∑ i, |x (Sum.inl i)|
  set Z := ∑ j, |x (Sum.inr j)|
  have hk : (0 : ℝ) ≤ 2 * k := by positivity
  have hle : ∀ t, 2 * k * |x t| ≤ max Y Z := by
    rintro (i | j)
    · calc 2 * k * |x (Sum.inl i)| ≤ 2 * k * (α * Z) := mul_le_mul_of_nonneg_left (hy i) hk
        _ = 2 * k * α * Z := by ring
        _ ≤ 1 * Z := mul_le_mul_of_nonneg_right h2 hZ.le
        _ ≤ max Y Z := by rw [one_mul]; exact le_max_right _ _
    · calc 2 * k * |x (Sum.inr j)| ≤ α * Fintype.card n * |x (Sum.inr j)| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ Y := hz j
        _ ≤ max Y Z := le_max_left _ _
  have hmax : max Y Z < Y + Z := max_lt (by linarith) (by linarith)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [Finset.card_eq_zero.1 hI, Finset.sum_empty]
    linarith
  · have hk0' : (0 : ℝ) < k := Nat.cast_pos.2 hk0
    have h3 := Finset.sum_le_card_nsmul I _ _ fun t _ => hle t
    rw [← Finset.mul_sum, hI, nsmul_eq_mul, mul_comm 2 (k : ℝ), mul_assoc] at h3
    have h4 := le_of_mul_le_mul_left h3 hk0'
    linarith

/-- For `α = 1 / √d` the linear dependences of the vectors `e_i` and `α h_j` have no dominant sets
of `k` coordinates if `k < (1 + √d) / 2`. -/
theorem isSpread_hadamardVectors_sqrt (hH : H.IsHadamard) (hn : 1 ≤ Fintype.card n)
    (hk : (k : ℝ) < (1 + √(Fintype.card n)) / 2) :
    IsSpread (dependences ℝ (hadamardVectors H (1 / √(Fintype.card n)))) k := by
  intro x hx hx0 I hI
  have hd : (0 : ℝ) < √(Fintype.card n) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hα := one_div_pos.2 hd
  obtain ⟨hy, hz⟩ := abs_le_of_mem_dependences hH hα hx
  obtain ⟨hY, hZ⟩ := sum_abs_pos_of_mem_dependences hH hα hx hx0
  have hα' : 1 / √(Fintype.card n) * (Fintype.card n : ℝ) = √(Fintype.card n) := by
    rw [one_div_mul_eq_div, Real.div_sqrt]
  rw [hα'] at hz
  rw [Fintype.sum_sum_type]
  set s := √(Fintype.card n)
  have hle : ∀ t, (1 + s) * |x t| ≤ ∑ i, |x (Sum.inl i)| + ∑ j, |x (Sum.inr j)| := by
    rintro (i | j)
    · have h1 := mul_le_mul_of_nonneg_left (hy i) hd.le
      rw [← mul_assoc, mul_one_div_cancel hd.ne', one_mul] at h1
      have h2 := Finset.single_le_sum (fun i _ => abs_nonneg (x (Sum.inl i))) (Finset.mem_univ i)
      linarith
    · have h2 := Finset.single_le_sum (fun i _ => abs_nonneg (x (Sum.inr i))) (Finset.mem_univ j)
      linarith [hz j]
  have h3 := Finset.sum_le_card_nsmul I _ _ fun t _ => hle t
  rw [← Finset.mul_sum, hI, nsmul_eq_mul] at h3
  have h4 := mul_lt_mul_of_pos_right hk (add_pos hY hZ)
  refine lt_of_mul_lt_mul_left (a := 1 + s) ?_ (by linarith)
  linarith

/-- The properties of the polytope `conv {± e_i, ± α h_j}` that follow from the condition on the
linear dependences. -/
theorem hadamardPolytope_of_isSpread (hk : 1 ≤ k) (hkn : k ≤ 2 * Fintype.card n)
    (h : IsSpread (dependences ℝ (hadamardVectors H α)) k) :
    IsPolytope (hadamardPolytope H α) ∧ -hadamardPolytope H α = hadamardPolytope H α ∧
      affineDim (hadamardPolytope H α) = Fintype.card n ∧
      ((hadamardPolytope H α).extremePoints ℝ).ncard = 4 * Fintype.card n ∧
      ∀ j ≤ k, IsCsNeighborly (hadamardPolytope H α) j := by
  have hcard : Fintype.card (n ⊕ n) = 2 * Fintype.card n := by rw [Fintype.card_sum, two_mul]
  rw [← hcard] at hkn
  refine ⟨isPolytope_csHull _, neg_csHull _, ?_, ?_, fun j hj => ?_⟩
  · rw [hadamardPolytope, affineDim_csHull, span_hadamardVectors, finrank_top,
      Module.finrank_fintype_fun_eq_card]
  · rw [hadamardPolytope, ncard_extremePoints_csHull_of_isSpread hk hkn h, hcard, ← mul_assoc]
    norm_num
  · exact isCsNeighborly_csHull_of_isSpread (hj.trans hkn) (h.mono hj hkn)

/-- The number `k = ⌊√d / 2⌋` is positive for `d ≥ 4`, and `4 k² ≤ d`. -/
theorem one_le_floor_sqrt_div_two {d : ℕ} (hd : 4 ≤ d) :
    1 ≤ ⌊√(d : ℝ) / 2⌋₊ ∧ 4 * (⌊√(d : ℝ) / 2⌋₊ : ℝ) ^ 2 ≤ d := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  constructor
  · rw [Nat.one_le_floor_iff, one_le_div two_pos]
    exact Real.le_sqrt_of_sq_le (by linarith)
  · have h1 : (⌊√(d : ℝ) / 2⌋₊ : ℝ) ≤ √(d : ℝ) / 2 := Nat.floor_le (by positivity)
    calc 4 * (⌊√(d : ℝ) / 2⌋₊ : ℝ) ^ 2 ≤ 4 * (√(d : ℝ) / 2) ^ 2 := by gcongr
      _ = (d : ℝ) := by rw [div_pow, Real.sq_sqrt (by positivity)]; ring

/-- **Neighborly centrally symmetric polytopes from Hadamard matrices**, for all factors `α` with
`2 k / d ≤ α ≤ 1 / (2 k)`, where `k = ⌊√d / 2⌋`; compare the inequalities (10) of
arXiv:math/0606748. -/
theorem isCsNeighborly_hadamardPolytope_of_le {d : ℕ} (hd : 4 ≤ d) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHadamard) {α : ℝ} (h1 : 2 * (⌊√(d : ℝ) / 2⌋₊ : ℝ) / d ≤ α)
    (h2 : α ≤ 1 / (2 * (⌊√(d : ℝ) / 2⌋₊ : ℝ))) :
    IsPolytope (hadamardPolytope H α) ∧ -hadamardPolytope H α = hadamardPolytope H α ∧
      affineDim (hadamardPolytope H α) = d ∧
      ((hadamardPolytope H α).extremePoints ℝ).ncard = 4 * d ∧
      ∀ j ≤ ⌊√(d : ℝ) / 2⌋₊, IsCsNeighborly (hadamardPolytope H α) j := by
  obtain ⟨hk, hkd⟩ := one_le_floor_sqrt_div_two hd
  set k := ⌊√(d : ℝ) / 2⌋₊
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hα : 0 < α := lt_of_lt_of_le (by positivity) h1
  have hkn : k ≤ 2 * Fintype.card (Fin d) := by
    have h3 : (k : ℝ) ≤ d := by nlinarith
    rw [Fintype.card_fin]
    have h4 : k ≤ d := by exact_mod_cast h3
    omega
  have h := hadamardPolytope_of_isSpread hk hkn (isSpread_hadamardVectors hH hα
    (by rwa [Fintype.card_fin, ← div_le_iff₀ hd0])
    (by rwa [mul_comm, ← le_div_iff₀ (by positivity)]))
  rwa [Fintype.card_fin] at h

/-- **Theorem 1 of arXiv:math/0606748.** Let `H` be a Hadamard matrix of order `d ≥ 4` with the
columns `h_1, …, h_d`, and let `k = ⌊√d / 2⌋`. The convex hull of the points `± e_i` and
`± h_j / (2 k)` is a centrally symmetric polytope of dimension `d` with `4 d` vertices. It is
`k`-neighborly: every set of `k` vertices, no two of which are antipodes, is the vertex set of a
face. This is the case `j = k` of the last statement; smaller sets of vertices have the same
property. -/
theorem isCsNeighborly_hadamardPolytope {d : ℕ} (hd : 4 ≤ d) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHadamard) {P : Set (Fin d → ℝ)}
    (hP : P = hadamardPolytope H (1 / (2 * (⌊√(d : ℝ) / 2⌋₊ : ℝ)))) :
    IsPolytope P ∧ -P = P ∧ affineDim P = d ∧ (P.extremePoints ℝ).ncard = 4 * d ∧
      ∀ j ≤ ⌊√(d : ℝ) / 2⌋₊, IsCsNeighborly P j := by
  subst hP
  obtain ⟨hk, hkd⟩ := one_le_floor_sqrt_div_two hd
  have hk' : (1 : ℝ) ≤ ⌊√(d : ℝ) / 2⌋₊ := by exact_mod_cast hk
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨h1, h2, h3, h4, h5⟩ := isCsNeighborly_hadamardPolytope_of_le hd hH
    (α := 1 / (2 * (⌊√(d : ℝ) / 2⌋₊ : ℝ)))
    (by rw [div_le_div_iff₀ hd0 (by positivity)]; nlinarith) le_rfl
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **The infinite series of polytopes** of arXiv:math/0606748: for every `d = 2 ^ e` with `e ≥ 2`
Sylvester's Hadamard matrix of order `d` gives a `⌊√d / 2⌋`-neighborly centrally symmetric
polytope of dimension `d` with `4 d` vertices. -/
theorem isCsNeighborly_hadamardPolytope_sylvesterMatrix {e d : ℕ} (he : 2 ≤ e) (hd : d = 2 ^ e)
    {P : Set (Fin (2 ^ e) → ℝ)}
    (hP : P = hadamardPolytope (sylvesterMatrix e) (1 / (2 * (⌊√(d : ℝ) / 2⌋₊ : ℝ)))) :
    IsPolytope P ∧ -P = P ∧ affineDim P = d ∧ (P.extremePoints ℝ).ncard = 4 * d ∧
      ∀ j ≤ ⌊√(d : ℝ) / 2⌋₊, IsCsNeighborly P j := by
  subst hd
  exact isCsNeighborly_hadamardPolytope (le_trans (by norm_num) (Nat.pow_le_pow_right two_pos he))
    (isHadamard_sylvesterMatrix e) hP

/-- **A larger range of neighborliness.** Let `H` be a Hadamard matrix of order `d ≥ 1`. For
`1 ≤ k < (1 + √d) / 2` the convex hull of the points `± e_i` and `± h_j / √d` is a centrally
symmetric polytope of dimension `d` with `4 d` vertices, and it is `j`-neighborly for all `j ≤ k`.
For `d = 12` this holds with `k = 2`, while `⌊√d / 2⌋ = 1`. -/
theorem isCsNeighborly_hadamardPolytope_sqrt {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHadamard) {k : ℕ} (hk : 1 ≤ k) (hkd : (k : ℝ) < (1 + √(d : ℝ)) / 2)
    {P : Set (Fin d → ℝ)} (hP : P = hadamardPolytope H (1 / √(d : ℝ))) :
    IsPolytope P ∧ -P = P ∧ affineDim P = d ∧ (P.extremePoints ℝ).ncard = 4 * d ∧
      ∀ j ≤ k, IsCsNeighborly P j := by
  subst hP
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : 1 < √(d : ℝ) := by linarith
  have hd1 : (1 : ℝ) < d := by
    rwa [Real.lt_sqrt zero_le_one, one_pow] at hs
  have hd : 1 ≤ d := by exact_mod_cast hd1.le
  have hkn : k ≤ 2 * Fintype.card (Fin d) := by
    have h1 : √(d : ℝ) ≤ d := by
      nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) d)]
    have h2 : (k : ℝ) ≤ 2 * d := by linarith
    rw [Fintype.card_fin]
    exact_mod_cast h2
  have h := hadamardPolytope_of_isSpread hk hkn (isSpread_hadamardVectors_sqrt hH
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]))
  rwa [Fintype.card_fin] at h

end TopComb.Polytopes
