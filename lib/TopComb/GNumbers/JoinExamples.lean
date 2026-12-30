module

public import TopComb.GNumbers.AffineStresses
public import TopComb.GNumbers.JoinPolytopes
import TopComb.GNumbers.JoinSocles

/-!
# Faces that are not in the support of an affine stress

Let `m ≥ 1`, and let `P` be the simplicial polytope of dimension `4 m + 2` with the vertices
`e_1, …, e_{2m}, -∑ e_i; e_{2m+1}, …, e_{4m}, -∑ e_i; e_{4m+1}, e_{4m+2}, -∑ e_i`, where each sum is
over the unit vectors of its group. Its boundary complex is the join
`∂σ^{2m} * ∂σ^{2m} * ∂σ^2`, which is in the class `S(2m, 4m + 1)`.

* `TopComb.GNumbers.Participates ω τ`: the set `τ` is contained in the support of a monomial of `ω`.
* `TopComb.GNumbers.not_participates_joinVertex`: **no set `F ∪ G ∪ {z}` with `m` vertices `F` in
  the first group, `m` vertices `G` in the second group and a vertex `z` in the third group
  participates in an affine stress of `(∂P, p)`**, for the natural embedding `p`.
* `TopComb.GNumbers.exists_polytope_face_not_participates`: **Corollary 6.11 of arXiv:2604.16905.**

In the quotient of the face ring of `∂P` by the linear forms of the embedding the variables of each
group are equal. For the three classes `y_1, y_2, y_3` the relations are
`y_1 ^ (2m+1) = y_2 ^ (2m+1) = y_3 ^ 3 = 0` and `(2m+1) (y_1 + y_2) + 3 y_3 = 0`. They imply
`y_1 ^ m y_2 ^ m y_3 = 0` (`TopComb.GNumbers.pow_mul_pow_mul_eq_zero`). Hence the monomials that are
divisible by the product of the variables of `F ∪ G ∪ {z}` do not occur in the affine stresses.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.GTheorem TopComb.Polytope Convex Finset
open Module (finrank)

namespace TopComb.GNumbers

/-! ### The relation in the quotient ring -/

section Relation

variable {R : Type*} [CommRing R]

theorem exists_add_pow_succ_eq (s y : R) (k : ℕ) :
    ∃ r, (s + y) ^ (k + 1) = y ^ (k + 1) + (k + 1) * s * y ^ k + s ^ 2 * r := by
  induction k with
  | zero => exact ⟨0, by simp; ring⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨(k + 1) * y ^ k + (s + y) * r, by rw [pow_succ, hr]; push_cast; ring⟩

theorem exists_two_mul_add_pow_eq (s y : R) (k : ℕ) :
    ∃ r, 2 * (s + y) ^ (k + 2) = 2 * y ^ (k + 2) + 2 * (k + 2) * s * y ^ (k + 1) +
      (k + 2) * (k + 1) * s ^ 2 * y ^ k + s ^ 3 * r := by
  induction k with
  | zero => exact ⟨0, by simp; ring⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨(k + 2) * (k + 1) * y ^ k + (s + y) * r, ?_⟩
    rw [show k + 1 + 2 = k + 2 + 1 by omega, pow_succ, ← mul_assoc, hr]
    push_cast
    ring

theorem eq_zero_of_natCast_mul_eq_zero [Algebra ℝ R] {n : ℕ} (hn : n ≠ 0) {x : R}
    (h : (n : R) * x = 0) : x = 0 := by
  have h1 : ((n : ℝ)⁻¹ * (n : ℝ)) = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn)
  calc x = algebraMap ℝ R ((n : ℝ)⁻¹ * n) * x := by rw [h1, map_one, one_mul]
    _ = algebraMap ℝ R (n : ℝ)⁻¹ * ((n : R) * x) := by rw [map_mul, map_natCast, mul_assoc]
    _ = 0 := by rw [h, mul_zero]

/-- **The relation.** If `y_1 ^ (2m+1) = y_2 ^ (2m+1) = 0`, `y_3 ^ 3 = 0` and
`(2m+1) (y_1 + y_2) + 3 y_3 = 0` in an algebra over the real numbers, `m ≥ 1`, then
`y_1 ^ m y_2 ^ m y_3 = 0`. -/
theorem pow_mul_pow_mul_eq_zero [Algebra ℝ R] {m : ℕ} (hm : 1 ≤ m) {y₁ y₂ y₃ : R}
    (h1 : y₁ ^ (2 * m + 1) = 0) (h2 : y₂ ^ (2 * m + 1) = 0) (h3 : y₃ ^ 3 = 0)
    (h : ((2 * m + 1 : ℕ) : R) * (y₁ + y₂) + 3 * y₃ = 0) : y₁ ^ m * y₂ ^ m * y₃ = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let s := y₁ + y₂
  have hs : s ^ 3 = 0 := by
    refine eq_zero_of_natCast_mul_eq_zero (n := (2 * (n + 1) + 1) ^ 3) (by positivity) ?_
    have h4 : ((2 * (n + 1) + 1 : ℕ) : R) * s = -(3 * y₃) := eq_neg_of_add_eq_zero_left h
    rw [Nat.cast_pow, ← mul_pow, h4]
    linear_combination (-27 : R) * h3
  have hy : y₂ = s + -y₁ := by simp [s]
  -- the coefficient of the expansion of `(s - y₁) ^ (2 n + 3)` in powers of `s`
  have h5 : s * (-y₁) ^ (2 * n + 2) + (n + 1) * s ^ 2 * (-y₁) ^ (2 * n + 1) = 0 := by
    obtain ⟨r, hr⟩ := exists_two_mul_add_pow_eq s (-y₁) (2 * n + 1)
    rw [← hy, show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega, h2, hs, neg_pow y₁ (2 * (n + 1) + 1),
      h1] at hr
    refine eq_zero_of_natCast_mul_eq_zero (n := 2 * (2 * n + 3)) (by omega) ?_
    push_cast at hr ⊢
    linear_combination -hr
  have h6 : y₁ ^ (n + 1) * y₂ ^ (n + 1) * s = 0 := by
    obtain ⟨r, hr⟩ := exists_add_pow_succ_eq s (-y₁) n
    have h7 : y₁ ^ (n + 1) = (-1) ^ (n + 1) * (-y₁) ^ (n + 1) := by
      rw [← mul_pow, neg_one_mul, neg_neg]
    rw [hy, hr, h7]
    linear_combination (-1) ^ (n + 1) * h5 + (-1) ^ (n + 1) * (-y₁) ^ (n + 1) * r * hs
  refine eq_zero_of_natCast_mul_eq_zero (n := 3) (by norm_num) ?_
  push_cast
  have h8 : ((2 * (n + 1) + 1 : ℕ) : R) * s + 3 * y₃ = 0 := h
  linear_combination y₁ ^ (n + 1) * y₂ ^ (n + 1) * h8 - ((2 * (n + 1) + 1 : ℕ) : R) * h6

end Relation

/-! ### The variables of a group are equal in the quotient -/

section Variables

variable {a b c d : ℕ}

theorem X_sub_X_mem_affineIdeal {ι : Type*} [Fintype ι] {L : PreAbstractSimplicialComplex ι}
    {p : ι → EuclideanSpace ℝ (Fin d)} {v w : ι}
    (l : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : r ≠ 0) (hv : l (p v) = r)
    (hw : l (p w) = -r) (h : ∀ x, x ≠ v → x ≠ w → l (p x) = 0) :
    (MvPolynomial.X v - MvPolynomial.X w : MvPolynomial ι ℝ) ∈ affineIdeal L p := by
  classical
  have h1 := sum_mem_affineIdeal (L := L) (p := p) l.toLinearMap 0
  have hvw : v ≠ w := by
    rintro rfl
    exact hr (by linarith)
  have h2 : ∑ x, C (l.toLinearMap (p x) + 0) * MvPolynomial.X x =
      C r * (MvPolynomial.X v - MvPolynomial.X w : MvPolynomial ι ℝ) := by
    rw [← Finset.sum_subset (subset_univ {v, w}) (fun x _ hx => ?_), Finset.sum_pair hvw]
    · change C (l (p v) + 0) * _ + C (l (p w) + 0) * _ = _
      rw [hv, hw, add_zero, add_zero, C_neg]
      ring
    · rw [mem_insert, mem_singleton, not_or] at hx
      change C (l (p x) + 0) * _ = _
      rw [h x hx.1 hx.2, add_zero, C_0, zero_mul]
  rw [h2] at h1
  have h3 := (affineIdeal L p).mul_mem_left (C r⁻¹) h1
  rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hr, C_1, one_mul] at h3

/-- In the quotient ring of `joinVertex d a b c` all variables of the first group are equal. -/
theorem X_inl_sub_mem (hd : d + 3 = a + b + c) (hb : 1 ≤ b) (hc : 1 ≤ c) (x x' : Fin a) :
    (MvPolynomial.X (.inl x) - MvPolynomial.X (.inl x') :
      MvPolynomial (Fin a ⊕ Fin b ⊕ Fin c) ℝ) ∈
        affineIdeal (joinBoundary a b c) (joinVertex d a b c) := by
  by_cases hx : x = x'
  · rw [hx, sub_self]
    exact Ideal.zero_mem _
  have ha : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt x.pos)
  have := x.pos
  refine X_sub_X_mem_affineIdeal (blockFunctional d 0 x - blockFunctional d 0 x') ha ?_ ?_ ?_
  · rw [sub_apply, joinVertex, blockFunctional_blockVertex (by omega),
      blockFunctional_blockVertex (by omega), ite_eq_left rfl, ite_eq_right (Ne.symm hx)]
    ring
  · rw [sub_apply, joinVertex, blockFunctional_blockVertex (by omega),
      blockFunctional_blockVertex (by omega), ite_eq_left rfl, ite_eq_right hx]
    ring
  · rintro (y | y | y) h1 h2
    · rw [sub_apply, joinVertex, blockFunctional_blockVertex (by omega),
        blockFunctional_blockVertex (by omega), ite_eq_right fun h : x = y => h1 (h ▸ rfl),
        ite_eq_right fun h : x' = y => h2 (h ▸ rfl)]
      ring
    all_goals rw [sub_apply, joinVertex, blockFunctional_blockVertex_of_disjoint (by omega),
      blockFunctional_blockVertex_of_disjoint (by omega), sub_zero]

/-- In the quotient ring of `joinVertex d a b c` all variables of the second group are equal. -/
theorem X_inr_inl_sub_mem (hd : d + 3 = a + b + c) (ha : 1 ≤ a) (hc : 1 ≤ c) (y y' : Fin b) :
    (MvPolynomial.X (.inr (.inl y)) - MvPolynomial.X (.inr (.inl y')) :
      MvPolynomial (Fin a ⊕ Fin b ⊕ Fin c) ℝ) ∈
        affineIdeal (joinBoundary a b c) (joinVertex d a b c) := by
  by_cases hy : y = y'
  · rw [hy, sub_self]
    exact Ideal.zero_mem _
  have hb : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt y.pos)
  have := y.pos
  refine X_sub_X_mem_affineIdeal (blockFunctional d (a - 1) y - blockFunctional d (a - 1) y') hb
    ?_ ?_ ?_
  · rw [sub_apply, joinVertex, blockFunctional_blockVertex (by omega),
      blockFunctional_blockVertex (by omega), ite_eq_left rfl, ite_eq_right (Ne.symm hy)]
    ring
  · rw [sub_apply, joinVertex, blockFunctional_blockVertex (by omega),
      blockFunctional_blockVertex (by omega), ite_eq_left rfl, ite_eq_right hy]
    ring
  · rintro (x | x | x) h1 h2
    · rw [sub_apply, joinVertex, blockFunctional_blockVertex_of_disjoint (by omega),
        blockFunctional_blockVertex_of_disjoint (by omega), sub_zero]
    · rw [sub_apply, joinVertex, blockFunctional_blockVertex (by omega),
        blockFunctional_blockVertex (by omega), ite_eq_right fun h : y = x => h1 (h ▸ rfl),
        ite_eq_right fun h : y' = x => h2 (h ▸ rfl)]
      ring
    · rw [sub_apply, joinVertex, blockFunctional_blockVertex_of_disjoint (by omega),
        blockFunctional_blockVertex_of_disjoint (by omega), sub_zero]

/-- In the quotient ring of `joinVertex d a b c` all variables of the third group are equal. -/
theorem X_inr_inr_sub_mem (hd : d + 3 = a + b + c) (ha : 1 ≤ a) (hb : 1 ≤ b) (z z' : Fin c) :
    (MvPolynomial.X (.inr (.inr z)) - MvPolynomial.X (.inr (.inr z')) :
      MvPolynomial (Fin a ⊕ Fin b ⊕ Fin c) ℝ) ∈
        affineIdeal (joinBoundary a b c) (joinVertex d a b c) := by
  by_cases hz : z = z'
  · rw [hz, sub_self]
    exact Ideal.zero_mem _
  have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt z.pos)
  have := z.pos
  refine X_sub_X_mem_affineIdeal (blockFunctional d (a - 1 + (b - 1)) z -
    blockFunctional d (a - 1 + (b - 1)) z') hc ?_ ?_ ?_
  · rw [sub_apply, joinVertex, blockFunctional_blockVertex (by omega),
      blockFunctional_blockVertex (by omega), ite_eq_left rfl, ite_eq_right (Ne.symm hz)]
    ring
  · rw [sub_apply, joinVertex, blockFunctional_blockVertex (by omega),
      blockFunctional_blockVertex (by omega), ite_eq_left rfl, ite_eq_right hz]
    ring
  · rintro (x | x | x) h1 h2
    · rw [sub_apply, joinVertex, blockFunctional_blockVertex_of_disjoint (by omega),
        blockFunctional_blockVertex_of_disjoint (by omega), sub_zero]
    · rw [sub_apply, joinVertex, blockFunctional_blockVertex_of_disjoint (by omega),
        blockFunctional_blockVertex_of_disjoint (by omega), sub_zero]
    · rw [sub_apply, joinVertex, blockFunctional_blockVertex (by omega),
        blockFunctional_blockVertex (by omega), ite_eq_right fun h : z = x => h1 (h ▸ rfl),
        ite_eq_right fun h : z' = x => h2 (h ▸ rfl)]
      ring

end Variables

/-! ### Participation in stresses -/

section Participation

variable {ι R : Type*} [CommSemiring R]

/-- The set `τ` **participates** in the polynomial `ω` if it is contained in the support of a
monomial of `ω` with nonzero coefficient, Section 3.1 of arXiv:2604.16905. The support of a stress
consists of the faces that participate in it. -/
def Participates (ω : MvPolynomial ι R) (τ : Finset ι) : Prop :=
  ∃ μ : ι →₀ ℕ, ω.coeff μ ≠ 0 ∧ τ ⊆ μ.support

/-- If the product of the variables of `τ` is in the ideal, then `τ` does not participate in the
stresses. -/
theorem not_participates_of_prod_mem {κ K : Type*} [Fintype ι] [Field K] [CharZero K]
    {L : PreAbstractSimplicialComplex ι} {A : κ → ι → K} {τ : Finset ι}
    (h : ∏ v ∈ τ, (MvPolynomial.X v : MvPolynomial ι K) ∈ faceFormIdeal L A) {i : ℕ}
    {ω : MvPolynomial ι K} (hω : ω ∈ affineStress L A i) : ¬ Participates ω τ := by
  rintro ⟨μ, hμ, hτ⟩
  refine hμ (coeff_eq_zero_of_monomial_mem hω ?_)
  exact Ideal.mem_of_dvd _ (prod_X_dvd_monomial hτ) h

/-- **Faces outside the supports of the stresses.** Let `m ≥ 1` and `p = joinVertex (4m+2) (2m+1)
(2m+1) 3`. No set of `m` vertices of the first group, `m` vertices of the second group and one
vertex of the third group participates in an affine stress of `(∂σ^{2m} * ∂σ^{2m} * ∂σ^2, p)`. -/
theorem not_participates_joinVertex {m : ℕ} (hm : 1 ≤ m) {F G : Finset (Fin (2 * m + 1))}
    (hF : F.card = m) (hG : G.card = m) (z : Fin 3) {i : ℕ}
    {ω : MvPolynomial (Fin (2 * m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin 3) ℝ}
    (hω : ω ∈ affineStress (joinBoundary (2 * m + 1) (2 * m + 1) 3)
      (affineRows (joinVertex (4 * m + 2) (2 * m + 1) (2 * m + 1) 3)) i) :
    ¬ Participates ω (F.disjSum (G.disjSum {z})) := by
  refine not_participates_of_prod_mem ?_ hω
  set I := affineIdeal (joinBoundary (2 * m + 1) (2 * m + 1) 3)
    (joinVertex (4 * m + 2) (2 * m + 1) (2 * m + 1) 3)
  let q := Ideal.Quotient.mk I
  let y₁ := q (MvPolynomial.X (.inl 0))
  let y₂ := q (MvPolynomial.X (.inr (.inl 0)))
  let y₃ := q (MvPolynomial.X (.inr (.inr 0)))
  have h1 (x) : q (MvPolynomial.X (.inl x)) = y₁ :=
    Ideal.Quotient.eq.mpr (X_inl_sub_mem (by omega) (by omega) (by omega) x 0)
  have h2 (y) : q (MvPolynomial.X (.inr (.inl y))) = y₂ :=
    Ideal.Quotient.eq.mpr (X_inr_inl_sub_mem (by omega) (by omega) (by omega) y 0)
  have h3 (z) : q (MvPolynomial.X (.inr (.inr z))) = y₃ :=
    Ideal.Quotient.eq.mpr (X_inr_inr_sub_mem (by omega) (by omega) (by omega) z 0)
  have hblock (j : Fin 3) : ∏ v ∈ joinBlock (2 * m + 1) (2 * m + 1) 3 j,
      q (MvPolynomial.X v) = 0 := by
    rw [← map_prod]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (prod_X_mem_faceFormIdeal fun h => ?_)
    exact (mem_augFaces_joinBoundary_iff_forall (by omega) (by omega) (by omega)).mp h j subset_rfl
  have h4 : y₁ ^ (2 * m + 1) = 0 := by simpa [joinBlock, h1] using hblock 0
  have h5 : y₂ ^ (2 * m + 1) = 0 := by simpa [joinBlock, h2] using hblock 1
  have h6 : y₃ ^ 3 = 0 := by simpa [joinBlock, h3] using hblock 2
  have h7 : ((2 * m + 1 : ℕ) : _ ⧸ I) * (y₁ + y₂) + 3 * y₃ = 0 := by
    have h8 := Ideal.Quotient.eq_zero_iff_mem.mpr (sum_mem_affineIdeal
      (L := joinBoundary (2 * m + 1) (2 * m + 1) 3)
      (p := joinVertex (4 * m + 2) (2 * m + 1) (2 * m + 1) 3) 0 1)
    change q _ = 0 at h8
    simp only [LinearMap.zero_apply, zero_add, C_1, one_mul] at h8
    rw [map_sum, Fintype.sum_sum_type, Fintype.sum_sum_type] at h8
    simp only [h1, h2, h3, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h8
    push_cast at h8 ⊢
    linear_combination h8
  refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
  change q _ = 0
  rw [map_prod, Finset.prod_disjSum, Finset.prod_disjSum, prod_singleton]
  simp only [h1, h2, h3, prod_const, hF, hG]
  rw [← mul_assoc]
  exact pow_mul_pow_mul_eq_zero hm h4 h5 h6 h7

/-- **Corollary 6.11 of arXiv:2604.16905.** For every `m ≥ 1` there is a simplicial polytope `P` of
dimension `4 m + 2` in `ℝ^{4m+2}`, with the origin in its interior, whose boundary complex is a
sphere in the class `S(2m, 4m + 1)`, and a face `τ` of `P` of dimension `2 m`, with `2 m + 1`
vertices, that does not participate in any affine `(2m+1)`-stress for the natural embedding. The
space of the affine `(2m+1)`-stresses has dimension one, so that there are nonzero stresses. The
polytope is the polytope with the vertices `joinVertex (4m+2) (2m+1) (2m+1) 3`, and `L` is the join
`∂σ^{2m} * ∂σ^{2m} * ∂σ^2`. -/
theorem exists_polytope_face_not_participates {m : ℕ} (hm : 1 ≤ m) :
    ∃ (L : PreAbstractSimplicialComplex (Fin (2 * m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin 3))
      (P : Set (EuclideanSpace ℝ (Fin (4 * m + 2))))
      (p : Fin (2 * m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin 3 → EuclideanSpace ℝ (Fin (4 * m + 2))),
      IsNaturalEmbedding L P p ∧ 0 ∈ interior P ∧
      IsSphereInClass (ZMod 2) (2 * m) (4 * m + 1) L ∧
      finrank ℝ (affineStress L (affineRows p) (2 * m + 1)) = 1 ∧
      ∃ τ ∈ L, τ.card = 2 * m + 1 ∧
        ∀ ω ∈ affineStress L (affineRows p) (2 * m + 1), ¬ Participates ω τ := by
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin (2 * m + 1)), F.card = m := by
    obtain ⟨F, -, hF⟩ := Finset.exists_subset_card_eq
      (s := (univ : Finset (Fin (2 * m + 1)))) (n := m) (by simp; omega)
    exact ⟨F, hF⟩
  refine ⟨joinBoundary (2 * m + 1) (2 * m + 1) 3, _,
    joinVertex (4 * m + 2) (2 * m + 1) (2 * m + 1) 3,
    isNaturalEmbedding_joinVertex (by omega) (by omega) (by omega) (by omega),
    zero_mem_interior_joinPolytope (by omega) (by omega) (by omega) (by omega),
    isSphereInClass_joinBoundary _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), ?_, F.disjSum (F.disjSum {0}), ?_, ?_, fun ω hω =>
        not_participates_joinVertex hm hF hF 0 hω⟩
  · rw [finrank_affineStress]
    exact ((isNaturalEmbedding_joinVertex (by omega) (by omega) (by omega)
      (by omega)).hasFacetFunctionals (by omega) (by omega) (by omega)
        (by omega)).finrank_quotientPiece_middle (by omega) (by omega)
  · have hex : ∃ x, x ∉ F := by
      by_contra! h
      rw [eq_univ_iff_forall.mpr h, card_univ, Fintype.card_fin] at hF
      omega
    obtain ⟨x, hx⟩ := hex
    rw [mem_joinBoundary (by omega) (by omega) (by omega)]
    exact ⟨⟨.inr (.inr 0), by simp⟩, ⟨x, by simpa using hx⟩, ⟨x, by simpa using hx⟩, ⟨1, by simp⟩⟩
  · rw [card_disjSum, card_disjSum, card_singleton, hF]
    omega

end Participation

end TopComb.GNumbers
