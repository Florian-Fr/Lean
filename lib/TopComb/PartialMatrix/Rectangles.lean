module

public import TopComb.PartialMatrix.Completion

/-!
# The smallest rank of a completion and the ranks of rectangles

Let `X` be a partial matrix with labels in finitely many classes, with exactly `r i` and `s i`
labels of the class `i` in every row and in every column. Let `D(X)` be the largest rank of a
completely prescribed rectangle, `q = ∏ i, (r i + s i).choose (r i)`, and `e = ∑ i, r i * s i`.

* `rectangle_bounds`: the smallest rank `μ` of a completion over any extension field satisfies
  `D(X) ≤ μ ≤ 2 * q * (2 * e + 1) ^ (∑ i, r i + ∑ i, s i) * D(X)`.
* `rectangle_bounds_infinite`: the same bounds for completions over an infinite field `F` itself.
* `random_specialization`: if the labels are replaced by independent uniformly random elements
  of a set `Q` of `2 * e + 1` elements of an extension field, then with probability at least `1/3`
  the rank of the matrix of products is at least a quarter of its generic rank.
* `random_estimate`: with this probability the rank `ρ` of the specialized matrix satisfies
  `ρ ≤ q * μ` and `μ ≤ 4 * q * ρ`. The first inequality holds for every specialization.
-/

@[expose] public section

open scoped BigOperators
open Matrix TopComb.DisjointRank

namespace TopComb.PartialMatrix

/-- The multiplicity form of the Schwartz–Zippel lemma of Dvir, Kopparty, Saraf, and Sudan: the
sum of the multiplicities of a nonzero polynomial in `k + 1` variables over the grid `Q ^ (k + 1)`
is at most the degree times `|Q| ^ k`. The multiplicity `Multiplicity.mult P c` is the lowest
degree of a monomial with nonzero coefficient in the translate of `P` by `c`. -/
theorem sum_multiplicity_le {F : Type*} [Field F] {k : ℕ} (P : MvPolynomial (Fin (k + 1)) F)
    (hP : P ≠ 0) (Q : Finset F) :
    ∑ c : Fin (k + 1) → Q, Multiplicity.mult P (fun i => (c i : F)) ≤
      P.totalDegree * Q.card ^ k := by
  rcases Q.eq_empty_or_nonempty with rfl | hQ
  · rw [Fintype.sum_eq_zero _ fun c => absurd (c 0).2 (Finset.notMem_empty _)]
    exact Nat.zero_le _
  · refine Nat.le_of_mul_le_mul_left ?_ (Finset.card_pos.mpr hQ)
    refine (Multiplicity.grid_mult_sum_le P hP Q).trans_eq ?_
    ring

namespace LabeledPartialMatrix
variable {F L ι m n : Type*} [DecidableEq ι] [Fintype ι] [Fintype m] [Fintype n] [Field F]
variable (X : LabeledPartialMatrix F L ι m n)

/-- If the variables take values in a finite set `Q`, then the rank of the matrix of products is
at most the number of types of rows and columns times the largest rank of a rectangle. -/
theorem mask_rank_le_rectangle {E : Type*} [Field E] [Algebra F E] (Q : Finset E) (c : L → Q) :
    (X.mask fun a => (c a : E)).rank ≤
      Q.card ^ (∑ i, X.r i + ∑ i, X.s i) * X.maxRectangleRank := by
  classical
  let ρ (x : m) (p : Σ i, Fin (X.r i)) : Q := c (X.rowTuple x p.1 p.2)
  let κ (y : n) (p : Σ i, Fin (X.s i)) : Q := c (X.colTuple y p.1 p.2)
  let w (p : (Σ i, Fin (X.r i)) → Q) (q : (Σ i, Fin (X.s i)) → Q) : E :=
    ∏ i, ∏ j, ∏ k, ((p ⟨i, j⟩ : E) - (q ⟨i, k⟩ : E))
  have hD (p) (q) (hw : w p q ≠ 0) :
      ((X.zeroFill.map (algebraMap F E)).submatrix (fun i : {i // ρ i = p} => i.val)
        (fun j : {j // κ j = q} => j.val)).rank ≤ X.maxRectangleRank := by
    rw [Matrix.submatrix_map, rank_map]
    refine X.submatrix_rank_le _ _ fun x y => (X.prescribed_iff _ _).mpr fun i j k h => hw ?_
    refine Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ j)
      (Finset.prod_eq_zero (Finset.mem_univ k) ?_))
    have hi : c (X.rowTuple x.1 i j) = p ⟨i, j⟩ := congrFun x.2 ⟨i, j⟩
    have hj : c (X.colTuple y.1 i k) = q ⟨i, k⟩ := congrFun y.2 ⟨i, k⟩
    rw [← hi, ← hj, h, sub_self]
  have hh := rank_type_blocks_le (X.zeroFill.map (algebraMap F E)) ρ κ w _ hD
  have he : (X.mask fun a => (c a : E)) =
      fun x y => w (ρ x) (κ y) * X.zeroFill.map (algebraMap F E) x y := by
    ext x y
    rw [mask_apply, mul_comm]
    rfl
  rw [he]
  simpa [Fintype.card_fun, pow_add] using hh

section Polynomial
variable (E : Type*) [Field E] [Algebra F E] {N : ℕ} (e : L ≃ Fin N)

/-- The matrix of products over the polynomial ring in numbered variables. -/
noncomputable def polynomialMask : Matrix m n (MvPolynomial (Fin N) E) :=
  fun x y => MvPolynomial.C (algebraMap F E (X.zeroFill x y)) * ∏ i, ∏ j, ∏ k,
    (MvPolynomial.X (e (X.rowTuple x i j)) - MvPolynomial.X (e (X.colTuple y i k)))

omit [Fintype m] [Fintype n] in
lemma polynomialMask_degree (x : m) (y : n) :
    (X.polynomialMask E e x y).totalDegree ≤ X.degree := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _j : Fin (X.r i), X.s i := Finset.sum_le_sum fun j _ => by
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        calc _ ≤ ∑ _k : Fin (X.s i), 1 := Finset.sum_le_sum fun k _ =>
              (MvPolynomial.totalDegree_sub _ _).trans (by simp)
          _ = X.s i := by simp
    _ = X.r i * X.s i := by simp

omit [Fintype m] [Fintype n] in
lemma polynomialMask_eval (c : Fin N → E) :
    (X.polynomialMask E e).map (MvPolynomial.eval c) = X.mask fun a => c (e a) := by
  ext x y
  simp [polynomialMask, mask_apply, map_prod, map_sub]

omit [Fintype m] in
lemma polynomialMask_genericRank [Fintype m] :
    Multiplicity.genericRank (X.polynomialMask E e) = X.generic.rank := by
  let f : GenericField F L →+* GenericField E (Fin N) :=
    (genericRename e).comp (genericMap (algebraMap F E))
  let c : Algebra F (GenericField E (Fin N)) :=
    ((algebraMap E (GenericField E (Fin N))).comp (algebraMap F E)).toAlgebra
  have hf (c : F) : f (algebraMap F _ c) = algebraMap E _ (algebraMap F E c) := by
    rw [RingHom.comp_apply, genericMap_base, genericRename_base]
  have hv (a : L) : f (genericVar F L a) = genericVar E _ (e a) := by
    rw [RingHom.comp_apply, genericMap_var, genericRename_var]
  have hm : X.generic.map f = (X.polynomialMask E e).map
      (algebraMap (MvPolynomial (Fin N) E) (GenericField E (Fin N))) := by
    refine (X.mask_map f hf _).trans ?_
    ext x y
    rw [mask_apply, Matrix.map_apply, polynomialMask, map_mul]
    simp only [map_prod, map_sub]
    congr 1
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ =>
      Finset.prod_congr rfl fun k _ => ?_
    exact congrArg₂ _ (hv _) (hv _)
  rw [← rank_map f, hm]
  rfl

end Polynomial

section Grid
variable [Fintype L] {E : Type*} [Field E] [Algebra F E]

/-- A specialization of the variables does not increase the rank of the matrix of products. -/
theorem mask_rank_le_generic (c : L → E) : (X.mask c).rank ≤ X.generic.rank := by
  let e := Fintype.equivFin L
  have := Multiplicity.eval_rank_le_generic (X.polynomialMask E e) fun i => c (e.symm i)
  rw [polynomialMask_eval, polynomialMask_genericRank] at this
  simpa using this

/-- If `Q` has more than twice as many elements as the degree of the entries, then there is a
specialization with values in `Q` that has at least half of the generic rank. -/
theorem exists_mask_half_rank (Q : Finset E) (hQ : 2 * X.degree < Q.card) :
    ∃ c : L → Q, X.generic.rank ≤ 2 * (X.mask fun a => (c a : E)).rank := by
  let e := Fintype.equivFin L
  obtain ⟨c, hc⟩ := Multiplicity.exists_grid_half_rank (X.polynomialMask E e) X.degree
    (X.polynomialMask_degree E e) Q hQ
  rw [polynomialMask_eval, polynomialMask_genericRank] at hc
  exact ⟨fun a => c (e a), hc⟩

open Classical in
/-- The sum of the rank deficiencies over all specializations with values in `Q`. -/
theorem sum_rank_deficiency_le (Q : Finset E) :
    Q.card * ∑ c : L → Q, (X.generic.rank - (X.mask fun a => (c a : E)).rank) ≤
      X.generic.rank * X.degree * Q.card ^ Fintype.card L := by
  let e := Fintype.equivFin L
  have h := Multiplicity.grid_rank_deficiency_sum_le (X.polynomialMask E e) X.degree
    (X.polynomialMask_degree E e) Q
  simp only [polynomialMask_eval, polynomialMask_genericRank] at h
  convert h using 2
  exact Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun c => by simp

/-- The rank of the matrix `Y` is bounded in terms of the largest rank of a rectangle. -/
theorem generic_rank_le_rectangle : X.generic.rank ≤
    2 * (2 * X.degree + 1) ^ (∑ i, X.r i + ∑ i, X.s i) * X.maxRectangleRank := by
  classical
  let Q : Finset (GenericField F ℕ) :=
    Finset.univ.image fun i : Fin (2 * X.degree + 1) => genericVar F ℕ i.val
  have hQ : Q.card = 2 * X.degree + 1 := by
    have hi : Function.Injective fun i : Fin (2 * X.degree + 1) => genericVar F ℕ i.val :=
      (genericVar_injective F ℕ).comp Fin.val_injective
    unfold Q
    rw [Finset.card_image_of_injective _ hi]
    simp
  obtain ⟨c, hc⟩ := X.exists_mask_half_rank Q (by omega)
  have := X.mask_rank_le_rectangle Q c
  rw [hQ] at this
  calc _ ≤ _ := hc
    _ ≤ _ := Nat.mul_le_mul_left 2 this
    _ = _ := by ring

/-- The upper bound for a completion over the field of rational functions in the labels. -/
theorem exists_completion_rectangle : ∃ Z : Matrix m n (FractionRing (MvPolynomial L F)),
    X.IsCompletion Z ∧ Z.rank ≤ 2 * X.factor *
      (2 * X.degree + 1) ^ (∑ i, X.r i + ∑ i, X.s i) * X.maxRectangleRank := by
  obtain ⟨Z, hZ, hr⟩ := X.exists_completion_generic
  refine ⟨Z, hZ, hr.trans ?_⟩
  calc _ ≤ _ := Nat.mul_le_mul_left _ X.generic_rank_le_rectangle
    _ = _ := by ring

/-- **The rectangle theorem.** The smallest rank `μ` of a completion over any extension field
satisfies `D(X) ≤ μ ≤ 2 * q * (2 * e + 1) ^ (r + s) * D(X)`, where `r = ∑ i, r i` and
`s = ∑ i, s i`. -/
theorem rectangle_bounds : X.maxRectangleRank ≤ X.minRank ∧
    X.minRank ≤ 2 * X.factor * (2 * X.degree + 1) ^ (∑ i, X.r i + ∑ i, X.s i) *
      X.maxRectangleRank := by
  constructor
  · obtain ⟨E, _, _, Z, hZ, hr⟩ := X.exists_minRank
    exact hr ▸ X.maxRectangleRank_le_rank hZ
  · obtain ⟨Z, hZ, hr⟩ := X.exists_completion_rectangle
    exact (X.minRank_le_rank hZ).trans hr

/-- **The rectangle theorem over an infinite field.** The smallest rank of a completion over the
infinite field `F` itself satisfies the same inequalities. -/
theorem rectangle_bounds_infinite [Infinite F] :
    X.maxRectangleRank ≤ X.minRankOver F ∧
    X.minRankOver F ≤ 2 * X.factor * (2 * X.degree + 1) ^ (∑ i, X.r i + ∑ i, X.s i) *
      X.maxRectangleRank := by
  constructor
  · obtain ⟨Z, hZ, hr⟩ := X.exists_minRankOver F
    exact hr ▸ X.maxRectangleRank_le_rank hZ
  · obtain ⟨Z, hZ, hr⟩ := X.exists_completion_rectangle
    let e := Fintype.equivFin L
    obtain ⟨W, hW, hrW⟩ := specialize_rational_completion X.zeroFill
      (Z.map (genericRename (F := F) e)) X.Prescribed fun x y hxy => by
        rw [Matrix.map_apply, hZ x y hxy, X.zeroFill_of_prescribed hxy]
        exact genericRename_base e _
    rw [rank_map] at hrW
    refine (X.minRankOver_le (Z := W) fun x y hxy => ?_).trans (hrW.trans hr)
    rw [hW x y hxy, X.zeroFill_of_prescribed hxy]
    rfl

open Classical in
/-- **Random specializations.** Let `Q` be a set of `2 * e + 1` elements of an extension field.
For at least one third of all points `c` of `Q ^ L` the rank of the matrix of products at `c` is at
least a quarter of the generic rank. -/
theorem random_specialization (Q : Finset E) (hQ : Q.card = 2 * X.degree + 1) :
    Fintype.card (L → Q) ≤
      3 * Fintype.card {c : L → Q // X.generic.rank ≤ 4 * (X.mask fun a => (c a : E)).rank} := by
  have h := X.sum_rank_deficiency_le Q
  set g := X.generic.rank with hg
  let ρ (c : L → Q) : ℕ := (X.mask fun a => (c a : E)).rank
  let bad : Finset (L → Q) := {c | ¬g ≤ 4 * ρ c}
  have hcard : Fintype.card (L → Q) = Q.card ^ Fintype.card L := by simp
  have hsplit : Fintype.card {c : L → Q // g ≤ 4 * ρ c} + bad.card = Fintype.card (L → Q) := by
    rw [Fintype.card_subtype]
    exact Finset.card_filter_add_card_filter_not _
  change _ ≤ 3 * Fintype.card {c : L → Q // g ≤ 4 * ρ c}
  rcases Nat.eq_zero_or_pos g with h0 | hpos
  · have : bad = ∅ := Finset.filter_eq_empty_iff.mpr fun c _ => by simp [h0]
    rw [this, Finset.card_empty] at hsplit
    omega
  have hbad : bad.card * (3 * g) ≤ 4 * ∑ c, (g - ρ c) := by
    calc bad.card * (3 * g) = ∑ _c ∈ bad, 3 * g := by simp
      _ ≤ ∑ c ∈ bad, 4 * (g - ρ c) := Finset.sum_le_sum fun c hc => by
          have := (Finset.mem_filter.mp hc).2
          omega
      _ ≤ ∑ c, 4 * (g - ρ c) := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = _ := by rw [Finset.mul_sum]
  rw [← hcard, hQ] at h
  change (2 * X.degree + 1) * ∑ c, (g - ρ c) ≤ _ at h
  have h1 : (2 * X.degree + 1) * (2 * ∑ c, (g - ρ c)) ≤
      (2 * X.degree + 1) * (g * Fintype.card (L → Q)) := by
    calc _ = 2 * ((2 * X.degree + 1) * ∑ c, (g - ρ c)) := by ring
      _ ≤ 2 * (g * X.degree * Fintype.card (L → Q)) := Nat.mul_le_mul_left 2 h
      _ = 2 * X.degree * (g * Fintype.card (L → Q)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h2 := Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos _)
  have h3 : g * (3 * bad.card) ≤ g * (2 * Fintype.card (L → Q)) := by
    calc _ = bad.card * (3 * g) := by ring
      _ ≤ _ := hbad
      _ = 2 * (2 * ∑ c, (g - ρ c)) := by ring
      _ ≤ 2 * (g * Fintype.card (L → Q)) := Nat.mul_le_mul_left 2 h2
      _ = _ := by ring
  have h4 := Nat.le_of_mul_le_mul_left h3 hpos
  omega

open Classical in
/-- The expected rank at a uniformly random point of `Q ^ L` is greater than half of the generic
rank, if the generic rank is positive. -/
theorem expected_rank (Q : Finset E) (hQ : Q.card = 2 * X.degree + 1)
    (hY : 0 < X.generic.rank) :
    X.generic.rank * Fintype.card (L → Q) <
      2 * ∑ c : L → Q, (X.mask fun a => (c a : E)).rank := by
  have h := X.sum_rank_deficiency_le Q
  set g := X.generic.rank with hg
  let ρ (c : L → Q) : ℕ := (X.mask fun a => (c a : E)).rank
  have hcard : Fintype.card (L → Q) = Q.card ^ Fintype.card L := by simp
  have hle (c : L → Q) : ρ c ≤ g := X.mask_rank_le_generic _
  have hsum : ∑ c, (g - ρ c) + ∑ c, ρ c = g * Fintype.card (L → Q) := by
    rw [← Finset.sum_add_distrib]
    simp only [Nat.sub_add_cancel (hle _), Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm]
  have hpos : 0 < Fintype.card (L → Q) := hcard ▸ Nat.pow_pos (by omega)
  rw [← hcard, hQ] at h
  change (2 * X.degree + 1) * ∑ c, (g - ρ c) ≤ _ at h
  change g * Fintype.card (L → Q) < 2 * ∑ c, ρ c
  rw [← hsum]
  by_contra hn
  have h1 : (2 * X.degree + 1) * (g * Fintype.card (L → Q)) ≤
      2 * X.degree * (g * Fintype.card (L → Q)) := by
    calc _ ≤ (2 * X.degree + 1) * (2 * ∑ c, (g - ρ c)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * ((2 * X.degree + 1) * ∑ c, (g - ρ c)) := by ring
      _ ≤ 2 * (g * X.degree * Fintype.card (L → Q)) := Nat.mul_le_mul_left 2 h
      _ = _ := by ring
  have := Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos hY hpos)
  omega

open Classical in
/-- **The randomized estimate.** Let `Q` be a set of `2 * e + 1` elements of an extension field.
For at least one third of all points `c` of `Q ^ L` the rank `ρ` of the matrix of products at `c`
satisfies `ρ ≤ q * μ` and `μ ≤ 4 * q * ρ`, where `μ` is the smallest rank of a completion. -/
theorem random_estimate (Q : Finset E) (hQ : Q.card = 2 * X.degree + 1) :
    Fintype.card (L → Q) ≤ 3 * Fintype.card {c : L → Q //
      (X.mask fun a => (c a : E)).rank ≤ X.factor * X.minRank ∧
        X.minRank ≤ 4 * X.factor * (X.mask fun a => (c a : E)).rank} := by
  refine (X.random_specialization Q hQ).trans (Nat.mul_le_mul_left 3 ?_)
  refine Fintype.card_subtype_mono _ _ fun c hc => ⟨?_, ?_⟩
  · exact (X.mask_rank_le_generic _).trans X.generic_rank_le
  · calc _ ≤ _ := X.minRank_le_generic
      _ ≤ X.factor * (4 * (X.mask fun a => (c a : E)).rank) := Nat.mul_le_mul_left _ hc
      _ = _ := by ring

end Grid
end LabeledPartialMatrix
end TopComb.PartialMatrix
