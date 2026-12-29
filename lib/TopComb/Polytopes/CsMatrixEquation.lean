module

public import TopComb.Polytopes.CsTransforms
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A matrix equation for neighborly centrally symmetric polytopes

Let `A` be a real `d × n`-matrix and `m = d + n`. The columns of the matrix `(I | A)` are `m`
vectors in `ℝᵈ` (`unitColumns A`), and the rows of the matrix with the blocks `-A` and `I` are `m`
vectors in `ℝⁿ` (`transformRows A`), a cs-transform of the first family. Up to the numbering and
linear isomorphisms, all cs-transforms of centrally symmetric polytopes are of this form
(`TopComb.Polytopes.exists_transformRows_eq`).

* `TopComb.Polytopes.isNeighborlyCsTransform_transformRows_iff`: **the matrix equation**. The rows
  of `(-A, I)` are a cs-transform of a `k`-neighborly centrally symmetric polytope of dimension `d`
  with `2 m` vertices if and only if there is a matrix `M' = (M | N)`, with one row for each vertex
  of `E(m, k)`, with the following properties, where `E' = (E | F)` is the matrix whose rows are the
  vertices of `E(m, k)`: all entries of `M'` have absolute value less than `1/2`,
  `(E + M) A = F + N`, and the rows of `M'` come from the linear combinations `IsRowCombination`.
* `TopComb.Polytopes.exists_isCsNeighborly_iff_exists_matrix`: there is a `k`-neighborly centrally
  symmetric polytope of dimension `d` with `2 m` vertices if and only if there are matrices `A` and
  `M'` with these properties.
* `TopComb.Polytopes.isRowCombination_of_forall_abs_lt`: the condition on the linear combinations
  follows from the other two.

## References

* J. Pfeifle, *An explicit construction for neighborly centrally symmetric polytopes*,
  arXiv:math/0606748.
-/

@[expose] public section

noncomputable section

open scoped Pointwise

open Set Convex Module Matrix TopComb.VectorConfiguration

namespace TopComb.Polytopes

/-! ### The rows of the matrices -/

/-- The index set of the vertices of `E(m, k)`: the sign vectors with exactly `k` entries that are
not zero. -/
abbrev SignRow (ι : Type*) [Fintype ι] (k : ℕ) : Type _ :=
  {e : ι → SignType // (Finset.univ.filter fun i => e i ≠ 0).card = k}

/-- The matrix `E'` whose rows are the vertices of `E(m, k)`. -/
def signRowMatrix (ι : Type*) [Fintype ι] (k : ℕ) : Matrix (SignRow ι k) ι ℝ :=
  Matrix.of fun e i => (e.1 i : ℝ)

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A point of the open cube `(-1/2, 1/2)ᵐ` is a combination of sign vectors with nonnegative
coefficients whose sum is less than `1/2`. -/
theorem exists_sum_signs_eq {y : ι → ℝ} (hy : ∀ i, |y i| < 1 / 2) :
    ∃ μ : (ι → ℤˣ) → ℝ, (∀ δ, 0 ≤ μ δ) ∧ ∑ δ, μ δ < 1 / 2 ∧
      ∀ i, y i = ∑ δ, μ δ * ((δ i : ℤ) : ℝ) := by
  obtain ⟨r, hr0, hr, hyr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 / 2 ∧ ∀ i, |y i| ≤ r := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1 / 4, by norm_num, by norm_num, fun i => h.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_max fun i => |y i|
      exact ⟨max (1 / 4) |y i|, lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (hy i),
        fun j => (hi j).trans (le_max_right _ _)⟩
  let p : (ι → ℤˣ) → ι → ℝ := fun δ i => ((δ i : ℤ) : ℝ)
  have hp : Function.Injective p := fun δ δ' h => funext fun i =>
    Units.ext (Int.cast_injective (congrFun h i))
  have hS : ((Finset.univ.image p : Finset (ι → ℝ)) : Set (ι → ℝ)) =
      univ.pi fun _ => {1, -1} := by
    ext x
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
    constructor
    · rintro ⟨δ, rfl⟩ i -
      rcases Int.units_eq_one_or (δ i) with h | h <;> simp [p, h]
    · intro hx
      refine ⟨fun i => if x i = 1 then 1 else -1, funext fun i => ?_⟩
      rcases hx i (mem_univ i) with h | h
      · simp [p, h]
      · have h' : x i = -1 := h
        have h'' : ¬(-1 : ℝ) = 1 := by norm_num
        simp [p, h', h'']
  have hmem : (fun i => y i / r) ∈ convexHull ℝ
      ((Finset.univ.image p : Finset (ι → ℝ)) : Set (ι → ℝ)) := by
    rw [hS, convexHull_pi]
    intro i _
    rw [convexHull_pair, segment_symm, segment_eq_Icc (by norm_num)]
    refine abs_le.1 ?_
    rw [abs_div, abs_of_pos hr0]
    exact (div_le_one hr0).2 (hyr i)
  rw [Finset.mem_convexHull'] at hmem
  obtain ⟨w, hw0, hw1, hwy⟩ := hmem
  rw [Finset.sum_image hp.injOn] at hw1 hwy
  refine ⟨fun δ => r * w (p δ), fun δ => mul_nonneg hr0.le
    (hw0 _ (Finset.mem_image_of_mem p (Finset.mem_univ δ))), ?_, fun i => ?_⟩
  · rw [← Finset.mul_sum, hw1, mul_one]
    exact hr
  · have h := congrFun hwy i
    rw [Finset.sum_apply] at h
    have h1 : y i = r * (y i / r) := by field_simp
    rw [h1, ← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun δ _ => (mul_assoc _ _ _).symm

end Cube

variable {d n : ℕ}

/-! ### The two configurations of a matrix -/

/-- The columns of the matrix `(I | A)`. -/
def unitColumns (A : Matrix (Fin d) (Fin n) ℝ) : Fin d ⊕ Fin n → Fin d → ℝ := (fromCols 1 A).col

/-- The rows of the matrix with the blocks `-A` and `I`. Its columns are a basis of the kernel of
`(I | A)`. -/
def transformRows (A : Matrix (Fin d) (Fin n) ℝ) : Fin d ⊕ Fin n → Fin n → ℝ :=
  (fromRows (-A) 1).row

variable (A : Matrix (Fin d) (Fin n) ℝ)

theorem span_unitColumns : Submodule.span ℝ (range (unitColumns A)) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin d)).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨Sum.inl i, funext fun j => ?_⟩
  simp [unitColumns, Matrix.one_apply, Pi.single_apply]

theorem span_transformRows : Submodule.span ℝ (range (transformRows A)) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin n)).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨Sum.inr i, funext fun j => ?_⟩
  simp [transformRows, Matrix.one_apply, Pi.single_apply, eq_comm]

variable {A}

/-- The values of the linear functionals on the columns of `(I | A)` are the vectors `(u | u A)`. -/
theorem mem_values_unitColumns {x : Fin d ⊕ Fin n → ℝ} :
    x ∈ values ℝ (unitColumns A) ↔ (fun i => x (Sum.inl i)) ᵥ* A = fun j => x (Sum.inr j) := by
  have hf : ∀ (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) (y : Fin d → ℝ),
      f y = (fun i => f (Pi.single i 1)) ⬝ᵥ y := fun f y => by
    conv_lhs => rw [← Finset.univ_sum_single y, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : (Pi.single i (y i) : Fin d → ℝ) = y i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h, map_smul, smul_eq_mul, mul_comm]
  have hl : ∀ i, unitColumns A (Sum.inl i) = Pi.single i 1 := fun i => funext fun j => by
    simp [unitColumns, Matrix.one_apply, Pi.single_apply]
  rw [mem_values]
  constructor
  · rintro ⟨f, hx⟩
    funext j
    have h1 : (fun i => x (Sum.inl i)) = fun i => f (Pi.single i 1) :=
      funext fun i => by rw [← hx (Sum.inl i), hl]
    rw [← hx (Sum.inr j), hf f, h1]
    rfl
  · intro h
    refine ⟨dotProductBilin ℝ ℝ fun i => x (Sum.inl i), ?_⟩
    rintro (i | j)
    · rw [hl]
      exact dotProduct_single_one (fun i => x (Sum.inl i)) i
    · exact congrFun h j

/-- **The rows of `(-A, I)` are a cs-transform of the columns of `(I | A)`.** -/
theorem isCsTransform_transformRows (A : Matrix (Fin d) (Fin n) ℝ) :
    IsCsTransform (unitColumns A) (transformRows A) := by
  refine dependences_eq_values_iff.1 ?_
  ext x
  rw [mem_values_unitColumns, mem_dependences, funext_iff, funext_iff]
  refine forall_congr' fun j => ?_
  have h1 : (∑ t, x t • transformRows A t) j =
      -((fun i => x (Sum.inl i)) ᵥ* A) j + x (Sum.inr j) := by
    rw [Finset.sum_apply, Fintype.sum_sum_type]
    congr 1
    · rw [vecMul, dotProduct, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => mul_neg _ _
    · rw [Finset.sum_eq_single j (fun i _ hi => by simp [transformRows, hi]) (by simp)]
      simp [transformRows]
  rw [h1, Pi.zero_apply]
  constructor <;> intro h <;> linarith

/-- **The normal form of cs-transforms.** Let `v` be a family of `d + n` vectors that spans `ℝᵈ`,
and let the spanning family `w` be a cs-transform of `v`. Then for a suitable numbering `σ` there is
a matrix `A` such that linear isomorphisms carry `v` to the columns of `(I | A)` and `w` to the rows
of `(-A, I)`. -/
theorem exists_transformRows_eq {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]
    {v : ι → Fin d → ℝ} (hv : Submodule.span ℝ (range v) = ⊤) (hι : Fintype.card ι = d + n)
    {w : ι → W} (hw : Submodule.span ℝ (range w) = ⊤) (h : IsCsTransform v w) :
    ∃ (σ : Fin d ⊕ Fin n ≃ ι) (A : Matrix (Fin d) (Fin n) ℝ) (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))
      (L : W ≃ₗ[ℝ] (Fin n → ℝ)),
      (∀ t, T (v (σ t)) = unitColumns A t) ∧ ∀ t, L (w (σ t)) = transformRows A t := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ v
  rw [hv] at hspan
  have := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  let b : Basis κ ℝ (Fin d → ℝ) := Basis.mk hli hspan.ge
  have hκ : Fintype.card κ = d := by
    rw [← finrank_eq_card_basis b, finrank_fin_fun]
  let e : Fin d ≃ κ := (Fintype.equivFinOfCardEq hκ).symm
  have hcompl : Fintype.card ((range a)ᶜ : Set ι) = n := by
    rw [Fintype.card_compl_set, card_range_of_injective ha, hκ, hι, Nat.add_sub_cancel_left]
  let σ : Fin d ⊕ Fin n ≃ ι :=
    (Equiv.sumCongr (e.trans (Equiv.ofInjective a ha)) (Fintype.equivFinOfCardEq hcompl).symm).trans
      (Equiv.Set.sumCompl (range a))
  have hσ : ∀ i, σ (Sum.inl i) = a (e i) := fun i => rfl
  let T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := (b.reindex e.symm).equivFun
  let A : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun i j => T (v (σ (Sum.inr j))) i
  have hT : ∀ t, T (v (σ t)) = unitColumns A t := by
    rintro (i | j)
    · have h1 : v (σ (Sum.inl i)) = b.reindex e.symm i := by
        rw [hσ, Basis.reindex_apply, Equiv.symm_symm, Basis.mk_apply]
        rfl
      rw [h1]
      funext i'
      rw [Basis.equivFun_self]
      simp [unitColumns, Matrix.one_apply, eq_comm]
    · rfl
  have hvalues : values ℝ (w ∘ σ) = values ℝ (transformRows A) := by
    have h1 : IsCsTransform (v ∘ σ) (w ∘ σ) := by
      have h2 : dependences ℝ w = values ℝ v := dependences_eq_values_iff.2 h
      refine dependences_eq_values_iff.1 ?_
      ext x
      have h3 : x ∘ σ.symm ∈ dependences ℝ w ↔ x ∘ σ.symm ∈ values ℝ v := by rw [h2]
      rw [mem_dependences, mem_values, ← σ.sum_comp] at h3
      rw [mem_dependences, mem_values]
      simp only [Function.comp_apply, σ.symm_apply_apply] at h3 ⊢
      rw [h3]
      refine exists_congr fun f => ?_
      rw [← σ.forall_congr_right]
      simp only [σ.symm_apply_apply]
    have h4 : unitColumns A = T.toLinearMap ∘ (v ∘ σ) := funext fun t => (hT t).symm
    rw [isCsTransform_transformRows A, h4, dependences_comp _ T.injective, h1]
  obtain ⟨L, hL, -⟩ := existsUnique_linearEquiv
    (by rw [σ.surjective.range_comp, hw]) (span_transformRows A) hvalues
  exact ⟨σ, A, T, L, hT, hL⟩

/-! ### The matrix equation -/

/-- The linear combinations (5) of arXiv:math/0606748. In homogeneous coordinates the vector
`(1, e)` is a combination of the vectors `(2, -δ)` for the sign vectors `δ` with coefficients
`μ δ ≥ 0`, of the vectors `(0, r_i)` for the rows `r_i` of `(I | A)` with real coefficients, and of
`(1, 0)` with a positive coefficient; there the last coefficient is nonnegative. The vector `y`
consists of the numbers `∑ δ, μ δ * δ t`. -/
def IsRowCombination (A : Matrix (Fin d) (Fin n) ℝ) (e y : Fin d ⊕ Fin n → ℝ) : Prop :=
  ∃ (μ : (Fin d ⊕ Fin n → ℤˣ) → ℝ) (ν : Fin d → ℝ) (ε : ℝ), (∀ δ, 0 ≤ μ δ) ∧ 0 < ε ∧
    1 = ∑ δ, μ δ * 2 + ε ∧
    (∀ t, e t = ∑ δ, μ δ * -((δ t : ℤ) : ℝ) + ∑ i, ν i * (fromCols 1 A : Matrix _ _ ℝ) i t) ∧
    ∀ t, y t = ∑ δ, μ δ * ((δ t : ℤ) : ℝ)

/-- **The conditions on the matrices** `A` and `M' = (M | N)` in Theorem 5 of arXiv:math/0606748,
where `E' = (E | F)` is the matrix of the vertices of `E(m, k)`. There the bound `1/2` in the first
condition and the coefficient `0` of `(1, 0)` in the third condition are permitted. -/
structure IsNeighborlyMatrixPair {k : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (M' : Matrix (SignRow (Fin d ⊕ Fin n) k) (Fin d ⊕ Fin n) ℝ) : Prop where
  /-- All entries of `M'` have absolute value less than `1/2`. -/
  abs_lt : ∀ e t, |M' e t| < 1 / 2
  /-- The matrix equation `(E + M) A = F + N`. -/
  mul_eq : ((signRowMatrix _ k).toCols₁ + M'.toCols₁) * A = (signRowMatrix _ k).toCols₂ + M'.toCols₂
  /-- The rows of `M'` come from linear combinations. -/
  isRowCombination : ∀ e, IsRowCombination A (signRowMatrix _ k e) (M' e)

/-- One row of the matrix equation says that `e + y` consists of the values of a linear functional
on the columns of `(I | A)`. -/
theorem add_mem_values_iff {e y : Fin d ⊕ Fin n → ℝ} :
    e + y ∈ values ℝ (unitColumns A) ↔
      ((fun i => e (Sum.inl i)) + fun i => y (Sum.inl i)) ᵥ* A =
        (fun j => e (Sum.inr j)) + fun j => y (Sum.inr j) := mem_values_unitColumns

/-- **The third condition follows from the other two.** -/
theorem isRowCombination_of_forall_abs_lt {e y : Fin d ⊕ Fin n → ℝ} (hy : ∀ t, |y t| < 1 / 2)
    (h : e + y ∈ values ℝ (unitColumns A)) : IsRowCombination A e y := by
  obtain ⟨μ, hμ0, hμ1, hμ⟩ := exists_sum_signs_eq hy
  rw [mem_values_unitColumns] at h
  refine ⟨μ, fun i => (e + y) (Sum.inl i), 1 - ∑ δ, μ δ * 2, hμ0, ?_, by ring, ?_, hμ⟩
  · rw [← Finset.sum_mul]
    linarith
  · intro t
    have h1 : ∑ i, (e + y) (Sum.inl i) * (fromCols 1 A : Matrix _ _ ℝ) i t = (e + y) t := by
      rcases t with i | j
      · rw [Finset.sum_eq_single i (fun i' _ hi => by simp [hi]) (by simp)]
        simp
      · exact congrFun h j
    rw [h1]
    simp only [mul_neg, Finset.sum_neg_distrib, ← hμ, Pi.add_apply]
    ring

/-- The linear dependences of the columns of `(I | A)` have no dominant sets of `k` coordinates if
and only if there is a matrix `M'` that satisfies the conditions together with `A`. -/
theorem isSpread_unitColumns_iff {k : ℕ} : IsSpread (dependences ℝ (unitColumns A)) k ↔
    ∃ M' : Matrix (SignRow (Fin d ⊕ Fin n) k) (Fin d ⊕ Fin n) ℝ, IsNeighborlyMatrixPair A M' := by
  have hsign : ∀ s : SignType, (s : ℝ) = 0 ∨ (s : ℝ) = 1 ∨ (s : ℝ) = -1 := by
    intro s
    cases s <;> simp
  have hne : ∀ s : SignType, (s : ℝ) ≠ 0 ↔ s ≠ 0 := by
    intro s
    cases s <;> simp
  rw [isSpread_iff_exists_dotProduct_eq]
  constructor
  · intro h
    have h1 : ∀ e : SignRow (Fin d ⊕ Fin n) k, ∃ y : Fin d ⊕ Fin n → ℝ, (∀ t, |y t| < 1 / 2) ∧
        signRowMatrix _ k e + y ∈ values ℝ (unitColumns A) := by
      intro e
      obtain ⟨z, hz, hze⟩ := h (signRowMatrix _ k e) (fun t => hsign (e.1 t)) (by
        refine Eq.trans ?_ e.2
        congr 1
        ext t
        rw [Finset.mem_filter, Finset.mem_filter]
        exact and_congr_right fun _ => hne (e.1 t))
      refine ⟨-z, fun t => by rw [Pi.neg_apply, abs_neg]; exact hz t, ?_⟩
      rw [← perp_dependences, mem_perp]
      intro x hx
      rw [add_dotProduct, neg_dotProduct, hze x hx, add_neg_cancel]
    choose M' hM' hvalues using h1
    exact ⟨M', hM', funext fun e => add_mem_values_iff.1 (hvalues e), fun e =>
      isRowCombination_of_forall_abs_lt (hM' e) (hvalues e)⟩
  · rintro ⟨M', h1, h2, -⟩ e he hek
    let s : Fin d ⊕ Fin n → SignType := fun t => SignType.sign (e t)
    have hs : ∀ t, (s t : ℝ) = e t := fun t => by
      rcases he t with h | h | h <;> simp [s, h]
    let r : SignRow (Fin d ⊕ Fin n) k := ⟨s, by
      rw [← hek]
      congr 1
      ext t
      rw [Finset.mem_filter, Finset.mem_filter, ← hs t]
      exact and_congr_right fun _ => (hne (s t)).symm⟩
    have hr : signRowMatrix _ k r = e := funext hs
    have h3 : e + M' r ∈ values ℝ (unitColumns A) := by
      rw [← hr]
      exact add_mem_values_iff.2 (congrFun h2 r)
    refine ⟨-M' r, fun t => by rw [Pi.neg_apply, abs_neg]; exact h1 r t, fun x hx => ?_⟩
    rw [← perp_dependences, mem_perp] at h3
    have h4 := h3 x hx
    rw [add_dotProduct] at h4
    rw [neg_dotProduct]
    linarith

/-- **The matrix equation** (Theorem 5 of arXiv:math/0606748, there with the bounds `|M'| ≤ 1/2`).
Let `A` be a `d × n`-matrix, and let `1 ≤ k ≤ m = d + n`. The rows of `(-A, I)` are a cs-transform
of a `k`-neighborly centrally symmetric polytope of dimension `d` with `2 m` vertices if and only if
there is a matrix `M'` that satisfies the conditions together with `A`. In this case the convex hull
of the columns of `(I | A)` and their negatives is such a polytope. -/
theorem isNeighborlyCsTransform_transformRows_iff (A : Matrix (Fin d) (Fin n) ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ d + n) :
    (IsNeighborlyCsTransform (transformRows A) d k ↔
      ∃ M' : Matrix (SignRow (Fin d ⊕ Fin n) k) (Fin d ⊕ Fin n) ℝ, IsNeighborlyMatrixPair A M') ∧
    ((((csHull (unitColumns A)).extremePoints ℝ).ncard = 2 * (d + n) ∧
        IsCsNeighborly (csHull (unitColumns A)) k) ↔
      ∃ M' : Matrix (SignRow (Fin d ⊕ Fin n) k) (Fin d ⊕ Fin n) ℝ,
        IsNeighborlyMatrixPair A M') := by
  have hcard : Fintype.card (Fin d ⊕ Fin n) = d + n := by simp
  rw [← hcard] at hkm ⊢
  rw [← isSpread_unitColumns_iff, ← isCsTransform_transformRows A]
  refine ⟨isNeighborlyCsTransform_iff_isSpread (span_transformRows A)
    (by rw [hcard, finrank_fin_fun, add_comm]) hk hkm, ?_⟩
  rw [isCsTransform_transformRows A]
  exact isCsNeighborly_csHull_iff hk hkm

/-- **The existence of neighborly centrally symmetric polytopes in terms of matrices.** Let
`1 ≤ k ≤ m = d + n`. There is a `k`-neighborly centrally symmetric polytope of dimension `d` with
`2 m` vertices if and only if there are a `d × n`-matrix `A` and a matrix `M'` that satisfy the
conditions of the matrix equation (Theorem 5 of arXiv:math/0606748, there with the bounds
`|M'| ≤ 1/2`). -/
theorem exists_isCsNeighborly_iff_exists_matrix {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ d + n) :
    (∃ P : Set (Fin d → ℝ), IsPolytope P ∧ -P = P ∧ affineDim P = d ∧
      (P.extremePoints ℝ).ncard = 2 * (d + n) ∧ IsCsNeighborly P k) ↔
    ∃ (A : Matrix (Fin d) (Fin n) ℝ) (M' : Matrix (SignRow (Fin d ⊕ Fin n) k) (Fin d ⊕ Fin n) ℝ),
      IsNeighborlyMatrixPair A M' := by
  constructor
  · rintro ⟨P, hP, hneg, hdim, hcard, h⟩
    obtain ⟨v, rfl⟩ := exists_eq_csHull hP hneg hcard
    have hspan : Submodule.span ℝ (range v) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [← affineDim_csHull, hdim, finrank_fin_fun]
    obtain ⟨σ, A, T, -, hT, -⟩ := exists_transformRows_eq hspan (Fintype.card_fin _)
      (span_dualConfiguration v) (values_dualConfiguration v)
    refine ⟨A, isSpread_unitColumns_iff.1 ?_⟩
    have h1 : unitColumns A = T.toLinearMap ∘ (v ∘ σ) := funext fun t => (hT t).symm
    rw [h1, dependences_comp _ T.injective, isSpread_dependences_comp_equiv]
    exact isSpread_of_isCsNeighborly hk (by rw [hcard, Fintype.card_fin]) h
  · rintro ⟨A, h⟩
    obtain ⟨h1, h2⟩ := (isNeighborlyCsTransform_transformRows_iff A hk hkm).2.2 h
    refine ⟨csHull (unitColumns A), isPolytope_csHull _, neg_csHull _, ?_, h1, h2⟩
    rw [affineDim_csHull, span_unitColumns, finrank_top, finrank_fin_fun]

end TopComb.Polytopes
