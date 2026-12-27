module

public import Mathlib.Analysis.Convex.Birkhoff
public import TopComb.Polytopes.FacetInequalities

/-!
# The dimension and the facets of the Birkhoff polytope

The Birkhoff polytope is the set `doublyStochastic ℝ (Fin d)` of the nonnegative matrices with row
sums and column sums `1`. By the theorem of Birkhoff and von Neumann it is the convex hull of the
permutation matrices.

* `TopComb.Polytopes.affineDim_doublyStochastic`: **the dimension of the Birkhoff polytope is
  `(d - 1) ^ 2`**.
* `TopComb.Polytopes.facets_doublyStochastic`, `ncard_facets_doublyStochastic`: **for `d ≥ 3` the
  facets are given by the `d ^ 2` equations `X i j = 0`**.
* `TopComb.Polytopes.ncard_facets_doublyStochastic_two`: for `d = 2` there are two facets.

The affine hull consists of all matrices with row sums and column sums `1`, since the matrix with
the entries `1 / d` satisfies all inequalities strictly. Such a matrix is determined by the entries
outside the first row and the first column, which are arbitrary.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 0.12.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

variable {d n : ℕ}

/-! ### Matrices with constant row sums and column sums -/

/-- The matrices with row sums and column sums `0`. -/
def zeroSumMatrices (d : ℕ) : Submodule ℝ (Fin d → Fin d → ℝ) where
  carrier := {X | (∀ i, ∑ k, X i k = 0) ∧ ∀ j, ∑ k, X k j = 0}
  add_mem' := fun {X Y} hX hY => by
    simp only [mem_ofPred_eq] at hX hY ⊢
    simp [Finset.sum_add_distrib, hX, hY]
  zero_mem' := by simp
  smul_mem' := fun c X hX => by
    simp only [mem_ofPred_eq] at hX ⊢
    simp [← Finset.mul_sum, hX]

theorem mem_zeroSumMatrices {X : Fin d → Fin d → ℝ} :
    X ∈ zeroSumMatrices d ↔ (∀ i, ∑ k, X i k = 0) ∧ ∀ j, ∑ k, X k j = 0 := Iff.rfl

/-- A matrix with row sums and column sums `0` is determined by the entries outside the first row
and the first column, and these are arbitrary. -/
noncomputable def zeroSumMatricesEquiv (n : ℕ) :
    zeroSumMatrices (n + 1) ≃ₗ[ℝ] (Fin n → Fin n → ℝ) := by
  refine LinearEquiv.ofBijective
    { toFun := fun X i j => X.1 i.succ j.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨X, hX⟩ h
    obtain ⟨h1, h2⟩ := mem_zeroSumMatrices.1 hX
    have h3 : ∀ i j : Fin n, X i.succ j.succ = 0 := fun i j => congrFun (congrFun h i) j
    have h4 : ∀ i : Fin n, X i.succ 0 = 0 := fun i => by
      have := h1 i.succ
      rwa [Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => h3 i j, add_zero] at this
    have h5 : ∀ j, X 0 j = 0 := fun j => by
      have := h2 j
      rw [Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero] at this
      · exact this
      · intro i _
        refine Fin.cases (h4 i) (fun j => h3 i j) j
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    refine Fin.cases (h5 j) (fun i => ?_) i
    exact Fin.cases (h4 i) (fun j => h3 i j) j
  · intro Y
    let X : Fin (n + 1) → Fin (n + 1) → ℝ := Fin.cons
      (Fin.cons (∑ i, ∑ j, Y i j) fun j => -∑ i, Y i j) fun i => Fin.cons (-∑ j, Y i j) (Y i)
    refine ⟨⟨X, mem_zeroSumMatrices.2 ⟨?_, ?_⟩⟩, ?_⟩
    · refine Fin.cases ?_ fun i => ?_
      · simp only [X, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_neg_distrib]
        rw [Finset.sum_comm, add_neg_cancel]
      · simp only [X, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, neg_add_cancel]
    · refine Fin.cases ?_ fun j => ?_
      · simp only [X, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_neg_distrib,
          add_neg_cancel]
      · simp only [X, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, neg_add_cancel]
    · rfl

theorem finrank_zeroSumMatrices (d : ℕ) :
    Module.finrank ℝ (zeroSumMatrices d) = (d - 1) ^ 2 := by
  cases d with
  | zero => exact Module.finrank_zero_of_subsingleton
  | succ n =>
    rw [(zeroSumMatricesEquiv n).finrank_eq]
    simp [Module.finrank_pi_fintype, sq]

/-- The matrix with all entries `1 / d`. -/
noncomputable def centerMatrix (d : ℕ) : Fin d → Fin d → ℝ := fun _ _ => 1 / d

/-- The affine subspace of the matrices with row sums and column sums `1`. -/
noncomputable def unitSumMatrices (d : ℕ) : AffineSubspace ℝ (Fin d → Fin d → ℝ) :=
  AffineSubspace.mk' (centerMatrix d) (zeroSumMatrices d)

theorem sum_centerMatrix (hd : d ≠ 0) : ∑ _k : Fin d, (1 / d : ℝ) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem mem_unitSumMatrices {X : Fin d → Fin d → ℝ} :
    X ∈ unitSumMatrices d ↔ (∀ i, ∑ k, X i k = 1) ∧ ∀ j, ∑ k, X k j = 1 := by
  rcases eq_or_ne d 0 with rfl | hd
  · refine iff_of_true ?_ ⟨fun i => i.elim0, fun i => i.elim0⟩
    rw [Subsingleton.elim X (centerMatrix 0)]
    exact AffineSubspace.self_mem_mk' _ _
  · rw [unitSumMatrices, AffineSubspace.mem_mk', mem_zeroSumMatrices]
    simp only [vsub_eq_sub, Pi.sub_apply, Finset.sum_sub_distrib, centerMatrix, sum_centerMatrix hd,
      sub_eq_zero]

/-- The function `X ↦ -X i j`. -/
noncomputable def negEntry (p : Fin d × Fin d) : (Fin d → Fin d → ℝ) →ᴬ[ℝ] ℝ :=
  functionalSub (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) p.2).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) p.1)) 0

@[simp] theorem negEntry_apply (p : Fin d × Fin d) (X : Fin d → Fin d → ℝ) :
    negEntry p X = -X p.1 p.2 := by simp [negEntry]

/-- The Birkhoff polytope as a set of functions of two variables. -/
def birkhoffSet (d : ℕ) : Set (Fin d → Fin d → ℝ) :=
  {X | (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ k, X i k = 1) ∧ ∀ j, ∑ k, X k j = 1}

theorem birkhoffSet_eq (d : ℕ) :
    birkhoffSet d = {X | X ∈ unitSumMatrices d ∧ ∀ p, negEntry p X ≤ 0} := by
  ext X
  simp only [birkhoffSet, mem_ofPred_eq, mem_unitSumMatrices, negEntry_apply, neg_nonpos,
    Prod.forall]
  tauto

theorem coe_doublyStochastic (d : ℕ) :
    (doublyStochastic ℝ (Fin d) : Set (Matrix (Fin d) (Fin d) ℝ)) = birkhoffSet d :=
  Set.ext fun _ => mem_doublyStochastic_iff_sum

theorem exists_unitSum_strict (d : ℕ) :
    ∃ X ∈ unitSumMatrices d, ∀ p : Fin d × Fin d, negEntry p X < 0 := by
  refine ⟨centerMatrix d, AffineSubspace.self_mem_mk' _ _, fun p => ?_⟩
  have hd : (0 : ℝ) < d := by exact_mod_cast p.1.pos
  rw [negEntry_apply, neg_lt_zero]
  exact div_pos one_pos hd

/-- **The dimension of the Birkhoff polytope** is `(d - 1) ^ 2`. -/
theorem affineDim_doublyStochastic (d : ℕ) :
    affineDim (doublyStochastic ℝ (Fin d) : Set (Matrix (Fin d) (Fin d) ℝ)) = (d - 1) ^ 2 := by
  have h : affineDim (birkhoffSet d) = (d - 1) ^ 2 := by
    rw [affineDim, ← direction_affineSpan,
      affineSpan_eq_of_strict (birkhoffSet_eq d) (exists_unitSum_strict d), unitSumMatrices,
      AffineSubspace.direction_mk', finrank_zeroSumMatrices]
  rw [coe_doublyStochastic]
  exact h

/-! ### Facets -/

/-- For `d ≥ 3` there is a matrix with row sums and column sums `1` in which exactly one prescribed
entry is `0` and all other entries are positive. -/
theorem exists_unitSum_single_zero (hd : 3 ≤ d) (p : Fin d × Fin d) :
    ∃ X ∈ unitSumMatrices d, negEntry p X = 0 ∧ ∀ q, q ≠ p → negEntry q X < 0 := by
  obtain ⟨a, b⟩ := p
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  -- a vector with the sum `0`
  let u : Fin d → Fin d → ℝ := fun a i => (if i = a then (d : ℝ) else 0) - 1
  have hu : ∀ a, ∑ i, u a i = 0 := fun a => by simp [u]
  -- the matrix `1 / d - u a i * u b j / (d * (d - 1) ^ 2)`
  let X : Fin d → Fin d → ℝ := fun i j => 1 / d - u a i * (u b j / (d * (d - 1) ^ 2))
  have hX : X ∈ unitSumMatrices d := by
    refine mem_unitSumMatrices.2 ⟨fun i => ?_, fun j => ?_⟩
    · rw [Finset.sum_sub_distrib, sum_centerMatrix (by omega), ← Finset.mul_sum, ← Finset.sum_div,
        hu, zero_div, mul_zero, sub_zero]
    · rw [Finset.sum_sub_distrib, sum_centerMatrix (by omega), ← Finset.sum_mul, hu, zero_mul,
        sub_zero]
  have hpos : (0 : ℝ) < d * (d - 1) ^ 2 := by
    have : (0 : ℝ) < d - 1 := by linarith
    have : (0 : ℝ) < d := by linarith
    positivity
  have hXe : ∀ i j, X i j = ((d - 1) ^ 2 - u a i * u b j) / (d * (d - 1) ^ 2) := fun i j => by
    simp only [X]
    field_simp
  refine ⟨X, hX, ?_, ?_⟩
  · rw [negEntry_apply, hXe]
    simp only [u, ite_true]
    rw [← sq, sub_self, zero_div, neg_zero]
  · rintro ⟨i, j⟩ hq
    rw [negEntry_apply, neg_lt_zero, hXe]
    refine div_pos ?_ hpos
    by_cases hi : i = a
    · have hj : j ≠ b := fun h => hq (by rw [hi, h])
      simp only [u, hi, ite_true, hj, ite_false]
      nlinarith
    · by_cases hj : j = b
      · simp only [u, hi, ite_true, hj, ite_false]
        nlinarith
      · simp only [u, hi, hj, ite_false]
        nlinarith

/-- **The facets of the Birkhoff polytope** for `d ≥ 3` are the sets given by the equations
`X i j = 0`. -/
theorem facets_doublyStochastic (hd : 3 ≤ d) :
    {H | IsFacet (doublyStochastic ℝ (Fin d) : Set (Matrix (Fin d) (Fin d) ℝ)) H} =
      range fun p : Fin d × Fin d => {X : Matrix (Fin d) (Fin d) ℝ |
        X ∈ doublyStochastic ℝ (Fin d) ∧ X p.1 p.2 = 0} := by
  have h := (facets_eq_of_strict (birkhoffSet_eq d) (exists_unitSum_strict d)
    (exists_unitSum_single_zero hd)).2
  simp only [negEntry_apply, neg_eq_zero] at h
  rw [coe_doublyStochastic]
  refine Eq.trans h (congrArg range (funext fun p => ?_))
  ext X
  exact and_congr_left' (Set.ext_iff.1 (coe_doublyStochastic d) X).symm

/-- **The Birkhoff polytope has `d ^ 2` facets** for `d ≥ 3`. -/
theorem ncard_facets_doublyStochastic (hd : 3 ≤ d) :
    {H | IsFacet (doublyStochastic ℝ (Fin d) : Set (Matrix (Fin d) (Fin d) ℝ)) H}.ncard =
      d ^ 2 := by
  have h := ncard_facets_of_strict (birkhoffSet_eq d) (exists_unitSum_strict d)
    (exists_unitSum_single_zero hd)
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, ← sq] at h
  rw [coe_doublyStochastic]
  exact h

/-- The Birkhoff polytope for `d = 2` is a segment and has two facets. -/
theorem ncard_facets_doublyStochastic_two :
    {H | IsFacet (doublyStochastic ℝ (Fin 2) : Set (Matrix (Fin 2) (Fin 2) ℝ)) H}.ncard = 2 := by
  have hP : birkhoffSet 2 = {X | X ∈ unitSumMatrices 2 ∧ ∀ j : Fin 2, negEntry (0, j) X ≤ 0} := by
    ext X
    rw [birkhoffSet_eq]
    refine and_congr_right fun hX => ⟨fun h j => h _, fun h => ?_⟩
    simp only [mem_unitSumMatrices, Fin.forall_fin_two, Fin.sum_univ_two] at hX
    simp only [negEntry_apply, Fin.forall_fin_two, Prod.forall] at h ⊢
    exact ⟨h, by linarith, by linarith⟩
  have h := ncard_facets_of_strict hP
    ⟨_, (exists_unitSum_strict 2).choose_spec.1, fun j => (exists_unitSum_strict 2).choose_spec.2 _⟩
    fun j => by
      refine ⟨fun i k => if (i = 0) = (k = j) then 0 else 1, mem_unitSumMatrices.2 ?_, ?_⟩
      · fin_cases j <;> simp [Fin.forall_fin_two, Fin.sum_univ_two]
      · refine ⟨by simp, fun k hk => ?_⟩
        simp [hk]
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  rw [coe_doublyStochastic]
  exact h

end TopComb.Polytopes
