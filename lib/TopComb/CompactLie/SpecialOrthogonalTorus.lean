module

public import TopComb.CompactLie.ClassicalGroups
public import TopComb.Dimension.DifferentiableImages
public import TopComb.Dimension.Hausdorff
public import TopComb.LinAlg.SkewSymmetricExp

/-!
# The standard torus of the rotation group in odd dimensions

Let the index set `ι` consist of one distinguished index and `m` pairs, by a bijection
`σ : ι ≃ Option (Fin m × Bool)`. The skew-symmetric matrices of size `ι` are the direct sum of the
abelian Lie algebra `𝔱` (`BlockTorus.torusAlgebra σ`) of the matrices supported on the pairs, of
dimension `m`, and the space `𝔪` (`BlockTorus.offAlgebra σ`) of the matrices which vanish on the
pairs, of dimension `2m²`.

* `BlockTorus.exists_conj_mem_torusAlgebra`: every skew-symmetric matrix is conjugate by a rotation
  to an element of `𝔱`;
* `BlockTorus.exists_countable_exp_mul_exp`: there is a countable set `s ⊆ SO(ι)` such that every
  rotation is of the form `g · exp X · exp Y` with `g ∈ s`, `X ∈ 𝔪`, `Y ∈ 𝔱`;
* `BlockTorus.exists_countable_conj`: there are countable sets `s` and `t ⊆ SO(ι)`, `1 ∉ t`, such
  that every rotation `≠ 1` of finite order is of the form `h k h⁻¹` with `h = g · exp X`, `g ∈ s`,
  `X ∈ 𝔪` and `k ∈ t`. Hence the rotations of finite order form a set of dimension at most `2m²`;
* `BlockTorus.signRot`: the diagonal rotations with equal signs on the pairs;
* `BlockTorus.hasCoveringDimLE_specialOrthogonalGroup`: the covering dimension of `SO(ι)` is at most
  `m(2m + 1)`.
-/

@[expose] public section

open NormedSpace Matrix Module Topology Set

namespace TopComb.BlockTorus

variable {ι : Type*} {m : ℕ} (σ : ι ≃ Option (Fin m × Bool))

/-- The number of the pair of an index, and `none` for the distinguished index. -/
def block (i : ι) : Option (Fin m) := (σ i).map Prod.fst

/-- The other index of the pair of `i`; the distinguished index is its own partner. -/
def partner (i : ι) : ι := σ.symm ((σ i).map fun p => (p.1, !p.2))

theorem partner_partner (i : ι) : partner σ (partner σ i) = i := by
  rw [partner, partner, Equiv.apply_symm_apply, Equiv.symm_apply_eq]
  rcases σ i with _ | ⟨k, b⟩ <;> simp

theorem block_partner (i : ι) : block σ (partner σ i) = block σ i := by
  rw [block, partner, Equiv.apply_symm_apply, block]
  rcases σ i with _ | ⟨k, b⟩ <;> simp

theorem eq_or_eq_partner {i j : ι} (h : block σ i = block σ j) : j = i ∨ j = partner σ i := by
  have h1 : σ j = σ i ∨ σ j = (σ i).map fun p => (p.1, !p.2) := by
    rw [block, block] at h
    rcases hi : σ i with _ | ⟨k, b⟩ <;> rcases hj : σ j with _ | ⟨l, c⟩ <;> rw [hi, hj] at h
    · exact Or.inl rfl
    · simp at h
    · simp at h
    · obtain rfl : k = l := by simpa using h
      cases b <;> cases c <;> simp
  rcases h1 with h1 | h1
  · exact Or.inl (σ.injective h1)
  · exact Or.inr (by rw [partner, ← h1, Equiv.symm_apply_apply])

/-- The skew-symmetric matrices supported on the pairs of `σ`. -/
def torusAlgebra : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {B | Bᵀ = -B ∧ ∀ i j, block σ i ≠ block σ j → B i j = 0}
  add_mem' {A B} hA hB := ⟨by rw [transpose_add, hA.1, hB.1, neg_add], fun i j h => by
    rw [Matrix.add_apply, hA.2 i j h, hB.2 i j h, add_zero]⟩
  zero_mem' := ⟨by simp, fun _ _ _ => rfl⟩
  smul_mem' c A hA := ⟨by rw [transpose_smul, hA.1, smul_neg], fun i j h => by
    rw [Matrix.smul_apply, hA.2 i j h, smul_zero]⟩

/-- The skew-symmetric matrices which vanish on the pairs of `σ`. -/
def offAlgebra : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {B | Bᵀ = -B ∧ ∀ i j, block σ i = block σ j → B i j = 0}
  add_mem' {A B} hA hB := ⟨by rw [transpose_add, hA.1, hB.1, neg_add], fun i j h => by
    rw [Matrix.add_apply, hA.2 i j h, hB.2 i j h, add_zero]⟩
  zero_mem' := ⟨by simp, fun _ _ _ => rfl⟩
  smul_mem' c A hA := ⟨by rw [transpose_smul, hA.1, smul_neg], fun i j h => by
    rw [Matrix.smul_apply, hA.2 i j h, smul_zero]⟩

variable {σ}

theorem skew_apply {B : Matrix ι ι ℝ} (hB : Bᵀ = -B) (i j : ι) : B j i = -B i j :=
  congrFun (congrFun hB i) j

theorem skew_apply_self {B : Matrix ι ι ℝ} (hB : Bᵀ = -B) (i : ι) : B i i = 0 := by
  have := skew_apply hB i i
  linarith

theorem apply_eq_zero {B : Matrix ι ι ℝ} (hB : B ∈ torusAlgebra σ) {i j : ι}
    (h : j ≠ partner σ i) : B i j = 0 := by
  by_cases hb : block σ i = block σ j
  · rcases eq_or_eq_partner σ hb with rfl | h1
    · exact skew_apply_self hB.1 _
    · exact absurd h1 h
  · exact hB.2 i j hb

/-- Every skew-symmetric matrix is the sum of its parts in `𝔪` and `𝔱`. -/
theorem exists_add_eq {B : Matrix ι ι ℝ} (hB : Bᵀ = -B) :
    ∃ X ∈ offAlgebra σ, ∃ Y ∈ torusAlgebra σ, X + Y = B := by
  refine ⟨of fun i j => if block σ i = block σ j then 0 else B i j,
    ⟨?_, fun i j h => ite_eq_left h⟩,
    of fun i j => if block σ i = block σ j then B i j else 0, ⟨?_, fun i j h => ite_eq_right h⟩, ?_⟩
  · ext i j
    simp only [transpose_apply, Matrix.neg_apply, of_apply, eq_comm (a := block σ j)]
    split_ifs
    exacts [neg_zero.symm, skew_apply hB i j]
  · ext i j
    simp only [transpose_apply, Matrix.neg_apply, of_apply, eq_comm (a := block σ j)]
    split_ifs
    exacts [skew_apply hB i j, neg_zero.symm]
  · ext i j
    simp only [Matrix.add_apply, of_apply]
    split_ifs
    exacts [zero_add _, add_zero _]

section Finite

variable [Fintype ι] [DecidableEq ι]

/-- The algebra `𝔱` is commutative. -/
theorem commute_of_mem {A B : Matrix ι ι ℝ} (hA : A ∈ torusAlgebra σ) (hB : B ∈ torusAlgebra σ) :
    Commute A B := by
  have key : ∀ {A B : Matrix ι ι ℝ}, A ∈ torusAlgebra σ → B ∈ torusAlgebra σ → ∀ i j,
      (A * B) i j = if j = i then A i (partner σ i) * B (partner σ i) i else 0 := by
    intro A B hA hB i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (partner σ i)
      (fun k _ hk => by rw [apply_eq_zero hA hk, zero_mul]) (by simp)]
    split_ifs with h
    · rw [h]
    · rw [apply_eq_zero hB (by rwa [partner_partner]), mul_zero]
  change A * B = B * A
  ext i j
  rw [key hA hB, key hB hA, skew_apply hB.1 i, skew_apply hA.1 i]
  split_ifs
  · ring
  · rfl

/-- A skew-symmetric matrix `X₀` in `𝔱` with distinct eigenvalues of `X₀²` on the pairs. -/
def genericElement (σ : ι ≃ Option (Fin m × Bool)) : Matrix ι ι ℝ := fun i j =>
  if j = partner σ i then
    (σ i).elim 0 fun p => if p.2 then ((p.1 : ℕ) + 1 : ℝ) else -((p.1 : ℕ) + 1 : ℝ) else 0

omit [Fintype ι] in
theorem genericElement_transpose : (genericElement σ)ᵀ = -genericElement σ := by
  ext i j
  simp only [genericElement, transpose_apply, Matrix.neg_apply]
  by_cases h : j = partner σ i
  · have h' : i = partner σ j := by rw [h, partner_partner]
    have h2 : σ j = (σ i).map fun p => (p.1, !p.2) := by rw [h, partner, Equiv.apply_symm_apply]
    rw [ite_eq_left h', ite_eq_left h, h2]
    rcases σ i with _ | ⟨k, b⟩
    · simp
    · cases b <;> simp
  · have h' : i ≠ partner σ j := fun h' => h (by rw [h', partner_partner])
    rw [ite_eq_right h', ite_eq_right h, neg_zero]

theorem genericElement_mul_self : genericElement σ * genericElement σ =
    diagonal fun i => -((block σ i).elim 0 fun k => ((k : ℕ) + 1 : ℝ)) ^ 2 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (partner σ i)
    (fun k _ hk => by rw [genericElement, ite_eq_right hk, zero_mul]) (by simp), diagonal_apply]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, skew_apply genericElement_transpose i (partner σ i), genericElement,
      ite_eq_left rfl, block]
    rcases σ i with _ | ⟨k, b⟩
    · simp
    · cases b <;> simp <;> ring
  · rw [ite_eq_right h, genericElement, genericElement, ite_eq_right (c := j = _)
      (by rw [partner_partner]; exact fun h' => h h'.symm), mul_zero]

/-- The centralizer of the generic element in the skew-symmetric matrices is `𝔱`. -/
theorem mem_torusAlgebra_of_commute {B : Matrix ι ι ℝ} (hB : Bᵀ = -B)
    (h : Commute B (genericElement σ)) : B ∈ torusAlgebra σ := by
  refine ⟨hB, fun i j hij => ?_⟩
  have h1 := congrFun (congrFun (h.mul_right h).eq i) j
  rw [genericElement_mul_self, mul_diagonal, diagonal_mul] at h1
  have helim (o : Option (Fin m)) : 0 ≤ o.elim 0 fun k => ((k : ℕ) + 1 : ℝ) := by
    cases o
    exacts [le_rfl, by simp only [Option.elim_some]; positivity]
  have h2 : ((block σ i).elim 0 fun k => ((k : ℕ) + 1 : ℝ)) ^ 2 ≠
      ((block σ j).elim 0 fun k => ((k : ℕ) + 1 : ℝ)) ^ 2 := by
    rw [Ne, sq_eq_sq₀ (helim _) (helim _)]
    rcases hi : block σ i with _ | k <;> rcases hj : block σ j with _ | l
    · exact absurd (hi.trans hj.symm) hij
    · exact (show (0 : ℝ) < (l : ℕ) + 1 by positivity).ne
    · exact (show (0 : ℝ) < (k : ℕ) + 1 by positivity).ne'
    · intro h3
      have h4 : (k : ℕ) = l := by exact_mod_cast add_right_cancel h3
      exact hij (by rw [hi, hj, Fin.ext h4])
  have h3 : B i j * (((block σ i).elim 0 fun k => ((k : ℕ) + 1 : ℝ)) ^ 2 -
      ((block σ j).elim 0 fun k => ((k : ℕ) + 1 : ℝ)) ^ 2) = 0 := by linarith
  exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 h2)

omit [DecidableEq ι] in
theorem eq_zero_of_trace_mul_self {C : Matrix ι ι ℝ} (hC : Cᵀ = -C) (h : (C * C).trace = 0) :
    C = 0 := by
  have h1 : ∑ i, ∑ j, C i j ^ 2 = 0 := by
    have : (C * C).trace = -∑ i, ∑ j, C i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [skew_apply hC i j]
      ring
    linarith
  ext i j
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg (C i j)).1 h1 i (Finset.mem_univ i)
  exact pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (C i j)).1 h2 j (Finset.mem_univ j))

/-! ### Rotations -/

theorem exp_mem_specialOrthogonalGroup {B : Matrix ι ι ℝ} (hB : Bᵀ = -B) :
    exp B ∈ specialOrthogonalGroup ι ℝ :=
  mem_specialOrthogonalGroup_iff.2
    ⟨(mem_orthogonalGroup_iff' ι ℝ).2 (exp_transpose_mul_exp hB), det_exp_of_skew hB⟩

/-- The exponential of a skew-symmetric matrix as a rotation. -/
noncomputable def rot (B : Matrix ι ι ℝ) (hB : Bᵀ = -B) : specialOrthogonalGroup ι ℝ :=
  ⟨exp B, exp_mem_specialOrthogonalGroup hB⟩

theorem coe_transpose_mul (R : specialOrthogonalGroup ι ℝ) : (R : Matrix ι ι ℝ)ᵀ * R = 1 :=
  (mem_orthogonalGroup_iff' ι ℝ).1 (mem_specialOrthogonalGroup_iff.1 R.2).1

theorem coe_mul_transpose (R : specialOrthogonalGroup ι ℝ) :
    (R : Matrix ι ι ℝ) * (R : Matrix ι ι ℝ)ᵀ = 1 :=
  (mem_orthogonalGroup_iff ι ℝ).1 (mem_specialOrthogonalGroup_iff.1 R.2).1

theorem coe_inv_eq (R : specialOrthogonalGroup ι ℝ) :
    ((R⁻¹ : specialOrthogonalGroup ι ℝ) : Matrix ι ι ℝ) = (R : Matrix ι ι ℝ)ᵀ := by
  have h : ((R⁻¹ : specialOrthogonalGroup ι ℝ) : Matrix ι ι ℝ) * R = 1 :=
    congrArg Subtype.val (inv_mul_cancel R)
  calc _ = ((R⁻¹ : specialOrthogonalGroup ι ℝ) : Matrix ι ι ℝ) *
          ((R : Matrix ι ι ℝ) * (R : Matrix ι ι ℝ)ᵀ) := by
        rw [coe_mul_transpose, mul_one]
    _ = _ := by rw [← mul_assoc, h, one_mul]

omit [DecidableEq ι] in
theorem transpose_conj {B : Matrix ι ι ℝ} (hB : Bᵀ = -B) (R : Matrix ι ι ℝ) :
    (R * B * Rᵀ)ᵀ = -(R * B * Rᵀ) := by
  rw [transpose_mul, transpose_mul, transpose_transpose, hB]
  noncomm_ring

theorem isCompact_specialOrthogonalGroup :
    IsCompact (specialOrthogonalGroup ι ℝ : Set (Matrix ι ι ℝ)) := by
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset ?_ fun A hA i _ j _ => ?_
  · have h : (specialOrthogonalGroup ι ℝ : Set (Matrix ι ι ℝ)) =
        {A | Aᵀ * A = 1} ∩ {A | A.det = 1} := by
      ext A
      exact mem_specialOrthogonalGroup_iff.trans
        (and_congr_left fun _ => mem_orthogonalGroup_iff' ι ℝ)
    rw [h]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · have h := congrFun (congrFun (coe_transpose_mul ⟨A, hA⟩) j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have h1 : A i j * A i j ≤ 1 := h ▸ Finset.single_le_sum
      (f := fun k => Aᵀ j k * A k j) (fun k _ => mul_self_nonneg (A k j)) (Finset.mem_univ i)
    exact ⟨by nlinarith, by nlinarith⟩

instance : CompactSpace (specialOrthogonalGroup ι ℝ) :=
  isCompact_iff_compactSpace.1 isCompact_specialOrthogonalGroup

variable (σ) in
/-- **Conjugation into the torus.** For every skew-symmetric matrix `B` there is a rotation `R` with
`R B Rᵀ ∈ 𝔱`. The rotation maximizes `tr (R B Rᵀ X₀)` for a generic element `X₀` of `𝔱`. -/
theorem exists_conj_mem_torusAlgebra {B : Matrix ι ι ℝ} (hB : Bᵀ = -B) :
    ∃ R : specialOrthogonalGroup ι ℝ, (R : Matrix ι ι ℝ) * B * (R : Matrix ι ι ℝ)ᵀ ∈
      torusAlgebra σ := by
  set X₀ := genericElement σ
  have hX₀ : X₀ᵀ = -X₀ := genericElement_transpose
  obtain ⟨R, hR, hmax⟩ := isCompact_specialOrthogonalGroup.exists_isMaxOn ⟨1, one_mem _⟩
    (f := fun R : Matrix ι ι ℝ => (R * B * Rᵀ * X₀).trace) (by fun_prop)
  refine ⟨⟨R, hR⟩, mem_torusAlgebra_of_commute (transpose_conj hB R) ?_⟩
  change Commute (R * B * Rᵀ) X₀
  set B' := R * B * Rᵀ
  have hB' : B'ᵀ = -B' := transpose_conj hB R
  let C := B' * X₀ - X₀ * B'
  have hC : Cᵀ = -C := by
    simp only [C, transpose_sub, transpose_mul, hB', hX₀]
    noncomm_ring
  have hder : HasDerivAt (fun t : ℝ => (exp (t • C) * B' * exp (t • (-C)) * X₀).trace)
      (C * B' * X₀ + B' * (-C) * X₀).trace 0 := by
    open scoped Matrix.Norms.Operator in
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) C 0
    open scoped Matrix.Norms.Operator in
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-C) 0
    open scoped Matrix.Norms.Operator in
    have h3 := ((h1.mul_const B').mul h2).mul_const X₀
    open scoped Matrix.Norms.Operator in
    have h4 := (LinearMap.toContinuousLinearMap (traceLinearMap ι ℝ ℝ)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) h3
    simp only [zero_smul, exp_zero, one_mul, mul_one, add_mul] at h4
    exact h4
  have hloc : IsLocalMax (fun t : ℝ => (exp (t • C) * B' * exp (t • (-C)) * X₀).trace) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have ht : (t • C)ᵀ = -(t • C) := by rw [transpose_smul, hC, smul_neg]
    have hm := hmax (mul_mem (exp_mem_specialOrthogonalGroup ht) hR)
    have h5 : exp (t • (-C)) = (exp (t • C))ᵀ := by rw [smul_neg, ← ht, Matrix.exp_transpose]
    simp only [zero_smul, exp_zero, one_mul, mul_one, h5]
    refine le_trans (le_of_eq ?_) hm
    simp only [B', transpose_mul, mul_assoc]
  have h0 := hloc.hasDerivAt_eq_zero hder
  have h6 : (C * C).trace = 0 := by
    have h7 : (C * C).trace = (C * B' * X₀).trace - (C * X₀ * B').trace := by
      rw [← trace_sub, mul_assoc C, mul_assoc C, ← mul_sub]
    rw [← h0, h7, trace_add, trace_mul_comm (C * X₀) B', mul_neg, neg_mul, trace_neg, mul_assoc B',
      sub_eq_add_neg]
  exact sub_eq_zero.1 (eq_zero_of_trace_mul_self hC h6)

variable (σ) in
/-- The rotation which multiplies the coordinates of the pair `k` by the sign `e k`. -/
def signRot (e : Fin m → ℤˣ) : specialOrthogonalGroup ι ℝ :=
  ⟨diagonal fun i => (block σ i).elim 1 fun k => ((e k : ℤ) : ℝ), by
    have he (k : Fin m) : ((e k : ℤ) : ℝ) * (e k : ℤ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    refine mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff' ι ℝ).2 ?_, ?_⟩
    · rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      ext i
      rcases block σ i with _ | k
      exacts [one_mul _, he k]
    · rw [det_diagonal, Fintype.prod_equiv σ (fun i => (block σ i).elim 1 fun k => ((e k : ℤ) : ℝ))
        (fun o => (o.map Prod.fst).elim 1 fun k => ((e k : ℤ) : ℝ)) (fun _ => rfl)]
      simp only [Fintype.prod_option, Fintype.prod_prod_type, Fintype.prod_bool, Option.map_none,
        Option.map_some, Option.elim_none, Option.elim_some, he, Finset.prod_const_one, one_mul]⟩

theorem signRot_ne_one {e : Fin m → ℤˣ} (he : e ≠ 1) : signRot σ e ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := Function.ne_iff.1 he
  have h1 := congrFun (congrFun (congrArg Subtype.val h) (σ.symm (some (k, true))))
    (σ.symm (some (k, true)))
  change diagonal _ _ _ = (1 : Matrix ι ι ℝ) _ _ at h1
  rw [diagonal_apply_eq, one_apply_eq, block, Equiv.apply_symm_apply] at h1
  have h2 : ((e k : ℤ) : ℝ) = (1 : ℤ) := h1.trans Int.cast_one.symm
  exact hk (Units.ext (Int.cast_injective h2))

/-! ### Local products and countability -/

theorem exists_injOn_exp :
    ∃ U ∈ 𝓝 (0 : Matrix ι ι ℝ), InjOn (exp : Matrix ι ι ℝ → Matrix ι ι ℝ) U := by
  open scoped Matrix.Norms.Operator in
  let e := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix ι ι ℝ)).toOpenPartialHomeomorph exp
    (f' := ContinuousLinearEquiv.refl ℝ _)
  open scoped Matrix.Norms.Operator in
  exact ⟨e.source, e.open_source.mem_nhds (HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _),
    e.injOn⟩

variable (σ) in
/-- Every rotation near `1` is of the form `exp X · exp Y` with `X ∈ 𝔪` and `Y ∈ 𝔱`. -/
theorem eventually_exists_exp_mul_exp : ∀ᶠ A in 𝓝 (1 : Matrix ι ι ℝ),
    A ∈ specialOrthogonalGroup ι ℝ → ∃ X ∈ offAlgebra σ, ∃ Y ∈ torusAlgebra σ,
      exp X * exp Y = A := by
  open scoped Matrix.Norms.Operator in
  let P := offAlgebra σ × torusAlgebra σ × Matrix ι ι ℝ
  open scoped Matrix.Norms.Operator in
  let L₁ : P →L[ℝ] Matrix ι ι ℝ :=
    (offAlgebra σ).subtypeL.comp (.fst ℝ _ _)
  open scoped Matrix.Norms.Operator in
  let L₂ : P →L[ℝ] Matrix ι ι ℝ :=
    (torusAlgebra σ).subtypeL.comp ((ContinuousLinearMap.fst ℝ _ _).comp (.snd ℝ _ _))
  open scoped Matrix.Norms.Operator in
  let S : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ := LinearMap.toContinuousLinearMap
    (LinearMap.id + (transposeLinearEquiv ι ι ℝ ℝ).toLinearMap)
  open scoped Matrix.Norms.Operator in
  let L₃ : P →L[ℝ] Matrix ι ι ℝ :=
    S.comp ((ContinuousLinearMap.snd ℝ _ _).comp (.snd ℝ _ _))
  let F : P → Matrix ι ι ℝ := fun p => exp (L₁ p) * exp (L₂ p) * exp (L₃ p)
  open scoped Matrix.Norms.Operator in
  have hexp (L : P →L[ℝ] Matrix ι ι ℝ) : HasStrictFDerivAt (fun p => exp (L p)) L 0 := by
    have h : HasStrictFDerivAt exp (1 : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ) (L 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero
    exact h.comp 0 L.hasStrictFDerivAt
  open scoped Matrix.Norms.Operator in
  have hF : HasStrictFDerivAt F (L₁ + L₂ + L₃) 0 := by
    refine (((hexp L₁).mul' (hexp L₂)).mul' (hexp L₃)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p => ?_
    change exp (L₁ 0) * exp (L₂ 0) * L₃ p + (exp (L₁ 0) * L₂ p + L₁ p * exp (L₂ 0)) * exp (L₃ 0) =
      L₁ p + L₂ p + L₃ p
    rw [map_zero, map_zero, map_zero, exp_zero, one_mul, one_mul, mul_one, mul_one, one_mul]
    abel
  have hsurj : (L₁ + L₂ + L₃).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun A => ?_
    have hskew : ((1 / 2 : ℝ) • (A - Aᵀ))ᵀ = -((1 / 2 : ℝ) • (A - Aᵀ)) := by
      rw [transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]
    obtain ⟨X, hX, Y, hY, hXY⟩ := exists_add_eq (σ := σ) hskew
    refine ⟨(⟨X, hX⟩, ⟨Y, hY⟩, (1 / 4 : ℝ) • (A + Aᵀ)), ?_⟩
    change X + Y + ((1 / 4 : ℝ) • (A + Aᵀ) + ((1 / 4 : ℝ) • (A + Aᵀ))ᵀ) = A
    rw [hXY]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, transpose_apply, smul_eq_mul]
    ring
  obtain ⟨U, hU, hinj⟩ := exists_injOn_exp (ι := ι)
  open scoped Matrix.Norms.Operator in
  have hmap := hF.map_nhds_eq_of_surj hsurj
  have hF0 : F 0 = 1 := by simp [F, exp_zero]
  rw [hF0] at hmap
  have hcont : ∀ᶠ p in 𝓝 (0 : P), L₃ p + L₃ p ∈ U := by
    have h : Filter.Tendsto (fun p => L₃ p + L₃ p) (𝓝 0) (𝓝 0) := by
      have h1 : Filter.Tendsto (fun p => L₃ p + L₃ p) (𝓝 0) (𝓝 (L₃ 0 + L₃ 0)) :=
        (L₃.continuous.add L₃.continuous).tendsto 0
      rwa [map_zero, add_zero] at h1
    exact h hU
  refine Filter.Eventually.filter_mono hmap.ge
    (Filter.eventually_map.2 (hcont.mono fun p hp hA => ?_))
  have hX := exp_transpose_mul_exp p.1.2.1
  have hY := exp_transpose_mul_exp p.2.1.2.1
  have hZ : (L₃ p)ᵀ = L₃ p := by
    change (p.2.2 + p.2.2ᵀ)ᵀ = p.2.2 + p.2.2ᵀ
    rw [transpose_add, transpose_transpose, add_comm]
  have h1 : exp (L₃ p + L₃ p) = exp 0 := by
    have h2 : (F p)ᵀ * F p = 1 := coe_transpose_mul ⟨_, hA⟩
    rw [exp_zero, ← h2, Matrix.exp_add_of_commute _ _ (Commute.refl _)]
    have h3 : (F p)ᵀ * F p = (exp (L₃ p))ᵀ * ((exp (L₂ p))ᵀ * ((exp (L₁ p))ᵀ * exp (L₁ p)) *
        exp (L₂ p)) * exp (L₃ p) := by
      simp only [F, transpose_mul, mul_assoc]
    have h4 : (exp (L₁ p))ᵀ * exp (L₁ p) = 1 := hX
    have h5 : (exp (L₂ p))ᵀ * exp (L₂ p) = 1 := hY
    rw [h3, h4, mul_one, h5, mul_one, ← Matrix.exp_transpose, hZ]
  have h2 : L₃ p + L₃ p = 0 := hinj hp (mem_of_mem_nhds hU) h1
  have h3 : L₃ p = 0 := by
    rw [← two_smul ℝ] at h2
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  refine ⟨p.1, p.1.2, p.2.1, p.2.1.2, ?_⟩
  change _ = exp (L₁ p) * exp (L₂ p) * exp (L₃ p)
  rw [h3, exp_zero, mul_one]
  rfl

variable (σ) in
/-- There is a countable set `s ⊆ SO(ι)` such that every rotation is of the form `r · exp X · exp Y`
with `r ∈ s`, `X ∈ 𝔪` and `Y ∈ 𝔱`. -/
theorem exists_countable_exp_mul_exp : ∃ s : Set (specialOrthogonalGroup ι ℝ), s.Countable ∧
    ∀ g : specialOrthogonalGroup ι ℝ, ∃ r ∈ s, ∃ X, ∃ hX : X ∈ offAlgebra σ, ∃ Y,
      ∃ hY : Y ∈ torusAlgebra σ, g = r * rot X hX.1 * rot Y hY.1 := by
  let N : Set (specialOrthogonalGroup ι ℝ) :=
    {A | ∃ X ∈ offAlgebra σ, ∃ Y ∈ torusAlgebra σ, exp X * exp Y = (A : Matrix ι ι ℝ)}
  have hN : N ∈ 𝓝 1 := by
    have h : Filter.Tendsto (Subtype.val : specialOrthogonalGroup ι ℝ → Matrix ι ι ℝ) (𝓝 1)
      (𝓝 1) := continuous_subtype_val.tendsto 1
    exact (h.eventually (eventually_exists_exp_mul_exp σ)).mono fun A hA => hA A.2
  have hN' (r : specialOrthogonalGroup ι ℝ) : (fun g => r⁻¹ * g) ⁻¹' N ∈ 𝓝 r := by
    have h : Filter.Tendsto (fun g => r⁻¹ * g) (𝓝 r) (𝓝 1) := by
      have h1 := (continuous_const_mul r⁻¹).tendsto r
      rwa [inv_mul_cancel] at h1
    exact h hN
  have : SecondCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℝ))
  have : SecondCountableTopology (specialOrthogonalGroup ι ℝ) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨s, hs, hU⟩ := TopologicalSpace.countable_cover_nhds hN'
  refine ⟨s, hs, fun g => ?_⟩
  obtain ⟨r, hr, X, hX, Y, hY, h⟩ := mem_iUnion₂.1 (hU ▸ mem_univ g)
  refine ⟨r, hr, X, hX, Y, hY, ?_⟩
  have h1 : rot X hX.1 * rot Y hY.1 = r⁻¹ * g := Subtype.ext h
  rw [mul_assoc, h1, mul_inv_cancel_left]

theorem countable_exp_eq_one : {Y : torusAlgebra σ | exp (Y : Matrix ι ι ℝ) = 1}.Countable := by
  obtain ⟨U, hU, hinj⟩ := exists_injOn_exp (ι := ι)
  have hW (Y : torusAlgebra σ) :
      {Z : torusAlgebra σ | (Z : Matrix ι ι ℝ) - (Y : Matrix ι ι ℝ) ∈ U} ∈ 𝓝 Y := by
    have h : Filter.Tendsto (fun Z : torusAlgebra σ => (Z : Matrix ι ι ℝ) - (Y : Matrix ι ι ℝ))
        (𝓝 Y) (𝓝 0) := by
      have h1 := (continuous_subtype_val.sub continuous_const).tendsto
        (f := fun Z : torusAlgebra σ => (Z : Matrix ι ι ℝ) - (Y : Matrix ι ι ℝ)) Y
      rwa [sub_self] at h1
    exact h hU
  have hexp {A B : torusAlgebra σ} (hA : exp (A : Matrix ι ι ℝ) = 1)
      (hB : exp (B : Matrix ι ι ℝ) = 1) : exp ((A : Matrix ι ι ℝ) - (B : Matrix ι ι ℝ)) = 1 := by
    have h := Matrix.exp_add_of_commute ((A : Matrix ι ι ℝ) - (B : Matrix ι ι ℝ)) B
      (((commute_of_mem A.2 B.2).sub_left (Commute.refl _)))
    rwa [sub_add_cancel, hA, hB, mul_one, eq_comm] at h
  have hW' (Y : torusAlgebra σ) : ∃ W ∈ 𝓝 Y,
      ({Z : torusAlgebra σ | exp (Z : Matrix ι ι ℝ) = 1} ∩ W).Subsingleton := by
    -- differences of close elements are small
    have hd : Filter.Tendsto (fun p : torusAlgebra σ × torusAlgebra σ =>
        (p.1 : Matrix ι ι ℝ) - (p.2 : Matrix ι ι ℝ)) (𝓝 (Y, Y)) (𝓝 0) := by
      have h1 := ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).tendsto
        (f := fun p : torusAlgebra σ × torusAlgebra σ =>
          (p.1 : Matrix ι ι ℝ) - (p.2 : Matrix ι ι ℝ)) (Y, Y)
      simp only [sub_self] at h1
      exact h1
    have h2 := hd hU
    rw [Filter.mem_map, nhds_prod_eq, Filter.mem_prod_same_iff] at h2
    obtain ⟨W, hW, hWU⟩ := h2
    refine ⟨W, hW, fun A hA B hB => Subtype.ext (sub_eq_zero.1 ?_)⟩
    have h3 : (A : Matrix ι ι ℝ) - (B : Matrix ι ι ℝ) ∈ U := hWU (mk_mem_prod hA.2 hB.2)
    exact hinj h3 (mem_of_mem_nhds hU) (by rw [hexp hA.1 hB.1, exp_zero])
  choose W hW hsub using hW'
  have : SecondCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℝ))
  have : SecondCountableTopology (torusAlgebra σ) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds hW
  refine (hs.biUnion fun Y _ => (hsub Y).countable).mono fun Z hZ => ?_
  obtain ⟨Y, hY, hZY⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ Z)
  exact mem_iUnion₂.2 ⟨Y, hY, hZ, hZY⟩

theorem coe_pow_rot {B : Matrix ι ι ℝ} (hB : Bᵀ = -B) (p : ℕ) :
    ((rot B hB ^ p : specialOrthogonalGroup ι ℝ) : Matrix ι ι ℝ) = exp (p • B) := by
  rw [SubmonoidClass.coe_pow, Matrix.exp_nsmul]
  rfl

variable (σ) in
/-- **Rotations of finite order.** There are countable sets `s, t ⊆ SO(ι)`, `1 ∉ t`, such that every
rotation `g ≠ 1` of finite order is of the form `h k h⁻¹` with `h = r · exp X`, where `r ∈ s`,
`X ∈ 𝔪` and `k ∈ t`. -/
theorem exists_countable_conj : ∃ s t : Set (specialOrthogonalGroup ι ℝ), s.Countable ∧
    t.Countable ∧ 1 ∉ t ∧ ∀ g : specialOrthogonalGroup ι ℝ, g ≠ 1 → IsOfFinOrder g →
      ∃ r ∈ s, ∃ X, ∃ hX : X ∈ offAlgebra σ, ∃ k ∈ t,
        g = r * rot X hX.1 * k * (r * rot X hX.1)⁻¹ := by
  obtain ⟨s, hs, hcov⟩ := exists_countable_exp_mul_exp σ
  refine ⟨s, {k | k ≠ 1 ∧ ∃ Y : torusAlgebra σ, IsOfFinOrder k ∧ k = rot Y Y.2.1}, hs, ?_,
    fun h => h.1 rfl, fun g hg hfin => ?_⟩
  · -- an element `exp Y` with `(exp Y) ^ p = 1` is `exp (p⁻¹ Z)` with `exp Z = 1`
    refine (countable_iUnion fun p : ℕ => (countable_exp_eq_one (σ := σ)).image fun Z =>
      rot ((p : ℝ)⁻¹ • Z : torusAlgebra σ) ((p : ℝ)⁻¹ • Z).2.1).mono ?_
    rintro k ⟨-, Y, hk, rfl⟩
    obtain ⟨p, hp, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hk
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    refine mem_iUnion.2 ⟨p, (p : ℝ) • Y, ?_, ?_⟩
    · have h2 := congrArg Subtype.val h1
      rw [coe_pow_rot, ← Nat.cast_smul_eq_nsmul ℝ] at h2
      exact h2
    · simp only [inv_smul_smul₀ hp0]
  · obtain ⟨B, hB, hBg⟩ := exists_skew_exp_eq g
    obtain ⟨R, hR⟩ := exists_conj_mem_torusAlgebra σ hB
    obtain ⟨r, hr, X, hX, Y, hY, hRY⟩ := hcov R⁻¹
    set Z := (R : Matrix ι ι ℝ) * B * (R : Matrix ι ι ℝ)ᵀ
    have hRg : R * g * R⁻¹ = rot Z hR.1 := by
      refine Subtype.ext ?_
      change (R : Matrix ι ι ℝ) * g * ((R⁻¹ : specialOrthogonalGroup ι ℝ) : Matrix ι ι ℝ) = exp Z
      have hu : IsUnit (R : Matrix ι ι ℝ) := IsUnit.of_mul_eq_one _ (coe_mul_transpose R)
      have hinv : (R : Matrix ι ι ℝ)⁻¹ = (R : Matrix ι ι ℝ)ᵀ :=
        Matrix.inv_eq_right_inv (coe_mul_transpose R)
      rw [coe_inv_eq, ← hBg, ← hinv, ← Matrix.exp_conj _ _ hu, hinv]
    have hgeq : g = R⁻¹ * rot Z hR.1 * R := by
      rw [← hRg]
      group
    have hcomm : rot Y hY.1 * rot Z hR.1 * (rot Y hY.1)⁻¹ = rot Z hR.1 := by
      have h : Commute (rot Y hY.1) (rot Z hR.1) := Subtype.ext (by
        have h1 := commute_of_mem hY hR
        change exp Y * exp Z = exp Z * exp Y
        rw [← Matrix.exp_add_of_commute _ _ h1, ← Matrix.exp_add_of_commute _ _ h1.symm, add_comm])
      rw [h.eq, mul_inv_cancel_right]
    refine ⟨r, hr, X, hX, rot Z hR.1, ⟨fun h => hg ?_, ⟨Z, hR⟩, ?_, rfl⟩, ?_⟩
    · rw [hgeq, h, mul_one, inv_mul_cancel]
    · rw [← hRg]
      exact (MulAut.conj R).toMonoidHom.isOfFinOrder hfin
    · calc g = R⁻¹ * rot Z hR.1 * (R⁻¹)⁻¹ := by rw [inv_inv]; exact hgeq
        _ = r * rot X hX.1 * (rot Y hY.1 * rot Z hR.1 * (rot Y hY.1)⁻¹) *
            (r * rot X hX.1)⁻¹ := by rw [hRY]; group
        _ = _ := by rw [hcomm]

/-! ### Dimensions -/

omit [Fintype ι] [DecidableEq ι] in
/-- The space `𝔪` has dimension at most `2m²`. -/
theorem finrank_offAlgebra_le : finrank ℝ (offAlgebra σ) ≤ 2 * m ^ 2 := by
  let K := (Fin m × Bool) ⊕ ({p : Fin m × Fin m // p.1 < p.2} × Bool × Bool)
  let L : offAlgebra σ →ₗ[ℝ] K → ℝ :=
    { toFun := fun B => Sum.elim (fun q => B.1 (σ.symm none) (σ.symm (some q))) fun q =>
        B.1 (σ.symm (some (q.1.1.1, q.2.1))) (σ.symm (some (q.1.1.2, q.2.2)))
      map_add' := fun A B => by ext (q | q) <;> rfl
      map_smul' := fun c B => by ext (q | q) <;> rfl }
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun B hB => Subtype.ext ?_
    have h1 (q : Fin m × Bool) : B.1 (σ.symm none) (σ.symm (some q)) = 0 := congrFun hB (Sum.inl q)
    have h2 (k l : Fin m) (hkl : k < l) (a b : Bool) :
        B.1 (σ.symm (some (k, a))) (σ.symm (some (l, b))) = 0 :=
      congrFun hB (Sum.inr (⟨(k, l), hkl⟩, a, b))
    have key (x y : Option (Fin m × Bool)) : B.1 (σ.symm x) (σ.symm y) = 0 := by
      rcases x with _ | ⟨k, a⟩ <;> rcases y with _ | ⟨l, b⟩
      · exact skew_apply_self B.2.1 _
      · exact h1 _
      · rw [skew_apply B.2.1, h1, neg_zero]
      · rcases lt_trichotomy k l with h | rfl | h
        · exact h2 k l h a b
        · exact B.2.2 _ _ (by simp [block])
        · rw [skew_apply B.2.1, h2 l k h, neg_zero]
    ext i j
    simpa using key (σ i) (σ j)
  refine (LinearMap.finrank_le_finrank_of_injective hL).trans ?_
  rw [finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    card_fin_lt, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have h := Nat.div_mul_le_self (m * (m - 1)) 2
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel] at h ⊢
    nlinarith

omit [Fintype ι] [DecidableEq ι] in
/-- The algebra `𝔱` has dimension at most `m`. -/
theorem finrank_torusAlgebra_le : finrank ℝ (torusAlgebra σ) ≤ m := by
  let L : torusAlgebra σ →ₗ[ℝ] Fin m → ℝ :=
    { toFun := fun B k => B.1 (σ.symm (some (k, false))) (σ.symm (some (k, true)))
      map_add' := fun A B => rfl
      map_smul' := fun c B => rfl }
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun B hB => Subtype.ext ?_
    have h1 (k : Fin m) : B.1 (σ.symm (some (k, false))) (σ.symm (some (k, true))) = 0 :=
      congrFun hB k
    have key (x y : Option (Fin m × Bool)) : B.1 (σ.symm x) (σ.symm y) = 0 := by
      rcases x with _ | ⟨k, a⟩ <;> rcases y with _ | ⟨l, b⟩
      · exact skew_apply_self B.2.1 _
      · exact B.2.2 _ _ (by simp [block])
      · exact B.2.2 _ _ (by simp [block])
      · rcases eq_or_ne k l with rfl | h
        · cases a <;> cases b
          exacts [skew_apply_self B.2.1 _, h1 k, by rw [skew_apply B.2.1, h1, neg_zero],
            skew_apply_self B.2.1 _]
        · exact B.2.2 _ _ (by simpa [block] using h)
    ext i j
    simpa using key (σ i) (σ j)
  exact (LinearMap.finrank_le_finrank_of_injective hL).trans (by simp)

include σ in
/-- The covering dimension of the rotation group `SO(ι)` in odd dimension `2m + 1` is at most
`m (2m + 1)`. -/
theorem hasCoveringDimLE_specialOrthogonalGroup :
    HasCoveringDimLE (specialOrthogonalGroup ι ℝ) (m * (2 * m + 1)) := by
  open scoped Matrix.Norms.Operator in
  have h : IsDiffImage (m * (2 * m + 1)) (specialOrthogonalGroup ι ℝ : Set (Matrix ι ι ℝ)) := by
    refine .of_countable (ι := Unit) (E := offAlgebra σ × torusAlgebra σ) ?_ (fun _ => univ)
      (fun _ p => exp ((p.1 : Matrix ι ι ℝ) + (p.2 : Matrix ι ι ℝ))) (fun _ => ?_) fun R hR => ?_
    · rw [finrank_prod]
      have h1 := finrank_offAlgebra_le (σ := σ)
      have h2 := finrank_torusAlgebra_le (σ := σ)
      nlinarith
    · have hexp : Differentiable ℝ (exp : Matrix ι ι ℝ → Matrix ι ι ℝ) := fun x =>
        (exp_analytic (𝕂 := ℝ) x).differentiableAt
      let L : offAlgebra σ × torusAlgebra σ →L[ℝ] Matrix ι ι ℝ :=
        (offAlgebra σ).subtypeL.comp (.fst ℝ _ _) + (torusAlgebra σ).subtypeL.comp (.snd ℝ _ _)
      exact (hexp.comp L.differentiable).differentiableOn
    · obtain ⟨B, hB, hBR⟩ := exists_skew_exp_eq ⟨R, hR⟩
      obtain ⟨X, hX, Y, hY, hXY⟩ := exists_add_eq (σ := σ) hB
      refine mem_iUnion.2 ⟨(), (⟨X, hX⟩, ⟨Y, hY⟩), mem_univ _, ?_⟩
      change exp (X + Y) = R
      rw [hXY, hBR]
  open scoped Matrix.Norms.Operator in
  exact hasCoveringDimLE_of_dimH_le h.dimH_le

end Finite

end TopComb.BlockTorus
