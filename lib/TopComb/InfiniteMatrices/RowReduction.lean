module

public import TopComb.InfiniteMatrices.Tight
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Logic.Relation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Row reduction of tight matrices with countably many rows

Let `J ⊆ I` and let `A` be an `I × J` matrix over a division ring with rows of finite support. The
matrix is *proudly diagonal* if `A i j = 0` for `i ≠ j` and `A j j ≠ 0` for all `j ∈ J`; the rows
with index in `I \ J` are then zero. For `I = ℕ` the matrix `A` is *reducible* to `B` if there are
matrices `A = C 0, C 1, C 2, …` such that `C (k + 1)` arises from `C k` by finitely many elementary
row operations and the first `k` rows of `C k` and `B` agree.

R. Aharoni and H. Guo showed that a tight matrix can be reduced to a proudly diagonal matrix, where
the columns are numbered in the same way as the rows. For a general subset `J ⊆ ℕ` the rows with
index in `ℕ \ J` have to be reduced to zero, which requires linear relations between the rows of
`A`. The result is: `A` is reducible to a proudly diagonal matrix if and only if it is tight and the
space of vectors `c` of finite support with `c A = 0` has at least dimension `|ℕ \ J|`. The second
condition holds for every tight matrix if `J = ℕ` or if `J` is finite. For
`J = {1, 2, …} ⊆ ℕ = {0, 1, …}` it does not hold for the tight matrix with rows
`e 1, e 2, …`.

## Main definitions

* `TopComb.InfiniteMatrices.RowOperation`, `TopComb.InfiniteMatrices.RowReduces`,
  `TopComb.InfiniteMatrices.IsReducibleTo`, `TopComb.InfiniteMatrices.IsProudlyDiagonal`,
  `TopComb.InfiniteMatrices.IsProudlyRowDiagonalizable`.

## Main results

* `TopComb.InfiniteMatrices.isProudlyRowDiagonalizable_iff`: the characterization for `J ⊆ ℕ`.
* `TopComb.InfiniteMatrices.isProudlyRowDiagonalizable_iff_isTight`: the equivalence with tightness
  if `J = ℕ` or `J` is finite.
* `TopComb.InfiniteMatrices.isTight_iff_exists_rowReduces`: the equivalence for finite `I` and
  finitely many row operations.
* `TopComb.InfiniteMatrices.isTight_shift` and
  `TopComb.InfiniteMatrices.not_isProudlyRowDiagonalizable_shift`: the example with
  `J = {1, 2, …}`.

## References

* R. Aharoni, H. Guo, *Tight infinite matrices*,
  [arXiv:2301.10312](https://arxiv.org/abs/2301.10312)
-/

@[expose] public section

namespace TopComb.InfiniteMatrices

open Set Submodule Cardinal

universe u v w

variable {I : Type u} {J : Type v} {K : Type w} [DivisionRing K]

/-! ### Definitions -/

open Classical in
/-- An *elementary row operation* exchanges two rows, or replaces a row `A i` by a linear
combination of finitely many rows in which `A i` has a nonzero coefficient (arXiv:2301.10312,
Section 2). -/
def RowOperation (A B : I → J →₀ K) : Prop :=
  (∃ i k, B = A ∘ Equiv.swap i k) ∨
    ∃ i, ∃ c : I →₀ K, c i ≠ 0 ∧ B = Function.update A i (c.sum fun k a ↦ a • A k)

/-- The matrix `B` is obtained from `A` by finitely many elementary row operations. -/
def RowReduces (A B : I → J →₀ K) : Prop :=
  Relation.ReflTransGen RowOperation A B

/-- A matrix `A` with rows indexed by `ℕ` is *reducible* to `B` if there is a sequence of matrices
`A = C 0, C 1, …` such that `C (k + 1)` is obtained from `C k` by finitely many elementary row
operations and `C k` has the same first `k` rows as `B` (arXiv:2301.10312, Section 2). -/
def IsReducibleTo (A B : ℕ → J →₀ K) : Prop :=
  ∃ C : ℕ → ℕ → J →₀ K, C 0 = A ∧ (∀ k, RowReduces (C k) (C (k + 1))) ∧
    ∀ k, ∀ i < k, C k i = B i

/-- For `J ⊆ I`, an `I × J` matrix `B` is *proudly diagonal* if `B i j = 0` for `i ≠ j` and
`B j j ≠ 0` for all `j ∈ J` (arXiv:2301.10312, Section 2). -/
def IsProudlyDiagonal {J : Set I} (B : I → J →₀ K) : Prop :=
  (∀ (i : I) (j : J), i ≠ j → B i j = 0) ∧ ∀ j : J, B j j ≠ 0

/-- For `J ⊆ ℕ`, an `ℕ × J` matrix is *proudly row-diagonalizable* if it is reducible to a proudly
diagonal matrix (arXiv:2301.10312, Section 2). -/
def IsProudlyRowDiagonalizable {J : Set ℕ} (A : ℕ → J →₀ K) : Prop :=
  ∃ B : ℕ → J →₀ K, IsProudlyDiagonal B ∧ IsReducibleTo A B

/-! ### Invariants of row operations -/

/-- An elementary row operation is the multiplication by an invertible matrix from the left. -/
theorem RowOperation.exists_linearEquiv {A B : I → J →₀ K} (h : RowOperation A B) :
    ∃ T : (I →₀ K) ≃ₗ[K] (I →₀ K),
      Finsupp.linearCombination K B = Finsupp.linearCombination K A ∘ₗ T.toLinearMap := by
  classical
  rcases h with ⟨i, k, rfl⟩ | ⟨i, c, hc, rfl⟩
  · refine ⟨Finsupp.domLCongr (Equiv.swap i k), Finsupp.lhom_ext fun l a ↦ ?_⟩
    simp only [Finsupp.linearCombination_single, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Finsupp.domLCongr_single, Function.comp_apply]
  · let T : (I →₀ K) →ₗ[K] (I →₀ K) :=
      LinearMap.id + (Finsupp.lapply i).smulRight (c - Finsupp.single i 1)
    have hT : ∀ v, T v = v + v i • (c - Finsupp.single i 1) := fun v ↦ by simp [T]
    have hTi : ∀ v, T v i = v i * c i := fun v ↦ by simp [hT, mul_sub]
    have hbij : Function.Bijective T := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro v hv
        have hvi : v i = 0 := by
          have := hTi v
          rw [hv, Finsupp.zero_apply, eq_comm, mul_eq_zero] at this
          exact this.resolve_right hc
        rwa [hT, hvi, zero_smul, add_zero] at hv
      · intro y
        refine ⟨y - (y i * (c i)⁻¹) • (c - Finsupp.single i 1), ?_⟩
        have : (y - (y i * (c i)⁻¹) • (c - Finsupp.single i 1) : I →₀ K) i = y i * (c i)⁻¹ := by
          simp [mul_sub, mul_assoc, inv_mul_cancel₀ hc]
        rw [hT, this, sub_add_cancel]
    refine ⟨LinearEquiv.ofBijective T hbij, Finsupp.lhom_ext fun l a ↦ ?_⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.ofBijective_apply, hT, map_add,
      map_smul, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul]
    by_cases hl : l = i
    · subst hl
      simp [Finsupp.linearCombination_apply, ← smul_add]
    · simp [hl]

theorem RowReduces.exists_linearEquiv {A B : I → J →₀ K} (h : RowReduces A B) :
    ∃ T : (I →₀ K) ≃ₗ[K] (I →₀ K),
      Finsupp.linearCombination K B = Finsupp.linearCombination K A ∘ₗ T.toLinearMap := by
  induction h with
  | refl => exact ⟨LinearEquiv.refl K _, by ext; simp⟩
  | tail _ hstep ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨T', hT'⟩ := hstep.exists_linearEquiv
    refine ⟨T'.trans T, ?_⟩
    rw [hT', hT]
    rfl

/-- Row operations preserve tightness. -/
theorem RowReduces.isTight_iff {A B : I → J →₀ K} (h : RowReduces A B) :
    IsTight B ↔ IsTight A := by
  obtain ⟨T, hT⟩ := h.exists_linearEquiv
  rw [isTight_iff_span_eq_top, isTight_iff_span_eq_top, ← Finsupp.range_linearCombination,
    ← Finsupp.range_linearCombination, hT, LinearMap.range_comp, LinearEquiv.range,
    LinearMap.range_eq_map]

/-- Row operations preserve the dimension of the space of linear relations between the rows. -/
theorem RowReduces.rank_ker_eq {A B : I → J →₀ K} (h : RowReduces A B) :
    Module.rank K (LinearMap.ker (Finsupp.linearCombination K B)) =
      Module.rank K (LinearMap.ker (Finsupp.linearCombination K A)) := by
  obtain ⟨T, hT⟩ := h.exists_linearEquiv
  rw [hT, LinearMap.ker_comp]
  exact (T.submoduleMap _).rank_eq.trans (by
    rw [Submodule.map_comap_eq_of_surjective T.surjective])

/-! ### The reduction of one row -/

section Step

variable {J : Set I}

open Classical in
/-- The `I × J` matrix with rows `e i` for `i ∈ J` and `0` for `i ∉ J`. -/
noncomputable def unitMatrix (J : Set I) (K : Type w) [DivisionRing K] (i : I) : J →₀ K :=
  if h : i ∈ J then Finsupp.single ⟨i, h⟩ 1 else 0

theorem unitMatrix_apply_of_ne {i : I} {j : J} (h : i ≠ j) : unitMatrix J K i j = 0 := by
  unfold unitMatrix
  split_ifs with hi
  · exact Finsupp.single_eq_of_ne fun h' ↦ h (congrArg Subtype.val h').symm
  · rfl

theorem unitMatrix_apply_self (j : J) : unitMatrix J K j j = 1 := by
  simp [unitMatrix]

theorem isProudlyDiagonal_unitMatrix : IsProudlyDiagonal (unitMatrix J K) :=
  ⟨fun _ _ h ↦ unitMatrix_apply_of_ne h, fun j ↦ by simp [unitMatrix_apply_self]⟩

/-- If the rows with index in `S` are reduced and `c` is supported in `S`, then the linear
combination `∑ i, c i • B i` has the entries `c j` for `j ∈ J`. -/
private theorem linearCombination_apply_of_support_subset {B : I → J →₀ K} {S : Finset I}
    (hB : ∀ i ∈ S, B i = unitMatrix J K i) {c : I →₀ K} (hc : ∀ i ∉ S, c i = 0) (j : J) :
    Finsupp.linearCombination K B c j = c j := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single (j : I)]
  · by_cases hj : (j : I) ∈ S
    · simp [hB j hj, unitMatrix_apply_self]
    · simp [hc j hj]
  · intro i hi hij
    have hiS : i ∈ S := by
      by_contra h
      exact Finsupp.mem_support_iff.1 hi (hc i h)
    simp [hB i hiS, unitMatrix_apply_of_ne hij]
  · intro hj
    simp [Finsupp.notMem_support_iff.1 hj]

/-- There is a linear combination of the rows with the value `unitMatrix J K k` that uses a row that
is not reduced. -/
private theorem exists_linearCombination_eq_unitMatrix {B : I → J →₀ K} (hB : IsTight B)
    (hrank : lift.{w} #(Jᶜ : Set I) ≤
      Module.rank K (LinearMap.ker (Finsupp.linearCombination K B)))
    {S : Finset I} (hS : ∀ i ∈ S, B i = unitMatrix J K i) {k : I} (hk : k ∉ S) :
    ∃ c : I →₀ K, Finsupp.linearCombination K B c = unitMatrix J K k ∧ ∃ i ∉ S, c i ≠ 0 := by
  classical
  by_contra! hcon
  by_cases hkJ : k ∈ J
  · obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
      ((isTight_iff_span_eq_top B).1 hB ▸ mem_top : unitMatrix J K k ∈ span K (range B))
    have hc' := hcon c hc
    have h1 := linearCombination_apply_of_support_subset hS hc' ⟨k, hkJ⟩
    rw [Finsupp.linearCombination_apply, hc, hc' k hk,
      unitMatrix_apply_self (K := K) (⟨k, hkJ⟩ : J)] at h1
    exact one_ne_zero h1
  · have hzero : unitMatrix J K k = 0 := by simp [unitMatrix, hkJ]
    let T : Finset I := S.filter (· ∉ J)
    have hker : LinearMap.ker (Finsupp.linearCombination K B) ≤
        Finsupp.supported K K (T : Set I) := by
      intro c hc
      have hc' := hcon c (by rw [LinearMap.mem_ker.1 hc, hzero])
      rw [Finsupp.mem_supported]
      intro i hi
      have hi' : c i ≠ 0 := Finsupp.mem_support_iff.1 hi
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, fun hiJ ↦ hi' ?_⟩)
      · by_contra h
        exact hi' (hc' i h)
      · have := linearCombination_apply_of_support_subset hS hc' ⟨i, hiJ⟩
        rw [LinearMap.mem_ker.1 hc] at this
        exact this.symm
    have h1 : Module.rank K (LinearMap.ker (Finsupp.linearCombination K B)) ≤
        (T.card : Cardinal) := by
      refine (Submodule.rank_mono hker).trans ?_
      rw [(Finsupp.supportedEquivFinsupp (R := K) (M := K) (T : Set I)).rank_eq]
      simp
    have h2 : ((T.card + 1 : ℕ) : Cardinal) ≤ lift.{w} #(Jᶜ : Set I) := by
      have hkT : k ∉ T := fun h ↦ hk (Finset.mem_filter.1 h).1
      rw [← Finset.card_insert_of_notMem hkT, ← lift_natCast.{w}, lift_le]
      refine (mk_coe_finset (s := insert k T)).symm.le.trans (mk_le_mk_of_subset fun i hi ↦ ?_)
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hi) with rfl | hi
      · exact hkJ
      · exact (Finset.mem_filter.1 hi).2
    have h3 := (h2.trans hrank).trans h1
    exact absurd (Nat.cast_le.1 h3) (by omega)

/-- One more row can be reduced by finitely many row operations that do not change the reduced
rows. -/
private theorem exists_rowReduces_step {B : I → J →₀ K} (hB : IsTight B)
    (hrank : lift.{w} #(Jᶜ : Set I) ≤
      Module.rank K (LinearMap.ker (Finsupp.linearCombination K B)))
    {S : Finset I} (hS : ∀ i ∈ S, B i = unitMatrix J K i) {k : I} (hk : k ∉ S) :
    ∃ B', RowReduces B B' ∧ (∀ i ∈ S, B' i = unitMatrix J K i) ∧ B' k = unitMatrix J K k := by
  classical
  obtain ⟨c, hc, i, hi, hci⟩ := exists_linearCombination_eq_unitMatrix hB hrank hS hk
  rw [Finsupp.linearCombination_apply] at hc
  have h₁ : RowOperation B (Function.update B i (unitMatrix J K k)) :=
    Or.inr ⟨i, c, hci, by rw [hc]⟩
  have h₂ : RowOperation (Function.update B i (unitMatrix J K k))
      (Function.update B i (unitMatrix J K k) ∘ Equiv.swap i k) := Or.inl ⟨i, k, rfl⟩
  refine ⟨_, (Relation.ReflTransGen.single h₁).tail h₂, ?_, ?_⟩
  · intro s hs
    have h1 : s ≠ i := fun h ↦ hi (h ▸ hs)
    have h2 : s ≠ k := fun h ↦ hk (h ▸ hs)
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Function.update_of_ne h1, hS s hs]
  · simp

end Step

/-! ### The characterizations -/

/-- For finite `J` the space of relations between the rows of a tight matrix has dimension
`|I \ J|`. -/
theorem IsTight.rank_ker_eq {J : Set I} {A : I → J →₀ K} (hA : IsTight A) (hJ : J.Finite) :
    Module.rank K (LinearMap.ker (Finsupp.linearCombination K A)) =
      lift.{w} #(Jᶜ : Set I) := by
  have h1 := LinearMap.rank_range_add_rank_ker (Finsupp.linearCombination K A)
  rw [Finsupp.range_linearCombination, (isTight_iff_span_eq_top A).1 hA, rank_top,
    rank_finsupp_self, rank_finsupp_self, ← mk_sum_compl J, lift_add] at h1
  have : Finite J := hJ
  exact Cardinal.eq_of_add_eq_add_left h1 (lift_lt_aleph0.2 (lt_aleph0_of_finite J))

/-- If a proudly diagonal matrix is obtained from `A` up to the row `j` for every `j ∈ J`, then `A`
is tight. -/
private theorem isTight_of_forall_rowReduces {J : Set I} {A B : I → J →₀ K}
    (hB : IsProudlyDiagonal B) (h : ∀ j : J, ∃ C, RowReduces A C ∧ C j = B j) : IsTight A := by
  rw [isTight_iff_forall_isStubborn]
  intro j
  obtain ⟨C, hC, hj⟩ := h j
  have hspan : span K (range C) = span K (range A) := by
    obtain ⟨T, hT⟩ := hC.exists_linearEquiv
    rw [← Finsupp.range_linearCombination, ← Finsupp.range_linearCombination, hT,
      LinearMap.range_comp, LinearEquiv.range, LinearMap.range_eq_map]
  rw [isStubborn_iff, ← hspan]
  have hBj : B j = Finsupp.single j (B j j) := by
    ext k
    by_cases hjk : j = k
    · simp [hjk]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hjk), hB.1 _ _ fun h ↦ hjk (Subtype.ext h)]
  have : Finsupp.single j 1 = (B j j)⁻¹ • C j := by
    rw [hj, hBj]
    simp [inv_mul_cancel₀ (hB.2 j)]
  rw [this]
  exact smul_mem _ _ (subset_span ⟨_, rfl⟩)

/-- **Proudly row-diagonalizable matrices.** Let `J ⊆ ℕ`. An `ℕ × J` matrix `A` with rows of finite
support is reducible to a proudly diagonal matrix if and only if it is tight and the space of
linear relations between the rows of `A` has at least dimension `|ℕ \ J|`. This is the form of
Theorem 2.5 of arXiv:2301.10312 for all subsets `J`. -/
theorem isProudlyRowDiagonalizable_iff {J : Set ℕ} (A : ℕ → J →₀ K) :
    IsProudlyRowDiagonalizable A ↔ IsTight A ∧
      lift.{w} #(Jᶜ : Set ℕ) ≤ Module.rank K (LinearMap.ker (Finsupp.linearCombination K A)) := by
  constructor
  · rintro ⟨B, hB, C, hC0, hC, hCB⟩
    have hred : ∀ k, RowReduces A (C k) := by
      intro k
      induction k with
      | zero => exact hC0 ▸ Relation.ReflTransGen.refl
      | succ k ih => exact ih.trans (hC k)
    refine ⟨isTight_of_forall_rowReduces hB fun j ↦
      ⟨C (j + 1), hred _, hCB _ _ (Nat.lt_succ_self _)⟩, ?_⟩
    have key : ∀ T : Finset ℕ, (∀ t ∈ T, t ∉ J) →
        (T.card : Cardinal) ≤ Module.rank K (LinearMap.ker (Finsupp.linearCombination K A)) := by
      intro T hT
      rw [← (hred (T.sup id + 1)).rank_ker_eq]
      have hmem : ∀ t : T, Finsupp.single (t : ℕ) (1 : K) ∈
          LinearMap.ker (Finsupp.linearCombination K (C (T.sup id + 1))) := by
        intro t
        have ht : B t = 0 := by
          ext j
          exact hB.1 _ _ fun h ↦ hT t t.2 (h ▸ j.2)
        rw [LinearMap.mem_ker, Finsupp.linearCombination_single,
          hCB _ (t : ℕ) (Nat.lt_succ_of_le (Finset.le_sup (f := id) t.2)), ht, smul_zero]
      have hli : LinearIndependent K
          fun t : T ↦ (⟨_, hmem t⟩ : LinearMap.ker (Finsupp.linearCombination K _)) := by
        refine LinearIndependent.of_comp (Submodule.subtype _) ?_
        exact (Finsupp.linearIndependent_single_one K ℕ).comp _ Subtype.val_injective
      simpa using hli.cardinal_lift_le_rank
    by_cases hfin : (Jᶜ : Set ℕ).Finite
    · obtain ⟨T, hT⟩ := hfin.exists_finset_coe
      have hcard : #(Jᶜ : Set ℕ) = T.card := by
        rw [← hT]
        exact mk_coe_finset
      rw [hcard, lift_natCast]
      exact key T fun t ht ↦ (hT ▸ Finset.mem_coe.2 ht : t ∈ Jᶜ)
    · have h1 : lift.{w} #(Jᶜ : Set ℕ) ≤ ℵ₀ := lift_le_aleph0.2 mk_le_aleph0
      refine h1.trans (aleph0_le.2 fun n ↦ ?_)
      obtain ⟨T, hT, rfl⟩ := Set.Infinite.exists_subset_card_eq hfin n
      exact key T fun t ht ↦ hT ht
  · rintro ⟨hA, hrank⟩
    let Good : ℕ → (ℕ → J →₀ K) → Prop := fun k B ↦
      RowReduces A B ∧ ∀ i < k, B i = unitMatrix J K i
    have hstep : ∀ k (B : {B // Good k B}), ∃ B' : {B // Good (k + 1) B},
        RowReduces B.1 B'.1 := by
      rintro k ⟨B, hAB, hB⟩
      obtain ⟨B', h1, h2, h3⟩ := exists_rowReduces_step (hAB.isTight_iff.2 hA)
        (hAB.rank_ker_eq ▸ hrank) (S := Finset.range k)
        (fun i hi ↦ hB i (Finset.mem_range.1 hi)) (k := k) (by simp)
      refine ⟨⟨B', hAB.trans h1, fun i hi ↦ ?_⟩, h1⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h2 i (Finset.mem_range.2 hi)
      · exact h3
    choose next hnext using hstep
    let s : ∀ k, {B // Good k B} := fun k ↦
      Nat.rec ⟨A, Relation.ReflTransGen.refl, by simp⟩ (fun k B ↦ next k B) k
    exact ⟨unitMatrix J K, isProudlyDiagonal_unitMatrix, fun k ↦ (s k).1, rfl,
      fun k ↦ hnext k (s k), fun k ↦ (s k).2.2⟩

/-- **Tightness and row reduction.** Let `J = ℕ`, or let `J ⊆ ℕ` be finite. An `ℕ × J` matrix with
rows of finite support is tight if and only if it is proudly row-diagonalizable. This is Theorem 2.5
of arXiv:2301.10312 for these `J`, in particular for all initial segments `J` of `ℕ`. -/
theorem isProudlyRowDiagonalizable_iff_isTight {J : Set ℕ} (hJ : J = univ ∨ J.Finite)
    (A : ℕ → J →₀ K) : IsProudlyRowDiagonalizable A ↔ IsTight A := by
  rw [isProudlyRowDiagonalizable_iff, and_iff_left_iff_imp]
  intro hA
  rcases hJ with rfl | hJ
  · simp
  · exact (hA.rank_ker_eq hJ).ge

/-- **Tightness and row reduction for finite `I`.** Let `I` be finite and `J ⊆ I`. An `I × J` matrix
is tight if and only if it can be transformed into a proudly diagonal matrix by finitely many
elementary row operations (arXiv:2301.10312, Theorem 2.5, for finite `I`). -/
theorem isTight_iff_exists_rowReduces [Finite I] {J : Set I} (A : I → J →₀ K) :
    IsTight A ↔ ∃ B, IsProudlyDiagonal B ∧ RowReduces A B := by
  classical
  refine ⟨fun hA ↦ ?_, fun ⟨B, hB, hAB⟩ ↦ isTight_of_forall_rowReduces hB fun j ↦ ⟨B, hAB, rfl⟩⟩
  have key : ∀ S : Finset I, ∃ B, RowReduces A B ∧ ∀ i ∈ S, B i = unitMatrix J K i := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨A, Relation.ReflTransGen.refl, by simp⟩
    | insert k S hk ih =>
      obtain ⟨B, hAB, hB⟩ := ih
      obtain ⟨B', h1, h2, h3⟩ := exists_rowReduces_step (hAB.isTight_iff.2 hA)
        (hAB.rank_ker_eq ▸ (hA.rank_ker_eq (Set.toFinite J)).ge) hB hk
      refine ⟨B', hAB.trans h1, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h3
      · exact h2 i hi
  have := Fintype.ofFinite I
  obtain ⟨B, hAB, hB⟩ := key Finset.univ
  obtain rfl : B = unitMatrix J K := funext fun i ↦ hB i (Finset.mem_univ i)
  exact ⟨_, isProudlyDiagonal_unitMatrix, hAB⟩

/-! ### An example with `J ≠ ℕ` -/

/-- For `J = {1, 2, …} ⊆ ℕ`, the `ℕ × J` matrix whose row with index `i` is the unit vector
`e (i + 1)`. -/
noncomputable def shift (K : Type w) [DivisionRing K] (i : ℕ) : ({0}ᶜ : Set ℕ) →₀ K :=
  Finsupp.single ⟨i + 1, Nat.succ_ne_zero i⟩ 1

/-- The matrix `shift K` is tight. -/
theorem isTight_shift : IsTight (shift K) := by
  intro x hx
  ext ⟨j, hj⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  simpa [shift] using mulVec_eq_zero_iff.1 hx i

/-- The matrix `shift K` is not proudly row-diagonalizable: a proudly diagonal matrix with columns
`{1, 2, …}` has the row `0` with index `0`, and the rows of `shift K` are linearly independent. -/
theorem not_isProudlyRowDiagonalizable_shift : ¬ IsProudlyRowDiagonalizable (shift K) := by
  rw [isProudlyRowDiagonalizable_iff]
  rintro ⟨-, h⟩
  have hli : LinearIndependent K (shift K) := by
    refine (Finsupp.linearIndependent_single_one K _).comp
      (fun i : ℕ ↦ (⟨i + 1, Nat.succ_ne_zero i⟩ : ({0}ᶜ : Set ℕ))) fun i k hik ↦ ?_
    exact Nat.succ_injective (congrArg Subtype.val hik)
  rw [linearIndependent_iff_ker.1 hli, rank_bot, compl_compl] at h
  simp at h

end TopComb.InfiniteMatrices
