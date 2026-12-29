module

public import TopComb.InfiniteMatrices.Tight
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Algebra.BigOperators.Finprod
import TopComb.InfiniteMatchings.StepwiseMatching

/-!
# Tight infinite matrices are loaded

Let `A` be a matrix over a division ring `K`, with index sets `I` and `J` of any cardinality and
rows of finite support, such that the system `A x = 0` has only the trivial solution. Then there is
an injection `φ : J → I` with `A (φ j) j ≠ 0` for all `j`. This is a theorem of J. P. Gollin and
A. Joó. The proof follows R. Aharoni and H. Guo.

Call a set `D` of columns and a set `R` of rows tight if every vector `x` with support in `D` that
satisfies the equations of `R` is zero. For `j ∈ D` the unit vector `e j` is a linear combination
`∑ i ∈ R, c i • A i` plus a vector supported outside `D`, so there is a row `i ∈ R` with `c i ≠ 0`
and `A i j ≠ 0`. A vector that is supported in `D \ {j}` and satisfies the equations of `R \ {i}`
satisfies the equation `i` as well, so `D \ {j}` and `R \ {i}` are tight. This is the step in
`TopComb.InfiniteMatchings.exists_injective_of_step`.

## Main results

* `TopComb.InfiniteMatrices.IsTight.isLoaded`: a tight matrix is loaded.
* `TopComb.InfiniteMatrices.exists_injective_matrix_ne_zero`: the same statement for a matrix
  `A : Matrix I J K` whose rows have finite support.
* `TopComb.InfiniteMatrices.IsTight.lift_mk_le`: a tight matrix has at least as many rows as
  columns.

## References

* R. Aharoni, H. Guo, *Tight infinite matrices*,
  [arXiv:2301.10312](https://arxiv.org/abs/2301.10312)
* J. P. Gollin, A. Joó, *Matching variables to equations in infinite linear equation systems*,
  Linear Algebra Appl. 660 (2023), 40–46
-/

@[expose] public section

namespace TopComb.InfiniteMatrices

open Set Submodule

universe u v w

variable {I : Type u} {J : Type v} {K : Type w} [DivisionRing K]

/-- The submatrix with columns `D` and rows `R` is tight. -/
private def IsTightOn (A : I → J →₀ K) (D : Set J) (R : Set I) : Prop :=
  ∀ x : J → K, (∀ j ∉ D, x j = 0) → (∀ i ∈ R, Finsupp.linearCombination K x (A i) = 0) → x = 0

private theorem IsTightOn.mono {A : I → J →₀ K} {D D' : Set J} {R R' : Set I}
    (h : IsTightOn A D R) (hD : D' ⊆ D) (hR : ∀ j ∈ D', ∀ i ∈ R \ R', ¬ A i j ≠ 0) :
    IsTightOn A D' R' := by
  intro x hx hx'
  refine h x (fun j hj ↦ hx j fun hj' ↦ hj (hD hj')) fun i hi ↦ ?_
  by_cases hi' : i ∈ R'
  · exact hx' i hi'
  · rw [Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j ∈ D'
    · simp [not_not.1 (hR j hj i ⟨hi, hi'⟩)]
    · simp [hx j hj]

private theorem IsTightOn.exists_remove {A : I → J →₀ K} {D : Set J} {R : Set I}
    (h : IsTightOn A D R) {j : J} (hj : j ∈ D) :
    ∃ i ∈ R, A i j ≠ 0 ∧ IsTightOn A (D \ {j}) (R \ {i}) := by
  have hmem : Finsupp.single j (1 : K) ∈ span K (A '' R) ⊔ Finsupp.supported K K Dᶜ := by
    by_contra hj'
    obtain ⟨x, hx, hx'⟩ := exists_linearCombination_eq_one hj'
    have : x = 0 := by
      refine h x (fun k hk ↦ ?_) fun i hi ↦ hx' _ (mem_sup_left (subset_span ⟨i, hi, rfl⟩))
      simpa using hx' _ (mem_sup_right (Finsupp.single_mem_supported K (1 : K) hk))
    simp [this] at hx
  obtain ⟨u, hu, g, hg, hug⟩ := mem_sup.1 hmem
  obtain ⟨c, hc, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 hu
  rw [Finsupp.mem_supported] at hc hg
  have hgj : ∀ k ∈ D, g k = 0 := fun k hk ↦ by
    by_contra hk'
    exact hg (Finsupp.mem_support_iff.2 hk') hk
  have hsum : ∑ i ∈ c.support, c i * A i j = 1 := by
    have := DFunLike.congr_fun hug j
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply, hgj j hj]
      using this
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ one_ne_zero)
  refine ⟨i, hc hi, right_ne_zero_of_mul hne, fun x hx hx' ↦ ?_⟩
  have hxj : x j = 0 := hx j (by simp)
  have hgx : Finsupp.linearCombination K x g = 0 := by
    rw [Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp [hx k fun hk' ↦ hg hk hk'.1]
  have hci : c i * Finsupp.linearCombination K x (A i) = 0 := by
    have := congrArg (Finsupp.linearCombination K x) hug
    rw [map_add, hgx, add_zero, Finsupp.linearCombination_single, hxj, smul_zero,
      Finsupp.linearCombination_apply K c, Finsupp.sum, map_sum, Finset.sum_eq_single i] at this
    · simpa using this
    · intro k hk hki
      rw [map_smul, hx' k ⟨hc hk, hki⟩, smul_zero]
    · exact fun hi' ↦ absurd hi hi'
  refine h x (fun k hk ↦ hx k fun hk' ↦ hk hk'.1) fun k hk ↦ ?_
  by_cases hki : k = i
  · rw [hki]
    exact (mul_eq_zero.1 hci).resolve_left (left_ne_zero_of_mul hne)
  · exact hx' k ⟨hk, hki⟩

/-- **Tight matrices are loaded** (J. P. Gollin, A. Joó). If the system `A x = 0`, where `A` is a
matrix with index sets `I` and `J` of any cardinality and rows of finite support, has only the
trivial solution, then there is an injection `φ : J → I` such that `A (φ j) j ≠ 0` for all `j`. This
is Theorem 1.4 of arXiv:2301.10312, for matrices over a division ring. -/
theorem IsTight.isLoaded {A : I → J →₀ K} (hA : IsTight A) : IsLoaded A := by
  obtain ⟨f, hf, hf'⟩ := InfiniteMatchings.exists_injective_of_step
    (r := fun j i ↦ A i j ≠ 0) (P := IsTightOn A) (D := univ) (R := univ)
    (fun i ↦ ((A i).hasFiniteSupport.countable))
    (fun D D' R R' hD _ h hP ↦ hP.mono hD h) (fun D R h j hj ↦ h.exists_remove hj)
    (fun x _ hx ↦ hA x (mulVec_eq_zero_iff.2 fun i ↦ hx i (mem_univ i)))
  exact ⟨fun j ↦ f ⟨j, mem_univ j⟩, fun j j' h ↦ congrArg Subtype.val (hf h),
    fun j ↦ (hf' ⟨j, mem_univ j⟩).2⟩

/-- The theorem that tight matrices are loaded, for a matrix `A : Matrix I J K` whose rows have
finite support: if `∑ j, A i j * x j = 0` for all `i` implies `x = 0`, then there is an injection
`φ : J → I` with `A (φ j) j ≠ 0` for all `j` (arXiv:2301.10312, Theorem 1.4). -/
theorem exists_injective_matrix_ne_zero (A : Matrix I J K)
    (hfin : ∀ i, (Function.support (A i)).Finite)
    (htight : ∀ x : J → K, (∀ i, ∑ᶠ j, A i j * x j = 0) → x = 0) :
    ∃ φ : J → I, Function.Injective φ ∧ ∀ j, A (φ j) j ≠ 0 := by
  let B : I → J →₀ K := fun i ↦ Finsupp.ofSupportFinite (A i) (hfin i)
  have hB : ∀ i j, B i j = A i j := fun i j ↦ rfl
  have : IsTight B := by
    refine fun x hx ↦ htight x fun i ↦ ?_
    have hi : ∑ j ∈ (B i).support, B i j * x j = 0 := congrFun hx i
    rw [← hi]
    refine finsum_eq_sum_of_support_subset _ fun j hj ↦ ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    exact left_ne_zero_of_mul hj
  exact this.isLoaded

/-- A tight matrix has at least as many rows as columns. This is Corollary 2.3 of
arXiv:2301.10312. -/
theorem IsTight.lift_mk_le {A : I → J →₀ K} (hA : IsTight A) :
    Cardinal.lift.{u} (Cardinal.mk J) ≤ Cardinal.lift.{v} (Cardinal.mk I) := by
  obtain ⟨φ, hφ, -⟩ := hA.isLoaded
  exact Cardinal.mk_le_of_injective (α := ULift.{u} J) (β := ULift.{v} I)
    (f := fun j ↦ ⟨φ j.down⟩) fun j j' h ↦ ULift.down_injective (hφ (ULift.up_injective h))

end TopComb.InfiniteMatrices
