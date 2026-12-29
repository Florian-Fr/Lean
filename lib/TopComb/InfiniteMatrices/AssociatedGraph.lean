module

public import TopComb.InfiniteMatrices.Loaded
public import TopComb.InfiniteMatchings.PodewskiSteffens
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Order.Group.Nat

/-!
# The bipartite graph of an infinite matrix, and two examples

The graph `G_A` of a matrix `A` with rows of finite support has the columns and the rows as its
sides, and a column `j` is adjacent to a row `i` if `A i j ≠ 0`. The matrix is loaded if and only if
the columns can be matched into the rows. Since every row has finitely many neighbours, this holds
if and only if the graph has no Podewski–Steffens obstruction. In particular the graph of a tight
matrix is unobstructed.

Two examples show that the conditions cannot be weakened:

* the `ℕ × ℕ` matrix with rows `e 0 - e (i + 1)` has linearly independent columns, and it is neither
  tight nor loaded;
* the graph of a tight matrix can have an impediment, which is an obstruction without the condition
  that the wave is critical. The system is `x (2k) + x (2k+1) + x (2k+2) = 0` and
  `x (2k+1) + x (2k+2) = 0` for `k = 0, 1, …`.

## Main results

* `TopComb.InfiniteMatrices.IsTight.isEspousable`, `TopComb.InfiniteMatrices.IsTight.isUnobstructed`
* `TopComb.InfiniteMatrices.isLoaded_iff_isUnobstructed`
* `TopComb.InfiniteMatrices.linearIndependent_columns_unitDiff`,
  `TopComb.InfiniteMatrices.not_isTight_unitDiff`, `TopComb.InfiniteMatrices.not_isLoaded_unitDiff`
* `TopComb.InfiniteMatrices.isTight_staircase`,
  `TopComb.InfiniteMatrices.exists_isImpediment_staircase`

## References

* R. Aharoni, H. Guo, *Tight infinite matrices*,
  [arXiv:2301.10312](https://arxiv.org/abs/2301.10312)
-/

@[expose] public section

namespace TopComb.InfiniteMatrices

open Set InfiniteMatchings

universe u v w

variable {I : Type u} {J : Type v} {K : Type w} [DivisionRing K]

/-- The edge relation of the bipartite graph `G_A` of a matrix `A`: the column `j` is adjacent to
the row `i` if `A i j ≠ 0` (arXiv:2301.10312, Section 4). -/
def graphRel (A : I → J →₀ K) (j : J) (i : I) : Prop :=
  A i j ≠ 0

/-- A matrix is loaded if and only if its graph is espousable. -/
theorem isLoaded_iff_isEspousable (A : I → J →₀ K) :
    IsLoaded A ↔ IsEspousable (graphRel A) univ univ := by
  constructor
  · rintro ⟨φ, hφ, hφ'⟩
    refine ⟨range fun j ↦ (j, φ j), ⟨by simp, by simp, ?_, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨j, rfl⟩
      exact hφ' j
    · rintro _ ⟨j, rfl⟩ _ ⟨j', rfl⟩ h
      rw [show j = j' from h]
    · rintro _ ⟨j, rfl⟩ _ ⟨j', rfl⟩ h
      rw [hφ (show φ j = φ j' from h)]
    · ext j
      simp
  · rintro ⟨F, hF, hFD⟩
    choose g hg hg' using fun j : J ↦ (hFD ▸ mem_univ j : j ∈ Prod.fst '' F)
    refine ⟨fun j ↦ (g j).2, fun j j' h ↦ ?_, fun j ↦ ?_⟩
    · rw [← hg' j, ← hg' j', hF.injOn_snd (hg j) (hg j') h]
    · have := hF.rel _ (hg j)
      rwa [hg' j] at this

/-- The graph of a tight matrix is espousable. This is Theorem 4.2 of arXiv:2301.10312. -/
theorem IsTight.isEspousable {A : I → J →₀ K} (hA : IsTight A) :
    IsEspousable (graphRel A) univ univ :=
  (isLoaded_iff_isEspousable A).1 hA.isLoaded

/-- The graph of a tight matrix has no Podewski–Steffens obstruction (arXiv:2301.10312,
Section 4). -/
theorem IsTight.isUnobstructed {A : I → J →₀ K} (hA : IsTight A) :
    IsUnobstructed (graphRel A) univ univ :=
  hA.isEspousable.isUnobstructed

/-- A matrix with rows of finite support is loaded if and only if its graph has no
Podewski–Steffens obstruction. -/
theorem isLoaded_iff_isUnobstructed (A : I → J →₀ K) :
    IsLoaded A ↔ IsUnobstructed (graphRel A) univ univ := by
  rw [isLoaded_iff_isEspousable]
  refine isEspousable_iff_isUnobstructed fun i _ ↦ ?_
  refine (A i).hasFiniteSupport.countable.mono fun j hj ↦ ?_
  exact hj.2

/-! ### Independent columns do not suffice -/

/-- The `ℕ × ℕ` matrix with rows `e 0 - e (i + 1)` (arXiv:2301.10312, Example 1.2, where the indices
start with `1`). -/
noncomputable def unitDiff (K : Type w) [DivisionRing K] (i : ℕ) : ℕ →₀ K :=
  Finsupp.single 0 1 - Finsupp.single (i + 1) 1

/-- The columns of the matrix `unitDiff K` are linearly independent. -/
theorem linearIndependent_columns_unitDiff :
    LinearIndependent K fun j i ↦ unitDiff K i j := by
  have key : ∀ (l : ℕ →₀ K) (i : ℕ),
      Finsupp.linearCombination K (fun j i ↦ unitDiff K i j) l i = l 0 - l (i + 1) := by
    intro l i
    induction l using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, Pi.add_apply, ha, hb, Finsupp.add_apply, Finsupp.add_apply,
        add_sub_add_comm]
    | single j a => simp [unitDiff, mul_sub, Finsupp.single_apply, eq_comm]
  rw [linearIndependent_iff]
  intro l hl
  have h : ∀ i, l 0 = l (i + 1) := fun i ↦ by
    have := key l i
    rwa [hl, Pi.zero_apply, eq_comm, sub_eq_zero] at this
  have h0 : l 0 = 0 := by
    rw [h (l.support.sup id)]
    by_contra hne
    exact absurd (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne))
      (Nat.not_succ_le_self _)
  ext j
  cases j with
  | zero => exact h0
  | succ j => rw [← h j, h0, Finsupp.zero_apply]

/-- The matrix `unitDiff K` is not tight: the vector with all entries `1` is a solution. -/
theorem not_isTight_unitDiff : ¬ IsTight (unitDiff K) := by
  intro h
  have := congrFun (h (fun _ ↦ 1) (mulVec_eq_zero_iff.2 fun i ↦ by simp [unitDiff])) 0
  simp at this

/-- The matrix `unitDiff K` is not loaded. -/
theorem not_isLoaded_unitDiff : ¬ IsLoaded (unitDiff K) := by
  rintro ⟨φ, hφ, h⟩
  have hsucc : ∀ j, φ (j + 1) = j := by
    intro j
    by_contra hne
    exact h (j + 1) (by simp [unitDiff, hne])
  exact Nat.succ_ne_zero _ (hφ (hsucc (φ 0)))

/-! ### A tight matrix whose graph has an impediment -/

/-- The matrix of the system `x (2k) + x (2k+1) + x (2k+2) = 0`, `x (2k+1) + x (2k+2) = 0` for
`k = 0, 1, …` (arXiv:2301.10312, Example 4.8, where the indices start with `1`). -/
noncomputable def staircase (K : Type w) [DivisionRing K] (i : ℕ) : ℕ →₀ K :=
  if Even i then Finsupp.single i 1 + Finsupp.single (i + 1) 1 + Finsupp.single (i + 2) 1
  else Finsupp.single i 1 + Finsupp.single (i + 1) 1

/-- The matrix `staircase K` is tight. -/
theorem isTight_staircase : IsTight (staircase K) := by
  intro x hx
  rw [mulVec_eq_zero_iff] at hx
  have h1 : ∀ k, x (2 * k) + x (2 * k + 1) + x (2 * k + 2) = 0 := fun k ↦ by
    simpa [staircase] using hx (2 * k)
  have h2 : ∀ k, x (2 * k + 1) + x (2 * k + 2) = 0 := fun k ↦ by
    simpa [staircase] using hx (2 * k + 1)
  have h3 : ∀ k, x (2 * k) = 0 := fun k ↦ by
    have := h1 k
    rwa [add_assoc, h2, add_zero] at this
  have h4 : ∀ k, x (2 * k + 1) = 0 := fun k ↦ by
    have := h2 k
    rwa [show 2 * k + 2 = 2 * (k + 1) from rfl, h3, add_zero] at this
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · exact h3 k
  · exact h4 k

/-- The graph of the tight matrix `staircase K` has an impediment: the variable `x (i + 1)` is
matched to the equation `i`, and `x 0` is not covered. -/
theorem exists_isImpediment_staircase :
    ∃ F, IsImpediment (graphRel (staircase K)) univ univ F 0 := by
  have hsnd : Prod.snd '' (range fun i : ℕ ↦ (i + 1, i)) = univ := by
    ext i
    simp
  refine ⟨range fun i : ℕ ↦ (i + 1, i), ⟨⟨by simp, by simp, ?_, ?_, ?_⟩, ?_⟩, by simp, ?_⟩
  · rintro _ ⟨i, rfl⟩
    by_cases hi : Even i <;> simp [graphRel, staircase, hi]
  · rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ h
    rw [Nat.succ_injective h]
  · rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ h
    rw [show i = k from h]
  · rw [hsnd, eq_univ_iff_forall]
    refine fun i ↦ ⟨mem_univ i, i + 1, ⟨_, ⟨i, rfl⟩, rfl⟩, ?_⟩
    by_cases hi : Even i <;> simp [graphRel, staircase, hi]
  · rw [hsnd]
    exact subset_univ _

end TopComb.InfiniteMatrices
