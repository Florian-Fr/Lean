module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.DirectSum.Module

/-!
# Dimensions of graded vector spaces

Let `V = ⨁ₙ Vₙ` be a graded vector space. If `V` is finite dimensional, then `Vₙ = 0` for large `n`;
if all `Vₙ` are finite dimensional and `Vⱼ = 0` for `j > n`, then `dim V = ∑_{j ≤ n} dim Vⱼ`.
-/

@[expose] public section

namespace TopComb.GradedDimensions

open DirectSum Module

variable {k : Type*} [Field k] {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]

/-- The components of an element of a direct sum vanish in large degrees. -/
theorem exists_component_eq_zero (x : ⨁ n, V n) : ∃ n, ∀ j, n < j → x j = 0 := by
  classical
  refine ⟨(DFinsupp.support x).sup id, fun j hj ↦ ?_⟩
  by_contra h
  exact absurd (Finset.le_sup (f := id) (DFinsupp.mem_support_iff.2 h)) (not_le.2 hj)

/-- A finite dimensional graded vector space vanishes in large degrees. -/
theorem exists_subsingleton_of_finite [Module.Finite k (⨁ n, V n)] :
    ∃ n, ∀ j, n < j → Subsingleton (V j) := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := k) (M := ⨁ n, V n)
  choose N hN using exists_component_eq_zero (V := V)
  refine ⟨S.sup N, fun j hj ↦ ⟨fun v w ↦ ?_⟩⟩
  have h : (⊤ : Submodule k (⨁ n, V n)) ≤ LinearMap.ker (DirectSum.component k ℕ V j) := by
    rw [← hS, Submodule.span_le]
    exact fun x hx ↦ hN x j ((Finset.le_sup hx).trans_lt hj)
  have h' (v : V j) : v = 0 := by
    have := LinearMap.mem_ker.1 (h (Submodule.mem_top (x := DirectSum.lof k ℕ V j v)))
    rwa [DirectSum.component.lof_self] at this
  rw [h' v, h' w]

/-- The components of a graded vector space with bounded degrees. -/
theorem bijective_components {n : ℕ} (hV : ∀ j, n < j → Subsingleton (V j)) :
    Function.Bijective (LinearMap.pi fun i : Fin (n + 1) ↦ DirectSum.component k ℕ V i) := by
  constructor
  · intro x y h
    refine DFinsupp.ext fun j ↦ ?_
    by_cases hj : j < n + 1
    · exact congrFun h ⟨j, hj⟩
    · exact (hV j (by omega)).elim _ _
  · intro f
    let g (i : (Finset.range (n + 1) : Set ℕ)) : V i := f ⟨i, Finset.mem_range.1 i.2⟩
    refine ⟨DirectSum.mk V (Finset.range (n + 1)) g, funext fun i ↦ ?_⟩
    have h : DirectSum.mk V (Finset.range (n + 1)) g i = g ⟨i, Finset.mem_range.2 i.2⟩ :=
      DirectSum.mk_apply_of_mem (Finset.mem_range.2 i.2)
    exact (DirectSum.apply_eq_component k _ _).symm.trans h

/-- The dimension of a graded vector space with bounded degrees. -/
theorem finite_and_finrank_eq {n : ℕ} (hV : ∀ j, n < j → Subsingleton (V j))
    (hf : ∀ j, Module.Finite k (V j)) : Module.Finite k (⨁ n, V n) ∧
      finrank k (⨁ n, V n) = ∑ j ∈ Finset.range (n + 1), finrank k (V j) := by
  let e := LinearEquiv.ofBijective _ (bijective_components (k := k) hV)
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_range]

/-- The components of a finite dimensional graded vector space are finite dimensional. -/
theorem finite_component [Module.Finite k (⨁ n, V n)] (j : ℕ) : Module.Finite k (V j) := by
  classical
  exact Module.Finite.of_surjective (DirectSum.component k ℕ V j) fun v ↦
    ⟨DirectSum.lof k ℕ V j v, DirectSum.component.lof_self ..⟩

end TopComb.GradedDimensions
