module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Hyperplanes in coordinate space and their normal vectors

A hyperplane in `K^ι` is a set of the form `{x | ⟨a, x⟩ = b}` with `a ≠ 0`; the vector `a` is a
normal vector of it. Normal vectors of a hyperplane are not unique, but the set of their nonzero
coordinates is: the `i`-th coordinate is nonzero exactly if the hyperplane is not parallel to the
`i`-th coordinate direction.

## Main results

* `TopComb.HasNormal`, `TopComb.IsHyperplane`: the definitions, for subsets of `K^ι`.
* `TopComb.isHyperplane_iff_affineSubspace`: hyperplanes are the nonempty affine subspaces of
  codimension one.
* `TopComb.HasNormal.apply_ne_zero_iff_of_mem`: the `i`-th coordinate of a normal vector is nonzero
  exactly if moving a point of the hyperplane in the direction `i` leaves the hyperplane.
* `TopComb.HasNormal.apply_ne_zero_iff`: two normal vectors of a hyperplane have the same support.
-/

@[expose] public section

open Module

namespace TopComb

variable {ι K : Type*} [Fintype ι] [Field K]

/-- `H` is the hyperplane `{x | ⟨a, x⟩ = b}` for the nonzero vector `a` and some scalar `b`. -/
def HasNormal (H : Set (ι → K)) (a : ι → K) : Prop :=
  a ≠ 0 ∧ ∃ b, H = {x | a ⬝ᵥ x = b}

/-- `H` is an affine hyperplane of `K^ι`: the solution set of `⟨a, x⟩ = b` for some `a ≠ 0`. -/
def IsHyperplane (H : Set (ι → K)) : Prop :=
  ∃ a, HasNormal H a

variable {H : Set (ι → K)} {a a' : ι → K}

theorem hasNormal_setOf (ha : a ≠ 0) (b : K) : HasNormal {x | a ⬝ᵥ x = b} a :=
  ⟨ha, b, rfl⟩

theorem HasNormal.isHyperplane (h : HasNormal H a) : IsHyperplane H :=
  ⟨a, h⟩

/-- The solution set of a linear equation with a nonzero coefficient is nonempty. -/
theorem nonempty_setOf_dotProduct_eq (ha : a ≠ 0) (b : K) : {x | a ⬝ᵥ x = b}.Nonempty := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  exact ⟨Pi.single i (b / a i), by
    rw [Set.mem_ofPred_eq, dotProduct_single, mul_div_cancel₀ _ hi]⟩

theorem HasNormal.nonempty (h : HasNormal H a) : H.Nonempty := by
  obtain ⟨ha, b, rfl⟩ := h
  exact nonempty_setOf_dotProduct_eq ha b

theorem IsHyperplane.nonempty (h : IsHyperplane H) : H.Nonempty :=
  h.choose_spec.nonempty

/-- The `i`-th coordinate of a normal vector is nonzero exactly if moving a point of the hyperplane
in the direction of the `i`-th coordinate leaves the hyperplane. -/
theorem HasNormal.apply_ne_zero_iff_of_mem [DecidableEq ι] (h : HasNormal H a) {x : ι → K}
    (hx : x ∈ H) (i : ι) {c : K} (hc : c ≠ 0) : a i ≠ 0 ↔ x + Pi.single i c ∉ H := by
  obtain ⟨-, b, rfl⟩ := h
  rw [Set.mem_ofPred_eq] at hx
  rw [Set.mem_ofPred_eq, dotProduct_add, dotProduct_single, hx, add_eq_left,
    mul_eq_zero, or_iff_left hc]

/-- **Two normal vectors of a hyperplane have the same support.** -/
theorem HasNormal.apply_ne_zero_iff (h : HasNormal H a) (h' : HasNormal H a') (i : ι) :
    a i ≠ 0 ↔ a' i ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := h.nonempty
  rw [h.apply_ne_zero_iff_of_mem hx i one_ne_zero, h'.apply_ne_zero_iff_of_mem hx i one_ne_zero]

/-- **Hyperplanes are the nonempty affine subspaces of codimension one.** -/
theorem isHyperplane_iff_affineSubspace :
    IsHyperplane H ↔ ∃ s : AffineSubspace K (ι → K),
      (s : Set (ι → K)) = H ∧ (s : Set (ι → K)).Nonempty ∧
        finrank K s.direction + 1 = Fintype.card ι := by
  classical
  have key (f : Dual K (ι → K)) (hf : f ≠ 0) :
      finrank K (LinearMap.ker f) + 1 = Fintype.card ι := by
    rw [Dual.finrank_ker_add_one_of_ne_zero hf, finrank_fintype_fun_eq_card]
  have hdot (f : Dual K (ι → K)) (x : ι → K) :
      (fun i => f (Pi.single i 1)) ⬝ᵥ x = f x := by
    rw [LinearMap.pi_apply_eq_sum_univ f x, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by
      rw [smul_eq_mul, mul_comm]
      congr 2
      ext j
      simp [Pi.single_apply, eq_comm]
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    obtain ⟨x, hx⟩ := nonempty_setOf_dotProduct_eq ha b
    let f : Dual K (ι → K) := Fintype.linearCombination K a
    have hfa (y : ι → K) : f y = a ⬝ᵥ y := by
      simp [f, Fintype.linearCombination_apply, dotProduct, mul_comm]
    have hf : f ≠ 0 := by
      intro h0
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
      apply hi
      have := hfa (Pi.single i 1)
      rwa [h0, LinearMap.zero_apply, dotProduct_single, mul_one, eq_comm] at this
    refine ⟨AffineSubspace.mk' x (LinearMap.ker f), ?_, AffineSubspace.mk'_nonempty _ _, ?_⟩
    · ext y
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub, hfa,
        hfa, sub_eq_zero, Set.mem_ofPred_eq, show a ⬝ᵥ x = b from hx]
    · rw [AffineSubspace.direction_mk', key f hf]
  · rintro ⟨s, rfl, ⟨x, hx⟩, hs⟩
    have hlt : s.direction < ⊤ := by
      refine lt_top_iff_ne_top.2 fun h => ?_
      rw [h, finrank_top, finrank_fintype_fun_eq_card] at hs
      omega
    obtain ⟨f, hf, hle⟩ := s.direction.exists_le_ker_of_lt_top hlt
    have heq : s.direction = LinearMap.ker f :=
      Submodule.eq_of_le_of_finrank_eq hle (by have := key f hf; omega)
    refine ⟨fun i => f (Pi.single i 1), fun h0 => hf ?_, f x, ?_⟩
    · ext i
      simpa using congrFun h0 i
    · ext y
      change y ∈ s ↔ (fun i => f (Pi.single i 1)) ⬝ᵥ y = f x
      rw [hdot, ← AffineSubspace.vsub_right_mem_direction_iff_mem hx, heq, LinearMap.mem_ker,
        vsub_eq_sub, map_sub, sub_eq_zero]

end TopComb
