module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.UnitInterval

@[expose] public section

/-!
# Topological monoids with one cell for each length of words

Let `B` be a topological monoid and `χ : Iᵏ → B` a map with value `1` on the boundary of the cube.
The words of length `l` in the letters `χ(d)` are parametrized by the map
`wordMap χ l : I^{kl} → B`, the product of the values of `χ` at the `l` blocks of coordinates.

`IsWordComplex χ` says that a CW structure of `B` has exactly one cell in each dimension `kl`,
with characteristic map `wordMap χ l`, and no other cells. The James reduced product `J(S^k)` with
the characteristic map `χ` of the cell of `S^k` is the main example.

* `mul_mem_range_wordMap`: the product of a word of length `a` and a word of length `b` is a word of
  length `a + b`.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. 62 (1955), 170–197.
-/

noncomputable section

open Set Topology Topology.RelCWComplex
open scoped unitInterval

namespace TopComb.LoopHomology

variable {B : Type} [TopologicalSpace B] [Monoid B] {k : ℕ}

/-- The product `χ(d₁) ⋯ χ(d_l)` of the values of `χ` at the `l` blocks of `k` coordinates of
`d ∈ I^{kl}`. -/
def wordFun (χ : C(Fin k → I, B)) : ∀ l : ℕ, (Fin (k * l) → I) → B
  | 0 => fun _ ↦ 1
  | l + 1 => fun d ↦ wordFun χ l (fun i ↦ d (Fin.castAdd k i)) * χ fun j ↦ d (Fin.natAdd (k * l) j)

@[simp] theorem wordFun_zero (χ : C(Fin k → I, B)) (d : Fin (k * 0) → I) : wordFun χ 0 d = 1 := rfl

theorem wordFun_succ (χ : C(Fin k → I, B)) (l : ℕ) (d : Fin (k * (l + 1)) → I) :
    wordFun χ (l + 1) d =
      wordFun χ l (fun i ↦ d (Fin.castAdd k i)) * χ fun j ↦ d (Fin.natAdd (k * l) j) := rfl

@[fun_prop]
theorem continuous_wordFun [ContinuousMul B] (χ : C(Fin k → I, B)) (l : ℕ) :
    Continuous (wordFun χ l) := by
  induction l with
  | zero => exact continuous_const
  | succ l ih =>
    exact (ih.comp (by fun_prop)).mul (χ.continuous.comp (by fun_prop))

/-- The parametrization `I^{kl} → B` of the words of length `l`. -/
def wordMap [ContinuousMul B] (χ : C(Fin k → I, B)) (l : ℕ) : C(Fin (k * l) → I, B) :=
  ⟨wordFun χ l, continuous_wordFun χ l⟩

variable [ContinuousMul B]

@[simp] theorem wordMap_apply (χ : C(Fin k → I, B)) (l : ℕ) (d : Fin (k * l) → I) :
    wordMap χ l d = wordFun χ l d := rfl

/-- The point of the cube `[-1, 1]ⁿ` that corresponds to a point of `Iⁿ`. -/
def cubePoint {n : ℕ} (d : Fin n → I) : Fin n → ℝ := fun i ↦ 2 * (d i : ℝ) - 1

/-- A CW structure of `B` with exactly one cell in each dimension `kl`, with the characteristic map
`wordMap χ l`, and no cells in the other dimensions. The map `χ` has the value `1` on the boundary
of the cube. -/
structure IsWordComplex [T2Space B] [CWComplex (univ : Set B)] (χ : C(Fin k → I, B)) : Prop where
  /-- The value of `χ` on the boundary is `1`. -/
  boundary : ∀ d : Fin k → I, (∃ i, d i = 0 ∨ d i = 1) → χ d = 1
  /-- There are no cells in the dimensions that are not divisible by `k`. -/
  isEmpty_cell : ∀ n, ¬k ∣ n → IsEmpty (cell (univ : Set B) n)
  /-- There is exactly one cell of dimension `kl`, with characteristic map `wordMap χ l`. -/
  exists_cell : ∀ l, ∃ i : cell (univ : Set B) (k * l), (∀ j, j = i) ∧
    ∀ d, map (k * l) i (cubePoint d) = wordMap χ l d
  /-- The union of the cells of dimension at most `kl` is the set of words of length `l`. -/
  skeletonLT_eq : ∀ l : ℕ,
    skeletonLT (univ : Set B) ((k * l + 1 : ℕ) : ℕ∞) = range (wordMap χ l)

/-- The product of a word of length `a` and a word of length `b` is a word of length `a + b`. -/
theorem mul_mem_range_wordMap (χ : C(Fin k → I, B)) {a b : ℕ} {x y : B}
    (hx : x ∈ range (wordMap χ a)) (hy : y ∈ range (wordMap χ b)) :
    x * y ∈ range (wordMap χ (a + b)) := by
  obtain ⟨d, rfl⟩ := hx
  obtain ⟨d', rfl⟩ := hy
  induction b with
  | zero => exact ⟨d, by simp [wordMap_apply χ 0]⟩
  | succ b ih =>
    obtain ⟨d'', h⟩ := ih fun i ↦ d' (Fin.castAdd k i)
    refine ⟨(Fin.append d'' fun j ↦ d' (Fin.natAdd (k * b) j) : Fin (k * (a + b) + k) → I), ?_⟩
    rw [wordMap_apply] at h
    simp only [wordMap_apply]
    refine (wordFun_succ χ (a + b) _).trans ?_
    simp only [Fin.append_left, Fin.append_right]
    rw [wordFun_succ, ← mul_assoc, ← wordMap_apply χ b, ← wordMap_apply χ a, ← h]

end TopComb.LoopHomology
