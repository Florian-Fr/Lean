module

public import TopComb.LoopHomology.CellQuotient
public import TopComb.LoopHomology.WordCells

/-!
# Paths to the words of a topological monoid

Let `B` be a topological monoid with one cell for each length of words, `IsWordComplex χ`.  The cube
`χ : Iᵏ → B` lifts to a cube `wordLift χ` of Moore paths from `1`, the path of `d` running along
the values `χ(s·d)`.  Its chain `wordClass χ` has the powers `(wordClass χ)ˡ` for the pointwise
product of paths, and these are the chains of cubes that lift the characteristic maps of the
cells.

## Main results

* `TopComb.LoopHomology.wordClass_pow`: the powers of the chain `wordClass χ`.
* `TopComb.LoopHomology.exists_eq_mul_wordClass_pow_add`,
  `TopComb.LoopHomology.exists_differential_eq_of_mul_wordClass_pow`: the chains over the words of
  length `l + 1`, relative to the chains over the words of length `l`, are the products
  `α * (wordClass χ)ˡ⁺¹` with cycles of loops.
-/

@[expose] public section

noncomputable section

open TauCeti Topology
open scoped unitInterval

namespace TopComb.LoopHomology

variable {B : Type} [TopologicalSpace B] [Monoid B] {k : ℕ} (χ : C(Fin k → I, B))

/-- The path `s ↦ χ(s·d)`, for each `d` in the cube. -/
def scalePath : C(Fin k → I, C(I, B)) :=
  ContinuousMap.curry ⟨fun p : (Fin k → I) × I ↦ χ fun i ↦ p.2 * p.1 i, by fun_prop⟩

omit [Monoid B] in
theorem scalePath_apply (d : Fin k → I) (s : I) : scalePath χ d s = χ fun i ↦ s * d i := rfl

variable {χ}

theorem source_ofUnitPath_scalePath (h0 : χ 0 = 1) (d : Fin k → I) :
    (MoorePath.ofUnitPath (scalePath χ d)).source = 1 := by
  rw [MoorePath.source_ofUnitPath, scalePath_apply, ← h0]
  exact congrArg χ (funext fun i ↦ zero_mul _)

/-- The lift of the cube `χ` to Moore paths from `1`: the path of `d` is `s ↦ χ(s·d)`. -/
def wordLift (h0 : χ 0 = 1) : C(Fin k → I, MoorePathFrom B 1) where
  toFun d := ⟨MoorePath.ofUnitPath (scalePath χ d), source_ofUnitPath_scalePath h0 d⟩
  continuous_toFun :=
    (MoorePath.continuous_ofUnitPath.comp (scalePath χ).continuous).subtype_mk _

@[simp]
theorem endpoint_wordLift (h0 : χ 0 = 1) (d : Fin k → I) :
    MoorePathFrom.endpoint B 1 (wordLift h0 d) = χ d := by
  rw [MoorePathFrom.endpoint_apply]
  refine (congrArg MoorePath.target (MoorePathFrom.toMoorePath_mk _ _)).trans ?_
  rw [MoorePath.target_ofUnitPath, scalePath_apply]
  exact congrArg χ (funext fun i ↦ one_mul _)

variable [ContinuousMul B]

theorem endpoint_wordMap_wordLift (h0 : χ 0 = 1) (l : ℕ) (d : Fin (k * l) → I) :
    MoorePathFrom.endpoint B 1 (wordMap (wordLift h0) l d) = wordMap χ l d := by
  induction l with
  | zero => exact endpoint_one
  | succ l ih =>
    simp only [wordMap_apply] at ih ⊢
    rw [wordFun_succ, wordFun_succ, endpoint_mul, ih, endpoint_wordLift]

/-- The chain of the cube of paths `wordLift`. -/
def wordClass (h0 : χ 0 = 1) : normalizedCubicalChainAlgebra (MoorePathFrom B 1) (ZMod 2) :=
  cubicalChainLof _ (ZMod 2) k (NormalizedCubicalChain.ofCube _ (ZMod 2) (wordLift h0))

/-- The powers of the chain of a cube in a topological monoid are the chains of the products of
cubes. -/
theorem lof_ofCube_pow {G R : Type} [TopologicalSpace G] [Monoid G] [ContinuousMul G] [CommRing R]
    (c : C(Fin k → I, G)) (l : ℕ) :
    cubicalChainLof G R k (NormalizedCubicalChain.ofCube G R c) ^ l =
      cubicalChainLof G R (k * l) (NormalizedCubicalChain.ofCube G R (wordMap c l)) := by
  induction l with
  | zero =>
    rw [pow_zero, ← cubicalChainLof_one, NormalizedCubicalChain.one_def]
    refine congrArg (fun c ↦ cubicalChainLof G R 0 (NormalizedCubicalChain.ofCube G R c)) ?_
    exact ContinuousMap.ext fun d ↦ SingularCube.point_apply _ _
  | succ l ih =>
    rw [pow_succ, ih, cubicalChainLof_mul, NormalizedCubicalChain.mul_ofCube]
    refine congrArg (fun c ↦ cubicalChainLof G R (k * l + k)
      (NormalizedCubicalChain.ofCube G R c)) ?_
    refine ContinuousMap.ext fun d ↦ ?_
    rw [ContinuousMap.comp_apply, SingularCube.crossProduct_apply, mulMap_apply]
    rfl

/-- **The powers of `wordClass`** are the chains of the lifts of the characteristic maps. -/
theorem wordClass_pow (h0 : χ 0 = 1) (l : ℕ) : wordClass h0 ^ l =
    cubicalChainLof _ (ZMod 2) (k * l)
      (NormalizedCubicalChain.ofCube _ (ZMod 2) (wordMap (wordLift h0) l)) :=
  lof_ofCube_pow _ l

theorem range_wordMap_zero : Set.range (wordMap χ 0) = {1} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨⟨0, rfl⟩, by rintro _ ⟨d, rfl⟩; rfl⟩

namespace IsWordComplex

variable [T2Space B] [CWComplex (Set.univ : Set B)] (h : IsWordComplex χ)

include h

theorem apply_zero (hk : k ≠ 0) : χ 0 = 1 :=
  h.boundary 0 ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Or.inl rfl⟩

theorem range_wordMap_mono : Monotone fun l ↦ Set.range (wordMap χ l) := by
  intro a b hab
  change Set.range (wordMap χ a) ⊆ Set.range (wordMap χ b)
  rw [← h.skeletonLT_eq, ← h.skeletonLT_eq]
  refine RelCWComplex.skeletonLT_mono ?_
  exact_mod_cast Nat.succ_le_succ (Nat.mul_le_mul_left k hab)

/-- Below the cell of dimension `k (l + 1)`, the skeleton is the set of words of length `l`. -/
theorem skeletonLT_mul_succ (hk : k ≠ 0) (l : ℕ) :
    (RelCWComplex.skeletonLT (Set.univ : Set B) ((k * (l + 1) : ℕ) : ℕ∞) : Set B) =
      Set.range (wordMap χ l) := by
  have key (j : ℕ) (hj : j < k) :
      (RelCWComplex.skeletonLT (Set.univ : Set B) ((k * l + 1 + j : ℕ) : ℕ∞) : Set B) =
        Set.range (wordMap χ l) := by
    induction j with
    | zero => exact h.skeletonLT_eq l
    | succ j ih =>
      have := h.isEmpty_cell (k * l + 1 + j) fun hd ↦ by
        have := (Nat.dvd_add_right (Dvd.intro l rfl)).1
          ((add_assoc (k * l) 1 j) ▸ hd)
        exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
      rw [← ih (by omega)]
      have e := RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ
        (C := (Set.univ : Set B)) (k * l + 1 + j)
      rw [Set.iUnion_of_empty, Set.union_empty] at e
      exact e.symm
  rw [← key (k - 1) (by omega), show k * l + 1 + (k - 1) = k * (l + 1) by
    rw [Nat.mul_succ]; omega]

variable (hk : k ≠ 0)

theorem exists_cell' (l : ℕ) : ∃ i₀ : RelCWComplex.cell (Set.univ : Set B) (k * l),
    (∀ j, j = i₀) ∧ ∀ d, RelCWComplex.map (k * l) i₀
      (cubeHomeomorphClosedBall (Fin (k * l)) d : Fin (k * l) → ℝ) = wordMap χ l d := by
  obtain ⟨i₀, hi, hφ⟩ := h.exists_cell l
  refine ⟨i₀, hi, fun d ↦ (congrArg _ (funext fun i ↦ ?_)).trans (hφ d)⟩
  exact coe_cubeHomeomorphClosedBall_apply d i

/-- **Every chain of paths over the words of length `l + 1` with boundary over the words of length
`l`** is a product of a cycle of loops with the power of `wordClass`, up to a boundary. -/
theorem exists_eq_mul_wordClass_pow_add (l : ℕ) {j : ℤ}
    {x : normalizedCubicalChainAlgebra (MoorePathFrom B 1) (ZMod 2)}
    (hx : x ∈ chainsIn (ZMod 2) (pathsOver B (Set.range (wordMap χ (l + 1)))) j)
    (hdx : cubicalChainDifferential _ (ZMod 2) x ∈
      chainsIn (ZMod 2) (pathsOver B (Set.range (wordMap χ l))) (j - 1)) :
    ∃ α ∈ chainsIn (ZMod 2) (pathsOver B {1}) (j - (k * (l + 1) : ℕ)),
      cubicalChainDifferential _ (ZMod 2) α = 0 ∧
      ∃ y ∈ chainsIn (ZMod 2) (pathsOver B (Set.range (wordMap χ (l + 1)))) (j + 1),
      ∃ f ∈ chainsIn (ZMod 2) (pathsOver B (Set.range (wordMap χ l))) j,
        x = α * wordClass (h.apply_zero hk) ^ (l + 1) + cubicalChainDifferential _ (ZMod 2) y +
          f := by
  obtain ⟨i₀, hi, hφ⟩ := h.exists_cell' (l + 1)
  have := exists_eq_mul_cell_add hi hφ (endpoint_wordMap_wordLift (h.apply_zero hk) (l + 1))
    (Nat.mul_ne_zero hk l.succ_ne_zero) (j := j) (x := x)
  rw [h.skeletonLT_eq, h.skeletonLT_mul_succ hk, ← wordClass_pow] at this
  exact this hx hdx

/-- **If the product of a cycle `α` of loops with the power of `wordClass` is a boundary relative
to the shorter words, then `α` is a boundary of a chain of loops.** -/
theorem exists_differential_eq_of_mul_wordClass_pow (l : ℕ) {q : ℤ}
    {α y : normalizedCubicalChainAlgebra (MoorePathFrom B 1) (ZMod 2)}
    (hα : α ∈ chainsIn (ZMod 2) (pathsOver B {1}) q)
    (hdα : cubicalChainDifferential _ (ZMod 2) α = 0)
    (hy : y ∈ chainsIn (ZMod 2) (pathsOver B (Set.range (wordMap χ (l + 1))))
      (q + (k * (l + 1) : ℕ) + 1))
    (hαy : α * wordClass (h.apply_zero hk) ^ (l + 1) + cubicalChainDifferential _ (ZMod 2) y ∈
      chainsIn (ZMod 2) (pathsOver B (Set.range (wordMap χ l))) (q + (k * (l + 1) : ℕ))) :
    ∃ β ∈ chainsIn (ZMod 2) (pathsOver B {1}) (q + 1),
      cubicalChainDifferential _ (ZMod 2) β = α := by
  obtain ⟨i₀, hi, hφ⟩ := h.exists_cell' (l + 1)
  have := exists_differential_eq_of_mul_cell hi hφ
    (endpoint_wordMap_wordLift (h.apply_zero hk) (l + 1))
    (Nat.mul_ne_zero hk l.succ_ne_zero) (q := q) (α := α) (y := y) hα hdα
  rw [h.skeletonLT_eq, h.skeletonLT_mul_succ hk, ← wordClass_pow] at this
  exact this hy hαy

end IsWordComplex

end TopComb.LoopHomology
