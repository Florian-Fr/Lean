module

public import TopComb.SelectionStructures.StairConnectivity

/-!
# Selection structures of chessboards

Let `M`, `N` and `d` be natural numbers with `min {M, N, ⌊(M + N + 1) / 3⌋} ≥ d + 1`, and let `W` be
the set of the squares of the `M × N` chessboard.

* `stairFamily M N d`: the family of all `U ⊆ W` that contain a copy of an `(a, b, d + 1)`-stair,
  for some numbers `a, b ≤ 2 d + 1` with `min {a, b, ⌊(a + b + 1) / 3⌋} ≥ d + 1`.
* `isSelectionStructure_chessboard`: **the placements of at most `d + 1` non-attacking rooks and the
  family `stairFamily M N d` form a `d`-admissible selection structure.** This is Theorem 8 of
  P. Soberón, *KKM theorems and discrete geometry beyond matroids*, arXiv:2606.16832.
* `not_isSelectionStructure_of_mem`: an example that shows how the inequality in the definition of a
  stair has to be read.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.SelectionStructures

open Chessboard

/-- The complex of the placements of at most `d + 1` non-attacking rooks on the `M × N` chessboard,
that is, the `d`-skeleton of the chessboard complex. -/
abbrev chessboardSkeleton (M N d : ℕ) : PreAbstractSimplicialComplex (Fin M × Fin N) :=
  (rookPre (Equiv.refl (Fin M × Fin N)) univ univ).skeleton d

theorem mem_chessboardSkeleton {M N d : ℕ} {σ : Finset (Fin M × Fin N)} :
    σ ∈ chessboardSkeleton M N d ↔ (σ.Nonempty ∧ Set.InjOn Prod.fst (σ : Set (Fin M × Fin N)) ∧
      Set.InjOn Prod.snd (σ : Set (Fin M × Fin N))) ∧ #σ ≤ d + 1 := by
  rw [mem_skeleton, mem_rookPre]
  simp

/-- The sets of squares of the `M × N` chessboard that contain a copy of an `(a, b, d + 1)`-stair,
for some `a, b ≤ 2 d + 1` with `min {a, b, ⌊(a + b + 1) / 3⌋} ≥ d + 1`. A copy is the image of the
stair under injective maps of the rows and of the columns. -/
def stairFamily (M N d : ℕ) : Set (Finset (Fin M × Fin N)) :=
  {U | ∃ a b, d + 1 ≤ connBound a b ∧ a ≤ 2 * d + 1 ∧ b ≤ 2 * d + 1 ∧
    ∃ (f : Fin a ↪ Fin M) (g : Fin b ↪ Fin N), ∀ v ∈ stair a b d, (f v.1, g v.2) ∈ U}

theorem isUpperSet_stairFamily (M N d : ℕ) : IsUpperSet (stairFamily M N d) := by
  rintro U U' hU ⟨a, b, h, ha, hb, f, g, hfg⟩
  exact ⟨a, b, h, ha, hb, f, g, fun v hv => hU (hfg v hv)⟩

theorem univ_mem_stairFamily {M N d : ℕ} (h : d + 1 ≤ connBound M N) :
    univ ∈ stairFamily M N d := by
  unfold connBound at h
  refine ⟨min M (2 * d + 1), min N (2 * d + 1), ?_, min_le_right _ _, min_le_right _ _,
    Fin.castLEEmb (min_le_left _ _), Fin.castLEEmb (min_le_left _ _), fun v _ => mem_univ _⟩
  unfold connBound
  omega

theorem containsStair_of_mem_stairFamily {M N d : ℕ} {U : Finset (Fin M × Fin N)}
    (h : U ∈ stairFamily M N d) : ContainsStair d 0 U := by
  obtain ⟨a, b, h, ha, hb, f, g, hfg⟩ := h
  unfold connBound at h
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  refine ⟨a, b, 2 * d + 1 - a, 2 * d + 1 - b, fun i => if hi : i < a then f ⟨i, hi⟩ else f ⟨0, ha0⟩,
    fun j => if hj : j < b then g ⟨j, hj⟩ else g ⟨0, hb0⟩, ∅, ∅, ⟨by omega, by omega, by omega⟩,
    fun i hi i' hi' he => ?_, fun j hj j' hj' he => ?_, ?_, by simp, by simp⟩
  · rw [Set.mem_Iio] at hi hi'
    simp only [hi, hi', dite_true] at he
    exact congrArg Fin.val (f.injective he)
  · rw [Set.mem_Iio] at hj hj'
    simp only [hj, hj', dite_true] at he
    exact congrArg Fin.val (g.injective he)
  · rintro i j ⟨hi, hj, h₁, h₂⟩ - -
    simp only [hi, hj, dite_true]
    refine hfg (⟨i, hi⟩, ⟨j, hj⟩) (mem_stair.2 ⟨?_, ?_⟩) <;> dsimp only <;> omega

/-- **The chessboard selection structure** (Theorem 8 of arXiv:2606.16832). Let `M`, `N` and `d` be
natural numbers with `min {M, N, ⌊(M + N + 1) / 3⌋} ≥ d + 1`. The complex of the placements of at
most `d + 1` non-attacking rooks on the `M × N` chessboard and the family of all sets of squares
that contain a copy of an `(a, b, d + 1)`-stair, for some `a, b ≤ 2 d + 1` with
`min {a, b, ⌊(a + b + 1) / 3⌋} ≥ d + 1`, form a `d`-admissible selection structure. -/
theorem isSelectionStructure_chessboard {M N d : ℕ} (h : d + 1 ≤ connBound M N) :
    IsSelectionStructure d (chessboardSkeleton M N d) (stairFamily M N d) := by
  refine isSelectionStructure_of_isLinkConnected ⟨univ, univ_mem_stairFamily h⟩
    (isUpperSet_stairFamily M N d) fun U hU => ?_
  rw [← matchingComplex_squareEdge]
  exact isLinkConnected_of_containsStair (containsStair_of_mem_stairFamily hU)

/-- **The inequality in the definition of a stair.** For `a = 2`, `b = 3` and `d = 1` the inequality
`a - (2 d + 1) ≤ j - i ≤ (2 d + 1) - b` describes the three squares `(0, 0)`, `(1, 0)`, `(1, 1)` of
the `2 × 3` board. The square `(1, 0)` attacks the two others, so that it is a facet of the complex
induced on these squares, but not a facet of the chessboard complex. So these squares do not belong
to the family `L` of a `1`-admissible selection structure for the chessboard complex. For this
reason the inequality is used in `stair` with `a` and `b` exchanged compared to the text of
arXiv:2606.16832. The resulting `(2, 3, 2)`-stair consists of the four squares shown in the figure
there. -/
theorem not_isSelectionStructure_of_mem {L : Set (Finset (Fin 2 × Fin 3))}
    (hL : (univ.filter fun v : Fin 2 × Fin 3 => (2 : ℤ) - (2 * 1 + 1) ≤ (v.2 : ℤ) - (v.1 : ℤ) ∧
      (v.2 : ℤ) - (v.1 : ℤ) ≤ (2 * 1 + 1) - 3) ∈ L) :
    ¬ IsSelectionStructure 1 (chessboardSkeleton 2 3 1) L := by
  intro h
  have he : (univ.filter fun v : Fin 2 × Fin 3 => (2 : ℤ) - (2 * 1 + 1) ≤ (v.2 : ℤ) - (v.1 : ℤ) ∧
      (v.2 : ℤ) - (v.1 : ℤ) ≤ (2 * 1 + 1) - 3) = {(0, 0), (1, 0), (1, 1)} := by decide +kernel
  rw [he] at hL
  obtain ⟨τ, hτ, hmem, hsub⟩ := h.exists_facet _ hL {(1, 0)}
    (mem_chessboardSkeleton.2 (by simp)) (by simp)
  rw [singleton_subset_iff] at hmem
  obtain ⟨⟨-, h₁, h₂⟩, -⟩ := mem_chessboardSkeleton.1 hτ.prop
  have hτ1 : τ ⊆ {(1, 0), (0, 1)} := fun v hv => by
    have := hsub hv
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact absurd (h₂ hv hmem rfl) (by decide)
    · simp
    · exact absurd (h₁ hv hmem rfl) (by decide)
  have hK : ({(1, 0), (0, 1)} : Finset (Fin 2 × Fin 3)) ∈ chessboardSkeleton 2 3 1 := by
    refine mem_chessboardSkeleton.2 ⟨⟨by simp, ?_, ?_⟩, by simp⟩ <;> simp
  have := hsub (hτ.le_of_ge hK hτ1 (mem_insert_of_mem (mem_singleton_self (0, 1))))
  exact absurd this (by decide)

end TopComb.SelectionStructures
