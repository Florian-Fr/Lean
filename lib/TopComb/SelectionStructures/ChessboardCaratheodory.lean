module

public import TopComb.SelectionStructures.Caratheodory
public import TopComb.SelectionStructures.Chessboard

/-!
# Carathéodory's theorem for chessboards

* `exists_rooks_zero_mem_convexHull`: let a point in a real normed space of dimension `d` be given
  for every square of the `M × N` chessboard, where `min {M, N, ⌊(M + N + 1) / 3⌋} ≥ d + 1`. If the
  origin is in the convex hull of the points of every set of squares that meets all copies of
  `(a, b, d + 1)`-stairs, then there is a placement of `d + 1` non-attacking rooks such that the
  origin is in the convex hull of their points.

This is Corollary 1 of P. Soberón, *KKM theorems and discrete geometry beyond matroids*,
arXiv:2606.16832.
-/

@[expose] public section

open Module Finset

namespace TopComb.SelectionStructures

open Chessboard

/-- **Carathéodory's theorem for chessboards** (Corollary 1 of P. Soberón, *KKM theorems and
discrete geometry beyond matroids*, arXiv:2606.16832). Let `E` be a real normed space of dimension
`d`, let `min {M, N, ⌊(M + N + 1) / 3⌋} ≥ d + 1`, and let `x v ∈ E` be a point for every square `v`
of the `M × N` chessboard. Suppose that `0` is in the convex hull of the points `x v`, `v ∈ W'`, for
every set `W'` of squares that meets every copy of every `(a, b, d + 1)`-stair with `a, b ≤ 2 d + 1`
and `min {a, b, ⌊(a + b + 1) / 3⌋} ≥ d + 1`. Then there are `d + 1` squares, no two of them in the
same row or column, such that `0` is in the convex hull of their points. -/
theorem exists_rooks_zero_mem_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M N d : ℕ} (hE : finrank ℝ E = d) (hMN : d + 1 ≤ connBound M N)
    (x : Fin M × Fin N → E)
    (hx : ∀ W' : Finset (Fin M × Fin N), (∀ a b, d + 1 ≤ connBound a b → a ≤ 2 * d + 1 →
        b ≤ 2 * d + 1 → ∀ (f : Fin a ↪ Fin M) (g : Fin b ↪ Fin N),
          ∃ v ∈ stair a b d, (f v.1, g v.2) ∈ W') →
      (0 : E) ∈ convexHull ℝ (x '' (W' : Set (Fin M × Fin N)))) :
    ∃ I : Finset (Fin M × Fin N), #I = d + 1 ∧ Set.InjOn Prod.fst (I : Set (Fin M × Fin N)) ∧
      Set.InjOn Prod.snd (I : Set (Fin M × Fin N)) ∧
      (0 : E) ∈ convexHull ℝ (x '' (I : Set (Fin M × Fin N))) := by
  subst hE
  obtain ⟨I, hI, y, hy, h0⟩ := (isSelectionStructure_chessboard hMN).exists_zero_mem_convexHull
    (X := fun v => {x v}) (fun v => Set.finite_singleton _) fun W' hW' => by
      have := hx W' fun a b hab ha hb f g => by
        by_contra! hfg
        exact hW' ⟨a, b, hab, ha, hb, f, g, fun v hv => mem_compl.2 (hfg v hv)⟩
      convert this using 2
      ext z
      simp [eq_comm]
  obtain ⟨⟨hne, h₁, h₂⟩, hcard⟩ := mem_chessboardSkeleton.1 hI
  obtain ⟨J, hJ, hIJ, hJcard⟩ := (isLinkConnected_of_containsStair
    (containsStair_of_mem_stairFamily (univ_mem_stairFamily hMN))).exists_card_eq (σ := I)
      (.inr (mem_matchingOn_squareEdge.2 ⟨hne, subset_univ I, h₁, h₂⟩)) hcard
  obtain ⟨-, -, h₃, h₄⟩ := mem_matchingOn_squareEdge.1 hJ
  refine ⟨J, hJcard, h₃, h₄, convexHull_mono ?_ h0⟩
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, hIJ hv, (hy v hv).symm⟩

end TopComb.SelectionStructures
