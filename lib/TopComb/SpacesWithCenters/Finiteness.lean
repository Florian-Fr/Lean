module

public import TopComb.SpacesWithCenters.Hausmann

/-!
# Gromov–Hausdorff stability and finiteness of homotopy types

Consequences for compact metric spaces with `λ`-centers below `D₀`. Statement numbers refer to
R. Komendarczyk, *Homotopy stability and Vietoris–Rips reconstruction for spaces with centers*,
arXiv:2612.46767.

* `HasCenters.nonempty_homotopyEquiv_of_ghDist_lt` (Corollary 6.5, second statement): compact `X`
  and `X'` with `λ`-centers below `D₀` and `d_GH(X, X') < (1 - λ) D₀ / 4` are homotopy equivalent.
* `HasCenters.nonempty_homotopyEquiv_of_ghDist_lt_of_le`: the reconstruction `ℛ_β(S) ≃ X` of
  Corollary 6.4 for compact `S` with `d_GH(X, S) < η`.
* `exists_finite_representatives` (Corollary 8.7): a family of such spaces, with common `λ` and
  `D₀`, that is precompact for the Gromov–Hausdorff distance contains only finitely many homotopy
  types. By Corollary 6.5 the homotopy type is constant on the members of the family in a ball of
  radius `(1 - λ) D₀ / 8` of the Gromov–Hausdorff space, and finitely many such balls suffice.
* `HasCenters.exists_finite_ripsComplex`: a compact space with `λ`-centers below `D₀` is homotopy
  equivalent to the finite complex `ℛ_{D₀/2}(A)` of a finite subset `A`.
-/

@[expose] public section

noncomputable section

open Metric AbstractSimplicialComplex GromovHausdorff

namespace TopComb.SpacesWithCenters

universe u v

variable {X : Type u} [MetricSpace X] {lam D₀ : ℝ}

namespace HasCenters

/-- Corollary 6.4 of arXiv:2612.46767 for compact spaces: if `d_GH(X, S) < η`, `β + 2η < D₀` and
`2 (1 + λ) η ≤ (1 - λ) β`, then `ℛ_β(S) ≃ X`. -/
theorem nonempty_homotopyEquiv_of_ghDist_lt_of_le [CompactSpace X] [Nonempty X]
    (h : HasCenters X lam D₀) {S : Type v} [MetricSpace S] [CompactSpace S] [Nonempty S]
    {η β : ℝ} (hS : ghDist X S < η) (hβ : 0 < β) (hD : β + 2 * η < D₀)
    (hηβ : 2 * (1 + lam) * η ≤ (1 - lam) * β) :
    Nonempty (ContinuousMap.HomotopyEquiv (Realization (ripsComplex S hβ)) X) := by
  have hη : 0 ≤ η := by
    refine le_trans ?_ hS.le
    exact dist_nonneg (x := toGHSpace X) (y := toGHSpace S)
  exact h.nonempty_homotopyEquiv_of_areClose h.hasRipsModelBelow hη (areClose_of_ghDist_lt hS β)
    hβ le_rfl hD hηβ

/-- **Corollary 6.5 of arXiv:2612.46767 (stability), for compact spaces.** Compact metric spaces `X`
and `X'` with `λ`-centers below `D₀` and `d_GH(X, X') < (1 - λ)/4 · D₀` are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_of_ghDist_lt [CompactSpace X] [Nonempty X] {X' : Type v}
    [MetricSpace X'] [CompactSpace X'] [Nonempty X'] (h : HasCenters X lam D₀)
    (h' : HasCenters X' lam D₀) (hXX' : ghDist X X' < (1 - lam) / 4 * D₀) :
    Nonempty (ContinuousMap.HomotopyEquiv X X') := by
  obtain ⟨η, hη1, hη2⟩ := exists_between hXX'
  have h0 : 0 ≤ ghDist X X' := dist_nonneg (x := toGHSpace X) (y := toGHSpace X')
  exact h.nonempty_homotopyEquiv_of_areClose_of_lt h.hasRipsModelBelow h' h'.hasRipsModelBelow
    (areClose_of_ghDist_lt hη1 _) (h0.trans_lt hη1) hη2 le_rfl

/-- A compact metric space with `λ`-centers below `D₀` is homotopy equivalent to the finite
complex `ℛ_{D₀/2}(A)` of a finite subset `A` with the restricted metric. -/
theorem exists_finite_ripsComplex [CompactSpace X] (h : HasCenters X lam D₀) :
    ∃ (A : Set X) (_ : A.Finite) (hβ : 0 < D₀ / 2),
      Nonempty (ContinuousMap.HomotopyEquiv (Realization (ripsComplex A hβ)) X) := by
  obtain ⟨c⟩ := id h
  have hl := c.one_sub_pos
  have hD := c.pos
  have hη : 0 < (1 - lam) * D₀ / 4 := by positivity
  obtain ⟨A, -, hA, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) hη
  refine ⟨A, hA, half_pos hD, h.nonempty_homotopyEquiv_of_subset h.hasRipsModelBelow hη
    (fun x => ?_) _ (by linarith) (by nlinarith [c.half_le])⟩
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 (hcov (Set.mem_univ x))
  exact ⟨a, ha, (mem_ball.1 hxa).le⟩

end HasCenters

/-- **Corollary 8.7 of arXiv:2612.46767 (finiteness).** Let `(X_i)` be a family of nonempty compact
metric spaces that is precompact for the Gromov–Hausdorff distance, that is, whose points in the
Gromov–Hausdorff space form a totally bounded set, and let every `X_i` have `λ`-centers below
`D₀`, for the same `λ` and `D₀`. Then the family contains only finitely many homotopy types: there
is a finite set of indices such that every `X_i` is homotopy equivalent to `X_j` for some `j` in
this set. -/
theorem exists_finite_representatives {ι : Type*} (X : ι → Type u) [∀ i, MetricSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)]
    (hprecompact : TotallyBounded (Set.range fun i => toGHSpace (X i)))
    (h : ∀ i, HasCenters (X i) lam D₀) :
    ∃ J : Set ι, J.Finite ∧ ∀ i, ∃ j ∈ J, Nonempty (ContinuousMap.HomotopyEquiv (X i) (X j)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨∅, Set.finite_empty, fun i => (hι.false i).elim⟩
  obtain ⟨c⟩ := h hι.some
  have hε : 0 < (1 - lam) / 8 * D₀ := by
    have := c.one_sub_pos
    have := c.pos
    positivity
  obtain ⟨t, ht, hcov⟩ := totallyBounded_iff.1 hprecompact _ hε
  -- one index for every ball that meets the family
  choose! j hj using fun (y : GHSpace) (hy : ∃ i, toGHSpace (X i) ∈ ball y ((1 - lam) / 8 * D₀)) =>
    hy
  refine ⟨j '' t, ht.image j, fun i => ?_⟩
  obtain ⟨y, hy, hiy⟩ := Set.mem_iUnion₂.1 (hcov (Set.mem_range_self i))
  refine ⟨j y, Set.mem_image_of_mem j hy, (h i).nonempty_homotopyEquiv_of_ghDist_lt (h (j y)) ?_⟩
  have h1 := mem_ball.1 hiy
  have h2 := mem_ball.1 (hj y ⟨i, hiy⟩)
  have h3 := dist_triangle_right (toGHSpace (X i)) (toGHSpace (X (j y))) y
  change dist (toGHSpace (X i)) (toGHSpace (X (j y))) < _
  linarith

end TopComb.SpacesWithCenters
