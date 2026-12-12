module

public import TopComb.Nerve.Circular.Circle
public import TopComb.Nerve.Circular.Suspension
public import TopComb.Nerve.Wedge

/-!
# The homotopy types of the nerve complexes `N(n, k)`

**Theorem 3.6 of arXiv:1410.4336**: for `0 ≤ k ≤ n - 2`,
`N(n, k) ≃ ⋁^{n-k-1} S^{2l}` if `k/n = l/(l+1)`, and `N(n, k) ≃ S^{2l+1}` if
`l/(l+1) < k/n < (l+1)/(l+2)`, for some `l ≥ 0`.

The proof applies Proposition 3.5 repeatedly to the initial cases `N(n, 0)` (`n` points) and
`N(n, k) ≃ S¹` for `1 ≤ k < n/2`, by induction on `l`. The statements here are stable equivalences
with the models `crossBoundary (2l + 2)` (a `(2l+1)`-sphere) and `pointsJoinCross (n - k) (2l)`
(`n - k` points joined with a `(2l-1)`-sphere); they hold for all `k < n` (for `k = n - 1` both
sides are contractible). The odd case is stated for the round sphere
(`TopComb.Nerve.Circular.nonempty_homotopyEquiv_nerveComplex_odd`), the even case for the wedge
`TopCat.sphereBouquet` (`TopComb.Nerve.Circular.nonempty_homotopyEquiv_nerveComplex_even`). The
inequalities are cleared of denominators. `TopComb.Nerve.Circular.exists_regime`: every `k < n`
lies in one of the regimes.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex ContinuousMap

namespace TopComb.Nerve

namespace Circular

open Fin.NatCast

/-- `N(n, 0)` is `n` points. -/
theorem nervePre_zero (n : ℕ) [NeZero n] : nervePre n 0 = points n := by
  have h0 : ∀ i : Fin n, cyclicInterval n i 0 = {i} := fun i => by
    rw [cyclicInterval, Finset.range_one, Finset.image_singleton]
    simp
  refine SetLike.ext fun s => ?_
  rw [nervePre_eq, mem_generated, mem_points]
  simp only [Set.mem_range, exists_exists_eq_and, h0]
  constructor
  · rintro ⟨hne, i, hi⟩
    exact ⟨i, (Finset.subset_singleton_iff.1 hi).resolve_left hne.ne_empty⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Finset.singleton_nonempty i, i, subset_rfl⟩

/-- **Theorem 3.6 of arXiv:1410.4336**, odd case, stable form: if
`l/(l+1) < k/n < (l+1)/(l+2)`, then `N(n, k)` is stably the boundary of the
`(2l+2)`-dimensional cross-polytope, a `(2l+1)`-sphere. -/
theorem stablyEquiv_nerveComplex_odd (l : ℕ) : ∀ {n k : ℕ} [NeZero n],
    l * n < k * (l + 1) → k * (l + 2) < (l + 1) * n →
      StablyEquiv (nervePre n k) (crossBoundary (2 * l + 2)) := by
  induction l with
  | zero =>
    intro n k _ h₁ h₂
    exact stablyEquiv_nerveComplex_crossBoundary_two (by omega) (by omega)
  | succ l ih =>
    intro n k _ h₁ h₂
    have hkn : k < n := by nlinarith
    have h2k : n ≤ 2 * k := by nlinarith
    have : NeZero k := ⟨by rintro rfl; omega⟩
    have h₁' : l * k < (2 * k - n) * (l + 1) := by
      zify [h2k]
      nlinarith
    have h₂' : (2 * k - n) * (l + 2) < (l + 1) * k := by
      zify [h2k]
      nlinarith
    refine (stablyEquiv_nerveComplex_suspension_suspension h2k hkn).trans ?_
    refine ((ih h₁' h₂').suspension.suspension).trans ?_
    refine ((stablyEquiv_crossBoundary_succ _).suspension).trans ?_
    exact stablyEquiv_crossBoundary_succ _

/-- **Theorem 3.6 of arXiv:1410.4336**, odd case: if `l/(l+1) < k/n < (l+1)/(l+2)`, then
`N(n, k) ≃ S^{2l+1}`. -/
theorem nonempty_homotopyEquiv_nerveComplex_odd {n k : ℕ} [NeZero n] (l : ℕ)
    (h₁ : l * n < k * (l + 1)) (h₂ : k * (l + 2) < (l + 1) * n) :
    Nonempty (Realization (nerveComplex n k) ≃ₕ Examples.Sphere (2 * l + 1)) := by
  obtain ⟨e⟩ := (stablyEquiv_nerveComplex_odd l h₁ h₂).nonempty_homotopyEquiv
  obtain ⟨f⟩ := nonempty_homeomorph_crossBoundary (2 * l + 1)
  exact ⟨(realizationHomeomorph _).toHomotopyEquiv.trans (e.trans f.toHomotopyEquiv)⟩

/-- **Theorem 3.6 of arXiv:1410.4336**, even case, stable form: if `k/n = l/(l+1)`, then `N(n, k)`
is stably `n - k` points joined with the boundary of the `2l`-dimensional cross-polytope. -/
theorem stablyEquiv_nerveComplex_even (l : ℕ) : ∀ {n k : ℕ} [NeZero n],
    k * (l + 1) = l * n → StablyEquiv (nervePre n k) (pointsJoinCross (n - k) (2 * l)) := by
  classical
  induction l with
  | zero =>
    intro n k _ h
    have hk : k = 0 := by simpa using h
    subst hk
    rw [nervePre_zero, Nat.sub_zero, pointsJoinCross, Nat.mul_zero, crossBoundary_zero,
      join_bot]
    exact StablyEquiv.of_map_eq Function.Embedding.inl rfl
  | succ l ih =>
    intro n k hn h
    have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hkn : k < n := by nlinarith
    have h2k : n ≤ 2 * k := by nlinarith
    have : NeZero k := ⟨by rintro rfl; nlinarith⟩
    have h' : (2 * k - n) * (l + 1) = l * k := by
      zify [h2k]
      nlinarith
    have hsub : k - (2 * k - n) = n - k := by omega
    refine (stablyEquiv_nerveComplex_suspension_suspension h2k hkn).trans ?_
    refine ((ih h').suspension.suspension).trans ?_
    rw [hsub]
    refine ((stablyEquiv_suspension_pointsJoinCross _ _).suspension).trans ?_
    refine (stablyEquiv_suspension_pointsJoinCross _ _).trans ?_
    rw [show 2 * l + 1 + 1 = 2 * (l + 1) by ring]

/-- **Theorem 3.6 of arXiv:1410.4336**, even case: if `k/n = l/(l+1)`, then
`N(n, k) ≃ ⋁^{n-k-1} S^{2l}`. -/
theorem nonempty_homotopyEquiv_nerveComplex_even {n k : ℕ} [NeZero n] (l : ℕ)
    (h : k * (l + 1) = l * n) :
    Nonempty (Realization (nerveComplex n k) ≃ₕ TopCat.sphereBouquet (n - k - 1) (2 * l)) := by
  have hk : k < n := by
    have := Nat.pos_of_ne_zero (NeZero.ne n)
    nlinarith
  obtain ⟨e⟩ := (stablyEquiv_nerveComplex_even l h).nonempty_homotopyEquiv
  obtain ⟨f⟩ := nonempty_homotopyEquiv_pointsJoinCross (m := n - k) (by omega) (2 * l)
  exact ⟨(realizationHomeomorph _).toHomotopyEquiv.trans (e.trans f)⟩

/-- Every `k < n` lies in one of the regimes of Theorem 3.6 of arXiv:1410.4336: there is `l` with
`k/n = l/(l+1)` or `l/(l+1) < k/n < (l+1)/(l+2)`. -/
theorem exists_regime {n k : ℕ} (hk : k < n) :
    ∃ l, k * (l + 1) = l * n ∨ (l * n < k * (l + 1) ∧ k * (l + 2) < (l + 1) * n) := by
  classical
  have hex : ∃ L, k * (L + 1) < L * n := ⟨k + 1, by nlinarith⟩
  let L := Nat.find hex
  have hL : k * (L + 1) < L * n := Nat.find_spec hex
  have hL0 : L ≠ 0 := by
    intro h
    rw [h] at hL
    simp at hL
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hL0
  have hnot : ¬ k * (l + 1) < l * n := Nat.find_min hex (by omega)
  refine ⟨l, ?_⟩
  rw [hl] at hL
  rcases (Nat.le_of_not_lt hnot).lt_or_eq with h | h
  · exact Or.inr ⟨h, by nlinarith⟩
  · exact Or.inl h.symm

end Circular

end TopComb.Nerve
