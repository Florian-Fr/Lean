module

public import Mathlib.Combinatorics.Hall.Basic
public import TopComb.Carriers.SimplicialCarrier
public import TopComb.FairDivision.KKM

/-!
# Integral points

* `TopComb.ConnectedPartitions.exists_rounding`: **rounding of a fractional assignment**. If `x` is a
  nonnegative matrix whose rows have sum `1` and whose columns have integral sums `n j`, there is a
  map `χ` from the rows to the columns with `x w (χ w) > 0` for all rows `w` that takes every value
  `j` exactly `n j` times. This follows from Hall's theorem.
* `TopComb.ConnectedPartitions.exists_eq_of_faces`: **a covering property of the simplex**. A map `g`
  from the simplex to `ℝ^{d+1}` with constant coordinate sum `∑ n j`, whose `j`-th coordinate is zero
  on the face opposite to the vertex `j`, takes the value `n` if all `n j` are nonnegative. This
  follows from the theorem of Knaster, Kuratowski and Mazurkiewicz.
-/

@[expose] public section

open Finset TauCeti.AbstractSimplicialComplex TopComb.FairDivision

namespace TopComb.ConnectedPartitions

/-- **Rounding of a fractional assignment.** -/
theorem exists_rounding {W J : Type*} [Fintype W] [Fintype J] [DecidableEq J] (x : W → J → ℝ)
    (h0 : ∀ w j, 0 ≤ x w j) (hrow : ∀ w, ∑ j, x w j = 1) (n : J → ℕ)
    (hcol : ∀ j, ∑ w, x w j = n j) :
    ∃ χ : W → J, (∀ w, 0 < x w (χ w)) ∧ ∀ j, #{w | χ w = j} = n j := by
  classical
  -- the rows are matched with `n j` places for every column `j`
  let t : W → Finset (Σ j, Fin (n j)) := fun w => univ.filter fun p => 0 < x w p.1
  have hall : ∀ s : Finset W, s.card ≤ (s.biUnion t).card := by
    intro s
    let N : Finset J := univ.filter fun j => ∃ w ∈ s, 0 < x w j
    have h1 : s.biUnion t = N.sigma fun _ => univ := by
      ext ⟨j, i⟩
      simp [t, N]
    have h2 : (s.card : ℝ) ≤ ∑ j ∈ N, (n j : ℝ) := by
      calc (s.card : ℝ) = ∑ w ∈ s, ∑ j, x w j := by simp [hrow]
        _ = ∑ w ∈ s, ∑ j ∈ N, x w j := by
          refine sum_congr rfl fun w hw => (sum_subset (subset_univ N) fun j _ hj => ?_).symm
          refine le_antisymm (not_lt.1 fun h => hj ?_) (h0 w j)
          exact mem_filter.2 ⟨mem_univ j, w, hw, h⟩
        _ = ∑ j ∈ N, ∑ w ∈ s, x w j := sum_comm
        _ ≤ ∑ j ∈ N, (n j : ℝ) := sum_le_sum fun j _ => (hcol j) ▸
          sum_le_sum_of_subset_of_nonneg (subset_univ s) fun w _ _ => h0 w j
    rw [h1, card_sigma]
    simp only [card_univ, Fintype.card_fin]
    exact_mod_cast h2
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hcard : Fintype.card W = Fintype.card (Σ j, Fin (n j)) := by
    have : (Fintype.card W : ℝ) = ∑ j, (n j : ℝ) := by
      simp_rw [← hcol]
      rw [sum_comm]
      simp [hrow]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact_mod_cast this
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩
  refine ⟨fun w => (f w).1, fun w => (mem_filter.1 (hft w)).2, fun j => ?_⟩
  have h3 : #{w | (f w).1 = j} = #{p : Σ j, Fin (n j) | p.1 = j} :=
    card_bij (fun w _ => f w) (by simp) (fun _ _ _ _ h => hf h) fun p hp => by
      obtain ⟨w, rfl⟩ := hbij.2 p
      exact ⟨w, by simpa using hp, rfl⟩
  rw [h3]
  have h4 : ({p | p.1 = j} : Finset (Σ j, Fin (n j))) = ({j} : Finset J).sigma fun _ => univ := by
    ext ⟨i, a⟩
    simp
  rw [h4, card_sigma]
  simp

/-- **A covering property of the simplex.** -/
theorem exists_eq_of_faces {d : ℕ}
    (g : C((⊤ : AbstractSimplicialComplex (Fin (d + 1))).Realization, Fin (d + 1) → ℝ))
    (n : Fin (d + 1) → ℝ) (hn : ∀ j, 0 ≤ n j) (hsum : ∀ x, ∑ j, g x j = ∑ j, n j)
    (hface : ∀ x j, x.1 j = 0 → g x j = 0) : ∃ x, g x = n := by
  classical
  let K : AbstractSimplicialComplex (Fin (d + 1)) := ⊤
  let e := K.realizationHomeomorphRange (Set.toFinite _)
  let ι : K.Realization → Fin (d + 1) → ℝ := fun y => y.1
  have hι : Continuous ι := AbstractSimplicialComplex.continuous_realization_coe K
  have hinj : Function.Injective ι := AbstractSimplicialComplex.injective_realization_coe K
  let C : Fin (d + 1) → Set (Fin (d + 1) → ℝ) := fun j => ι '' {y | n j ≤ g y j}
  have hcompact : CompactSpace K.Realization := inferInstance
  have hsurj : ∀ x ∈ simplex (Fin (d + 1)), ∃ y, ι y = x := by
    intro x hx
    refine ⟨⟨Finsupp.equivFunOnFinite.symm x, AbstractSimplicialComplex.mem_realization_iff.2
      ⟨univ, univ_nonempty, ?_⟩⟩, rfl⟩
    have h : Finsupp.equivFunOnFinite.symm x ∈ convexHull ℝ
        ((fun v => Finsupp.single v (1 : ℝ)) '' ((univ : Finset (Fin (d + 1))) : Set _)) := by
      refine AbstractSimplicialComplex.mem_standardSimplex_iff.2 ⟨hx.1, ?_, subset_univ _⟩
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      exact hx.2
    convert h
    exact Set.ext fun y => by simp only [mem_coe, mem_image, Set.mem_image]
  have hC : IsKKMCover C := by
    rw [isKKMCover_iff]
    refine ⟨fun j => ((isClosed_le continuous_const
      ((continuous_apply j).comp g.continuous)).isCompact.image hι).isClosed, fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := hsurj x hx
    by_contra! hall
    have hlt : ∀ j, 0 < ι y j → g y j < n j := fun j hj => by
      by_contra! h
      exact absurd hj (not_lt.2 (hall j ⟨y, h, rfl⟩))
    have hle : ∀ j, g y j ≤ n j := fun j => by
      rcases (hx.1 j).eq_or_lt with h | h
      · rw [hface y j h.symm]
        exact hn j
      · exact (hlt j h).le
    obtain ⟨j, hj⟩ : ∃ j, 0 < ι y j := by
      by_contra! h
      have := sum_nonpos fun j (_ : j ∈ univ) => h j
      rw [hx.2] at this
      linarith
    exact (sum_lt_sum (fun j _ => hle j) ⟨j, mem_univ j, hlt j hj⟩).ne (hsum y)
  obtain ⟨x, hx, τ, hτ⟩ := colorful_kkm (fun _ => C) fun _ => hC
  obtain ⟨y, rfl⟩ := hsurj x hx
  have hge : ∀ j, n j ≤ g y j := fun j => by
    obtain ⟨z, hz, hzy⟩ := hτ (τ.symm j)
    rw [τ.apply_symm_apply] at hz
    exact hinj hzy ▸ hz
  refine ⟨y, funext fun j => le_antisymm ?_ (hge j)⟩
  by_contra! h
  exact (sum_lt_sum (fun j _ => hge j) ⟨j, mem_univ j, h⟩).ne' (hsum y)

end TopComb.ConnectedPartitions
