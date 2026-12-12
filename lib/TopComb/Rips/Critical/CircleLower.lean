module

public import TopComb.Rips.Critical.CircleCutProduct
public import TopComb.Rips.Critical.CircleSignedSupport
public import TopComb.Rips.Critical.CircleMoments

@[expose] public section

/-! # Circle critical scales from moments and cyclic sign changes -/

namespace TopComb.Rips

open TopComb Real

/-- A subcritical clique in the circle is strictly separated from its negative
by an odd product of at most 2ℓ−1 homogeneous linear forms. -/
theorem circle_clique_separation (l : ℕ) (hl : 0 < l) (C : Finset (Rips.S 1)) (hne : C.Nonempty)
    (hclose : ∀ x ∈ C, ∀ y ∈ C, Rips.θ x y < 2*π*l/(2*(l:ℝ)+1)) :
    ∃ L : List (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ), Odd L.length ∧ L.length ≤ 2*l-1 ∧
      ∀ x ∈ C, 0 < (L.map fun g => g x.val).prod := by
  obtain ⟨u,N,t,b,t₀,t₁,b₀,b₁,ht,gap,cover⟩ := exists_signed_samples hl C hne hclose
  obtain ⟨L,odd,size,pos⟩ := CircleTransitions.exists_separator_of_samples u t b t₀ t₁ b₀ b₁ ht gap
  refine ⟨L,odd,size,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := cover x hx
  cases hb : b i <;> simpa [hi,hb] using pos i

/-- The lower bound in both consecutive degrees of Theorem 5.1 of arXiv:2301.00246. -/
theorem circleRadius_le_cnk_even (l : ℕ) (hl : 0 < l) : 2*π*l/(2*(l:ℝ)+1) ≤ cnk 1 (2*l) :=
  circleRadius_le_cnk_even_of_separation l hl (circle_clique_separation l hl)

/-- Theorem 5.1 of arXiv:2301.00246 in even degree. -/
theorem cnk_circle_even (l : ℕ) (hl : 0 < l) : cnk 1 (2*l) = 2*π*l/(2*(l:ℝ)+1) :=
  (cnk_circle_even_le l).antisymm (circleRadius_le_cnk_even l hl)

theorem circleRadius_le_cnk_odd (l : ℕ) (hl : 0 < l) : 2*π*l/(2*(l:ℝ)+1) ≤ cnk 1 (2*l+1) :=
  (circleRadius_le_cnk_even l hl).trans (cnk_mono_degree 1 (Nat.le_succ _))

end TopComb.Rips
