module

public import NormedGH.Planar

/-!
# Lemma 4.4: cylindrical norms have the intersection property

Lemma 4.4 of arXiv:2607.18447, proved by D. A. Ilyukhin (arXiv:2606.27583): if `B²` is the unit
ball of a norm on the plane and `Bⁿ = B² × K^{n-2}` with the cube `K^{n-2}`, the norm on `ℝⁿ` with
unit ball `Bⁿ` satisfies the intersection property. Here the plane is a two-dimensional real
normed space `P`, and the space is `P × ℝᵏ` with `k = n - 2`, where `ℝᵏ = Fin k → ℝ` carries the
sup-norm; Mathlib's norm on a product is the maximum of the norms, so
`‖(u, z)‖ = max (‖u‖, |z₁|, …, |zₖ|)` and the unit ball of `P × ℝᵏ` is `B² × [-1, 1]ᵏ`.

Balls of `P × ℝᵏ` are products of balls, so for a nonempty finite family of open balls with radii
less than `R`, with `D = ⋂ᵢ B(uᵢ; rᵢ) ⊆ P` and the box `I = ⋂ᵢ B(zᵢ; rᵢ) ⊆ ℝᵏ`,
`(⋂ᵢ B((uᵢ, zᵢ); rᵢ)) ∖ B̄(0; R) = ((D ∖ B̄(0; R)) × I) ∪ (D × (I ∖ B̄(0; R)))`.
Ilyukhin writes this as a union of contractible open sets with contractible intersections. Here,
when `W = I ∖ B̄(0; R)` is nonempty, it is star-convex (the proof of Lemma 4.2,
`exists_starConvex_iInter_ball_diff_closedBall_pi`), and the union is contracted directly
(`TopComb.contractibleSpace_prod_union`); otherwise the set is `(D ∖ B̄(0; R)) × I`, a product of
a contractible set (Lemma 4.3, `contractibleSpace_iInter_ball_diff_closedBall_of_finrank_eq_two`)
and a convex one.
-/

@[expose] public section

noncomputable section

open Metric Set Module

namespace NormedGH

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}

/-- **Intersections of balls for a cylindrical norm** (Theorem 3.6 of D. A. Ilyukhin,
arXiv:2606.27583). In `P × ℝᵏ` with `P` a normed plane and the maximum norm, for a nonempty
finite family of open balls `B(xᵢ; rᵢ)` with `rᵢ < R`, the set `(⋂ᵢ B(xᵢ; rᵢ)) ∖ B̄(0; R)`, if
nonempty, is contractible. -/
theorem contractibleSpace_iInter_ball_diff_closedBall_prod (hP : finrank ℝ P = 2) {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (x : ι → P × (Fin k → ℝ)) (r : ι → ℝ) {R : ℝ}
    (hr : ∀ i ∈ s, r i < R) (hne : ((⋂ i ∈ s, ball (x i) (r i)) \ closedBall 0 R).Nonempty) :
    ContractibleSpace ↥((⋂ i ∈ s, ball (x i) (r i)) \ closedBall 0 R) := by
  set D := ⋂ i ∈ s, ball (x i).1 (r i) with hDdef
  set I := ⋂ i ∈ s, ball (x i).2 (r i) with hIdef
  set Y := D \ closedBall (0 : P) R with hYdef
  set W := I \ closedBall (0 : Fin k → ℝ) R with hWdef
  have hset : (⋂ i ∈ s, ball (x i) (r i)) \ closedBall 0 R = Y ×ˢ I ∪ D ×ˢ W := by
    ext ⟨u, z⟩
    simp only [hYdef, hWdef, hDdef, hIdef, mem_sdiff, mem_iInter₂, mem_ball, mem_closedBall,
      Prod.dist_eq, max_lt_iff, max_le_iff, mem_union, mem_prod, dist_zero_right, Prod.norm_mk]
    constructor
    · rintro ⟨h, hn⟩
      by_cases hu : ‖u‖ ≤ R
      · exact Or.inr ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2, fun hz ↦ hn ⟨hu, hz⟩⟩
      · exact Or.inl ⟨⟨fun i hi ↦ (h i hi).1, hu⟩, fun i hi ↦ (h i hi).2⟩
    · rintro (⟨⟨h₁, hu⟩, h₂⟩ | ⟨h₁, h₂, hz⟩)
      · exact ⟨fun i hi ↦ ⟨h₁ i hi, h₂ i hi⟩, fun h ↦ hu h.1⟩
      · exact ⟨fun i hi ↦ ⟨h₁ i hi, h₂ i hi⟩, fun h ↦ hz h.2⟩
  rw [hset] at hne ⊢
  have hDc : Convex ℝ D := convex_iInter₂ fun _ _ ↦ convex_ball _ _
  have hIc : Convex ℝ I := convex_iInter₂ fun _ _ ↦ convex_ball _ _
  rcases W.eq_empty_or_nonempty with hW | hW
  · -- `W` is empty: the set is the product `Y × I`.
    rw [hW, prod_empty, union_empty] at hne ⊢
    obtain ⟨⟨u, z⟩, hu, hz⟩ := hne
    have : ContractibleSpace Y :=
      contractibleSpace_iInter_ball_diff_closedBall_of_finrank_eq_two hP s hs (fun i ↦ (x i).1) r
        hr ⟨u, hu⟩
    have : ContractibleSpace I := hIc.contractibleSpace ⟨z, hz⟩
    exact (Homeomorph.Set.prod Y I).contractibleSpace
  · -- `W` is nonempty and star-convex: contract the union directly.
    obtain ⟨e, he⟩ := exists_starConvex_iInter_ball_diff_closedBall_pi s hs (fun i ↦ (x i).2) r
      (fun i hi ↦ Finset.le_sup' r hi) ((Finset.sup'_lt_iff hs).2 hr) hW
    obtain ⟨⟨u, z⟩, hp⟩ := hne
    have hDne : D.Nonempty := by
      rcases hp with hp | hp
      exacts [⟨u, hp.1.1⟩, ⟨u, hp.1⟩]
    exact TopComb.contractibleSpace_prod_union sdiff_subset sdiff_subset hDc hIc he (he.mem hW) hDne

/-- **Lemma 4.4 of arXiv:2607.18447** (D. A. Ilyukhin). For a two-dimensional real normed space
`P` and `k : ℕ`, the space `P × ℝᵏ` with the norm `‖(u, z)‖ = max (‖u‖, |z₁|, …, |zₖ|)`, whose
unit ball is the product of the unit ball of `P` with the cube `[-1, 1]ᵏ`, satisfies the
intersection property, with `t = ρ`. -/
theorem lemma_4_4 (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] (hP : finrank ℝ P = 2)
    (k : ℕ) : IntersectionProperty (P × (Fin k → ℝ)) := by
  intro ρ hρ
  refine ⟨ρ, hρ, fun t' ht' B hB hBρ ↦ ?_⟩
  rcases eq_empty_or_nonempty
    ((⋂ p ∈ B, ball p.1 p.2) \ closedBall (0 : P × (Fin k → ℝ)) t') with h | h
  · exact Or.inl h
  · exact Or.inr (contractibleSpace_iInter_ball_diff_closedBall_prod hP B hB Prod.fst Prod.snd
      (fun p hp ↦ (hBρ p hp).trans_lt ht') h)

end NormedGH
