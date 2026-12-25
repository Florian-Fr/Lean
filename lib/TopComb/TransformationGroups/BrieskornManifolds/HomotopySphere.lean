module

public import TopComb.TransformationGroups.BrieskornManifolds.SimplyConnected
public import TopComb.TransformationGroups.HomotopySpheres.Recognition
public import TopComb.TransformationGroups.HomotopySpheres.Sigma

/-!
# Brieskorn manifolds that are homeomorphic to spheres

Bredon, *Introduction to Compact Transformation Groups*, Section V.9 (pp. 275–280). The Brieskorn
manifold `W_a` of dimension `n = 2 |ι| - 3` is homeomorphic to `Sⁿ` in the following cases.

* `TopComb.Brieskorn.nonempty_homeomorph_sphere`: the exponents are `(p, q, 2, …, 2)` with `p` and
  `q` odd and prime to each other, and `n ≥ 5`. By Corollary V.9.5 (p. 280),
  `TopComb.Brieskorn.isIntCohomologySphere`, `W_a` is an integral cohomology sphere, and it is
  simply connected by `TopComb.Brieskorn.simplyConnectedSpace`. The topological Poincaré theorem
  applies, `TopComb.nonempty_homeomorph_sphere_of_isIntCohomologySphere`.
* `TopComb.Brieskorn.nonempty_homeomorph_sphere_of_odd`: the exponents are `(p, 2, …, 2)` with `p`
  odd and an odd number of entries `2`, and `n ≥ 3`. This is Corollary V.9.3 (p. 275),
  `TopComb.nonempty_homeomorph_brieskorn_sphere_of_odd`, for any order of the exponents.
-/

@[expose] public section

noncomputable section

open Set Function Module Metric

open scoped Manifold

namespace TopComb

namespace Brieskorn

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} {n : ℕ}
  [hn : Fact (2 * Fintype.card ι = n + 3)]

/-- **The exponents `(p, q, 2, …, 2)`**, `p = a_u` and `q = a_v` odd and prime to each other: the
Brieskorn manifold of dimension `n ≥ 5` is homeomorphic to `Sⁿ`, by Corollary V.9.5 of Bredon
(p. 280) and the topological Poincaré theorem. -/
theorem nonempty_homeomorph_sphere {u v : ι} (huv : u ≠ v) (hu : Odd (a u)) (hv : Odd (a v))
    (hc : (a u).Coprime (a v)) (h2 : ∀ j, j ≠ u → j ≠ v → a j = 2) (h5 : 5 ≤ n) :
    Nonempty (Brieskorn a ≃ₜ USph n) := by
  have hι := hn.out
  have hu' : ∀ j, j ≠ u → (a u).Coprime (a j) := fun j hj => by
    by_cases hjv : j = v
    · exact hjv ▸ hc
    · exact h2 j hj hjv ▸ hu.coprime_two_right
  have hv' : ∀ j, j ≠ v → (a v).Coprime (a j) := fun j hj => by
    by_cases hju : j = u
    · exact hju ▸ hc.symm
    · exact h2 j hju hj ▸ hv.coprime_two_right
  have ha : ∀ i, 0 < a i := fun i => by
    by_cases hi : i = u
    · exact hi ▸ hu.pos
    · by_cases hi' : i = v
      · exact hi' ▸ hv.pos
      · exact h2 i hi hi' ▸ two_pos
  have : ∀ i, NeZero (a i) := fun i => ⟨(ha i).ne'⟩
  have := simplyConnectedSpace huv ha h2 hu' (by omega)
  have hS := isIntCohomologySphere ha huv hu' hv' (by omega)
  rw [show 2 * (Fintype.card ι - 1) - 1 = n by omega] at hS
  exact nonempty_homeomorph_sphere_of_isIntCohomologySphere h5
    (Cech.isLocallyEuclidean_of_chartedSpace (n := n)) hS

/-- **The exponents `(p, 2, …, 2)`**, `p = a_u` odd, with an odd number of entries `2`: the
Brieskorn manifold of dimension `n ≥ 3` is homeomorphic to `Sⁿ` (Bredon, *Introduction to Compact
Transformation Groups*, Corollary V.9.3 (p. 275)). -/
theorem nonempty_homeomorph_sphere_of_odd {u : ι} (hu : Odd (a u)) (h2 : ∀ j, j ≠ u → a j = 2)
    {l : ℕ} (hl : Fintype.card ι = l + 1) (ho : Odd l) (h3 : 3 ≤ n) :
    Nonempty (Brieskorn a ≃ₜ USph n) := by
  have hι := hn.out
  let e₀ : ι ≃ Fin (l + 1) := Fintype.equivFinOfCardEq hl
  let e : ι ≃ Fin (l + 1) := e₀.trans (Equiv.swap (e₀ u) 0)
  have hu' : e.symm 0 = u := by
    rw [Equiv.symm_apply_eq]
    exact (Equiv.swap_apply_left _ _).symm
  have hae : a ∘ e.symm = (Fin.cons (a u) (fun _ => 2) : Fin (l + 1) → ℕ) := by
    funext i
    induction i using Fin.cases with
    | zero => exact congrArg a hu'
    | succ i =>
      refine h2 _ fun h => ?_
      rw [← hu', e.symm.injective.eq_iff] at h
      exact absurd h (Fin.succ_ne_zero _)
  obtain ⟨f⟩ := nonempty_homeomorph_brieskorn_sphere_of_odd (by omega : 2 ≤ l) ho hu
  rw [← hae, show 2 * l = n + 1 by omega] at f
  exact ⟨(reindex e.symm a).trans f⟩

end Brieskorn

end TopComb
