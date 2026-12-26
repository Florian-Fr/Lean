module

public import TopComb.BrieskornFibres.CircleAction
public import TopComb.BrieskornFibres.FibreFilling
public import TopComb.BrieskornFibres.Parallelizable
public import TopComb.TransformationGroups.BrieskornManifolds.HomotopySphere

@[expose] public section

/-!
# Brieskorn fibres as fillings of circle actions

Let `V` be the compact fibre of `x_u³ + x_v^{6j - 1} + ∑ zⱼ²` in `2n + 1` variables, and let the
circle rotate `r` pairs of the variables `zⱼ`.

* `TopComb.BrieskornFibres.CircleFibre.isParallelizable`: `V` is parallelizable.
* `TopComb.BrieskornFibres.CircleFibre.isConnBelow`: `V` is `(2n - 1)`-connected.
* `TopComb.BrieskornFibres.CircleBoundary.nonempty_homeomorph_sphere`: `∂V` is homeomorphic to
  `S^{4n - 1}` for `n ≥ 2`.
* `TopComb.BrieskornFibres.exists_isCircleFilling`: with suitable orientations `V` is an oriented
  equivariant filling of `∂V`, and its index is `8j`.
-/

noncomputable section

open Set Function Topology TopologicalSpace Module TauCeti
open TopComb.FramedManifolds TopComb.Brieskorn

open scoped Manifold ContDiff

namespace TopComb.BrieskornFibres

variable {κ : Type} [Fintype κ] {a : κ → ℕ} {r d : ℕ} [ha : ∀ k, NeZero (a k)]
  [hd : Fact (2 * Fintype.card (κ ⊕ Fin r × Fin 2) = d + 3)]

omit [Fintype κ] ha in
theorem two_le_pairExp (h : ∀ k, 2 ≤ a k) (i : κ ⊕ Fin r × Fin 2) : 2 ≤ pairExp r a i := by
  rcases i with k | i
  · exact h k
  · exact le_rfl

omit [Fintype κ] ha in
theorem pairExp_eq_two {u v : κ} (h : ∀ k, k ≠ u → k ≠ v → a k = 2) (i : κ ⊕ Fin r × Fin 2)
    (hu : i ≠ .inl u) (hv : i ≠ .inl v) : pairExp r a i = 2 := by
  rcases i with k | i
  · exact h k (fun hk => hu (congrArg _ hk)) fun hk => hv (congrArg _ hk)
  · rfl

/-- **The compact fibre is parallelizable** if one of the exponents is `2`. -/
theorem CircleFibre.isParallelizable [DecidableEq κ] (h : ∀ k, 2 ≤ a k) {i : κ ⊕ Fin r × Fin 2}
    (hi : pairExp r a i = 2) : IsParallelizable (𝓡∂ (d + 1)) (CircleFibre a r) :=
  isParallelizable_fibre (a := pairExp r a) (two_le_pairExp h) hi

variable [DecidableEq κ] {u v : κ}

omit ha hd [DecidableEq κ] in
theorem card_coord : Fintype.card (κ ⊕ Fin r × Fin 2) = Fintype.card κ + 2 * r := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

include hd in
/-- **The compact fibre is highly connected**: for `m + 2` variables and all exponents but two equal
to `2`, it is `m`-connected. -/
theorem CircleFibre.isConnBelow {m : ℕ} (hm : Fintype.card κ + 2 * r = m + 2) (huv : u ≠ v)
    (h₂ : ∀ k, k ≠ u → k ≠ v → a k = 2) : IsConnBelow (m + 1) (CircleFibre a r) := by
  have := nonempty_brieskorn (a := pairExp r a) (by rw [card_coord]; omega)
  exact isConnBelow_fibre (a := pairExp r a) (n := d) (card_coord.trans hm)
    (Sum.inl_injective.ne huv) (pairExp_eq_two h₂)

/-- The Brieskorn manifold of the filling is not empty. -/
theorem CircleBoundary.nonempty (hm : 2 ≤ Fintype.card κ + 2 * r) :
    Nonempty (CircleBoundary a r) :=
  nonempty_brieskorn (a := pairExp r a) (by rwa [card_coord])

omit ha in
/-- **The Brieskorn manifold is a sphere**, up to homeomorphism, for the exponents
`(3, 6j - 1, 2, …, 2)` and dimension `d ≥ 5`. -/
theorem CircleBoundary.nonempty_homeomorph_sphere (huv : u ≠ v) (hu : a u = 3) {j : ℕ}
    (hq : a v + 1 = 6 * j) (h₂ : ∀ k, k ≠ u → k ≠ v → a k = 2) (h5 : 5 ≤ d) :
    Nonempty (CircleBoundary a r ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  Brieskorn.nonempty_homeomorph_sphere (a := pairExp r a) (n := d)
    (Sum.inl_injective.ne huv) (hu.symm ▸ by decide : Odd (a u))
    (Nat.odd_iff.2 (by omega) : Odd (a v))
    (coprime_left (a := pairExp r a) (u := .inl u) (v := .inl v) hu rfl hq (pairExp_eq_two h₂) _
      (Sum.inl_injective.ne huv.symm))
    (pairExp_eq_two h₂) h5

/-- **Brieskorn fibres are fillings of circle actions.** Let `V` be the compact fibre of
`x_u³ + x_v^{6j - 1} + ∑ zⱼ²`, of dimension `4n`, with the circle action that rotates `r` pairs of
the variables `zⱼ`. With suitable orientations `V` is an oriented equivariant filling of the
Brieskorn manifold `∂V`, and its index is `8j`. -/
theorem exists_isCircleFilling {n : ℕ} (hdn : d + 1 = 4 * n) (huv : u ≠ v) (hu : a u = 3) {j : ℕ}
    (hq : a v + 1 = 6 * j) (h₂ : ∀ k, k ≠ u → k ≠ v → a k = 2) :
    ∃ (o : HomologicalOrientation (CircleBoundary a r) (EuclideanSpace ℝ (Fin d)) d)
      (w : PairHomology (CircleFibre a r) ((𝓡∂ (d + 1)).boundary (CircleFibre a r)) (d + 1)),
      IsCircleFilling o circleIncl w ∧ fillingIndex hdn w = 8 * j := by
  have hd' := hd.out
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨w, o, hw, hδ, hi⟩ := exists_fundamentalClass_fibre (a := pairExp r a) (n := d)
    (m := 2 * m + 1) (u := .inl u) (v := .inl v) (q := a v) (by omega) ⟨m, rfl⟩
    (Sum.inl_injective.ne huv) hu rfl hq (pairExp_eq_two h₂) (by omega)
  exact ⟨o, w, ⟨isSmoothEmbedding_circleIncl, range_circleIncl, circleIncl_smul, hw, hδ⟩, hi⟩

end TopComb.BrieskornFibres
