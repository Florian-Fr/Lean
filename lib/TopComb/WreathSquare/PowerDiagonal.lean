module

public import TopComb.WreathSquare.PowerOperation
public import TopComb.Cohomology.DoubleCover.NormSquares
public import TopComb.Covering.Pullback

@[expose] public section

/-!
# The power operation on the diagonal, and the Steenrod squares

Let `t` be the generator of `H¹(ℝP^k; 𝔽₂)`. Along the diagonal
`δ : X × ℝP^k → WreathSquare X k`, `(x, [s]) ↦ [x, x, s]`, the power operation `P` restricts to

`δ^* P(a) = ∑ᵢ tʲ⁻ⁱ Sqⁱ(a)` for `a ∈ Hʲ(X; 𝔽₂)`

(`pullRing_diagonal_powerOp`, in the ring `H^*(X × ℝP^k; 𝔽₂)`). For `k ≥ j` this formula determines
the squares; it is Steenrod's definition. Moreover `P(1) = 1` (`powerOp_one`).

Sources: N. E. Steenrod and D. B. A. Epstein, *Cohomology operations* (1962), Chapter VII;
P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of
configuration spaces mod 2* (2021), arXiv:2004.12350, Section 3.
-/

noncomputable section

namespace TopComb.WreathSquare

open Height Height.DoubleCover Topology Examples
open TopComb.Postnikov (pull pull_comp)

variable {X : Type} [TopologicalSpace X] {k j : ℕ}

/-- **`P(1) = 1`.** -/
@[simp] theorem powerOp_one (X : Type) [TopologicalSpace X] (k : ℕ) :
    powerOp k (one X) = one (WreathSquare X k) := by
  rw [powerOp, pull_one]
  exact DoubleCover.norm_one _

/-- The pullback of the antipodal cover of `ℝP^k` along `X × ℝP^k → ℝP^k`: the space of the triples
`(x, [s], s)`, a model of `X × S^k`. -/
abbrev DiagonalDouble (X : Type) [TopologicalSpace X] (k : ℕ) : Type :=
  ConnectedCover.Pull (Geometry.antipodal_principal k) (.snd : C(X × RP k, RP k))

/-- The double cover `X × S^k → X × ℝP^k`. -/
theorem isQuotientCoveringMap_diagonalDouble (X : Type) [TopologicalSpace X] (k : ℕ) :
    IsQuotientCoveringMap (ConnectedCover.Pull.fst (Geometry.antipodal_principal k)
      (.snd : C(X × RP k, RP k))) ℤˣ :=
  ConnectedCover.Pull.quotient _ _

/-- The class of the double cover `X × S^k → X × ℝP^k` is the pullback of the generator of
`H¹(ℝP^k; 𝔽₂)`. -/
theorem w₁_diagonalDouble (X : Type) [TopologicalSpace X] (k : ℕ) :
    w₁ (isQuotientCoveringMap_diagonalDouble X k) =
      pull (.snd : C(X × RP k, RP k)) R 1 (Geometry.antipodalClass k) :=
  (w₁_natural (isQuotientCoveringMap_diagonalDouble X k) (Geometry.antipodal_principal k)
    (ConnectedCover.Pull.snd _ _) (.snd : C(X × RP k, RP k)) (fun a ↦ a.2.symm) fun _ ↦ rfl).symm

/-- The map of double covers `(x, [s], s) ↦ (x, x, s)` over the diagonal. -/
def DiagonalDouble.toCover (X : Type) [TopologicalSpace X] (k : ℕ) :
    C(DiagonalDouble X k, Cover X k) :=
  (Cover.diagonal X k).comp (((ContinuousMap.fst : C(X × RP k, X)).comp
    (ConnectedCover.Pull.fst _ _)).prodMk (ConnectedCover.Pull.snd _ _))

theorem pull_diagonal_powerOp_eq_norm (a : H X j) :
    pull (diagonal X k) R (2 * j) (powerOp k a) =
      norm (isQuotientCoveringMap_diagonalDouble X k) j
        (pull (ConnectedCover.Pull.fst _ _) R j (pull (.fst : C(X × RP k, X)) R j a)) := by
  rw [powerOp, ← norm_natural (isQuotientCoveringMap_diagonalDouble X k) isQuotientCoveringMap_mk
    (DiagonalDouble.toCover X k) (diagonal X k), ← pull_comp, ← pull_comp]
  · rfl
  · rintro ⟨⟨⟨x, q⟩, s⟩, h⟩
    have h : q = projection k s := h
    subst h
    exact (diagonal_projection x s).symm
  · rintro ⟨⟨⟨x, q⟩, s⟩, h⟩
    refine (congrArg (fun t ↦ Cover.diagonal X k (x, t)) ?_).trans (Cover.diagonal_neg x s)
    exact TauCeti.Sphere.neg_one_smul s

/-- **The power operation on the diagonal** `δ : X × ℝP^k → WreathSquare X k`: with the generator
`t` of `H¹(ℝP^k; 𝔽₂)`, `δ^* P(a) = ∑ᵢ tʲ⁻ⁱ Sqⁱ(a)` for `a ∈ Hʲ(X; 𝔽₂)`. -/
theorem pullRing_diagonal_powerOp (a : H X j) :
    pullRing (diagonal X k) (cls (2 * j) (powerOp k a)) =
      ∑ i ∈ Finset.range (j + 1),
        pullRing (.snd : C(X × RP k, RP k)) (cls 1 (Geometry.antipodalClass k)) ^ (j - i) *
          pullRing (.fst : C(X × RP k, X)) (cls (j + i) (sq i a)) := by
  rw [pullRing_cls, pull_diagonal_powerOp_eq_norm, cls_norm_pull, w₁_diagonalDouble, ← pullRing_cls]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pullRing_cls _ (j + i), pull_sq]

end TopComb.WreathSquare
