module

public import TopComb.MW.Global.Induction

@[expose] public section

/-!
# Re-approximation keeping nondegeneracy: the interface

The globalization of the library (`TopComb.MW.exists_fr_mem_Ydel`) re-approximates the map after
each cell step by a generic PL map (`TopComb.MW.plApprox_li`), so that the Ball Lemma applies to
the next cell: the approximation is in general position (`TopComb.IsGP`), in strong general
position (`TopComb.IsStrongGP`) and injective near the `r`-fold points of the cells
(`TopComb.MW.LocInjR`). Weber's theorem needs the map to stay *nondegenerate*, that is injective
on every face of `K` ([Sk06, §8]); the generic interpolations of `plApprox_li` are not injective on
the faces when `2 dim σ ≥ d`.

`TopComb.HW.ReapproxNDStmt r d k` states the nondegenerate form: a PL map on `|K|` (faces of at
most `k + 1` vertices) that is injective on every face has arbitrarily close PL maps that are
injective on every face, in general position and strong general position, and with `LocInjR`.
The hypotheses `2 ≤ r`, `dd i ≤ d` and `(r + 1) k ≤ r d` are those of `plApprox_li`.

This file states the interface; `TopComb.HW.reapproxND` (`HW/ReapproxProof.lean`) proves it, by a
generic perturbation of the vertex values of a triangulation on which the map is affine.

## References

* [Sk06] A. Skopenkov, *Embedding and knotting of manifolds in Euclidean spaces*,
  arXiv:math/0604045, §8.
-/

namespace TopComb.HW

open Set TopComb
open Finset (card)

/-- **Re-approximation keeping nondegeneracy**. For `2 ≤ r`,
`dd i ≤ d` and `(r + 1) k ≤ r d`: every PL map `f : |K| → ℝ^d` on a complex whose faces have at
most `k + 1` vertices, injective on every face, has arbitrarily close PL maps `g` that are
injective on every face, in general position for `Π_r^{dd}(K)`, in strong general position, and
injective near the `r`-fold points of the cells (`LocInjR`). -/
def ReapproxNDStmt (r d k : ℕ) : Prop :=
  2 ≤ r → (r + 1) * k ≤ r * d →
  ∀ (N : ℕ) (K : Cx N) (dd : Fin r → ℕ), (∀ τ ∈ K.faces, card τ ≤ k + 1) → (∀ i, dd i ≤ d) →
  ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsPLOn K f → (∀ σ ∈ K.faces, InjOn f (face σ)) →
  ∀ ε : ℝ, 0 < ε →
    ∃ g : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd g ∧ IsPLOn K g ∧ IsStrongGP K g ∧
      MW.LocInjR r K g ∧ (∀ σ ∈ K.faces, InjOn g (face σ)) ∧
      ∀ x ∈ K.space, ‖g x - f x‖ < ε

end TopComb.HW
