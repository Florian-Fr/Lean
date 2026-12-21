module

public import TopComb.Cech.BorelFormula

/-!
# Chapter III, Section 10: Borel's formula

Bredon, *Introduction to Compact Transformation Groups*, Theorem III.10.12 (pp. 164–165), in Čech
cohomology.

The torus `Tᵏ` is `Fin k → Circle`, acting continuously on a paracompact Hausdorff space `Σ`
(written `Z`). `Σ` is `Tᵏ`-finitistic (`TopComb.Cech.TorusFinitistic`) when the orbit spaces
`Σ/S` are finitistic for all subtori `S` (closed connected subgroups, the trivial one included). A
rational Čech cohomology `n`-sphere is `TopComb.Cech.IsRatCohomologySphere Σ n` (ranks
`1, 0, …, 0, 1` of `Ȟⁱ(Σ; ℚ)`, rank `2` in degree `0` for `n = 0`); the empty fixed set (the
book's `r = −1`) is `Σ^H = ∅`. Finitely many orbit types is stated as finitely many isotropy
groups (the torus being commutative), and "no stationary points" as `Σ^{Tᵏ} = ∅`.

The subtori of `Tᵏ` of dimension `k − 1` are encoded as the kernels of the characters
`t ↦ ∏ t_j^{a_j}` with primitive weights `a ∈ ℤᵏ` (`gcd a_j = 1`),
`TopComb.Cech.codimOneSubtori k`. Only finitely many of them have `Σ^H ≠ ∅`; they form the finite
set `𝓗`, and the others contribute `r(H) + 1 = 0` to the sum. For `H ∈ 𝓗`, `r(H)` is odd, as
the proof of the book shows; the conclusion records it.

* Theorem III.10.12: `theorem_III_10_12`.
-/

@[expose] public section

noncomputable section

open Set MulAction TopComb TopComb.Cech

namespace CompactTransformationGroups

universe u

variable {k : ℕ} {Z : Type u} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z]
  [MulAction (Fin k → Circle) Z] [ContinuousSMul (Fin k → Circle) Z]

/-- **Theorem III.10.12** (pp. 164–165, Borel's formula). Let `Σ` be a `Tᵏ`-finitistic
`Tᵏ`-space which is a rational Čech cohomology `n`-sphere, and assume that there are only a finite
number of orbit types and no stationary points. If `H ⊆ Tᵏ` is a subtorus of dimension `k − 1`,
let `r(H)` denote the integer, between `−1` and `n`, for which `Σ^H` is a rational Čech cohomology
`r(H)`-sphere. Then, with `H` ranging over all subtori of dimension `k − 1`,
`n + 1 = ∑_H (r(H) + 1)`.

Here `H` ranges over the subtori of dimension `k − 1`, encoded as the kernels of the characters
`Tᵏ → T` with primitive weights (`TopComb.Cech.codimOneSubtori k`). The finite set `𝓗` consists of
those `H` with `Σ^H ≠ ∅`; for `H ∈ 𝓗`, `Σ^H` is a rational Čech cohomology `r(H)`-sphere with
`0 ≤ r(H) ≤ n`, and every other `H` has `Σ^H = ∅`, that is `r(H) = −1`, and contributes `0`.
The conclusion also records that `r(H)` is odd for `H ∈ 𝓗`, which the proof of the book shows
(`Ȟⁱ(Σ^H/S; ℚ)` is `ℚ` for `i = 0, 2, …, r(H) − 1` and `0` otherwise). -/
theorem theorem_III_10_12 (hX : TorusFinitistic k Z) {n : ℕ} (hS : IsRatCohomologySphere Z n)
    (hfin : (range fun z : Z => stabilizer (Fin k → Circle) z).Finite)
    (hfree : fixedPoints (Fin k → Circle) Z = ∅) :
    ∃ (𝓗 : Finset (Subgroup (Fin k → Circle))) (r : Subgroup (Fin k → Circle) → ℕ),
      (∀ H, H ∈ 𝓗 ↔ H ∈ codimOneSubtori k ∧ (fixedPoints H Z).Nonempty) ∧
      (∀ H ∈ 𝓗, r H ≤ n ∧ IsRatCohomologySphere (fixedPoints H Z) (r H) ∧ Odd (r H)) ∧
      n + 1 = ∑ H ∈ 𝓗, (r H + 1) :=
  borel_formula hX hfin hfree hS

end CompactTransformationGroups
