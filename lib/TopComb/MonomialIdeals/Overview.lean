module

public import TopComb.MonomialIdeals.Depth
public import TopComb.MonomialIdeals.Froberg
public import TopComb.MonomialIdeals.ProjectivePlaneSix
public import TopComb.MonomialIdeals.Scarf

/-!
# Monomial ideals and their resolutions

This file collects the main results on the Betti numbers of monomial ideals in the polynomial ring
`S = k[x_v]` in finitely many variables over a field `k`. All names are in the namespace
`TopComb.MonomialIdeals`.

**Betti numbers.** The Koszul complex of the variables is a free resolution of `k`, so its homology
with coefficients in `M` is `Tor_i(M, k)` (`koszulResolution`, `torEquivKoszulHomologyX`). For a
multigraded module with the pieces `𝓜 a` this gives a decomposition of `Tor` into multidegrees, and
`bettiNumber 𝓜 i a` is the dimension of the piece of degree `a`; `gradedBettiNumber 𝓜 i j` is the
sum over the degrees with `|a| = j`. The pieces of a monomial ideal `I` and of `S / I` are
`idealPiece I` and `ringQuotPiece I`; `finrank_torResidue` is the sum formula for `Tor`.

**Homology of complexes.**
* `bettiNumber_idealPiece`: `β_{i,a}(I) = dim H̃_{i-1}(K^a(I))` for the upper Koszul complex.
* `bettiNumber_faceRing`, `finrank_tor_faceRing`: the formula of Hochster for a face ring.
* `bettiNumber_faceIdeal`: the dual formula with links in the Alexander dual.

**Regularity and projective dimension.**
* `regularity_faceRing`: `reg k[K]` is the Leray number of `K` over `k`.
* `regularity_sup_le`, `regularity_inf_le`: `reg S / (I + J) ≤ reg S / I + reg S / J` and
  `reg S / (I ∩ J) ≤ reg S / I + reg S / J + 1` for squarefree monomial ideals (Kalai and Meshulam).
* `hasLinearResolution_faceIdeal_iff`, `projDim_faceRing`: the theorems of Eagon and Reiner and of
  Terai, for complexes different from the full simplex.
* `projDim_faceRing_eq_iff`: `k[K]` is Cohen–Macaulay if and only if `pd k[K] = n - dim k[K]`, if
  `K` is not the full simplex.
* `depth_add_projDim`: the equality of Auslander and Buchsbaum for nonzero multigraded modules with
  parts of finite dimension.
* `hasLinearResolution_edgeIdeal_iff`: the theorem of Fröberg on edge ideals and chordal graphs.
* `ringIsCohenMacaulay_projectivePlaneSix_iff`: the dependence on the characteristic.

**Resolutions through labeled complexes.**
* `isCellularResolution_iff`: the criterion of Bayer and Sturmfels.
* `taylorResolution`, `scarfResolution`: the resolutions of Taylor and of Bayer, Peeva and
  Sturmfels. The second one is for monomials different from `1` such that no variable has the same
  positive exponent in two of them.
* `bettiNumber_eq_intervalChains`: the formula of Gasharov, Peeva and Welker with the lcm-lattice.

The examples below are the edge ideals of the complements of cycles, and the ideal `(x², xy, y³)`.
-/

public section

open Finset

namespace TopComb.MonomialIdeals

/-- The edge ideal of the complement of a cycle with at least four vertices has no linear
resolution. For four vertices this is the ideal `(x₀x₂, x₁x₃)`. -/
example (k : Type*) [Field k] {n : ℕ} (hn : 4 ≤ n) :
    ¬ HasLinearResolution (idealPiece (edgeIdeal k (SimpleGraph.cycleGraph n)ᶜ)) 2 := by
  rw [hasLinearResolution_edgeIdeal_iff, compl_compl]
  exact fun h => (h n hn).false SimpleGraph.Embedding.refl

/-- The exponents of the monomials `x²`, `xy`, `y³`. -/
noncomputable def exampleExponents : Fin 3 → Fin 2 →₀ ℕ := fun j =>
  Finsupp.equivFunOnFinite.symm (![![2, 0], ![1, 1], ![0, 3]] j)

theorem isStronglyGeneric_exampleExponents : IsStronglyGeneric exampleExponents := by
  have h : ∀ (i j : Fin 3) (v : Fin 2),
      (![![2, 0], ![1, 1], ![0, 3]] : Fin 3 → Fin 2 → ℕ) i v = ![![2, 0], ![1, 1], ![0, 3]] j v →
        (![![2, 0], ![1, 1], ![0, 3]] : Fin 3 → Fin 2 → ℕ) i v ≠ 0 → i = j := by decide
  exact h

/-- No variable has the same positive exponent in two of the monomials `x²`, `xy`, `y³`, so the
Scarf complex gives a free resolution of the quotient by the ideal that they generate. -/
example (k : Type*) [Field k] :
    SupportsResolution k (scarfComplex exampleExponents) exampleExponents :=
  supportsResolution_scarfComplex k isStronglyGeneric_exampleExponents

/-- The least common multiple `x²y³` of `x²` and `y³` is divisible by `xy`. The set of these two
monomials is not a face of the Scarf complex. -/
example : {0, 2} ∉ scarfComplex exampleExponents := by
  intro h
  have h1 : (univ : Finset (Fin 3)).sup exampleExponents =
      ({0, 2} : Finset (Fin 3)).sup exampleExponents := by
    ext v
    rw [finset_sup_apply, finset_sup_apply]
    revert v
    change ∀ v : Fin 2, (univ.sup fun j =>
      (![![2, 0], ![1, 1], ![0, 3]] : Fin 3 → Fin 2 → ℕ) j v) = ({0, 2} : Finset (Fin 3)).sup
        fun j => (![![2, 0], ![1, 1], ![0, 3]] : Fin 3 → Fin 2 → ℕ) j v
    decide
  exact absurd (h _ h1) (by decide)

end TopComb.MonomialIdeals
