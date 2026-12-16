module

public import TopBounds.Attr
public import TopBounds.Sphere
public import TopComb.Nerve.Circular.HomotopyType
public import TopComb.Nerve.Circular.Clique

@[expose] public section

/-!
# Nerve and clique complexes of evenly spaced circular arcs

The complexes of M. Adamaszek, H. Adams, F. Frick, C. Peterson, C. Previte-Johnson, *Nerve
complexes of circular arcs*, arXiv:1410.4336, on the vertex set `ℤ/n`:

* `nerve-circular.conn`: the nerve complex `N(n, k)` (`TopComb.Nerve.Circular.nerveComplex n k`),
  whose maximal simplices are the arcs `{i, i + 1, …, i + k}`, is homotopy equivalent to `S^{2l+1}`
  for `l/(l+1) < k/n < (l+1)/(l+2)` (Theorem 3.6 of arXiv:1410.4336), so `conn N(n, k) = 2l`;
* `clique-circular.conn`: the clique complex `N̄(n, k)` of the `k`-th distance power of the
  `n`-cycle (`TopComb.Nerve.Circular.cliqueComplex n k`), the Vietoris–Rips complex of `n` evenly
  spaced points of the circle, is homotopy equivalent to `S^{2l+1}` for `2k < n` and
  `l/(2l+1) < k/n < (l+1)/(2l+3)` (Theorem 8.2 of arXiv:1410.4336), so `conn N̄(n, k) = 2l`.

The inequalities are cleared of denominators.
-/

namespace TopBounds.Nerve

open TopComb TopComb.Nerve.Circular
open scoped ContinuousMap

/-- **The nerve complex `N(n, k)` is a `(2l+1)`-sphere up to homotopy** for
`l/(l+1) < k/n < (l+1)/(l+2)`. Theorem 3.6 of arXiv:1410.4336. -/
@[topbounds "nerve-circular.conn"]
theorem homotopyEquiv_nerveComplex {n k : ℕ} [NeZero n] (l : ℕ) (h₁ : l * n < k * (l + 1))
    (h₂ : k * (l + 2) < (l + 1) * n) :
    Nonempty ((nerveComplex n k).Realization ≃ₕ Examples.Sphere (2 * l + 1)) :=
  nonempty_homotopyEquiv_nerveComplex_odd l h₁ h₂

/-- **The connectivity of the nerve complex `N(n, k)` is `2l`** for
`l/(l+1) < k/n < (l+1)/(l+2)`. Theorem 3.6 of arXiv:1410.4336. -/
@[topbounds "nerve-circular.conn"]
theorem conn_nerveComplex {n k : ℕ} [NeZero n] (l : ℕ) (h₁ : l * n < k * (l + 1))
    (h₂ : k * (l + 2) < (l + 1) * n) :
    conn (nerveComplex n k).Realization = ((2 * l : ℕ) : ℤ) := by
  obtain ⟨e⟩ := homotopyEquiv_nerveComplex l h₁ h₂
  rw [conn_congr e, Sphere.conn_eq]
  congr 1
  push_cast
  ring

/-- **The clique complex `N̄(n, k)` is a `(2l+1)`-sphere up to homotopy** for `2k < n` and
`l/(2l+1) < k/n < (l+1)/(2l+3)`. Theorem 8.2 of arXiv:1410.4336 (M. Adamaszek, *Clique complexes
and graph powers*, Israel J. Math. 196 (2013), Corollary 6.7). -/
@[topbounds "clique-circular.conn"]
theorem homotopyEquiv_cliqueComplex {n k : ℕ} [NeZero n] (h : 2 * k < n) (l : ℕ)
    (h₁ : l * n < k * (2 * l + 1)) (h₂ : k * (2 * l + 3) < (l + 1) * n) :
    Nonempty ((cliqueComplex n k).Realization ≃ₕ Examples.Sphere (2 * l + 1)) :=
  nonempty_homotopyEquiv_cliqueComplex_odd h l h₁ h₂

/-- **The connectivity of the clique complex `N̄(n, k)` is `2l`** for `2k < n` and
`l/(2l+1) < k/n < (l+1)/(2l+3)`. Theorem 8.2 of arXiv:1410.4336. -/
@[topbounds "clique-circular.conn"]
theorem conn_cliqueComplex {n k : ℕ} [NeZero n] (h : 2 * k < n) (l : ℕ)
    (h₁ : l * n < k * (2 * l + 1)) (h₂ : k * (2 * l + 3) < (l + 1) * n) :
    conn (cliqueComplex n k).Realization = ((2 * l : ℕ) : ℤ) := by
  obtain ⟨e⟩ := homotopyEquiv_cliqueComplex h l h₁ h₂
  rw [conn_congr e, Sphere.conn_eq]
  congr 1
  push_cast
  ring

end TopBounds.Nerve
