module

public import TopBounds.Attr
public import TopComb.Connectivity.DeletedProduct
public import TopComb.Index.HomComplexConn

@[expose] public section

/-!
# Deleted products of a simplex

The `r`-fold deleted product `(Δ_N)^{×r}_Δ` (`TopComb.X r N N`): `r`-tuples of points of the
simplex `Δ_N` with pairwise disjoint supports, and its form `TopComb.DeletedProduct.DP V C` for
a finite vertex set `V` and a finite set `C` of factors.

* `deleted-product.sym.conn`: `(Δ_N)^{×r}_Δ` is `(N - r)`-connected for `r ≤ N + 1` (Bárány,
  Shlosman and Szűcs; Theorem 3.4 of arXiv:1605.07321). The proof is an induction on the number of
  vertices: the tuples in which only the factors of a set `T` may use a fixed vertex `v` are glued
  from two open sets, each retracting along straight lines onto a smaller such set or onto a deleted
  product with one vertex and one factor fewer. The bound is sharp for `2 ≤ r ≤ N + 1`:
  `(Δ_N)^{×r}_Δ` is the Hom complex `Hom(K_r, K_{N+1})`, whose ℤ/2-index for the exchange of two
  factors is `N - r + 1`, so it is not `(N - r + 1)`-connected. `𝔖_r` acts freely by permuting the
  factors (Section 3.2.1 of arXiv:1605.07321), and `(Δ_{d+1})^{×2}_Δ` is homeomorphic to `S^d`, the
  exchange of the factors going to the antipodal map (Matoušek, *Using the Borsuk–Ulam Theorem*,
  Exercise 5.4.3(c); Kozlov, *Combinatorial Algebraic Topology*, Proposition 19.8 with Definition
  19.9).
-/

namespace TopBounds.DeletedProduct

open TopComb

/-- **The deleted product `(Δ_N)^{×r}_Δ` is `(N - r)`-connected** for `r ≤ N + 1`. -/
@[topbounds "deleted-product.sym.conn"]
theorem connGE (r N : ℕ) (h : r ≤ N + 1) : ConnGE (X r N N) ((N : ℤ) - r) :=
  DeletedProduct.connGE_X r N h

/-- **`conn (Δ_N)^{×r}_Δ ≥ N - r`** for `r ≤ N + 1`. -/
@[topbounds "deleted-product.sym.conn"]
theorem le_conn (r N : ℕ) (h : r ≤ N + 1) : (((N : ℤ) - r : ℤ) : WithTop ℤ) ≤ conn (X r N N) :=
  le_conn_iff.mpr (connGE r N h)

/-- **The deleted product on a finite vertex set `V` with factors `C` is
`(|V| - |C| - 1)`-connected** when `|C| ≤ |V|`. -/
@[topbounds "deleted-product.sym.conn"]
theorem connGE_DP {V C : Type} [Fintype V] [Fintype C] (h : Fintype.card C ≤ Fintype.card V) :
    ConnGE (DeletedProduct.DP V C) ((Fintype.card V : ℤ) - Fintype.card C - 1) :=
  TopComb.DeletedProduct.connGE_DP h

/-- **`conn (Δ_N)^{×r}_Δ = N - r`** for `2 ≤ r ≤ N + 1`: Theorem 3.4 of arXiv:1605.07321 is sharp
there. -/
@[topbounds "deleted-product.sym.conn"]
theorem conn_eq {r N : ℕ} (hr : 2 ≤ r) (h : r ≤ N + 1) :
    conn (X r N N) = (((N : ℤ) - r : ℤ) : WithTop ℤ) :=
  TopComb.DeletedProduct.conn_X_eq hr h

/-- **`conn (Δ_N)^{×r}_Δ = N - r`** for `2 ≤ r ≤ N + 1`, in the form `DP (Fin (N + 1)) (Fin r)`. -/
@[topbounds "deleted-product.sym.conn"]
theorem conn_DP {r N : ℕ} (hr : 2 ≤ r) (h : r ≤ N + 1) :
    conn (DeletedProduct.DP (Fin (N + 1)) (Fin r)) = (((N : ℤ) - r : ℤ) : WithTop ℤ) :=
  TopComb.DeletedProduct.conn_eq hr h

/-- **`𝔖_C` acts freely on the deleted product** by permuting the factors (Section 3.2.1 of
arXiv:1605.07321). -/
@[topbounds "deleted-product.sym.conn"]
theorem isFreeAction {V C : Type} [Fintype V] :
    IsFreeAction (Equiv.Perm C) (DeletedProduct.DP V C) :=
  TopComb.DeletedProduct.isFreeAction

/-- **`(Δ_{d+1})^{×2}_Δ ≅ S^d`**, the exchange of the two factors going to the antipodal map
(Matoušek, *Using the Borsuk–Ulam Theorem*, Exercise 5.4.3(c); Kozlov, *Combinatorial Algebraic
Topology*, Proposition 19.8). -/
@[topbounds "deleted-product.sym.conn"]
theorem exists_homeomorph_sphere (d : ℕ) :
    ∃ e : DeletedProduct.DP (Fin (d + 2)) (Fin 2) ≃ₜ Examples.Sphere d,
      ∀ x, e (Equiv.swap (0 : Fin 2) 1 • x) = -e x :=
  ⟨TopComb.DeletedProduct.sphereHomeomorph d, TopComb.DeletedProduct.sphereHomeomorph_swap⟩

end TopBounds.DeletedProduct
