module

public import TopBounds.Attr
public import TopComb.Index.Spaces
public import TopComb.Connectivity.Configuration

@[expose] public section

/-!
# Configuration spaces

The ordered configuration space `Conf₂(ℝ^d)` of two distinct points of `ℝ^d`
(`TopComb.Z2.ConfTwo d`), with the free involution `(x, y) ↦ (y, x)`.

* `conf2.z2.ind`: `ind Conf₂(ℝ^{k+1}) = coind Conf₂(ℝ^{k+1}) = ht Conf₂(ℝ^{k+1}) = k`. The map
  `(x, y) ↦ (y - x)/‖y - x‖` is an odd map to `S^k` (an equivariant deformation retraction), and
  `u ↦ (-u, u)` is an odd map from `S^k`.
* `conf.sym.conn`: `conn Conf_n(ℝ^d) = d - 2` for `n ≥ 2` and `d ≥ 1`, for the ordered
  configuration space `TopComb.Configuration.Conf n d` of `n` pairwise distinct points.
-/

namespace TopBounds.Conf

open TopComb

/-- **`Conf₂(ℝ^{k+1})` has index `k`**: `(x, y) ↦ y - x` is an odd map to `ℝ^{k+1} ∖ 0`, and
`u ↦ (-u, u)` is an odd map from `S^k`. -/
@[topbounds "conf2.z2.ind"]
theorem ind_eq (k : ℕ) : Z2.ind (Z2.ConfTwo (k + 1)) = k :=
  Z2.ind_eq_of_indexLE_of_coindexGE (Z2.indexLE_confTwo k) (Z2.coindexGE_confTwo k)

/-- **`Conf₂(ℝ^{k+1})` has coindex `k`.** -/
@[topbounds "conf2.z2.ind"]
theorem coind_eq (k : ℕ) : Z2.coind (Z2.ConfTwo (k + 1)) = k :=
  Z2.coind_eq_of_indexLE_of_coindexGE (Z2.indexLE_confTwo k) (Z2.coindexGE_confTwo k)

/-- **`Conf₂(ℝ^{k+1})` has Stiefel–Whitney height `k`.** -/
@[topbounds "conf2.z2.ind"]
theorem ht_eq (k : ℕ) : Z2.ht (Z2.ConfTwo (k + 1)) = k :=
  Z2.ht_eq_of_indexLE_of_coindexGE (Z2.indexLE_confTwo k) (Z2.coindexGE_confTwo k)

/-- **`Conf_n(ℝ^d)` is `(d - 2)`-connected**, for all `n` and `d`. It is the complement in
`(ℝ^d)^n` of the `n(n - 1)/2` linear subspaces `{x_i = x_j}` of codimension `d`, and a map from a
sphere of dimension at most `d - 2` into the complement extends to a disk that avoids them by
general position. -/
@[topbounds "conf.sym.conn"]
theorem connGE (n d : ℕ) : ConnGE (Configuration.Conf n d) ((d : ℤ) - 2) :=
  Configuration.connGE_conf n d

/-- **`Conf_n(ℝ^d)` is not `(d - 1)`-connected** for `n ≥ 2` and `d ≥ 1`: swapping the first two
points is a free involution and `(x_i) ↦ (x_1 - x_0)/‖x_1 - x_0‖` is an odd map to `S^{d-1}`. -/
@[topbounds "conf.sym.conn"]
theorem not_connGE (n e : ℕ) : ¬ ConnGE (Configuration.Conf (n + 2) (e + 1)) (e : ℤ) :=
  Configuration.not_connGE_conf n e

/-- **`conn Conf_n(ℝ^d) = d - 2`** for `n ≥ 2` and `d ≥ 1`. -/
@[topbounds "conf.sym.conn"]
theorem conn_eq {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    conn (Configuration.Conf n d) = ((d : ℤ) - 2 : ℤ) :=
  Configuration.conn_conf hn hd

end TopBounds.Conf
