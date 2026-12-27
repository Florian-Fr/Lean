module

public import TopComb.ConfigurationCategory.CellularCategory
public import TopComb.ConfigurationCategory.EuclideanConfigurations

/-!
# The Lusternik–Schnirelmann category of configuration spaces: overview

The theorems on the Lusternik–Schnirelmann category from Sections 5 and 8.2 of P. V. M. Blagojević,
W. Lück and G. M. Ziegler, *Equivariant topology of configuration spaces*.

The category `cat(X)` is `TauCeti.normalizedLSCategory X`: a contractible space has the category
`0`. The number `TauCeti.lsCategoryCount X univ = cat(X) + 1` counts the open sets of a cover with
nullhomotopic inclusions. The theorems are stated in both forms.

## Orbit spaces of finite groups

* `finrank_le_normalizedLSCategory`, `finrank_lt_lsCategoryCount`
  (`TopComb.ConfigurationCategory.MissingMaps`): **if there is no `G`-map from a normal `G`-space
  `X` to `W ∖ 0`, then `cat(Y/G) ≥ dim W`** for every free Hausdorff `G`-space `Y` with a `G`-map `X
  → Y`. `finrank_lt_genus` is the same bound for the genus of `X`.
* `normalizedLSCategory_orbitSpace_eq`, `finrank_le_normalizedLSCategory_of_gCWComplex`
  (`TopComb.ConfigurationCategory.CellularCategory`): the two parts of the theorem in Section 5 for
  `G`-CW complexes and spheres `S(W)`. The upper bound is
  `lsCategoryCount_le_of_skeletonLT_eq_univ`: the category of a connected CW complex is at most its
  dimension.
* `normalizedLSCategory_orbitSpace_realization_eq`
  (`TopComb.ConfigurationCategory.SimplicialCategory`): the equality for finite simplicial
  complexes.
* `genus_eq_sectionalCategoryCount`, `genus_le_lsCategoryCount`
  (`TopComb.ConfigurationCategory.OrbitCovering`): the genus of a free `G`-space is the sectional
  category of its orbit projection, and is at most the category of the orbit space.

## Configuration spaces

In `TopComb.ConfigurationCategory.EuclideanConfigurations`, for a prime power `n` and `d ≥ 2`:

* `normalizedLSCategory_unorderedConfiguration`: **`cat(F(ℝ^d, n)/𝔖_n) = (d - 1)(n - 1)`**;
* `le_normalizedLSCategory_unorderedConfiguration`: **`cat(F(M, n)/𝔖_n) ≥ (d - 1)(n - 1)`** for a
  Hausdorff space `M` with an injective continuous map `ℝ^d → M`;
* `sectionalCategory_orbitProj_orderedConfiguration`, `genus_orderedConfiguration`: the sectional
  category and the genus of the covering `F(ℝ^d, n) → F(ℝ^d, n)/𝔖_n`.

The bound `cat(F(ℝ^d, n)/𝔖_n) ≤ (d - 1)(n - 1)` holds for all `n, d ≥ 2`
(`normalizedLSCategory_unorderedConfiguration_le`).

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852.
-/
