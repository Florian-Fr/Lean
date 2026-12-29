# Fractional Sylvester–Gallai theorems

Boaz Barak, Zeev Dvir, Avi Wigderson, Amir Yehudayoff, *Fractional Sylvester–Gallai theorems*,
Proceedings of the National Academy of Sciences of the USA 110 (48), 19213–19219 (2013).

Formalized in this collection; the authors of the paper were not involved.

If the lines through each point of a finite set that contain at least three points of the set cover
a fixed fraction of the set, then the set has bounded dimension. The proof bounds the rank of
matrices with a given pattern of zeros. Variants concern flats, averages, and points of two or three
colors. Theorem 1.3, the average cases, the versions for flats, and the versions with two and three
colors, over fields of characteristic zero; the rank bound for design matrices with another
constant.

Formalization: TopComb; PaperLib.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.3 | `TopComb.finrank_vectorSpan_lt_of_le_card_partners` | proved | The dimension of a δ-SG configuration is less than 13/δ²; over every field of characteristic zero. |
| Theorem 1.3, linear bound | `TopComb.finrank_vectorSpan_add_one_le` | proved | The dimension is at most 13/δ − 1, by the theorem of Dvir, Saraf and Wigderson. |
| Theorem 1.5 | `TopComb.Configuration.IsDesign.div_le_rank'` | proved-weaker | A (q,k,t)-design matrix with n columns has rank at least n/(1 + (q−1)t/k). This gives the printed bound n − (qtn/(2k))² if qtn ≥ 4k, not in general for qtn < 4k. |
| Theorem 4.1 | `TopComb.exists_subset_finrank_vectorSpan_le_of_collinear_triples` | proved | If V has at least α\|V\|² collinear triples and any two points lie in at most c of them, some subset with at least α\|V\|/c points has dimension at most 13c/α. As α ≤ c/6 this is at most 13c²/(6α²). |
| Theorem 4.3 | `TopComb.Configuration.exists_subset_finrank_vectorSpan_lt` | proved | If at least β\|V\|² pairs of points of V are on lines with at least three points of V, then some subset with at least β\|V\| points has dimension less than 8/β. The paper has (β/6)\|V\| points and O(1/β²). |
| Theorem 4.6 | `TopComb.finrank_vectorSpan_add_one_le_of_flats` | proved | The dimension of a δ-SG*ₖ configuration is at most 27k/δ − 1. |
| Theorem 4.7 | `TopComb.finrank_vectorSpan_add_one_le_of_elementary_flats` | proved | The dimension of a δ-SGₖ configuration is at most 28ᵏ/δ − 1. |
| Theorem 4.10 | `TopComb.finrank_vectorSpan_union_add_one_le` | proved | The dimension of a δ-MR configuration is at most 39/δ² − 1. |
| Theorem 4.12 | `TopComb.finrank_vectorSpan_le_of_three_colors` | proved | The dimension of a 3MR configuration is at most 584. |
| Theorem 4.12, several colors | `TopComb.finrank_vectorSpan_add_one_le_of_coloring` | proved | With k colors the dimension is at most 65 · 3^(k−1) − 1, if the line through two points of the same color contains a third point of the set. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.finrank_vectorSpan_lt_of_le_card_partners` | [Lean file](../../lib/TopComb/Geometry/SylvesterGallai/Points.lean) | [Audit](../../lib/Audit/SylvesterGallai.lean) |
| `TopComb.finrank_vectorSpan_add_one_le` | [Lean file](../../lib/TopComb/Geometry/SylvesterGallai/Points.lean) | [Audit](../../lib/Audit/SylvesterGallai.lean) |
| `TopComb.Configuration.IsDesign.div_le_rank'` | [Lean file](../../lib/TopComb/Configuration/DesignMatrix.lean) | [Audit](../../lib/Audit/DesignMatrixConfigurations.lean) |
| `TopComb.exists_subset_finrank_vectorSpan_le_of_collinear_triples` | [Lean file](../../lib/TopComb/Geometry/SylvesterGallai/Points.lean) | [Audit](../../lib/Audit/SylvesterGallai.lean) |
| `TopComb.Configuration.exists_subset_finrank_vectorSpan_lt` | [Lean file](../../lib/TopComb/Configuration/SylvesterGallai.lean) | [Audit](../../lib/Audit/DesignMatrixConfigurations.lean) |
| `TopComb.finrank_vectorSpan_add_one_le_of_flats` | [Lean file](../../lib/TopComb/Geometry/SylvesterGallai/Flats.lean) | [Audit](../../lib/Audit/SylvesterGallai.lean) |
| `TopComb.finrank_vectorSpan_add_one_le_of_elementary_flats` | [Lean file](../../lib/TopComb/Geometry/SylvesterGallai/Flats.lean) | [Audit](../../lib/Audit/SylvesterGallai.lean) |
| `TopComb.finrank_vectorSpan_union_add_one_le` | [Lean file](../../lib/TopComb/Geometry/SylvesterGallai/Points.lean) | [Audit](../../lib/Audit/SylvesterGallai.lean) |
| `TopComb.finrank_vectorSpan_le_of_three_colors` | [Lean file](../../lib/TopComb/Geometry/SylvesterGallai/Points.lean) | [Audit](../../lib/Audit/SylvesterGallai.lean) |
| `TopComb.finrank_vectorSpan_add_one_le_of_coloring` | [Lean file](../../lib/TopComb/Geometry/SylvesterGallai/Points.lean) | [Audit](../../lib/Audit/SylvesterGallai.lean) |

## Differences from the paper

Lean uses the linear bound 13/δ for lines. The bounds in Theorems 4.6, 4.7 and 4.10 have the orders
k/δ, 28ᵏ/δ and 1/δ² in Lean, and (k/δ)², 2^(Cᵏ)/δ² and 1/δ⁴ in the paper.

The bound O(1/α²) of Theorem 4.1 needs a constant that depends on c. For all triples of m points on
a line, with c = m − 2, the number α grows like m/6, so that 1/α² tends to 0, while every subset
with at least αm/(2c) points has dimension 1 for large m. Lean has the bound 13c/α.

In Theorem 4.10 the point itself is not counted among the points on the lines through it, as in the
proof in the paper.

The results are stated over every field of characteristic zero.


## Not formalized

- The exact bound of Theorem 1.5 for matrices with qtn < 4k.
- Theorem 4.15 and the part of Corollary 4.16 on fields of large positive characteristic.
- The bound 10 for δ = 1 after Theorem 1.3; the linear bound gives 12.

## Sources consulted

- Manuscript of the authors with the title of the journal article (15 pages; read in full). The
  numbers are those of the manuscript.
- Proceedings of the National Academy of Sciences of the USA 110 (48) (2013), 19213–19219 (the
  printed version was not compared)
