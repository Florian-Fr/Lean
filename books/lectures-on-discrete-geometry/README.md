# Lectures on discrete geometry

> J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
> ISBN 978-0-387-95374-8.

The statements of the book are given here in its form and named by its numbering: `theorem_1_3_1` is Theorem
1.3.1. A statement without a number has the number of its section or page and a short name, for instance
`page_4_perturbation`. The page numbers are the printed ones. Most proofs are in the shared library.

Every result is proved without `sorry` and depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`. No statement with a number of the book has a literature hypothesis that is not part of the printed
statement. Three general statements, `page_209_second_proof`, `page_259_scheme` and `page_262_leray`, take
theorems as hypotheses, as described below. Names without a namespace are in `LecturesOnDiscreteGeometry`.
[`formalization.yaml`](formalization.yaml) records the same information in machine-readable form.

## Results

There is one table for each chapter. A result is listed only if it is proved in Lean. For some definitions there
is a statement that the notion of the library is the printed one. The parts of a chapter that are not covered
are described after its table; exercises are not covered in general, and those that are proved in this package
are listed in the tables.

### Chapter 1: Convexity

Affine and convex hulls, separation, the Farkas lemma, the theorems of Carathéodory, Radon and Helly, and the
ham sandwich theorem.

| Item | Lean | Statement |
| --- | --- | --- |
| Section 1.1, the affine hull, p. 2 | `section_1_1_affine_hull` | The affine hull of a set `X ⊆ ℝ^d` is the intersection of all affine subspaces that contain `X`, and it consists of the affine combinations `∑ t_i a_i`, `∑ t_i = 1`, of points `a_1, …, a_n ∈ X`. |
| Section 1.1, affine dependence, p. 2 | `section_1_1_affine_dependence` | Points `a_0, …, a_n` of `ℝ^d` are affinely dependent if there are real numbers `α_i`, not all of them zero, with `∑ α_i = 0` and `∑ α_i a_i = 0`. This holds if and only if the vectors `a_1 - a_0, …, a_n - a_0` are linearly dependent. |
| Section 1.1, the number of affinely independent points, p. 2 | `page_2_affine_independent_card` | Affinely independent points of `ℝ^d` are at most `d + 1`, and there are `d + 1` such points. |
| Section 1.1, lifting, p. 2 | `section_1_1_lifting` | Points `a_i` of `ℝ^d` are affinely independent if and only if the vectors `(a_i, 1)` of `ℝ^{d+1}` are linearly independent. |
| Section 1.1, linear and affine subspaces, p. 2 | `hyperplaneSlice`, `section_1_1_subspaces` | The part in the hyperplane `x_{d+1} = 1` gives a bijection of the linear subspaces of `ℝ^{d+1}` of dimension `k + 1` that are not contained in `x_{d+1} = 0` with the `k`-flats of `ℝ^d`. |
| Section 1.1, general position, p. 3 | `page_3_general_position` | A family of points of `ℝ^d` is in general position if and only if no `k ≤ d + 1` of the points, `k ≥ 1`, lie in a flat of dimension less than `k - 1`. |
| Section 1.1, determinant criterion, p. 3 | `section_1_1_determinant` | Points `a_1, …, a_{d+1}` of `ℝ^d` are affinely independent if and only if the matrix with the columns `a_i - a_{d+1}` has a nonzero determinant. |
| Section 1.1, flats, p. 3 | `page_3_equations`, `page_3_affine_image`, `page_3_parameters` | The flats of dimension `d - m` are the intersections of `m` hyperplanes with linearly independent normal vectors; the image of `y ↦ B y + c` is a flat of dimension `rank B`; every `k`-flat is such an image of `ℝ^k`. |
| Section 1.1, zero sets of polynomials, p. 4 | `page_4_zero_set` | The zero set of a nonzero real polynomial in `m` variables has Lebesgue measure zero. |
| Section 1.1, conditions by polynomials, p. 4 | `page_4_generic` | For countably many nonzero polynomials in `m` real variables almost all points of `ℝ^m` are zeros of none of them, and these points are dense. |
| Section 1.1, general position by perturbation, p. 4 | `page_4_almost_all`, `page_4_perturbation`, `page_4_determinants` | Almost all sequences of `n` points in `ℝ^d` are in general position, with distinct coordinates in every direction of the axes; every sequence can be moved into such a position by less than any `ε > 0`; general position is a condition on determinants. |
| 1.2.1 Definition, p. 5 | `definition_1_2_1` | A set `C ⊆ ℝ^d` is convex if and only if for all `x, y ∈ C` and `t ∈ [0, 1]` the point `t x + (1 - t) y` is in `C`. |
| Section 1.2, convex hulls, p. 5 | `page_5_convex_hull` | The convex hull of `X` is the intersection of all convex sets that contain `X`. |
| 1.2.2 Claim, p. 6 | `claim_1_2_2` | A point `x` belongs to the convex hull of `X` if and only if it is a convex combination of points of `X`: there are `x_1, …, x_n ∈ X` and `t_1, …, t_n ≥ 0` with `∑ t_i = 1` and `x = ∑ t_i x_i`. |
| 1.2.3 Theorem, Carathéodory's theorem, p. 6 | `theorem_1_2_3` | Each point of the convex hull of `X ⊆ ℝ^d` is a convex combination of at most `d + 1` points of `X`. |
| 1.2.4 Theorem, strict separation, p. 6 | `theorem_1_2_4_strict` | Let `C` and `D` be nonempty disjoint closed convex sets in `ℝ^d`, one of them bounded. Then there is a hyperplane `⟪a, x⟫ = b` with a unit vector `a` such that `C` lies in one of its open half-spaces and `D` in the other. |
| Section 1.2, intersections of half-spaces, p. 6 | `page_6_halfspaces`, `page_6_halfspaces_compact` | For `d ≥ 1` the closure of the convex hull of `X ⊆ ℝ^d` is the intersection of the closed half-spaces that contain `X`. A closed convex set, and the convex hull of a compact set, is the intersection of the closed half-spaces that contain it. |
| 1.2.4 Theorem, first part, p. 6 | `theorem_1_2_4_weak`, `theorem_1_2_4_weak'` | Two disjoint nonempty convex sets in `ℝ^d` lie in opposite closed halfspaces of a hyperplane; for `d ≥ 1` this holds for all disjoint convex sets different from `ℝ^d`, one of which may be empty. |
| 1.2.5 Lemma, the Farkas lemma in the form of Gordan, p. 7 | `lemma_1_2_5` | For every real `d × n` matrix `A` exactly one of the following holds: the system `A x = 0` has a solution `x ≥ 0` with `x ≠ 0`, or there is a vector `y ∈ ℝ^d` such that all entries of `yᵀ A` are negative. |
| Section 1.2, Steinitz' theorem, p. 8 | `page_8_steinitz` | If `x` is in the interior of the convex hull of `X ⊆ ℝ^d`, `d ≥ 1`, then it is in the interior of the convex hull of at most `2d` points of `X`. |
| Section 1.2, `k`-interior points, pp. 8–9 | `page_9_k_interior_points` | A `k`-interior point of `C` lies in the relative interior of the convex hull of `k + 1` affinely independent points of `C`. The `0`-interior points of `conv X`, for `X ⊆ ℝ^d`, are its points, and its `d`-interior points are the points of its interior. |
| Section 1.2, the theorem of Bonnice and Klee, pp. 8–9 | `page_8_bonnice_klee` | Every `k`-interior point of the convex hull of `X ⊆ ℝ^d` is a `k`-interior point of the convex hull of some `Y ⊆ X` with at most `max(2k, d + 1)` points. |
| 1.3.1 Theorem, Radon's lemma, p. 9 | `theorem_1_3_1` | Every set `A` of `d + 2` points in `ℝ^d` is the union of two disjoint subsets whose convex hulls have a common point. |
| 1.3.2 Theorem, Helly's theorem, p. 10 | `theorem_1_3_2` | Let `C_1, …, C_n` be convex sets in `ℝ^d`, `n ≥ d + 1`, such that every `d + 1` of them have a common point. Then all of them have a common point. |
| Section 1.3, Helly's theorem in contrapositive form, p. 10 | `page_10_helly_witness` | If convex sets `C_1, …, C_n` in `ℝ^d` have empty intersection, then some at most `d + 1` of them have empty intersection. |
| 1.3.3 Theorem, Helly's theorem for infinite families, p. 11 | `theorem_1_3_3` | Let `𝒞` be an infinite family of compact convex sets in `ℝ^d` such that any `d + 1` of them have a common point. Then all sets of `𝒞` have a common point. |
| Section 1.3, infinite families, p. 11 | `page_11_open_intervals`, `page_11_rays` | Any finitely many of the intervals `(0, 1/n)` have a common point, but all together have none; the same for the closed intervals `[n, ∞)`. |
| Section 1.3, the Helly number of the convex sets, p. 12 | `page_12_helly_number_convex` | The convex sets in `ℝ^d` have Helly number `d + 1`: a finite family of convex sets has a common point if any `d + 1` or fewer of them have one. In the library this is the bound `d + 1` for the Helly number of the convexity space of `ℝ^d`. |
| Section 1.3, Helly numbers, p. 12 | `page_12_helly_number`, `page_12_common_point` | The Helly number of a family of sets with respect to a property of finite families, in two equivalent forms; to have a common point is a hereditary property, and the convex sets in `ℝ^d` have Helly number at most `d + 1` with respect to it. |
| 1.4.1 Definition, p. 14 | `definition_1_4_1` | A centerpoint `x` of `X`: every closed halfspace that contains `x` contains at least `∣X∣/(d+1)` points of `X`; equivalently, `x` is in every open halfspace with more than `d∣X∣/(d+1)` points of `X`. |
| Section 1.4, the part 1/(d+1), p. 14 | `page_14_sharp` | For `d ≥ 1` and `α > 1/(d+1)`, a set of `d + 1` affinely independent points in `ℝ^d` has no `α`-centerpoint. |
| 1.4.2 Centerpoint theorem, p. 14 | `theorem_1_4_2` | Every finite set in `ℝ^d` has a centerpoint. |
| 1.4.3 Theorem, the ham sandwich theorem, p. 15 | `theorem_1_4_3` | For `d ≥ 1` any `d` finite sets `A_1, …, A_d` in `ℝ^d` are simultaneously bisected by a hyperplane: each of its two open half-spaces contains at most `⌊∣A_i∣/2⌋` points of `A_i`. |
| Section 1.4, the ham sandwich theorem for measures, p. 15 | `page_15_measures` | For any `d ≥ 1` Borel probability measures on `ℝ^d` there is a hyperplane such that both closed half-spaces bounded by it have measure at least `1/2` for each of the measures. |
| Section 1.4, centerpoints of measures, p. 15 | `page_15_centerpoint_measures` | For every Borel probability measure on `ℝ^d` there is a point such that every closed halfspace that contains it has measure at least `1/(d + 1)`. |
| Section 1.4, sets of odd size, p. 15 | `page_15_odd_sizes` | If `d` disjoint sets in `ℝ^d` have odd sizes and their union is in general position, then every hyperplane that bisects all of them contains exactly one point of each set and is the affine hull of these points; there are only finitely many such hyperplanes. |
| 1.4.4 Center transversal theorem, p. 15 | `theorem_1_4_4` | For `k` finite sets `A_i` in `ℝ^d`, `1 ≤ k ≤ d`, there is a `(k-1)`-flat such that for every hyperplane that contains it both closed halfspaces contain at least `∣A_i∣/(d-k+2)` points of `A_i`, for all `i`. |

**Not formalized:** the remarks on algorithms (p. 16); the exercises that are not in the table.

### Chapter 2: Lattices and Minkowski's theorem

Minkowski's theorem for `ℤ^d` and for general lattices, approximation by fractions, the lattice constant and
lattice packings, the Minkowski–Hlawka theorem, successive minima, the flatness theorem, and sums of two squares.

| Item | Lean | Statement |
| --- | --- | --- |
| 2.1.1 Theorem, Minkowski's theorem, p. 17 | `theorem_2_1_1` | A convex set `C ⊆ ℝ^d` that is symmetric about the origin and has volume greater than `2^d` contains a point with integer coordinates different from `0`. |
| Section 2.1, the claim in the proof of Theorem 2.1.1, p. 17 | `page_17_claim` | If a measurable set `S ⊆ ℝ^d`, for instance a convex set, has volume greater than `1`, then `S` meets its translate `S + z` for some nonzero integer vector `z`. |
| 2.1.2 Example, the regular forest, p. 18 | `example_2_1_2` | Every ray from the origin meets one of the discs of radius `0.08` about the integer points different from the origin in the disc of radius `13`, within distance `13` from the origin. |
| 2.1.3 Proposition, p. 19 | `proposition_2_1_3` | For a real number `α ∈ (0, 1)` and a natural number `N ≥ 1` there are natural numbers `m` and `n` with `1 ≤ n ≤ N` and `∣α - m / n∣ < 1 / (n N)`. |
| Section 2.1, infinitely many approximations, p. 19 | `page_19_infinitely_many` | For an irrational number `α` there are infinitely many fractions `m / n` with `∣α - m / n∣ < 1 / n²`. |
| Section 2.2, lattices and determinants, p. 21 | `page_21_determinant` | Let `z_1, …, z_d` be a basis of `ℝ^d`. The integer combinations of the `z_i` form a lattice `Λ`; its determinant is `∣det Z∣`, where `Z` is the matrix with the columns `z_i`, and this is the volume of the parallelepiped `{∑ α_i z_i : α_i ∈ [0, 1]}`. |
| Section 2.2, change of basis, p. 21 | `page_21_change_of_basis` | The columns of the invertible matrices `Z` and `Z'` are bases of the same lattice if and only if `Z' = Z U` for an integer matrix `U` of determinant `1` or `-1`; then `∣det Z'∣ = ∣det Z∣`. |
| 2.2.1 Theorem, Minkowski's theorem for general lattices, p. 22 | `theorem_2_2_1` | Let `Λ` be a lattice in `ℝ^d` and let `C ⊆ ℝ^d` be a convex set that is symmetric about the origin and has volume greater than `2^d det Λ`. Then `C` contains a point of `Λ` different from `0`. |
| Section 2.2, a group that is not discrete, p. 22 | `page_22_dense` | The integer combinations of `1` and `√2` are dense in the real line. |
| 2.2.2 Theorem, the lattice basis theorem, p. 22 | `theorem_2_2_2` | Let `Λ` be a discrete subgroup of `ℝ^d` that spans `ℝ^d`. Then there is a basis `z_1, …, z_d` of `ℝ^d` such that `Λ` consists of the integer combinations of the `z_i`. |
| Section 2.2, Mahler's compactness theorem, p. 23 | `page_23_mahler` | Let `Λ_1, Λ_2, …` be lattices in `ℝ^d` with determinants at most `M` such that every nonzero vector of each of them has length at least `r > 0`. Then a subsequence converges to a lattice `Λ'`: it has bases that converge to a basis of `Λ'`. The determinants converge to `det Λ'`. |
| Section 2.2, the lattice constant, p. 23 | `page_23_lattice_constant`, `page_23_not_attained` | Let `C ⊆ ℝ^d` be a bounded set with the origin in its interior. Among the lattices that have no point except the origin in the interior of `C` there is one of least determinant, and this determinant is the lattice constant `Δ(C) > 0`. With `C` in place of its interior, for compact `C` and `d ≥ 1`, there is no such lattice of least determinant. |
| Section 2.2, the best constant, p. 23 | `page_23_best_constant` | For a bounded star body `C ⊆ ℝ^d` with the origin in its interior, `vol(C)/Δ(C)` is the smallest number `D` such that every lattice `Λ` with `D det Λ < vol(C)` has a point different from the origin in `C`. |
| Section 2.2, lattice packings, p. 23 | `page_23_packing`, `page_23_packing_density`, `page_23_packing_density_cubes` | Let `C ⊆ ℝ^d` be a bounded convex set. If the translates `v + C`, `v ∈ Λ`, have pairwise disjoint interiors, they cover the part `vol(C)/det Λ` of the space, as a limit for large balls. If `C` is symmetric about the origin and has interior points, the largest density of such a packing is `2^(-d) vol(C)/Δ(C)`, for balls and for cubes. |
| Section 2.2, the Minkowski–Hlawka theorem, p. 23 | `page_23_minkowski_hlawka`, `page_23_minkowski_hlawka_symmetric`, `page_23_compact_sets` | Let `C ⊆ ℝ^d`, `d ≥ 1`, be compact and star-shaped. For every `c > vol(C)` there is a lattice of determinant `c` without a point of `C` except the origin, and `vol(C)/Δ(C) ≥ 1` if the origin is an interior point. If `C` is symmetric and `d ≥ 2`, the same holds for `2ζ(d) c > vol(C)`, and `vol(C)/Δ(C) ≥ 2ζ(d)`. For `d ≥ 2` and any compact `C` there is such a lattice of determinant at most `c`, for every `c > vol(C)`. |
| Section 2.2, successive minima, p. 24 | `page_24_successive_minima` | Let `C` be a convex body in `ℝ^d` with the origin in its interior. The `i`-th successive minimum of `C` with respect to the lattice `Λ` is the smallest `λ ≥ 0` for which `λ C` contains `i` linearly independent points of `Λ`. (The library counts `i` from zero.) |
| Section 2.2, Minkowski's second theorem, p. 24 | `page_24_second_theorem` | For a lattice `Λ` in `ℝ^d` and a convex body `C` with the origin in its interior that is symmetric about the origin, the successive minima `λ_1, …, λ_d` satisfy `(2^d / d!) det Λ ≤ λ_1 ⋯ λ_d vol(C) ≤ 2^d det Λ`. |
| Section 2.2, the lattice width, p. 24 | `page_24_lattice_width` | For a compact set `K ⊆ ℝ^d`, `d ≥ 1`, with interior points the lattice width is the least of the numbers `max_{x ∈ K} ⟨x, y⟩ - min_{x ∈ K} ⟨x, y⟩` for nonzero vectors `y ∈ ℤ^d`. |
| Section 2.2, the flatness theorem, p. 24 | `page_24_flatness` | A compact convex set `K ⊆ ℝ^d`, `d ≥ 1`, without integer points has lattice width at most `d(d+1)(d!)²/2^d`: for some nonzero `y ∈ ℤ^d` the values `⟨x, y⟩`, `x ∈ K`, differ by at most this number. |
| 2.3.1 Theorem, the two-square theorem, p. 27 | `theorem_2_3_1` | Every prime `p ≡ 1 (mod 4)` is a sum of two squares. |
| 2.3.2 Lemma, p. 27 | `lemma_2_3_2` | For a prime `p ≡ 1 (mod 4)` the number `-1` is a quadratic residue modulo `p`. |

**Not formalized:** the bound `O(d^(3/2))` of Banaszczyk, Litvak, Pajor and Szarek in the flatness theorem
(p. 24), the bound for the first successive minimum (p. 24) and the remarks on algorithms; the exercises
that are not in the table.

### Chapter 3: Convex independent subsets

Ramsey's theorem, the Erdős–Szekeres theorem with cups and caps, the upper bound for `n(k)`, convex sets in convex position, dense sets, holes and Horton sets, convex independent sets and holes in higher dimensions, holes modulo `q`, and holes in almost convex sets.

| Item | Lean | Statement |
| --- | --- | --- |
| Chapter 3, introduction, Ramsey's theorem, p. 29 | `page_29_ramsey` | For all natural numbers `p`, `r` and `n` there is a number `N` such that for every set `X` with at least `N` elements and every coloring of the `p`-element subsets of `X` with `r` colors there is an `n`-element subset `Y` of `X` all of whose `p`-element subsets have the same color. |
| 3.1.1 Definition, p. 30 | `definition_3_1_1` | A set `X ⊆ ℝ^d` is convex independent if and only if `x` is not in the convex hull of `X \ {x}` for every `x ∈ X`. |
| 3.1.3 Theorem, the Erdős–Szekeres theorem, p. 30 | `theorem_3_1_3` | For every natural number `k` there is a number `n(k)` such that every set of at least `n(k)` points in general position in the plane contains a convex independent set of `k` points. |
| Section 3.1, four points are enough, p. 30 | `page_30_four_points` | A set `X` of at least four points in the plane is convex independent if every four of its points are. |
| Section 3.1, cups, p. 30 | `page_30_cup` | A finite set of points in general position in the plane is a cup if and only if its points lie on the graph of a convex function. |
| 3.1.2 Proposition, p. 30 | `proposition_3_1_2` | Among any five points in general position in the plane there are four that are convex independent. |
| Section 3.1, the first proof of 3.1.3, p. 30 | `page_30_ramsey_proof` | Let `N` be a number as in Ramsey's theorem for sets of four points and two colors, for homogeneous sets of `max(k, 5)` elements. Then every set of `N` points in general position in the plane contains a convex independent set of `k` points. |
| Section 3.1, an explicit bound, p. 31 | `page_31_bound` | For `k ≥ 2` one can take `n(k) = C(2k - 4, k - 2) + 1` in the Erdős–Szekeres theorem. |
| Section 3.1, caps, p. 31 | `page_31_cap` | A finite set of points in general position in the plane is a cap if and only if its points lie on the graph of a concave function. |
| Section 3.1, the bound (3.1), p. 31 | `formula_3_1` | Let `k, l ≥ 2`. Every set of at least `C(k + l - 4, k - 2) + 1` points in general position in the plane contains a cup of `k` points or a cap of `l` points. |
| Section 3.1, sets without large cups and caps, p. 31 | `page_31_no_cup_no_cap` | For `k, l ≥ 2` there is a set of `C(k + l - 4, k - 2)` points in general position in the plane that contains no cup of `k` points and no cap of `l` points. |
| Section 3.1, the number `f(k, l)`, p. 31 | `page_31_cup_cap_number` | For `k, l ≥ 2` the number `C(k + l - 4, k - 2) + 1` is the smallest `N` such that every set of `N` points in general position in the plane contains a cup of `k` points or a cap of `l` points. |
| Section 3.1, convex independent subsets of logarithmic size, p. 31 | `page_31_logarithmic` | For every `n ≥ 1` there are `n` points in general position in the plane such that every convex independent subset has at most `log₂ n + 2` points. |
| Section 3.1, the lower bound, p. 32 | `page_32_lower_bound` | For `k ≥ 2` there are `2^(k - 2)` points in general position in the plane such that no `k` of them are convex independent. Hence `n(k) ≥ 2^(k - 2) + 1`. |
| Section 3.1, the upper bound for `n(k)`, p. 32 | `page_32_upper_bound` | For `k ≥ 3` every set of at least `C(2k - 5, k - 2) + 2` points in general position in the plane contains a convex independent set of `k` points. |
| Section 3.1, the proof of 3.1.3 by Ramsey's theorem for triples (Tarsi), p. 32 | `page_32_homogeneous`, `page_32_ramsey_triples` | Let points in the plane be numbered in an arbitrary way. If all triples `x_i, x_j, x_k` with `i < j < k` make a left turn, or all make a right turn, then at least three points are convex independent. Let `N` be a number as in Ramsey's theorem for triples and two colors, for homogeneous sets of `max(k, 3)` elements. Then every set of `N` points in general position in the plane contains a convex independent set of `k` points. |
| Section 3.1, the ratio of the distances, p. 33 | `page_33_distances` | If the distances of any two points of a finite set in the plane are between `δ > 0` and `D`, then the set has at most `(1 + 2D/δ)²` points. For `n ≥ 2` points the ratio of the largest and the smallest distance is at least `√n / 3`. |
| Section 3.1, the upper bound for `n_d(k)`, a theorem of Károlyi, p. 33 | `page_33_upper_bound` | Let `d ≥ 2` and `k ≥ d + 1`. Every set of at least `C(2k - 2d - 1, k - d) + d` points in general position in `ℝ^d` contains a convex independent set of `k` points. |
| Section 3.1, the doubling construction of Károlyi and Valtr, p. 33 | `page_33_doubling` | For `d ≥ 1` and every `m` there are `2^m` points in general position in `ℝ^d` such that every convex independent subset has at most `2 (m + 1)^(d - 1)` points. |
| Section 3.1, the lower bound for `n_d(k)`, a theorem of Károlyi and Valtr, p. 33 | `page_33_lower_bound` | For `d ≥ 2` there is `c > 0` such that `n_d(k) ≥ exp(c k^(1/(d-1)))` for all `k ≥ 2`. |
| Section 3.1, the Erdős–Szekeres theorem for convex sets, a theorem of Bisztriczky and G. Fejes Tóth, p. 33 | `page_33_convex_sets` | For every `k` there is `N` such that any `n ≥ N` pairwise disjoint convex sets in the plane, none of which is contained in the convex hull of the union of two others, include `k` sets none of which is contained in the convex hull of the union of the other `k - 1`. |
| Section 3.1, general position of convex sets is necessary, p. 33 | `page_33_general_position` | For every `n` there are `n` pairwise disjoint convex sets in the plane, namely parallel segments of the same length, such that no three or more of them are in convex position. |
| Section 3.1, dense sets, p. 33 | `page_33_dense_set` | A set of `n` points in the plane is `c`-dense if and only if every distance of two points is at most `c √n` times the distance of any two different points. |
| Exercise 3.1.5, p. 34 | `exercise_3_1_5` | Let `k, l ≥ 2`, and let `t` be the topmost point of a set `X` of `C(k + l - 4, k - 2) + 2` points in general position in the plane. Then `X \ {t}` contains `k` points that are convex independent together with `t`, or `l` points no three of which are convex independent together with `t`. |
| Section 3.2, holes, p. 34 | `page_34_hole` | A subset `Y` of `X ⊆ ℝ^d` is a hole in `X` if and only if it is convex independent and `conv(Y) ∩ X = Y`. Subsets of holes are holes. |
| Section 3.1, convex independent subsets of dense sets, a theorem of Valtr, p. 34 | `page_34_dense_sets` | For every `c > 0` there is `c₁ > 0` such that every `c`-dense set of `n` points in the plane contains a convex independent subset with at least `c₁ n^(1/3)` points. |
| Section 3.1, the bound for dense sets is optimal, a theorem of Valtr, p. 34 | `page_34_dense_sets_optimal` | There is `C` such that for all `c ≥ 8` and all `n` there is a `c`-dense set of `n` points in general position in the plane whose convex independent subsets have at most `C n^(1/3)` points. |
| 3.2.1 Proposition, the existence of a `5`-hole, p. 35 | `proposition_3_2_1` | Every set of at least `37` points in general position in the plane contains a `5`-hole. |
| 3.2.2 Theorem, the seven-hole theorem, p. 35 | `theorem_3_2_2` | For every `n` there are `n` points in general position in the plane, with different first coordinates, without a `k`-hole for any `k ≥ 7`. |
| Section 3.2, sets high above others, pp. 35–36 | `page_35_high_above` | The set `X` lies high above `Y` if and only if no two points of `X ∪ Y` lie on a vertical line, every line through two points of `X` lies above all points of `Y`, and every line through two points of `Y` lies below all points of `X`. |
| Section 3.2, the points with odd and even numbers, p. 36 | `page_36_odd_even` | If the points of a set are numbered in the order of their first coordinates, then `oddPoints` and `evenPoints` are the sets of the points with odd and with even numbers. |
| Section 3.2, Horton sets, p. 36 | `page_36_horton`, `page_36_general_position` | A finite set `H` in the plane is a Horton set if and only if it has at most one point, or the sets of its points with odd and with even numbers are Horton sets and one of them lies high above the other. The points of a Horton set are in general position and have different first coordinates. |
| 3.2.3 Lemma, p. 36 | `lemma_3_2_3` | For every `n` there is a Horton set with `n` points. If points are deleted from the right, a Horton set remains. |
| Section 3.2, sets that are `r`-closed, p. 36 | `page_36_closed` | A set `X` is `r`-closed from above if for every cup of `r` points of `X` there is a point of `X` above the lower boundary of the convex hull of the cup, and `r`-closed from below if the corresponding condition holds for caps. |
| 3.2.4 Lemma, p. 36 | `lemma_3_2_4` | Every Horton set is `4`-closed from above and `4`-closed from below. |
| 3.2.5 Proposition, p. 37 | `proposition_3_2_5` | No Horton set contains a `k`-hole for any `k ≥ 7`. |
| Section 3.2, holes with `2d + 1` points, a theorem of Valtr, p. 37 | `page_37_large_holes` | For `d ≥ 2` every set of at least `C(6d + 1, 3d + 1) + d` points in general position in `ℝ^d` contains a `(2d + 1)`-hole. |
| Section 3.2, large sets without large holes, a theorem of Valtr, p. 37 | `page_37_no_large_holes` | Let `P` be the product of the first `d - 1` prime numbers, `d ≥ 1`. For every `n` there are `n` points in general position in `ℝ^d` without a `k`-hole for any `k > 2^(d-1) (P + 1)`. |
| Section 3.2, `5`-holes among ten points, a theorem of Harborth, p. 37 | `page_37_harborth` | Every set of at least `10` points in general position in the plane contains a `5`-hole. |
| Section 3.2, the definition of Horton sets in `ℝ^d`, p. 38 | `page_38_high_above`, `page_38_residue_classes`, `page_38_horton` | A set `A` in `ℝ^d` lies high above `B` if every hyperplane through `d` points of `A` lies above `B` and every hyperplane through `d` points of `B` lies below `A`. All finite sets in `ℝ^1` are Horton sets. For `d ≥ 2` let `p` be the prime number with the number `d - 1`. A finite set in general position without common coordinates is a Horton set if its projection to `ℝ^(d-1)` is one and if it has at most one point or satisfies the condition on the residue classes modulo `p` and their partitions. |
| Section 3.2, Horton sets in `ℝ^2`, p. 38 | `page_38_plane` | For sets in general position in the plane without common coordinates the definition for `d = 2` agrees with the definition on p. 36. |
| Section 3.2, existence of Horton sets in `ℝ^d`, p. 38 | `page_38_existence` | For all `d ≥ 1` and `n` there is a Horton set with `n` points in `ℝ^d`. |
| Section 3.2, holes in Horton sets in `ℝ^d`, p. 38 | `page_38_holes` | No Horton set in `ℝ^d` contains a `k`-hole for any `k > 2^(d-1) (P + 1)`, where `P` is the product of the first `d - 1` prime numbers. |
| Section 3.2, holes modulo `q`, a theorem of Bialostocki, Dierker and Voxman (also Exercise 3.2.6(b)), p. 38 | `page_38_holes_modulo` | Let `q ≥ 1` and `k ≥ q + 2`. Every sufficiently large set `X` of points in general position in the plane contains a convex independent set `Y` of `k` points such that the number of points of `X` in the interior of `conv(Y)` is divisible by `q`. |
| Section 3.2, almost convex sets, p. 38 | `page_38_almost_convex` | A finite set `X` in the plane is `k`-almost convex if and only if every triangle with vertices in `X` has at most `k` points of `X` in its interior. |
| Section 3.2, holes in almost convex sets, a theorem of Károlyi, Pach and Tóth and of Valtr, p. 38 | `page_38_almost_convex_holes` | For all `k` and `m` every sufficiently large `k`-almost convex set of points in general position in the plane contains an `m`-hole. |
| Exercise 3.2.2, p. 38 | `exercise_3_2_2` | There are `9` points in general position in the plane without a `5`-hole. |
| Exercise 3.2.6(a), p. 39 | `exercise_3_2_6_a` | The statement on holes modulo `q` for `q ≥ 2` and `k = m q + 2` with `m ≥ 1`. |

**Not formalized:** the conjecture of Füredi on `n_3(k)` (p. 33); holes with six points (p. 34); holes
modulo `q` for `k ≥ 5q/6 + O(1)`, a theorem of Károlyi, Pach and Tóth (p. 38); the exercises that are not
in the table.

### Chapter 4: Incidence problems

Incidences of points and lines, unit distances and distinct distances, arrangements of lines, and crossings of
edges.

| Item | Lean | Statement |
| --- | --- | --- |
| 4.1.1 Theorem, the upper bound in the theorem of Szemerédi and Trotter, p. 41 | `theorem_4_1_1_upper` | Between `m` points and `n` lines in the plane there are at most `2^(5/3) (m n)^(2/3) + 4 m + n` incidences. |
| Section 4.1, the number `I(m,n)`, p. 41 | `page_41_maximum_incidences`, `page_41_monotone` | `I(m,n)` is the largest number of incidences between `m` points and `n` lines in the plane; it is attained, and monotone in `m` and `n`. |
| Section 4.1, trivial bound, p. 41 | `page_41_trivial_bound` | `I(m,n) ≤ mn`, with equality if and only if `m ≤ 1` or `n ≤ 1`. |
| Section 4.1, three points and three lines, p. 41 | `page_41_three_points_three_lines` | `I(3,3) = 6`. |
| 4.1.1 Theorem, tightness, p. 41 | `page_41_tightness` | For all `m, n ≥ 1` the number `I(m,n)` lies between `(m^(2/3) n^(2/3) + m + n)/10` and `4(m^(2/3) n^(2/3) + m + n)`. |
| Section 4.1, unit distances, p. 42 | `page_42_unit_distances` | Among `n` points in the plane there are at most `2^(5/3) n^(4/3) + 6 n` unordered pairs of points with distance one. |
| Section 4.1, distinct distances, p. 42 | `page_42_distinct_distances` | There is a constant `c > 0` such that any `n ≥ 2` points in the plane determine at least `c n^(2/3)` different distances. |
| Section 4.1, faces of a line arrangement, p. 42 | `page_42_faces` | The nonempty faces are convex sets that partition the plane. |
| Section 4.1, the number `U(n)`, p. 42 | `page_42_maximum_unit_distances`, `page_42_small_sets` | `U(n)` is the largest number of pairs of points at distance one among `n` points in the plane. `U(n) = C(n,2)` for `n ≤ 3`, and `U(4) = 5`. |
| Section 4.1, incidences with unit circles, p. 42 | `page_42_unit_circles`, `page_42_unit_distances_as_incidences` | `I_1circ(m,n)` is the largest number of incidences between `m` points and `n` unit circles, and `U(n) ≤ I_1circ(n,n)/2`. |
| Section 4.1, the number `g(n)`, p. 42 | `page_42_least_number_of_distances`, `page_42_distances_and_unit_distances` | `g(n)` is the least number of different distances between two of `n` points in the plane, and `g(n) ≥ C(n,2)/U(n)`. |
| Section 4.1, few distinct distances, p. 42 | `page_42_upper_bound` | `g(n) ≤ 124 n/√(log n)` for `n ≥ 2`. |
| Section 4.1, cells, p. 43 | `page_43_cells` | The cells, that is the faces of dimension two, are the faces on which no form vanishes. They are open, and they are the connected components of the complement of the lines. |
| Section 4.1, vertices, p. 43 | `page_43_vertices` | The faces of dimension zero are single points; each of them is the only common point of the lines that contain it. |
| Section 4.1, edges, p. 43 | `page_43_edges` | A face of dimension one lies on a line of the arrangement and spans this line. |
| Section 4.1, lines in general position, p. 43 | `page_43_general_position` | An arrangement of `n` lines in the plane, any two of which meet in exactly one point and no three of which have a common point, has `C(n,2)` vertices, `n²` edges and `C(n,2) + n + 1` cells. |
| Section 4.1, the number `K(m, n)`, p. 43 | `page_43_many_cells` | For `m ≤ C(n, 2) + n + 1` the number `K(m, n)`, the largest total number of vertices of `m` different cells in an arrangement of `n` lines, is attained. The cells are the connected components of the complement of the lines, and the vertices of a cell are the points of its closure on two different lines. |
| Section 4.1, the vertices of all cells, p. 43 | `page_43_all_cells` | All cells of an arrangement of `n` lines together have at most `4 C(n, 2)` vertices, and this number is attained. |
| Section 4.1, incidences and cells, p. 43 | `page_43_incidences` | For `m, n ≥ 1` the inequality `I(m, n) ≤ K(m, 2n)/2` holds if and only if `n ≥ 2` and `m ≤ n(7n-3)/2`. For all `m` and `n`, `I(m, n) ≤ K(m, 2n)/2 + m`. |
| Section 4.1, the order of magnitude of `K(m, n)`, p. 43 | `page_43_order` | `K(m, n) ≤ A (m^(2/3) n^(2/3) + m + n)` for all `m` and `n`, and `m^(2/3) n^(2/3) + m + n ≤ A K(m, n)` for `n ≥ 2` and `1 ≤ m ≤ n²`, with a constant `A`. |
| Section 4.1, Sylvester's problem, p. 44 | `page_44_sylvester` | If finitely many points in the plane do not all lie on a line, then some line contains exactly two of them; there are even at least `3 n / 7` such lines for `n` points. |
| Section 4.1, finite projective planes in `ℝ²`, p. 44 | `page_44_projective_planes` | If the points of a finite projective plane are different points of `ℝ²` and the points of each line are collinear, then all points are on one straight line. Hence points and lines cannot be represented by different points and different straight lines. |
| Section 4.1, distances in the square grid, p. 45 | `page_45_square_grid` | For `s ≥ 2` and `n = s²` the points of the `√n × √n` grid have at least `c n/√(log n)` and at most `124 n/√(log n)` different distances, with a constant `c > 0`. |
| Exercise 4.1.6, lines with at least `k` points, p. 50 | `exercise_4_1_6` | For `k ≥ 2` and a set `P` of `m` points in the plane, at most `256m²/k³ + 8m/k` lines contain at least `k` points of `P`, and these lines have at most `256m²/k² + 8m` incidences with `P`. |
| 4.2.1 Proposition, many incidences, p. 51 | `proposition_4_2_1` | `I(n,n) ≥ 4k⁴ = 4^(-1/3) n^(4/3)` for `n = 4k³`, and `I(n,n) ≥ n^(4/3)/8` for every `n`. |
| 4.2.2 Theorem, many unit distances, p. 52 | `theorem_4_2_2`, `page_52_three_points` | There is a constant `c > 0` such that for every `n ≥ 4` some `n` points in the plane have at least `n^(1 + c/log log n)` unit distances. For `n = 3` this does not hold. |
| 4.2.3 Lemma, sums of two squares, p. 52 | `lemma_4_2_3` | The product of `r` different primes of the form `4k + 1` is a sum of the squares of two integers in at least `2^r` ways. |
| Section 4.2, the prime number theorem, p. 53 | `page_53_prime_number_theorem` | `π(n) = (1 + o(1)) n / ln n`. |
| Section 4.2, Chebyshev's bounds, p. 53 | `page_53_chebyshev` | There are positive constants `c` and `C` such that `c n / ln n < π(n) < C n / ln n` for all `n ≥ 2`. |
| Section 4.2, Dirichlet's theorem, p. 53 | `page_53_dirichlet` | An arithmetic progression `a, a + d, a + 2 d, …` with relatively prime `a` and `d ≥ 1` contains infinitely many primes. |
| 4.2.4 Theorem, primes in arithmetic progressions, p. 53 | `theorem_4_2_4` | If `d ≥ 1` and `a` are relatively prime, then the number of primes of the form `a + kd` up to `n` is `(1 + o(1)) n/(φ(d) ln n)`. |
| Section 4.2, the constant in 4.2.2, p. 53 | `page_53_constant` | For every `c < log 2` and all large `n` some `n` points in the plane have at least `n^(1 + c/log log n)` unit distances. |
| Section 4.3, crossings and crossing pairs, p. 54 | `page_54_crossings` | A crossing on `k` edges is counted `C(k, 2)` times: the number of crossings of a drawing is the sum over the pairs of edges of the number of common points of their interiors. It is at least the number of pairs of edges that cross. |
| Section 4.3, number of crossings of a drawing, p. 54 | `page_54_multiplicity` | The number of crossings of a drawing is the sum of `C(k(x), 2)` over the crossing points `x`, where `k(x)` is the number of edges with `x` in the interior. |
| Section 4.2, points and curves, p. 54 | `page_54_curves` | For `k ≥ 2`, `m ≥ 1` and `n ≥ m^((k-1)/2)` there are `m` points and `n` graphs of polynomials of degree less than `k`, any two with less than `k` common points, with at least `m^(2/(k+1)) n^(1-2/(k(k+1)))/(4k)` incidences. |
| Exercise 4.2.1, p. 54 | `exercise_4_2_1` | `I(m,n) ≥ m^(2/3) n^(2/3)/8` for all `m` and `n`. |
| Section 4.3, planar graphs, p. 55 | `page_55_planar` | A planar simple graph with `n ≥ 3` vertices has at most `3 n - 6` edges. |
| 4.3.2 Lemma, p. 55 | `lemma_4_3_2` | In every drawing of a simple graph `G` in the plane at least `∣E∣ - 3 ∣V∣` pairs of edges cross. |
| Section 4.3, crossing number, p. 55 | `page_55_crossing_number`, `page_55_crossing_number_zero` | The crossing number `cr(G)` is the smallest number of crossings of a drawing in the plane with arbitrary curves as edges; it is finite for finite multigraphs without loops, and `0` if and only if the multigraph is planar. |
| Section 4.3, crossing number of `K_5`, p. 55 | `page_55_complete_graph_five` | `cr(K_5) = 1`. |
| Section 4.3, graphs with many edges, p. 55 | `page_55_positive` | A simple graph with `n ≥ 3` vertices and at least `3n - 5` edges has `cr(G) > 0`. |
| 4.3.1 Crossing number theorem, p. 55 | `theorem_4_3_1`, `theorem_4_3_1_drawing` | `cr(G) ≥ (1/64)∣E∣³/∣V∣² - ∣V∣` for every finite simple graph; if `∣E∣ ≥ 4∣V∣`, then in every drawing at least `(1/64)∣E∣³/∣V∣²` pairs of edges without a common end cross. |
| Section 4.3, multiple edges, p. 55 | `page_55_parallel_edges` | Two vertices and any number of parallel edges have crossing number `0`, so that 4.3.1 needs simple graphs. |
| Exercise 4.3.1, tightness of 4.3.1, p. 58 | `exercise_4_3_1` | For `5n ≤ m ≤ C(n,2)` there is a graph with `n` vertices, `m` edges and crossing number at most `171 m³/n²`. |
| Section 4.3, pairwise crossing number, p. 58 | `page_58_pair_crossing_number` | The smallest number of pairs of edges that cross in a drawing is at most `cr(G)`, and at least the smallest number of crossing pairs without a common end. |
| Exercise 4.3.3, p. 58 | `exercise_4_3_3` | The sum of the numbers of edges of `m` different cells in an arrangement of `n` lines is at most `A (m^(2/3) n^(2/3) + m + n)`, with a constant `A`. |
| 4.4.1 Proposition, distinct distances, p. 59 | `proposition_4_4_1`, `proposition_4_4_1_point_set` | `g(n) ≥ n^(4/5)/256` for `n ≥ 2`: any `n` points in the plane have at least `n^(4/5)/256` different distances. |
| 4.4.2 Lemma, multigraphs, p. 60 | `lemma_4_4_2` | `cr(G) ≥ (1/64)∣E∣³/(k∣V∣²) - k²∣V∣` for a finite multigraph without loops and with at most `k` edges between any two vertices. |
| Section 4.4, arcs through vertices, p. 62 | `page_62_arcs_through_vertices` | The inequality of 4.4.2 for arbitrary continuous curves as edges, which may pass through other vertices; pairs of edges without a common end whose curves meet are counted. |
| 4.5.1 Lemma, p. 64 | `lemma_4_5_1` | `I(m,n) ≤ n√m + m` and `I(m,n) ≤ m√n + n`. |
| Section 4.5, exchange of points and lines, p. 64 | `page_64_symmetry` | `I(m,n) = I(n,m)`. |
| Section 4.5, forbidden subgraphs that are not bipartite, p. 65 | `page_65_not_bipartite` | The graph `K_{n,n}` has `2n` vertices and `n²` edges and contains no graph that is not bipartite. |
| 4.5.2 Kővári–Sós–Turán theorem, p. 65 | `theorem_4_5_2`, `theorem_4_5_2_bipartite` | A graph with `n` vertices without `K_{r,s}` has at most `(r + s)n^(2-1/r)` edges. A bipartite graph with classes of `m` and `n` vertices without `K_{r,s}`, the `r` vertices in the first class, has at most `(r + s)·min(mn^(1-1/r) + n, m^(1-1/s)n + m)` edges. |
| Section 4.5, the graph of incidences, p. 65 | `page_65_incidence_graph` | The graph of the incidences between points and lines in the plane contains no `K_{2,2}`. |
| Section 4.5, as many points as lines, p. 66 | `page_66_incidences` | Between `n` points and `n` lines in the plane there are at most `2^(5/3) n^(4/3) + 5 n` incidences. |
| Section 4.5, incidences in finite projective planes, p. 66 | `page_66_projective_planes`, `page_66_prime_powers` | A projective plane of order `q` has `n = q² + q + 1` points, `n` lines and `(q + 1)n` incidences, which is between `n^(3/2)` and `n^(3/2) + n`, and two points have only one common line. There is one for every prime power `q`. |
| Section 4.5, tightness of 4.5.2 for `K_{2,2}`, p. 66 | `page_66_tightness` | For `n ≥ 2` there is a graph with `n` vertices and at least `n^(3/2)/750` edges that contains no `K_{2,2}`. |
| Section 4.5, definition of a cutting, p. 66 | `page_66_cutting` | A `1/r`-cutting for `n` lines is a finite family of generalized triangles with interior points, that is, of intersections of three closed half-planes, that cover the plane, such that the interior of each of them meets at most `n/r` of the lines. The lines may be repeated. |
| 4.5.3 Lemma, cutting lemma, p. 66 | `lemma_4_5_3` | There is a constant `C`, such that for every set of `n` lines in the plane and every `r ≥ 1` there is a `1/r`-cutting with at most `C r²` generalized triangles, which have disjoint interiors. |
| Section 4.6, lower bound for cuttings, p. 71 | `page_71_lower_bound` | For `1 ≤ r ≤ n` every `1/r`-cutting for `n` lines in general position has at least `r²/4` generalized triangles. |
| 4.6.1 Lemma, a sample that gives a cutting, p. 71 | `lemma_4_6_1` | Let `n ≥ 2` nonvertical lines and `r > 0` be given, and let `S` be the set of the lines that occur in `s ≥ 6 r ln n` independent random draws. With positive probability every trapezoid in the vertical decomposition of the arrangement of `S` meets at most `n/r` of the `n` lines in its interior. |
| Section 4.6, the weaker cutting lemma, p. 71 | `page_71_weaker_cutting_lemma` | For every set of `n ≥ 2` lines in the plane and every `r ≥ 1` there is a `1/r`-cutting with at most `200 r² ln² n` generalized triangles, which have disjoint interiors. |
| Section 4.6, the probability of missing a large set, p. 71 | `page_71_missed_lines` | If more than `n/r` of `n` lines are marked and `s ≥ 6 r ln n`, then none of `s` random draws gives a marked line with probability at most `n^(-6)`. |
| Section 4.6, the number of interesting trapezoids, p. 72 | `page_72_interesting_trapezoids` | The trapezoids that occur in the vertical decompositions for all subsets of `n` lines are at most `n(n-1)(2n-1)² + 2n³ + 1`; for `n ≥ 2` this is less than `n^6`. |
| Section 4.7, level of a point, p. 73 | `page_73_level` | The level of a point is the number of the lines strictly below it. It is constant on every cell and on every edge; the level of an edge is at least that of an endpoint and exceeds it by at most the number of the lines through the endpoint. |
| Section 4.7, level k, p. 73 | `page_73_level_k` | For `n` nonvertical lines in general position and `k < n`, every vertical line meets the union of the closed edges of level `k` in exactly one point, and two edges of level `k` with a common endpoint lie on different lines. |
| Section 4.7, number of edges of the levels, p. 73 | `page_73_edges` | For `n` lines in general position the levels `0, …, n-1` have `n²` edges altogether; for arbitrary lines the number is at most `n²`. |
| Section 4.7, the reduction to general position, p. 73 | `page_73_reduction_to_general_position` | If every family of `n` nonvertical lines in general position has a `1/r`-cutting with at most `N` generalized triangles and disjoint interiors, then so has every family of `n` lines in the plane. |
| Section 4.7, the edges of a level, p. 74 | `page_74_level_edges` | For `k < n` nonvertical lines the level `k` is the graph of a continuous function, which agrees with one of the lines close to every point that is not a turn. There are points `P_0, …, P_t` in the interiors of the edges, where `t` is the number of the turns. |
| Section 4.7, the q-simplification of a level, p. 74 | `page_74_simplification` | The polygonal line that agrees with the level on the left of `P_0` and on the right of `P_t` and consists of segments between the points `P_0, P_q, P_2q, …, P_t`. It has at most `⌈t/q⌉ + 1` vertices, hence at most `⌈t/q⌉ + 2` edges. |
| 4.7.1 Lemma, p. 74 | `lemma_4_7_1` | For `n` lines in general position and `q ≥ 2`: the part of the level `k` between `P_j` and `P_(j+q)` meets at most `q + 1` lines, the segment between these points meets at most `q + 1` lines, and the `q`-simplification of the level `k` lies between the levels `k - ⌈q/2⌉` and `k + ⌈q/2⌉`. |
| Section 4.7, a group of levels with few edges, p. 74 | `page_74_group` | For `n` different lines and `q ≥ 1` there is `i < q` such that the levels `i, q + i, 2q + i, …` have together at most `n(n-1)/q` turns. |
| Section 4.7, the trapezoids between simplified levels, p. 75 | `page_75_trapezoids` | For lines in general position and `q ≥ 2` the `q`-simplifications of two levels with a distance of at least `q` are disjoint. Each trapezoid in the vertical decomposition for the simplified levels `i, q + i, 2q + i, …` meets at most `4q + 2` lines in its interior. If these levels have at most `n(n-1)/q` turns, then there are at most `2(n/q)² + 5n/q + 6` trapezoids. |
| Section 4.7, the cutting lemma in general position, p. 75 | `page_75_cutting_general_position` | For `n` lines in general position and `r ≥ 1` the plane is divided into at most `256 r²` generalized trapezoids that meet at most `n/r` lines in their interiors, and there is a `1/r`-cutting with at most `512 r²` generalized triangles. |
| 4.5.3 with an explicit constant, by simplified levels, p. 75 | `lemma_4_5_3_explicit` | For every set of `n` lines in the plane and every `r ≥ 1` there is a `1/r`-cutting with at most `512 r²` generalized triangles, which have disjoint interiors. |

**Not formalized:** the other results that are quoted on pp. 42, 44–49, 56–58, 61–63, 65, 68–70 and 75; the
exercises that are not in the table.

### Chapter 5: Convex polytopes

Dual sets, polytopes and their faces, cyclic polytopes, the upper bound theorem, Gale transforms and Voronoi
diagrams.

| Item | Lean | Statement |
| --- | --- | --- |
| Chapter 5, introduction, the permutahedron, pp. 77–78 | `page_77_permutahedron` | The `d`-dimensional permutahedron is the convex hull of the points of `ℝ^(d+1)` whose coordinates are the numbers `1, …, d + 1` in some order. It has dimension `d`, these `(d + 1)!` points are its vertices, and the segment between two of them is an edge if and only if one point is obtained from the other by the exchange of two values `i` and `i + 1`. |
| 5.1.1 Definition, duality transform, p. 78 | `definition_5_1_1` | The hyperplane of `a ≠ 0` is `{x ∣ ⟨a, x⟩ = 1}`; this is a bijection of the points different from `0` with the hyperplanes that do not contain `0`. |
| Section 5.1, position of the dual hyperplane, p. 79 | `page_79_distance` | The hyperplane of a point at distance `δ > 0` from `0` is perpendicular to the line through `0` and the point, on the side of the point, at distance `1/δ` from `0`. |
| Section 5.1, duals of flats, p. 79 | `page_79_flats`, `page_79_lifting` | The dual of a `k`-flat of `ℝ^d` that does not contain `0` is a `(d-k-1)`-flat that does not contain `0`; the dual of the dual is the flat, and inclusions are reversed. With `ℝ^d` placed at the heights `1` and `-1` in `ℝ^{d+1}` the dual is given by the orthogonal complement of the linear span. |
| Section 5.1 and Exercise 5.1.2, hyperplanes that meet a polytope, pp. 79–80 | `page_79_hyperplanes_meeting`, `page_79_dual_polytope` | The points dual to the hyperplanes that meet a compact convex set `P` with `0 ∈ P` and do not contain `0` fill the complement of the interior of `P*`; for a polytope with `0` in its interior the vertices of `P*` are the points dual to the hyperplanes of the facets. |
| 5.1.3 Definition, p. 80 | `definition_5_1_3` | The set dual to `X` consists of the points `y` with `⟨x, y⟩ ≤ 1` for all `x ∈ X`. |
| Section 5.1, properties of the dual set, p. 80 | `page_80_dual_set` | The dual set is closed, convex and contains `0`, and the dual of the dual set is the closure of `conv (X ∪ {0})`. In particular a closed convex set that contains `0` is the dual of its dual. |
| 5.1.2 Lemma, p. 80 | `lemma_5_1_2` | Duality preserves incidences and the closed half-spaces that contain `0`. |
| Section 5.1, the dual set by half-spaces, p. 80 | `page_80_half_spaces` | `X*` is the intersection of the half-spaces `{y ∣ ⟨x, y⟩ ≤ 1}`, `x ∈ X`, and the set of all `y` with `X ⊆ {x ∣ ⟨y, x⟩ ≤ 1}`. |
| 5.1.4 Definition, duality for nonvertical hyperplanes, p. 81 | `definition_5_1_4`, `page_81_plane` | The hyperplane of `a ∈ ℝ^{d+1}` is `{x ∣ x_{d+1} = a_1 x_1 + … + a_d x_d - a_{d+1}}`; this is a bijection of the points with the nonvertical hyperplanes. In the plane the line of `(a, b)` is `y = a x - b`. |
| Section 5.1, properties (i) and (ii'), p. 81 | `page_81_above_below` | A point `p` is on, above or below a nonvertical hyperplane `h` if and only if the point of `h` is on, above or below the hyperplane of `p`; exactly one of the three cases occurs. |
| 5.2.1 Definition, p. 82 | `definition_5_2_1` | An H-polyhedron is an intersection of finitely many closed half-spaces, and an H-polytope is a bounded H-polyhedron. A V-polytope is the convex hull of a finite set. |
| 5.2.2 Theorem, p. 82 | `theorem_5_2_2` | Every V-polytope is an H-polytope and every H-polytope is a V-polytope. |
| Section 5.2, the dimension of a polytope, p. 83 | `page_83_dimension` | The dimension of a polytope is the dimension of its affine hull. |
| Section 5.2, the cube, p. 83 | `page_83_cube` | The `d`-dimensional cube is the convex hull of the points with coordinates `1` and `-1`, it is given by the `2 d` inequalities `-1 ≤ x_i ≤ 1`, and it is the unit ball of the maximum norm. |
| Section 5.2, the crosspolytope, pp. 83–84 | `page_83_crosspolytope` | For `d ≥ 1` the convex hull of the points `e_i` and `-e_i` is the unit ball of the norm `∑ ∣x_i∣`. It is the intersection of the `2 ^ d` half-spaces `⟨σ, x⟩ ≤ 1` with `σ ∈ {-1, 1}^d`, and it is a polytope of dimension `d`. |
| 5.2.3 Definition, p. 84 | `definition_5_2_3` | A simplex is the convex hull of an affinely independent point set. The simplex spanned by `d + 1` such points has dimension `d`, and the points are its vertices. |
| Section 5.2, the regular simplex, p. 84 | `page_84_regular_simplex` | The convex hull of the standard basis vectors of `ℝ^(d+1)` is a simplex of dimension `d`, and its vertices have pairwise distance `√2`. |
| Section 5.2 and Exercise 5.2.1, simplex by half-spaces, p. 84 | `page_84_simplex_half_spaces`, `exercise_5_2_1` | A simplex of dimension `d` in `ℝ^d` is the intersection of `d + 1` closed half-spaces; the hyperplane of the `i`-th one contains all vertices except the `i`-th. |
| 5.3.1 Definition, pp. 86–87 | `definition_5_3_1` | A face of a polytope `P` is `P` itself, the empty set, or a set `P ∩ h` for a hyperplane `h` such that `P` lies in one of the closed half-spaces of `h`. Vertices, edges and facets are the faces of dimension `0`, `1` and `dim P - 1`. |
| Section 5.2, unbounded polyhedra, p. 86 | `page_86_unbounded_polyhedra` | A set is an intersection of finitely many closed half-spaces if and only if it is a sum `P + C`, where `P` is the convex hull of a finite set `V` and `C` is the convex cone generated by a finite set `Y`. |
| 5.3.2 Proposition (i), p. 87 | `proposition_5_3_2_i` | The vertices of a polytope are its extremal points, that is, the points `v` of `P` that do not lie in the convex hull of `P \ {v}`, and the polytope is the convex hull of its vertices. |
| 5.3.2 Proposition (ii), p. 87 | `proposition_5_3_2_ii` | The faces of a face `F` of a polytope `P` are the faces of `P` that are contained in `F`, and the same holds for the vertices. |
| Section 5.3, the graph of a polytope, p. 87 | `page_87_graph` | Two different vertices of `P` are adjacent in the graph of `P` if and only if the segment between them is an edge of `P`. |
| Section 5.3, the faces of a simplex, p. 88 | `page_88_simplex_faces` | The vertex sets of the faces of a simplex are all subsets of its vertex set. A simplex of dimension `d` has `C(d + 1, k + 1)` faces of dimension `k` and `2 ^ (d + 1)` faces in all. |
| Section 5.3, the faces of the cube, p. 88 | `page_88_cube_faces` | The nonempty faces of the `d`-dimensional cube correspond to the sign vectors in `{-1, 0, 1}^d`: the face of `σ` consists of the points of the cube with `x_i = σ_i` for all `i` with `σ_i ≠ 0`, and its dimension is the number of the zeros of `σ`. So the cube has `3 ^ d + 1` faces. |
| Section 5.3, Balinski's theorem, p. 88 | `page_88_balinski` | The graph of a polytope of dimension `d` is `d`-connected: it has at least `d + 1` vertices, and it remains connected if fewer than `d` vertices are removed. |
| Section 5.3, the faces of the crosspolytope, p. 88 | `page_88_crosspolytope_faces` | Let `V = {e_1, -e_1, …, e_d, -e_d}` with `d ≥ 1`. A set `A ⊆ V` is the vertex set of a face other than the crosspolytope itself if and only if there is no `i` with `e_i ∈ A` and `-e_i ∈ A`, and every such face is the convex hull of a set of this kind. So the crosspolytope has `3 ^ d + 1` faces. |
| Section 5.3, the cube and the crosspolytope, pp. 88–90 | `page_90_cube_simple` | The `d`-dimensional cube is simple and the `d`-dimensional crosspolytope is simplicial. |
| Section 5.3, the graph of a polytope of dimension three, p. 88 | `page_88_graph_planar` | The graph of a polytope of dimension three is planar and `3`-connected. |
| 5.3.3 Theorem, Steinitz's theorem, p. 88 | `theorem_5_3_3` | A finite graph is isomorphic to the graph of a polytope of dimension three if and only if it is planar and `3`-connected. |
| 5.3.4 Definition, p. 89 | `definition_5_3_4` | Two polytopes are combinatorially equivalent if there is a bijection between their faces that preserves the inclusion in both directions. |
| Section 5.3, the face lattice, p. 89 | `page_89_face_lattice` | The faces of a polytope form a finite lattice, in which the meet of two faces is their intersection. It is graded by the rank `dim F + 1`, where the empty face has rank `0`: the rank increases by one from a face to a face that covers it. |
| Section 5.3, the face lattice is atomic and coatomic, p. 89 | `page_89_atomic_coatomic` | Every face of a polytope is the convex hull of the vertices that it contains, and for a polytope of dimension at least one every face other than `P` is the intersection of the facets that contain it. In the face lattice every element is a join of atoms and a meet of coatoms. |
| Section 5.3, vertex–facet incidences, p. 89 | `page_89_vertex_facet_incidences` | The vertex sets of the facets determine the vertex sets of all faces: these are the empty set and the intersections of vertex sets of facets, where the empty intersection is the set of all vertices. Two polytopes are combinatorially equivalent if and only if there is a bijection of the vertices that carries the vertex sets of the facets of one to those of the other. |
| 5.3.6 Definition, p. 90 | `definition_5_3_6` | A polytope is simplicial if every facet is a simplex. A polytope of dimension `d` is simple if every vertex lies in exactly `d` facets. |
| Section 5.3, faces of simplicial polytopes, p. 90 | `page_90_proper_faces` | The faces of a simplex are simplices, and so every proper face of a simplicial polytope is a simplex. |
| Section 5.3, the dual of the cube, p. 90 | `page_90_dual_cube` | The dual set of the cube `[-1, 1]^d` is the crosspolytope, and the dual set of the crosspolytope is the cube. |
| Section 5.3, the dual polytope, p. 90 | `page_90_dual_polytope` | If the polytope `P` contains the origin in its interior, then the dual set `P*` is a polytope with the origin in its interior, and `P** = P`. |
| 5.3.5 Proposition, p. 90 | `proposition_5_3_5` | Let `P` be a polytope in `ℝ^d` with the origin in its interior. The map that takes a face `F` to the set of the points `y ∈ P*` with `⟨x, y⟩ = 1` for all `x ∈ F` is a bijection from the faces of `P` to the faces of `P*` that reverses inclusion. It takes the `j`-faces to the `(d - j - 1)`-faces, `j = -1, 0, …, d`, where `-1` is the dimension of the empty face. |
| Section 5.3, duals of simple and of simplicial polytopes, p. 90 | `page_90_dual_simple` | The dual of a simple polytope is simplicial, and vice versa. |
| Section 5.3, the dual of a simplex, p. 90 | `page_90_dual_simplex` | The dual of a polytope with the origin in its interior is a simplex if and only if the polytope is a simplex. |
| Section 5.3, the graph of the dual polytope, p. 90 | `page_90_dual_graph` | Let `P` be a polytope of dimension three. The graph of `P*` is the dual graph of the graph of `P`: its vertices correspond to the facets of `P`, and two of them are adjacent if and only if the facets have a common edge. |
| Section 5.3, the faces at a vertex of a simple polytope, p. 90 | `page_90_simple_vertex` | Let `v` be a vertex of a simple polytope of dimension `d`. There are `d` edges that contain `v`. For every set `T` of `k` neighbours of `v` there is exactly one face that contains `v` and the edges from `v` to the points of `T`, but no other edge at `v`, and it has dimension `k`. So `v` lies in `d.choose k` faces of dimension `k`. |
| Section 5.3, the theorem of Blind and Mani, p. 93 | `page_93_blind_mani` | A simple polytope is determined by its graph: every isomorphism of the graphs of two simple polytopes is induced by an isomorphism of the face lattices. |
| Section 5.3, Kalai's bound, p. 93 | `page_93_kalai_bound` | Let `P` be a convex polyhedron of dimension `d ≥ 1` with `n` facets, and let `c` be a linear function that is bounded above on `P`. From every vertex of `P` there is a path in the graph of `P` to a vertex at which `c` is maximal, such that `c` increases along the path and the path has at most `2 n binom (d + ⌊log₂ n⌋ - 1) (d - 1) ≤ 2 n ^ (log₂ d + 1)` edges. Any two vertices are joined by a path with at most this number of edges. |
| Section 5.3, integral realizations, p. 94 | `page_94_integral_realizations` | Every polytope of dimension three is combinatorially equivalent to a polytope in `ℝ^3` whose vertices have integer coordinates, and every simple and every simplicial polytope of dimension `d` to such a polytope in `ℝ^d`. |
| Section 5.4, polytopes of dimension three, p. 96 | `page_96_dimension_three` | A polytope of dimension three with `n` vertices has at most `3n - 6` edges and at most `2n - 4` facets; each equality holds if and only if the polytope is simplicial. |
| Section 5.4, polygons, p. 96 | `page_96_polygons` | A convex polygon has as many edges as vertices. |
| 5.4.1 Definition, p. 97 | `definition_5_4_1` | The moment curve in `ℝ^d` consists of the points `(s, s^2, …, s^d)`. |
| Section 5.4, general position on the moment curve, p. 97 | `page_97_general_position` | Any `d + 1` or fewer different points of the moment curve in `ℝ^d` are affinely independent. |
| 5.4.3 Definition, p. 97 | `definition_5_4_3` | A cyclic polytope is the convex hull of finitely many points of the moment curve. For `d ≥ 2` all these points are vertices. |
| 5.4.4 Proposition, Gale's evenness criterion, p. 97 | `proposition_5_4_4` | Let `F` be a set of `d ≥ 2` vertices of a `d`-dimensional cyclic polytope. The points of `F` are the vertices of a facet if and only if between any two vertices outside `F` there is an even number of elements of `F`. |
| 5.4.2 Lemma, p. 97 | `lemma_5_4_2` | A hyperplane contains at most `d` points of the moment curve in `ℝ^d`; if it contains `d` points, then at each of them the curve is not tangent to it and changes its side. |
| 5.4.5 Theorem, p. 98 | `theorem_5_4_5` | The number of facets of a cyclic polytope of dimension `d ≥ 1` with `n` vertices is `C(n-k, k) + C(n-k-1, k-1)` for even `d` and `2 C(n-k-1, k)` for odd `d`, where `k = ⌊d/2⌋`. |
| Section 5.4, order of magnitude, p. 98 | `page_98_order` | For `d ≥ 2`, `n ≥ 2d` and `k = ⌊d/2⌋` this number is between `(n/(2k))^k` and `2 n^k`. |
| 5.5.1 Theorem, the upper bound theorem, p. 100 | `theorem_5_5_1` | Among all polytopes of dimension `d ≥ 2` with `N + 1` vertices, the cyclic polytope has the largest number of faces of each dimension `k`. |
| 5.5.2 Proposition, asymptotic upper bound theorem, p. 100 | `proposition_5_5_2`, `proposition_5_5_2_dual` | A polytope of dimension `d ≥ 1` with `n` vertices has at most `2 C(n, ⌊d/2⌋)` facets and at most `2^{d+1} C(n, ⌊d/2⌋)` faces, `∅` and `P` included; the same for the vertices and faces of a polytope with `n` facets. |
| 5.5.3 Proposition, p. 100 | `proposition_5_5_3` | For a simplicial polytope of dimension `d ≥ 1`, `f_0 + … + f_d ≤ 2^d f_{d-1}` and `f_{d-1} ≤ 2 f_{⌊d/2⌋-1}`. |
| 5.5.4 Lemma, p. 101 | `lemma_5_5_4` | For every polytope `P` of dimension `d ≥ 1` there is a simplicial polytope of dimension `d` with the same number of vertices and with at least as many faces of each dimension. |
| Section 5.5, simple and simplicial polytopes, p. 101 | `page_101_simple_and_simplicial` | A simple polytope with `n` vertices has at most `2^d n` faces, a simplicial polytope with `m` facets at most `2^d m`. |
| Section 5.5, the Dehn–Sommerville relations, p. 103 | `page_103_dehn_sommerville` | `h_i = h_{d-i}` for a simplicial polytope of dimension `d ≥ 1`. |
| Section 5.5, the h-vector and the f-vector, pp. 102–103 | `page_103_h_vector` | Let `P` be a simplicial polytope of dimension `d ≥ 1` and let `f_{-1} = 1` and `f_k` be the number of its faces of dimension `k`, for `k < d`. Then `f_{j-1} = ∑ i ≤ j, C(d - i, j - i) h_i` and `h_j = ∑ i ≤ j, (-1)^(j-i) C(d - i, j - i) f_{i-1}`. In particular `h_0 = 1` and `h_1 = n - d` for the number `n` of the vertices. |
| Section 5.5, h-vector by directed edges, p. 102 | `page_102_h_vector`, `page_102_lowest_vertices` | `h_i` is the number of vertices of a simple polytope at which `i` edges go up; `h_0 = h_d = 1`. Every nonempty face has one lowest vertex, and a vertex with `i` edges going up is the lowest vertex of `C(i, k)` faces of dimension `k`. |
| Formula (5.1), p. 102 | `formula_5_1` | `f_k = Σ_i C(i, k) h_i` for a simple polytope. |
| Section 5.5, the bound (5.3), p. 103 | `formula_5_3` | `h_i ≤ C(n - d + i - 1, i)` for a simplicial polytope of dimension `d ≥ 1` with `n` vertices. |
| Formula (5.2), h-vector from the f-vector, p. 103 | `formula_5_2`, `page_103_dual_h_vector` | `h_j = Σ_k (-1)^{k-j} C(k, j) f_k` for a simple polytope; hence `h_j` does not depend on the direction, and `h_j = h_{d-j}`. The h-vector is that of the dual simplicial polytope. |
| Section 5.5, shellability, a theorem of Bruggesser and Mani, p. 104 | `page_104_shellable` | The boundary complex of every polytope is shellable. |
| Section 5.5, the upper bound theorem for spheres, a theorem of Stanley, p. 104 | `page_104_spheres` | A simplicial complex with `N + 1` vertices whose polyhedron is homeomorphic to the sphere of dimension `d - 1` has at most as many faces of dimension `k` as the cyclic polytope of dimension `d` with `N + 1` vertices. |
| Section 5.5, the g-theorem, pp. 104–105 | `page_105_g_theorem` | A sequence `h_0, …, h_d` is the h-vector of a simplicial polytope of dimension `d ≥ 1` if and only if `h_i = h_{d-i}`, `h_0 = 1`, and the differences `g_0 = 1`, `g_i = h_i - h_{i-1}` for `1 ≤ i ≤ d / 2` are the beginning of an M-sequence, that is, of the numbers of the monomials of degree `i` in a set of monomials that is closed under divisors. In particular the h-vector is unimodal. |
| Section 5.5, face numbers that are not unimodal, p. 105 | `page_105_not_unimodal` | There is a simple polytope of dimension twenty with fewer faces of dimension `7` than faces of dimension `6` and than faces of dimension `8`. So its f-vector is not unimodal. |
| Section 5.6, the Gale transform, p. 108 | `page_108_gale_transform` | Let `a` be a sequence of `n` points in `ℝ^d` that affinely span `ℝ^d`, and let `V ⊆ ℝ^n` be spanned by the rows of the matrix with the columns `(a_i, 1)`. A sequence `g` in `ℝ^(n-d-1)` is a Gale transform of `a` if the rows of the matrix with the columns `g_i` form a basis of the orthogonal complement of `V`. |
| 5.6.1 Observation (i), p. 108 | `observation_5_6_1_i` | The Gale transform is determined up to a linear isomorphism: if `g` is a Gale transform of `a`, then the Gale transforms of `a` in `ℝ^q` are the sequences `L g_1, …, L g_n`, where `L` is a linear automorphism of `ℝ^q`, and `L` is unique. |
| Section 5.6, spaces of values and of dependences, p. 109 | `page_109_values` | The vectors of the values of the affine functions on a sequence of points and the affine dependences of the points form linear subspaces `AffVal(a)` and `AffDep(a)` of `ℝ^n`; they are the spaces `LinVal` and `LinDep` of the lifted points `(1, a_i)`. For a sequence `v` of vectors, `LinVal(v)` consists of the values of the linear functions and `LinDep(v)` of the linear dependences. |
| 5.6.1 Observation (ii), p. 109 | `observation_5_6_1_ii` | Let `n = d + q + 1`. A sequence `g` of `n` vectors in `ℝ^q` is the Gale transform of a sequence that affinely spans `ℝ^d` if and only if it spans `ℝ^q` and `g_1 + ⋯ + g_n = 0`. |
| 5.6.1 Observation (iii), p. 109 | `observation_5_6_1_iii` | Let `g` be a sequence that spans `ℝ^q` and has the sum `0`. If `b` is a Gale transform of `g`, where `g` is interpreted as a sequence of points, and `h` is a Gale transform of `b` in `ℝ^q`, then `h` arises from `g` by a linear isomorphism. |
| Section 5.6, values and dependences are orthogonal, p. 110 | `page_110_orthogonal` | The space `LinDep(v)` is the orthogonal complement of `LinVal(v)`, and conversely; for the vectors `(1, a_i)` this is the statement for `AffDep(a)` and `AffVal(a)`. In particular each of the two spaces determines the other one. |
| 5.6.2 Lemma, p. 110 | `lemma_5_6_2` | If `g` is a Gale transform of the sequence `a`, then `LinVal(g) = AffDep(a)` and `LinDep(g) = AffVal(a)`. Conversely, `g` is a Gale transform of `a` if it spans `ℝ^q` and has one of these two properties. |
| Section 5.6, convex hulls and affine dependences, p. 110 | `page_110_radon_partitions` | Let `I₁` and `I₂` be disjoint sets of indices. The convex hulls of the points with indices in `I₁` and in `I₂` intersect if and only if there is an affine dependence `α ≠ 0` with `{i ∣ α_i > 0} ⊆ I₁` and `{i ∣ α_i < 0} ⊆ I₂`. |
| Section 5.6, vertices and affine dependences, p. 110 | `page_110_extremal` | A point `a_i` of a sequence is extremal, that is, it is not in the convex hull of the points with the other indices, if and only if there is no affine dependence `α` with `{j ∣ α_j > 0} = {i}`. |
| Section 5.6, signs suffice, pp. 110–111 | `page_111_signs` | For two sequences of points with the same index set the affine dependences have the same sign vectors if and only if the values of the affine functions have the same sign vectors. If this holds, then the sequences are combinatorially isomorphic: the same sets of indices belong to the faces of the two convex hulls. |
| 5.6.3 Corollary (i), p. 111 | `corollary_5_6_3_i` | Let `g` be a Gale transform of the points `a_1, …, a_n` in `ℝ^d`. For a set `I` of `d + 1` indices, the points `a_i`, `i ∈ I`, lie in a common hyperplane if and only if the vectors `g_j`, `j ∉ I`, lie in a common linear hyperplane. |
| 5.6.3 Corollary (ii), p. 111 | `corollary_5_6_3_ii` | Let `n = d + q + 1`, and let `g` be a Gale transform in `ℝ^q` of the points `a_1, …, a_n` in `ℝ^d`. No `d + 1` of the points `a_i` lie in a common hyperplane if and only if every `q = n - d - 1` of the vectors `g_j` span `ℝ^q`. |
| 5.6.3 Corollary (iii), p. 111 | `corollary_5_6_3_iii` | Let the points `a_1, …, a_n` affinely span `ℝ^d`, `d ≥ 1`, let `P` be their convex hull, and let `g` be a Gale transform. 1. The points `a_i`, `i ∈ I`, are contained in a common facet of `P` if and only if `0` is in the convex hull of the vectors `g_j`, `j ∉ I`. 2. A set `J` is the set of all indices of the points on some face of `P` if and only if it is the set of all indices or `0` is in the relative interior of the convex hull of the `g_j`, `j ∉ J`. 3. If `P` is simplicial and the `a_i` are in convex position, then a set `J` that does not contain all indices spans a face of `P` if and only if `0` is in the convex hull of the `g_j`, `j ∉ J`. |
| 5.6.3 Corollary (iv), p. 111 | `corollary_5_6_3_iv` | The points `a_i` form a convex independent set if and only if there is no oriented linear hyperplane that has exactly one of the vectors `g_j` of the Gale transform on its positive side. |
| Section 5.6, positive multiples, p. 112 | `page_112_positive_multiples` | If the vectors of a sequence `g` are multiplied by positive numbers `t_i`, then the sets of the sign vectors of `LinVal` and of `LinDep` do not change. |
| Section 5.6, existence and signs of affine Gale diagrams, p. 112 | `IsAffineDiagram`, `page_112_affine_gale_diagrams` | 1. Every sequence of nonzero vectors has an affine diagram in some hyperplane `h`. 2. The sign vectors of `AffDep(b, σ)`, the set of all `α` with `∑ σ_i α_i b_i = 0` and `∑ σ_i α_i = 0`, are those of `LinDep(g)`. 3. The sign vectors of `AffVal(b, σ)`, the set of all `(σ_1 f(b_1), …, σ_n f(b_n))` for affine functions `f`, are those of `LinVal(g)`. |
| 5.6.4 Proposition, p. 113 | `proposition_5_6_4` | Let `(b, σ)` be an affine Gale diagram, in a hyperplane `h`, of the points `a_1, …, a_n`, which affinely span `ℝ^d`, `d ≥ 1`. 1. The points `a_i`, `i ∈ I`, lie in a common facet of the convex hull if and only if the convex hulls of `{b_j ∣ j ∉ I, σ_j = 1}` and of `{b_j ∣ j ∉ I, σ_j = -1}` intersect. 2. Let `h` have dimension at least one. The points `a_i` are in convex position if and only if for every oriented hyperplane in `h` the number of the positive points `b_j` on its positive side plus the number of the negative points `b_j` on its negative side is at least two. The oriented hyperplanes are given by the affine functions that are not constant on `h`. |
| Section 5.6, special points, p. 113 | `page_113_special_points` | The vector `g_i` of the Gale transform is zero if and only if `a_i` is not in the affine hull of the other points of the sequence. |
| Section 5.6, nine points without rational coordinates, p. 113 | `page_113_nine_points` | There are nine distinct points in the plane, not all on a line, such that no nine distinct points with rational coordinates have the same collinear triples. |
| Section 5.6, a nonrational polytope, pp. 113–114 | `page_113_nonrational_polytope` | There is a polytope of dimension eight with twelve vertices such that no polytope with an isomorphic face lattice has all its vertices with rational coordinates. |
| Exercise 5.6.4, polytopes with `d + 2` vertices, p. 115 | `exercise_5_6_4` | There are `⌊d ^ 2 / 4⌋` combinatorial types of polytopes of dimension `d` with `d + 2` vertices, and `⌊d / 2⌋` of them are types of simplicial polytopes. The number of the simple types, which the exercise also asks for, is not stated. |
| Section 5.7, the Voronoi diagram, p. 115 | `page_115_voronoi_diagram` | The region of `p_i` consists of the points `x` with `dist x p_i ≤ dist x p_j` for all `j`. The regions cover the space, and for different points their interiors are disjoint. |
| 5.7.1 Observation, the regions of a Voronoi diagram, p. 116 | `observation_5_7_1` | The region of a point in the Voronoi diagram of `n` points is the intersection of `n - 1` half-spaces, and it is a convex polyhedron with at most `n - 1` facets. |
| Section 5.7, the faces of a Voronoi diagram, p. 115 | `page_116_faces` | The nonempty faces of the region of `p_i` are the nonempty intersections of regions, the region of `p_i` among them; there are finitely many. |
| Section 5.7, Voronoi diagrams in the plane, p. 116 | `page_116_plane` | The Voronoi diagram of `n` points in the plane has at most `16 (n + 4)` regions, edges and vertices together. |
| 5.7.2 Proposition, p. 118 | `proposition_5_7_2` | For the hyperplane `e(p)` with the equation `t = 2 ⟨p, x⟩ - ‖p‖²` the point `(x, ‖x‖²)` of the paraboloid lies on or above `e(p)`, at the vertical distance `dist(x, p)²`; it lies on `e(p)` only for `x = p`. |
| 5.7.3 Corollary, p. 119 | `corollary_5_7_3` | The regions of the Voronoi diagram are the projections of the facets of the polyhedron of the points on or above all hyperplanes `e(p_i)`. The projection is an isomorphism from the poset of the nonempty proper faces of the polyhedron onto the poset of the faces of the diagram, and it keeps the dimensions. |
| 5.7.4 Corollary, p. 119 | `corollary_5_7_4` | The Voronoi diagram of `n ≥ 1` points in `ℝ^d` has at most `2^{d+2} C(n+d+2, ⌈d/2⌉)` faces, and at most `C_d n^{⌈d/2⌉}` with `C_d = 2^{d+2} (d+3)^{⌈d/2⌉}`. |
| Section 5.7 and Exercise 5.7.2, the order is attained, p. 119 | `page_119_lower_bound` | For `d ≥ 1` and `n ≥ d + 1` there are `n` points in `ℝ^d` whose Voronoi diagram has at least `(n/(4(d+1)))^{⌈d/2⌉}` vertices. |
| Section 5.7, the Delaunay triangulation, pp. 117 and 120 | `page_120_delaunay` | The cells of the Delaunay subdivision are the sets of points on the boundary of a ball that has all other points outside. It is dual to the Voronoi diagram, and it is a triangulation if at most `d + 1` points are always affinely independent and no `d + 2` points lie on a sphere. For the plane see also `page_121_local_flips`: there it is enough that the points are different and not all on a line and that no four lie on a circle. |
| Section 5.7, the farthest-point Voronoi diagram, p. 120 | `page_120_farthest_point` | The faces of the farthest-point diagram are the projections of the nonempty proper faces of the polyhedron of the points on or below all hyperplanes `e(p_i)`. For `d ≥ 1` the nonempty regions are unbounded, and the region of `p_i` is nonempty if and only if `p_i` is a vertex of the convex hull. |
| Section 5.7, optimality of the Delaunay triangulation, p. 120 | `page_120_optimality` | For points in the plane that do not lie on a line and of which no four lie on a circle: among the triangulations with all points as vertices, the Delaunay triangulation has the greatest smallest angle and the smallest greatest circumradius. |
| Section 5.7, local flips, p. 121 | `page_121_local_flips` | For points in the plane in general position a flip in a triangulation is improving if it lowers the piecewise linear function with the values `‖p_i‖²`. Every triangulation other than the Delaunay triangulation admits an improving flip, and every sequence of improving flips is finite, so it ends with the Delaunay triangulation. |
| Section 5.7, power diagrams, p. 121 | `page_121_power_diagrams` | The projection of every intersection of finitely many nonvertical upper half-spaces of `ℝ^{d+1}` is a power diagram in `ℝ^d`. The section of a power diagram by an affine subspace, for instance by a hyperplane, is a power diagram. |
| Section 5.7, Voronoi diagrams of higher order, p. 122 | `page_122_higher_order` | For a set `T` of `k` of the `n` points and `i ∈ T` let `Φ(T, i)` be the set of the points of `e(p_i)` that lie on or below the other hyperplanes of `T` and on or above the remaining ones. The region of `T` is the union of the projections of the sets `Φ(T, i)`, `i ∈ T`; these sets, for all `T`, form the surface of level `n - k`. If a point of `Φ(T, i)` satisfies all conditions strictly, then `Φ(T, i)` is a closed facet of level `n - k`. The interior of the region is the projection of one cell of level `n - k`. The cases `k = 1` and `k = n - 1` are the Voronoi diagram and the farthest-point diagram. |
| Section 5.7 and Exercise 5.7.6, minimum spanning trees, p. 122 | `page_122_spanning_tree` | A finite nonempty family of points in `ℝ^d` has a spanning tree of the smallest total length. For different points the ends of each edge of such a tree form a cell of the Delaunay subdivision. |

**Not formalized:** the dual pair of the dodecahedron and the icosahedron (p. 90); drawings of planar graphs by
touching disks, cage representations, drawings by rubber bands and on small grids, the examples for the Hirsch
conjecture, the randomized simplex algorithm, the size of integral realizations, and polytopes of dimension four
(pp. 92–94); the results on convex hulls of random points (pp. 96, 99); the realization of simplicial complexes
by points of the moment curve (p. 99); the upper bound theorem for Eulerian pseudomanifolds and the strong form
of Kalai (pp. 103–104); that the face numbers of simple polytopes are unimodal up to dimension 19 (p. 105);
algorithms, polytopes with more faces of intermediate dimension than vertices and facets, the flag vector, the
metric cone (pp. 101, 105–107); the criteria for spanned hyperplanes and for `0` in the convex hull of signed
vectors (p. 110); applications of Voronoi diagrams and α-complexes (pp. 116–117, 122); that the Delaunay
triangulation maximizes the sum of the inradii (p. 120); Voronoi diagrams for other distance functions and other
sites, abstract Voronoi diagrams, diagrams with multiplicative weights, and the bound of Lee for diagrams of
higher order in the plane (pp. 121–122); the exercises that are not in the table.

### Chapter 6: Number of faces in arrangements

Faces of arrangements of hyperplanes, zonotopes, pseudolines and oriented matroids.

| Item | Lean | Statement |
| --- | --- | --- |
| Section 6.1, zonotopes, pp. 125, 129 | `page_129_zonotopes` | Let `v_1, …, v_n` be vectors in `ℝ^d`. The nonempty faces of the zonotope `{∑ i, c_i v_i ∣ 0 ≤ c_i ≤ 1}` correspond to the faces of the arrangement of the forms `φ ↦ φ (v_i)`, and the inclusion is reversed: the face of `σ` is contained in the face of `τ` if and only if `τ` arises from `σ` by replacing some signs by `0`. |
| Section 6.1, sign vectors, p. 126 | `page_126_sign_vectors` | A face of an arrangement is determined by its sign vector: it is the intersection of the hyperplanes `f_i = 0` with `σ_i = 0` and of the open half-spaces `f_i > 0` with `σ_i = 1` and `f_i < 0` with `σ_i = -1`. Every point lies in exactly one face. The closure of a face is given by the corresponding weak inequalities. |
| Section 6.1, definition of the faces, p. 126 | `page_126_faces` | The components of a flat `X` of the arrangement without the hyperplanes that do not contain `X` are the sets of the points with a given sign vector; their dimension is that of `X`, and every point lies in one of them. |
| 6.1.1 Proposition, p. 127 | `proposition_6_1_1` | An arrangement of `n` hyperplanes in `ℝ^d` is simple if any `k ≤ d` of the hyperplanes meet in a flat of dimension `d - k` and more than `d` of them have no common point. A simple arrangement of `n` hyperplanes in `ℝ^d` has `Φ_d(n) = ∑ i ≤ d, C(n, i)` cells, that is, components of the complement of the hyperplanes. |
| Section 6.1, simple arrangements, p. 127 | `page_127_simple` | An arrangement of `n ≥ d` hyperplanes in `ℝ^d` is simple if and only if any `d` of them meet in exactly one point and no `d + 1` have a common point. |
| Section 6.1, vertices, p. 127 | `page_127_vertices` | In a simple arrangement any `d` hyperplanes determine one vertex, which lies on no other hyperplane; there are `C(n,d)` vertices. |
| Section 6.1, the recurrence, p. 128 | `page_128_recurrence` | If a hyperplane that does not contain the flat `E` is added, then the number of cells in `E` increases by the number of cells in the intersection of `E` with this hyperplane. Accordingly `Φ_d(n) = Φ_d(n-1) + Φ_{d-1}(n-1)`. |
| 6.1.1, second proof, p. 128 | `page_128_second_proof` | For a height that has different values at the vertices, `n ≥ d + 1`: a cell on which the height is bounded from below has a unique lowest point, a vertex; every vertex is the lowest point of exactly one cell; the other cells are those that meet a horizontal hyperplane below all vertices, and their number is `Φ_{d-1}(n)`. |
| Section 6.1, number of all faces, p. 128 | `page_128_all_faces` | A simple arrangement of `n` hyperplanes in `ℝ^d` has `∑_{i ≤ d} 2^i C(n,i) ≤ (2n+1)^d` faces. |
| Section 6.1, arrangements that are not simple, p. 128 | `page_128_nonsimple` | For every `k`, simple arrangements have the largest number of `k`-faces among all arrangements of `n` hyperplanes in `ℝ^d`; every arrangement can be moved into a simple one by arbitrarily small changes. |
| Exercise 6.1.1, p. 129 | `exercise_6_1_1` | A simple arrangement of `n` hyperplanes in `ℝ^d` has `C(n,d-k) Φ_k(n-d+k)` faces of dimension `k`; for `d = 3` these are `C(n,2)(n-1)` edges and `n(C(n-1,0) + C(n-1,1) + C(n-1,2))` faces of dimension two. |
| Section 6.1, central and affine arrangements, p. 129 | `page_129_central` | A hyperplane `φ = 1` of `ℝ^{d+1}` meets exactly the faces of a central arrangement that contain points with `φ > 0`, and the dimension decreases by one; every affine arrangement in this hyperplane comes from exactly one central arrangement. |
| Section 6.2, arrangements of arbitrary sets, p. 130 | `page_130_arrangement`, `page_130_hyperplanes` | The faces of the arrangement of sets `A_1, …, A_n` are the maximal connected sets whose points lie in the same sets `A_i`; they form a partition of the space. For hyperplanes they are the faces defined by sign vectors. |
| Section 6.2, arrangements of segments, p. 130 | `page_130_segments` | The cells of the arrangement of `n` segments in the plane are the connected components of the complement of their union. If two segments have exactly one common point, it is a vertex. There are at most `4n² + 3n + 1` faces of all dimensions together, and at most `C(n, 2) + n + 1` of them are cells. |
| 6.2.1 Theorem, number of sign patterns, p. 131 | `theorem_6_2_1` | For `n ≥ d` real polynomials of degree at most `D ≥ 1` in `d` variables the arrangement of the zero sets has at most `(48e·Dn/d)^d` faces; the number of sign patterns is at most the number of faces and at most `(32e·Dn/d)^d`. |
| Section 6.2, the bound for fixed d and D, p. 131 | `page_131_faces` | For `n ≥ 1` and arbitrary `d` the arrangement of the zero sets has at most `(48e·Dn)^d` faces. |
| Section 6.2, the theorem of Szemerédi and Trotter for pseudolines, p. 132 | `page_132_pseudoline_incidences` | Let `γ_1, …, γ_n` be injective continuous curves in the plane, any two of which have at most one common point. Then there are at most `2^(5/3) (m n)^(2/3) + 4 m + n` incidences between the curves and `m` points. |
| Section 6.2, arrangements of pseudolines, p. 132 | `page_132_pseudolines` | Let `n` continuous functions `ℝ → ℝ` be given such that the graphs of any two of them have exactly one common point and cross there. Then there is exactly one numbering, that from bottom to top on the left, with which they form an arrangement of pseudolines `IsPseudolineArrangement`. |
| Section 6.2, vertices, edges and cells of an arrangement of pseudolines, p. 132 | `page_132_numbers` | An arrangement of `n` pseudolines has at most `C(n, 2)` vertices, `n²` edges and `C(n, 2) + n + 1` cells, and a simple one has exactly these numbers. For every `n` there are `n` lines that form a simple arrangement, so the maximal numbers are the same as for lines. |
| Section 6.2, wiring diagrams, p. 133 | `page_133_wiring_diagram`, `page_133_exchanges` | Every arrangement of pseudolines is affinely isomorphic to one by polygonal lines that are horizontal, at the height given by the number of the pseudolines below, outside small disjoint neighbourhoods of the crossings, where different crossings have different abscissas. For a simple arrangement two neighbouring pseudolines are exchanged at each crossing, and the order of all other pairs stays the same. |
| Section 6.2, affine isomorphism, p. 133 | `page_133_isomorphism` | Two arrangements are affinely isomorphic if every pseudoline meets the others in the same order, coinciding crossings included. For `i < j < k` the crossing of `i, k` is between those of `i, j` and of `j, k`, or all three coincide, and it suffices to compare the crossings of `i, j` and of `i, k` for all `i < j < k`. |
| Section 6.2, isomorphic arrangements and homeomorphisms, p. 133 | `page_133_homeomorphism` | Two arrangements of pseudolines are affinely isomorphic if and only if there is a homeomorphism of the plane that maps the points above, on and below each pseudoline to the points above, on and below the corresponding one. |
| Section 6.2, the example with five pseudolines, p. 133 | `page_133_example` | The five orders of the crossings that the book gives for its example are realized by five lines with integer coefficients. |
| Section 6.2, an arrangement of nine pseudolines that is not stretchable, p. 134 | `page_134_not_stretchable` | There is an arrangement of nine pseudocircles in the sphere, that is, of nine pseudolines in the projective plane, that no homeomorphism of the sphere carries to an arrangement of great circles. In its oriented matroid exactly the eight triples of `pappusTriples` are dependent. |
| Section 6.2, the number of simple arrangements of pseudolines, pp. 134–135 | `page_134_simple_arrangements` | For `n ≥ 5` there are at least `2^{n²/81}` affine isomorphism classes of simple arrangements of `n` pseudolines, and at least `2^{m²}` if `5m ≤ n`. |
| Section 6.2, number of cells, p. 135 | `page_135_cells` | The complement of the zero sets of `n ≥ d` real polynomials of degree at most `D ≥ 1` in `d` variables has at most `(32e·Dn/d)^d` components. |
| Section 6.2, the number of arrangements of lines, p. 135 | `page_135_line_arrangements` | There are at most `n^{18n}` affine isomorphism classes of arrangements of `n` lines, simple or not. The class of the lines `y = a_i x + b_i` with decreasing slopes is determined by the signs of `(b_k - b_i)(a_i - a_j) - (b_j - b_i)(a_i - a_k)` for `i < j < k`. |
| Section 6.2, most arrangements are not stretchable, p. 135 | `page_135_nonstretchable` | The proportion of the stretchable classes among the affine isomorphism classes of simple arrangements of `n` pseudolines tends to `0`, and so does the proportion among all classes. For all large `n` there are simple arrangements of `n` pseudolines that are not stretchable. |
| Section 6.2, zero patterns, p. 136 | `page_136_zero_patterns` | `n` polynomials of degree at most `D` in `d` variables over a field have at most `C(Dn+d, d)` zero patterns. |
| Section 6.2, oriented matroids, p. 137 | `page_137_oriented_matroid` | A set of sign vectors is the set of the covectors of an oriented matroid if and only if it contains `0` and is closed under negation, composition and elimination. |
| Section 6.2, the representation theorem, a theorem of Lawrence, p. 137 | `page_137_representation` | Every oriented matroid of rank `n + 1` without loops and parallel elements comes from an essential arrangement of pseudospheres in the unit sphere of `ℝ^(n+1)`, unique up to homeomorphisms of the sphere. With loops and parallel elements there is a representation in which pseudospheres may coincide or be the whole sphere. |
| Section 6.2, the oriented matroids of a sequence of vectors, p. 137 | `page_137_vector_configurations` | Let `v` be a sequence of `n` vectors that spans `ℝ^r`. The sign vectors of the values `(f(v_1), …, f(v_n))` of the linear functions `f` are the covectors of an oriented matroid of rank `r`, and the sign vectors of the linear dependences of `v` are the covectors of an oriented matroid of rank `n - r`. |
| Exercise 6.2.1, p. 139 | `exercise_6_2_1` | `n` real polynomials of degree at most `D` in one variable have at most `2nD + 1` sign patterns. |
| Section 6.2, the encoding of simple arrangements of pseudolines by matrices, a theorem of Felsner, p. 139 | `page_139_encoding` | Let the entry in row `i` and column `j` of a matrix be `1` if the `j`-th crossing from the left on the pseudoline `i` is with a pseudoline of larger number, and `0` otherwise. Two simple arrangements of `n` pseudolines are affinely isomorphic if and only if their matrices are equal. |
| Section 6.2, an upper bound for the number of arrangements of pseudolines, p. 139 | `page_139_number_of_classes` | There are at most `2^{(n-1)²}`, hence at most `2^{n²}`, affine isomorphism classes of arrangements of `n` pseudolines, simple or not, and at most `∏_{i<n} C(n-1, i)` classes of simple arrangements. For `n ≥ 5` there are at least `2^{n²/81}` classes of simple arrangements. |
| Section 6.3, definition of the level, p. 141 | `page_141_level` | The level of a point is the number of the hyperplanes that contain a point strictly below it on the same vertical line. It is constant on every face, and a point of the closure of a face has at most the level of the face. |
| Section 6.3, vertices of level 0, p. 141 | `page_141_level_zero` | An arrangement of `n` nonvertical hyperplanes in `ℝ^D`, `D ≥ 1`, has at most `2 C(n, ⌊D/2⌋)` vertices of level `0`. |
| 6.3.1 Theorem, Clarkson's theorem on levels, p. 141 | `theorem_6_3_1` | An arrangement of `n` nonvertical hyperplanes in `ℝ^D`, `D ≥ 1`, simple or not, has at most `6 C(n, ⌊D/2⌋) (k+1)^⌈D/2⌉ ≤ 6 n^⌊D/2⌋ (k+1)^⌈D/2⌉` vertices of level at most `k`. |
| 6.3.1 Theorem, tightness, p. 141 | `page_141_tightness` | For `D ≥ 1` and every `n` there is a simple arrangement of `n` nonvertical hyperplanes in `ℝ^D` that has, for all `0 ≤ k ≤ n-D`, at least `c n^⌊D/2⌋ (k+1)^⌈D/2⌉` vertices of level at most `k`. The constant is `c = 1/((D+1)^⌊D/2⌋ 2^⌈D/2⌉ ⌊D/2⌋! ⌈D/2⌉!)`, and the arrangement does not depend on `k`. |
| Section 6.3, an arrangement with known numbers of vertices of all levels, p. 141 | `page_141_numbers_of_levels` | For `D ≥ 1`, `a = ⌊D/2⌋`, `b = ⌈D/2⌉` and every `n` there is a simple arrangement of `n` nonvertical hyperplanes in `ℝ^D` with exactly `C(k+b-1, k) C(n-D-k+a, a)` vertices of level `k`, for all `0 ≤ k ≤ n-D`. |
| 6.3.1 for d = 2, p. 142 | `page_142_plane` | `n` nonvertical lines in the plane have at most `3(k+1)n` vertices of level at most `k`. |
| Inequality (6.2), p. 144 | `formula_6_2` | In a simple arrangement of `n` nonvertical hyperplanes in `ℝ^D`, for `D ≤ r ≤ n`, the number of vertices of level at most `k` times `C(n-D-k, r-D)/C(n, r)` is at most the largest number of vertices of level `0` for `r` of the hyperplanes, which is at most `2 C(r, ⌊D/2⌋)`. |
| 6.3.2 Lemma, p. 144 | `lemma_6_3_2` | For `d ≥ 1`, `1 ≤ k ≤ n/(2d) - 1` and `r = ⌊n/(k+1)⌋`: `2d ≤ r ≤ n/2` and `C(n-d-k, r-d)/C(n, r) ≥ e⁻¹ 2^{-d} (k+1)^{-d}`. |
| Section 6.3, all faces of level at most k, p. 145 | `page_145_all_faces` | An arrangement of `n ≥ 1` nonvertical hyperplanes in `ℝ^D`, `D ≥ 1`, simple or not, has at most `6·3^D n^⌊D/2⌋ (k+1)^⌈D/2⌉` faces of level at most `k`, of all dimensions together. |
| Section 6.3, the level k as a surface, p. 145 | `page_145_level_surface` | For `k < n` the boundary of the set of the points of level at most `k` meets every vertical line in exactly one point, whose height depends continuously on the line. It lies in the union of the hyperplanes, and with a point of a face it contains the closure of the face. |
| Section 6.4, definition of the zone, p. 146 | `page_146_zone` | Whether a face sees a set `G` does not depend on the point of the face. If the hyperplanes and the hyperplane `g = 0` are in general position, a face belongs to the zone of `g = 0` if and only if `g = 0` contains a point on the same side as the face of all hyperplanes that do not contain the face. |
| 6.4.1 Theorem, the zone theorem, p. 146 | `theorem_6_4_1` | In an arrangement of `n ≥ 1` hyperplanes in `ℝ^d`, simple or not, the zone of a hyperplane, which may belong to the arrangement, has at most `24^d (d-1)! n^{d-1}` faces, of all dimensions together. |
| Section 6.4, cells of the zone, p. 147 | `page_147_cells` | The cells that meet a hyperplane in `ℝ^{d+1}` are the cells of the arrangement induced in it, at most `C(n, 0) + ⋯ + C(n, d)`. In general position these are all cells of the zone; in every arrangement the zone has at most twice this number of cells. |
| 6.4.1 for d = 2, p. 147 | `page_147_plane` | The zone of a line in general position to `n` lines has at most `5n` edges. For arbitrary `n` lines, the cells that meet a line have at most `5n` edges, the sum of the numbers of their edges is at most `10n`, and the zone of a line has at most `10n` edges. |
| Section 6.4, deletion of a random hyperplane, pp. 148–149 | `page_149_deletion` | In general position in `ℝ^{d+1}`, the number of the `(k+1)`-faces of the zone outside of a hyperplane `h` is at most the number of the `(k+1)`-faces of the zone without `h` plus the number of the `k`-faces of the zone in the arrangement induced in `h`. If the zone has `N` faces of dimension `k+1`, the sum of the first number over all `h` is `(n-(d-k)) N`. |
| Section 6.4, recurrence, p. 149 | `page_149_recurrence` | If `k ≤ d-2` and `((n-k)/n) F(n) ≤ F(n-1) + C n^{d-2}` for all `n > k`, then `F(n) ≤ C' n^{d-1}` for all `n ≥ 1`, with a constant `C'`. |
| Section 6.4, vertices and edges, p. 150 | `page_150_vertices` | In general position in `ℝ^d`, the zone has at most twice as many vertices as `2`-faces if `d ≥ 3`; if `n ≥ d`, it has at most `2d` times as many edges as vertices and at most `3^d` times as many faces as vertices. |
| Section 6.4, the zone of a segment and single cells, p. 150 | `page_150_zone_of_segment` | Let `K(n)` be the largest number of vertices and edges on the boundary of a cell in an arrangement of `n` segments in the plane. The zone of a segment in such an arrangement has at most `K(2n)` vertices and edges. The zone of a point of a cell consists of this cell and of the vertices and edges on its boundary, so the largest number of vertices and edges in a zone is between `K(n)` and `K(2n)`. |
| Section 6.5, blocks of tails, p. 154 | `page_154_blocks` | Among `n` tosses of a coin that shows heads with probability `p` there are no `k` consecutive tails with probability at most `(1 - (1 - p)^k)^⌊n/k⌋`. |
| Section 6.5, two-level decomposition, p. 154 | `page_154_refinement` | Each simplex `Δ` of a family with excess `t_Δ > 1` is covered by simplices whose interiors meet at most the fraction `1/t_Δ` of the hyperplanes through the interior of `Δ`. Then the union of the family is a union of simplices whose interiors meet at most `n/r` hyperplanes; `Δ` contributes one simplex if `t_Δ ≤ 1`, and otherwise at most `C(4^(d+1), d+1)` for each member of its covering. |
| 6.5.1 Lemma, suboptimal cutting lemma, abstract form, p. 155 | `lemma_6_5_1_abstract` | Under (C0)–(C3) for every `u ≥ 1` some `S ⊆ V` has at most `K (u log(u+1))^k` regions, each in conflict with at most `n/u` elements of `V`; `K` depends only on the constants in the axioms. |
| 6.5.1 Lemma, suboptimal cutting lemma, p. 155 | `lemma_6_5_1` | For every finite set of lines in the plane and every `u ≥ 1` there is a `1/u`-cutting with at most `K(u log(u+1))²` generalized triangles, with `K = 1200`. |
| 6.5.2 Proposition, regions with large excess are rare, abstract form, p. 156 | `proposition_6_5_2_abstract` | Under (C0)–(C3), for `1 ≤ r ≤ n/2`, `p = r/n` and `t ≥ 0`, the expected number of regions with at least `t n/r` conflicts is at most `C 2^(-t) r^k`, with `C = 8 m! 4^m A ((k+1)^k + 1)`. |
| Section 6.5, definition of the vertical decomposition, p. 156 | `page_156_vertical_decomposition` | From each vertex of the arrangement of the lines in `S` the vertical segments upwards and downwards are drawn until they meet another line, or to infinity. The regions are the closures of the components of the rest of the plane. |
| Section 6.5, the regions are trapezoids, p. 156 | `page_156_trapezoids` | The regions are generalized trapezoids, whose lower and upper sides lie on lines of `S`. They cover the plane, they have disjoint interiors, and each of them is the union of at most two generalized triangles with disjoint interiors. |
| 6.5.2 Proposition, trapezoids with large excess are rare, p. 156 | `proposition_6_5_2` | Let `n` lines in general position be given, `1 ≤ r ≤ n/2`, `t ≥ 0`, and let `S` be a random sample with probability `r/n`. The expected number of the trapezoids for `S` that meet at least `t n/r` lines in their interiors is at most `C 2^(-t) r²`, with `C = 737280`. |
| Section 6.5, the sample in the proof of 6.5.1, p. 156 | `page_156_good_sample` | For lines in general position and `u ≥ 1` some set `S` of the lines has a vertical decomposition with at most `K(u log(u+1))²` trapezoids, each of which meets at most `n/u` lines in its interior. |
| Section 6.5, average of the excess, p. 157 | `page_157_excess_average` | The expected sum of `max(1, t_Δ^c)` over the regions of the sample is at most a constant times `r^k`. |
| Section 6.5, the cutting lemma in the plane, p. 157 | `page_157_cutting_lemma` | 4.5.3 as the case `d = 2` of 6.5.3, for families of lines. |
| Section 6.5, the defining set of a trapezoid, p. 157 | `page_157_defining_set` | `D(Δ)` consists of the lines that meet `Δ`, but not its interior. If `Δ` has a vertex, then these are the lines through at least one vertex of `Δ`. |
| Section 6.5, inequality (6.4), p. 158 | `page_158_expected_size` | Under (C3) the expected number of regions is at most `A ((k+1)^k + 1) r^k`. |
| Section 6.5, (C0)–(C3) in the plane, p. 158 | `page_158_axioms` | For the vertical decompositions `𝒯(S)` of lines in general position, with the lines `I(Δ)` that meet the interior of `Δ`: `∣D(Δ)∣ ≤ 4`, and at most 23 trapezoids have a given defining set; `Δ` belongs to `𝒯(S)` if and only if `D(Δ) ⊆ S` and `I(Δ) ∩ S = ∅`, for the trapezoids that occur for some set; `∣𝒯(S)∣ ≤ 3 C(∣S∣, 2) + ∣S∣ + 1`. |
| Section 6.5, probability of a region, p. 159 | `page_159_probability` | A region `Δ` occurs for the sample `S` with probability `p^∣D(Δ)∣ (1 - p)^∣I(Δ)∣`. |
| Section 6.5, definition of the bottom-vertex triangulation, p. 160 | `bottomOrder`, `page_160_bottom_vertex_simplices` | The lowest vertex is the one with the smallest last coordinate; ties are broken by the other coordinates. The simplices for a polytope `P` of dimension `n + 1` are the cones with the lowest vertex `v` as apex over the simplices for the facets that do not contain `v`. The only simplex for a segment is the segment. |
| Section 6.5, the bottom-vertex triangulation is a triangulation, p. 160 | `page_160_bottom_vertex_triangulation` | The simplices cover `P`, their vertices are affinely independent vertices of `P`, and two simplices or faces of simplices meet in the convex hull of their common vertices. So they form a simplicial complex whose space is `P` and whose vertices are the vertices of `P`. |
| 6.5.3 Theorem, cutting lemma for arbitrary dimension, p. 160 | `theorem_6_5_3` | For every `d` there is a constant `C`, such that for every family of `n` hyperplanes in `ℝ^d` and every `r ≥ 1` the space is covered by at most `C r^d` generalized simplices, that is, intersections of `d + 1` closed half-spaces, with disjoint interiors, and the interior of each of them meets at most `n/r` of the hyperplanes. |
| Section 6.5, triangulated arrangements, pp. 160–161 | `page_160_cells` | For hyperplanes in general position in a box, the simplices for a subset `S` are those of the bottom-vertex triangulations of the cells of the arrangement of `S` in the box; they cover the box and have disjoint interiors. |
| Section 6.5, (C0)–(C3) in dimension d, pp. 160–161 | `page_161_axioms` | For this triangulation, with the hyperplanes `I(Δ)` that meet the interior of a simplex and the hyperplanes `D(Δ)` that contain a vertex of it: `∣D(Δ)∣ ≤ d(d+3)/2`, the number of the simplices with a given `D(Δ)` is bounded, `Δ` belongs to the triangulation for `S` if and only if `D(Δ) ⊆ S` and `I(Δ) ∩ S = ∅`, for the simplices that belong to the triangulation for some set, and there are at most `C(∣S∣^d + 1)` simplices for `S`. |
| Section 6.5, optimal cuttings from the axioms, p. 161 | `page_161_optimal_cuttings` | If a scheme with (C0)–(C3) consists of `d`-dimensional simplices that cover a set `Y` contained in the closure of its interior, then `Y` is covered by at most `K r^k` simplices whose interiors meet at most `n/r` hyperplanes each. |
| Section 6.5, bounds for the expected size, p. 161 | `page_161_expected_size` | 6.5.2 with a bound `B max(1, qn)^κ` for the expected number of regions, for all probabilities `q ≤ 1/2`, in place of (C3); `κ ≥ 0` is a real number. |
| Exercise 6.5.1, the longest run of tails, p. 163 | `exercise_6_5_1` | Among `n` tosses of a fair coin `k` consecutive tails occur with probability at least `1/2` if `k 2^k ≤ n`, and less than `1/2` if `k ≥ 1` and `2^k > 2n`. For `k = ⌊(log₂ n)/2⌋`, `n ≥ 4`, they do not occur with probability at most `exp(-√n/log₂ n)`. |
| Exercise 6.5.2(a), (b), moments of the size of a sample, p. 163 | `exercise_6_5_2a`, `exercise_6_5_2b` | `E∣S∣² = p² n(n-1) + pn`, and `E(∣S∣ + a)^d ≤ (np + d + a)^d` for `a ≥ 0`. |
| Exercise 6.5.3, binomial moments, p. 163 | `exercise_6_5_3` | `E C(∣S∣, d) = p^d C(n, d)`, and `E∣S∣^d ≤ 2^d (np)^d` for `np ≥ d`. |
| Exercise 6.5.4, triangulations of simple polytopes, p. 163 | `exercise_6_5_4` | The bottom-vertex triangulation of a simple polytope of dimension `n` with `f_0` vertices has at most `n!·f_0` simplices. |

**Not formalized:** the explicit sums in the bounds of pp. 131 and 135; sign patterns on a variety (p.
135); arrangements of pseudolines in the projective plane and their isomorphism (pp. 133–134); that
arrangements of at most eight pseudolines are stretchable, and a simple arrangement of nine pseudolines
that is not (p. 134); the complexity of stretchability (p. 135); the extension of arrangements of
pseudolines to topological planes (p. 136); the quoted results on realizations (pp. 138–139); the quoted
exact bounds (p. 145); the zones of flats of lower dimension and of varieties, and the other quoted
bounds for zones and single cells (pp. 150–152); the examples in which a random sample or an arbitrary
triangulation does not give a `1/r`-cutting (pp. 153–156); the weaker form of (C2) and the quoted
decompositions for algebraic surfaces (pp. 162–163); the exercises that are not in the table.

### Chapter 7: Lower envelopes

Davenport–Schinzel sequences, lower envelopes of segments and of curves in the plane, algebraic surface patches and minimization diagrams, and semialgebraic sets.

| Item | Lean | Statement |
| --- | --- | --- |
| Section 7.1, vertices and pieces, p. 165 | `page_165_vertices` | For `n` segments that are not vertical and of which any two have at most one common point, at most `3 σ(n)` points of the lower envelope belong to at least two of the segments. |
| Section 7.1, the edges and the vertices of a cell, p. 165 | `page_165_edges_of_cell` | If the boundary of a cell of `n` segments in the plane contains `v` vertices, then it contains at most `3 (v + 2n)` edges. |
| Section 7.1, the lower envelope of segments, p. 166 | `page_166_lower_envelope` | `σ(n)` is the largest number of pieces of the lower envelope of `n` segments that are not vertical: the largest length of a sequence of indices such that adjacent indices are different and there are points `x_1 < … < x_ℓ` for which the segment with the `k`-th index is the only lowest one above `x_k`. |
| Section 7.1, Davenport–Schinzel sequences, p. 166 | `page_166_davenport_schinzel` | A sequence is a Davenport–Schinzel sequence of order `s` if and only if adjacent terms are different and there are no symbols `a ≠ b` and `s + 2` increasing indices with the terms `a, b, a, b, …`. |
| Section 7.1, lower envelopes of curves, p. 166 | `page_166_curves` | For continuous functions on the line of which any two have at most `s` common points, the sequence of the indices along the lower envelope is a Davenport–Schinzel sequence of order `s`. |
| Section 7.1, partially defined functions, p. 167 | `page_167_partial_functions` | For continuous functions on intervals of which any two have at most `s` common points, the sequence of the indices along the lower envelope is a Davenport–Schinzel sequence of order `s + 2`. |
| Section 7.1, lower envelopes of segments, p. 167 | `page_167_segments` | The sequence of the indices along the lower envelope of segments that are not vertical is a Davenport–Schinzel sequence of order `3`. The segments may overlap. |
| Section 7.1 and Exercise 7.1.3, the numbers `λ_s(n)`, p. 167 | `page_167_finite` | The largest length `λ_s(n)` of a Davenport–Schinzel sequence of order `s` over `n` symbols exists, and `λ_s(n) ≤ 1 + s C(n, 2)`. |
| Section 7.1, monotonicity of `λ_s(n)`, p. 167 | `page_167_monotone` | `λ_s(n)` is monotone in `n` and in `s`, and `λ_s(m) + λ_s(n) ≤ λ_s(m + n)` for `s ≥ 1`. |
| Section 7.1 and Exercise 7.1.2, the orders `1` and `2`, p. 167 | `page_167_orders_one_two` | `λ_1(n) = n`, and `λ_2(n) = 2 n − 1` for `n ≥ 1`. |
| 7.1.1 Proposition, p. 167 | `proposition_7_1_1` | `σ(n) ≤ λ_3(n) ≤ 2 n ln n + 3 n`. |
| 7.2.1 Theorem, for sequences, p. 169 | `theorem_7_2_1_sequences` | `λ_3(n)` is superlinear: for every `C` there is `n ≥ 1` with `λ_3(n) ≥ C n`. Indeed `λ_3(n) / n` tends to infinity. |
| 7.2.1 Theorem, p. 169 | `theorem_7_2_1` | `σ(n)` is superlinear: for every `C` there is `n ≥ 1` with `σ(n) ≥ C n`. Indeed `σ(n) / n` tends to infinity. Since `σ(n) ≤ λ_3(n)`, also `λ_3(n)` is superlinear. |
| Section 7.2 and Exercise 7.2.1, the construction for sequences, p. 170 | `page_170_construction` | For all `k` and `m ≥ 1` the word `fanWord k m`, which describes `f_k(m)` fans of `m` segments, is a Davenport–Schinzel sequence of order `3` in which exactly `m f_k(m)` symbols occur. |
| Section 7.2, the construction with fans of segments, p. 170 | `page_170_fans_of_segments` | For all `k`, `m ≥ 1` and `r` there are `f_k(m)` fans of `m` segments such that the word `fanWord k m` is read along their lower envelope. The common left end of the segments of a fan is below all segments of other fans, and the slopes are positive and increase in each fan at least by the factor `r`. Hence `σ(m f_k(m)) ≥ e_k(m)`. |
| Section 7.2, the recursion, p. 172 | `page_172_recursion` | `f_1(m) = 1`, `f_k(1) = 2 f_{k-1}(2)`, and `f_k(m) = f_{k-1}(M) M` with `M = f_k(m-1)`. The lengths of the words satisfy `e_1(m) = m`, `e_k(1) = e_{k-1}(2) + 2 f_{k-1}(2)` and `e_k(m) = e_{k-1}(M) + f_{k-1}(M) (e_k(m-1) + M - 1)`. Hence `e_k(m) ≥ k m f_k(m) / 2`. |
| Section 7.3, the Ackermann hierarchy, p. 173 | `page_173_hierarchy` | `A_1(n) = 2 n`, and `A_k(n)` for `k ≥ 2` is the value at `1` of the `n`-fold iterate of `A_{k-1}`. Thus `A_2(n) = 2^n`, and `A_3(n)` is a tower of `n` twos. The functions `A_k` are strictly increasing. |
| Section 7.3, the Ackermann function, p. 173 | `page_173_ackermann` | `A(n) = A_n(n)`. Its first values are `2`, `4` and `16`, and `A(4)` is a tower of `2^16` twos. |
| Section 7.3, the inverse Ackermann function, p. 173 | `page_173_inverse` | `α(n)` is the least `k ≥ 1` with `A(k) ≥ n`. The function `α` is monotone and tends to infinity, and `α(n) ≤ 4` for all `n` up to a tower of `2^16` twos. |
| Section 7.3, versions of the Ackermann function, p. 173 | `page_173_versions` | The two-argument Ackermann function `ack` of Mathlib satisfies `A_k(n + 3) = ack (k + 1) n + 3` for `k ≥ 1`. Hence `ack n n < A(n + 3)` and `A(n) ≤ ack (n + 1) (n + 1)`. |
| Section 7.3, primitive recursive functions, p. 174 | `page_174_primitive_recursive` | Every primitive recursive function `f` satisfies `f(n) < A(n)` for all sufficiently large `n`. In particular `A` is not primitive recursive. |
| Section 7.3, the lower bound for `λ_3`, p. 174 | `page_174_lower_bound` | `λ_3(n) ≥ n α(n) / 2 - 2 n` for every `n`. Hence `λ_3(n) = Ω(n α(n))`. |
| Section 7.3, the order of magnitude of `λ_3`, p. 174 | `page_174_order_of_magnitude` | `λ_3(n) = Θ(n α(n))`, and `n α(n) / 6 ≤ λ_3(n) ≤ 70 n α(n)` for every `n`. |
| Section 7.3, the lower bound for `σ`, p. 174 | `page_174_lower_bound_segments` | `σ(n) ≥ n α(n) / 2 - 2 n` for every `n`. |
| Section 7.3, the order of magnitude of `σ`, p. 174 | `page_174_order_of_magnitude_segments` | `σ(n) = Θ(n α(n))`, and `n α(n) / 6 ≤ σ(n) ≤ 70 n α(n)` for every `n`. |
| Section 7.3, the complexity of a single cell, a theorem of Pollack, Sharir and Sifrony, p. 176 | `page_176_single_cell` | The largest number of vertices and edges on the boundary of a cell of `n` segments in the plane is `O(n α(n))`. |
| Section 7.3, matrices without a given permutation matrix, the conjecture of Füredi and Hajnal, p. 177 | `page_177_furedi_hajnal` | Let `σ` be a permutation of `k` elements. A matrix of zeros and ones with `n` rows and `n` columns that has no rows `r_1 < … < r_k` and columns `s_1 < … < s_k` with ones at all the positions `(r_u, s_{σ(u)})` has at most `2 k⁴ C(k², k) n` ones (Marcus and Tardos). |
| Section 7.3, a theorem of Klazar, p. 177 | `page_177_klazar` | If the matrices with `m` rows and `m` columns that do not contain the permutation matrix of `σ` have at most `c m` ones, for all `m`, there are at most `15^{2cn}` permutations of `n` elements that do not contain `σ`. |
| Section 7.3, permutations that avoid a pattern, the conjecture of Stanley and Wilf, p. 177 | `page_177_stanley_wilf` | For every `k` there is a number `C`, namely `15^{4 k⁴ C(k², k)}`, such that for every permutation `σ` of `k` elements and all `n` at most `C^n` permutations of `n` elements do not contain `σ` (Marcus and Tardos). |
| Exercise 7.3.1 (c), a single cell, p. 177 | `exercise_7_3_1_c` | The boundary of a cell of `n` segments in the plane contains at most `3 λ_3(4n) + 38 n` vertices and edges, and at most `2558 n α(n)`. The segments are arbitrary, and the boundary need not be connected. |
| Section 7.4, the numbers `ψ(m, n)`, p. 178 | `page_178_decomposable` | `ψ(m, n)` is the largest length of a Davenport–Schinzel sequence of order `3` over `n` symbols that is the concatenation of at most `m` words without repeated symbols. It is at most `m n`. |
| 7.4.1 Lemma, p. 178 | `lemma_7_4_1` | Every Davenport–Schinzel sequence of order `3` over `n` symbols is the concatenation of at most `2 n - 1` words without repeated symbols. Consequently `λ_3(n) = ψ(2 n, n)`. |
| 7.4.2 Proposition, p. 179 | `proposition_7_4_2` | If `m = m_1 + ⋯ + m_p`, then there is a partition `n = n_1 + ⋯ + n_p + N` with `ψ(m, n) ≤ 4 m + 4 N + ψ(p, N) + ∑ k, ψ(m_k, n_k)`. |
| Exercise 7.4.1 (a), p. 181 | `exercise_7_4_1_a` | `λ_s(n) = ψ_s^{s−1}(n, n)` for `s ≥ 2`, where `ψ_s^t(m, n)` is the largest length of a Davenport–Schinzel sequence of order `s` over `n` symbols that is the concatenation of at most `m` such sequences of order `t`. |
| Section 7.4, the first bound from the recurrence, p. 181 | `page_181_logarithm` | `ψ(m, n) ≤ 4 m log₂ m + 6 n` for every power `m` of `2`. |
| Section 7.4, the bounds from the recurrence, p. 181 | `page_181_hierarchy` | `ψ(m, n) ≤ (4 k - 4) r m + (4 k - 2) n` for `m = A_k(r)` and `k ≥ 2`. For the tower function `A_3` this is `ψ(m, n) ≤ 8 r m + 10 n`. |
| Section 7.4, the upper bound for `λ_3`, p. 181 | `page_181_upper_bound` | `ψ(m, n) ≤ 32 α(m) m + 6 α(m) n` and `λ_3(n) ≤ 70 n α(n)` for all `m` and `n`. Hence `λ_3(n) = O(n α(n))`. |
| Section 7.4, lower envelopes of segments, p. 181 | `page_181_lower_envelope` | The lower envelope of `n` segments in the plane has at most `70 n α(n)` pieces. Hence `σ(n) = O(n α(n))`. |
| Exercise 7.4.1 (c), the recurrence for `ψ_s(m, n)`, p. 182 | `exercise_7_4_1_c` | For `m = m_1 + ⋯ + m_p` there are numbers `a_k`, `b_k`, `c_k`, `N` with `∑ a_k + N ≤ n`, `∑ b_k ≤ N` and `∑ c_k ≤ N` such that `ψ_{s+2}(m, n) ≤ 4 m + ∑ ψ_{s+2}(m_k, a_k) + ∑ ψ_{s+1}(m_k, b_k) + ∑ ψ_{s+1}(m_k, c_k) + ψ_{s+2}^s(p, N)`. The last term is not needed for `p ≤ 2`. |
| Exercise 7.4.1 (d), p. 182 | `exercise_7_4_1_d` | For every `s ≥ 2` there is a constant `C` with `ψ_s(m, n) ≤ C (m + n) log^{s−2}(m + 1)` and `λ_s(n) ≤ C n log^{s−2}(n + 1)` for all `m` and `n`. |
| Section 7.5, the projection of the lower envelope, p. 182 | `lowestTriangles`, `envelopeComplexity` | For triangles in space, none of them vertical, `lowestTriangles p H x` is the set of the lowest triangles above the point `x` of the plane. The complexity of the lower envelope is the number of the vertices, edges and polygons of the projection. |
| Section 7.5, the vertices control the complexity, p. 182 | `page_182_complexity_from_vertices` | For `n ≥ 1` triangles in general position the complexity of the lower envelope is at most `24 f_0(H) + 189 n σ(n)`, where `f_0(H)` is the number of vertices of level `0`. |
| Section 7.5, levels and general position, p. 183 | `verticesOfLevel`, `TrianglesInGeneralPosition` | A vertex of level `k` is a point in which the planes of the triangles through this point have only one common point, and below which there are exactly `k` triangles. General position: no point belongs to four triangles, and no vertex is above a line through the projection of an edge. |
| Section 7.5, inner vertices, p. 183 | `page_183_inner_vertices` | A point on no line through the projection of an edge is a vertex of the projection of the lower envelope if and only if it is the projection of a vertex of level `0`. |
| Section 7.5, boundary vertices, p. 183 | `page_183_boundary_vertices` | At most `36 n σ(n)` vertices of the projection of the lower envelope of `n` triangles lie on projections of edges. |
| 7.5.1 Proposition, p. 183 | `proposition_7_5_1` | The complexity of the lower envelope of `n ≥ 2` triangles in space, none of them vertical, is at most `14100 n σ(n) ln n` and at most `987000 n² α(n) ln n`. No condition of general position is needed. |
| 7.5.2 Lemma, p. 184 | `lemma_7_5_2` | For `n ≥ 1` triangles in general position, `(n − 3) / n · f_0(H) ≤ M − f_1(H) / n` for every upper bound `M` of the numbers `f_0(H ∖ {h})`, in particular for `M = f_0(n − 1)`. |
| Section 7.5, the charging of the vertices, p. 184 | `page_184_charging` | `f_0(H) ≤ f_1(H) + 96 n σ(n)` for `n` triangles in general position. |
| Section 7.5, the recurrence (7.1), p. 184 | `page_184_recurrence` | For `n ≥ 1` triangles in general position, `(n − 2) / n · f_0(H) ≤ M + 96 σ(n)` for every upper bound `M` of the numbers `f_0(H ∖ {h})`. |
| Exercise 7.5.2, p. 186 | `exercise_7_5_2` | For `k < n` at most `12 (k + 1)² σ(⌊n / (k + 1)⌋)` crossings of `n` segments in the plane, none of them vertical, have at most `k` segments strictly below them. The segments may overlap. |
| 7.6.1 Proposition, p. 187 | `proposition_7_6_1` | For all `s` and `ε > 0` there is a constant `C` such that the lower envelope of `n` continuous functions on the line, of which any two have at most `s` common points, has at most `C n^(1 + ε)` vertices. |
| Section 7.6, the bound by Davenport–Schinzel sequences, p. 187 | `page_187_davenport_schinzel` | The lower envelope of `n ≥ 1` such functions has at most `λ_{2s}(n)` vertices, and at most `λ_s(n) − 1` vertices if the curves cross at the common points. |
| Section 7.7, semialgebraic sets, p. 189 | `page_189_semialgebraic` | A subset of `ℝ^d` is semialgebraic if and only if there are polynomials `p_1, …, p_r` and a Boolean formula `Φ` in `r` variables such that the set consists of the points `x` at which `Φ` is true for the truth values of `p_i(x) ≥ 0`. The Boolean formula is given by its truth function. |
| Section 7.7, Tarski's theorem, p. 190 | `page_190_tarski` | A set that is defined by a formula with quantifiers over the real numbers is semialgebraic: this holds for every formula of the first-order language of ordered rings with real parameters. In particular, for a semialgebraic set `A` in `ℝ^(d+1)` the set of the points `x` with `(y, x) ∈ A` for some `y`, and the one with `(y, x) ∈ A` for all `y`, are semialgebraic. |
| Section 7.7, description complexity, p. 190 | `page_190_description_complexity` | The description complexity of a set in `ℝ^d` is at most `b` if `d ≤ b` and the set is given by a Boolean formula for the truth values of `p_i(x) ≥ 0` with at most `b` polynomials of degree at most `b`. A set has a finite description complexity if and only if it is semialgebraic. |
| Section 7.7, algebraic surface patches, p. 190 | `page_190_patches`, `page_190_graphs` | An algebraic surface patch is the intersection of the set of zeros of a polynomial `q ≠ 0` with a closed semialgebraic set. Graphs of polynomials are algebraic surface patches. |
| Section 7.7, the minimization diagram, p. 191 | `page_191_minimization_diagram` | The set `M_i` of the points `x` for which the lowest point above `x` of the union of finitely many algebraic surface patches exists and belongs to the `i`-th patch is semialgebraic. |
| Section 7.7, Voronoi diagrams, p. 192 | `page_192_voronoi` | The Voronoi diagram of sets `s_1, …, s_n` in a metric space is the minimization diagram of the graphs of the functions `x ↦ dist(x, s_i)`. |

**Not formalized:** a single cell for curves with at most `s` common points of any two (p. 176); the
realization of Davenport–Schinzel sequences by curves (p. 167); the quoted upper bound for λ_3 with the
constant 2, the bounds for λ_s with s ≥ 4, generalized sequences, path compression, geometric graphs with
forbidden patterns, and matrices with other forbidden patterns of ones (pp. 174–177); the quoted bounds
of order n² α(n) for triangles and n^(d−1) α(n) for simplices (p. 186); the proof of 7.6.1 by charging
(pp. 187–189); the quoted results 7.7.1 and 7.7.2 and those on pp. 191–194; the exercises that are not in
the table.

### Chapter 8: Intersection patterns of convex sets

The fractional Helly theorem, the colorful Carathéodory theorem, and the theorems of Tverberg type.

| Item | Lean | Statement |
| --- | --- | --- |
| 8.1.1 Theorem, the fractional Helly theorem, p. 195 | `theorem_8_1_1` | For `d ≥ 1` and `α > 0` there is `β > 0` such that the following holds: if `F_1, …, F_n` are `n ≥ d + 1` convex sets in `ℝ^d` and at least `α C(n, d + 1)` of the sets of `d + 1` indices have intersecting sets, then some point lies in at least `β n` of the sets. The number `β = α / (d + 1)` has this property, and so has the larger number `1 - (1 - α)^(1 / (d + 1))` for `α ≤ 1`. |
| Section 8.1, polytopes suffice, p. 196 | `page_196_polytopes` | For finitely many convex sets in `ℝ^d` there are convex polytopes contained in them that have the same intersecting subfamilies. |
| Section 8.1, the best constant, p. 196 | `page_196_best_constant` | The number `1 - (1-α)^{1/(d+1)}` in the fractional Helly theorem cannot be replaced by a larger one, for every `α ∈ (0,1]`. |
| 8.1.2 Lemma, p. 196 | `lemma_8_1_2` | The lexicographically smallest point of a nonempty intersection of the compact convex sets `F_i`, `i ∈ I`, in `ℝ^d` is also that of the intersection of at most `d` of these sets. |
| Section 8.1, nerves, collapsibility and Leray complexes, p. 197 | `page_197_nerves` | The nerve of a family of sets is a simplicial complex. The definitions of `d`-collapsible complexes, by elementary `d`-collapses, and of `d`-Leray complexes, by the homology of the induced subcomplexes. |
| Section 8.1, Wegner's theorem, p. 197 | `page_197_wegner` | The nerve of finitely many convex sets in `ℝ^d` is `d`-collapsible, and every `d`-collapsible complex is `d`-Leray, over every commutative ring. |
| Section 8.1, the exact form of the fractional Helly theorem, p. 197 | `page_197_exact_form` | Let `d ≤ m ≤ n`. If at most `m` of `n` convex sets in `ℝ^d` have a common point, then at most `C(n, d+1) - C(n-m+d, d+1)` of the `(d + 1)`-tuples are intersecting. For `n - m + d` hyperplanes in general position and `m - d` copies of `ℝ^d` equality holds, and for `d ≥ 1` there are such hyperplanes. |
| Section 8.1, the theorem of Eckhoff and Kalai, p. 197 | `page_197_eckhoff_kalai` | Let `d ≥ 1`, let `f_0, f_1, …` be natural numbers, almost all `0`, and let `h_k = f_k` for `k < d` and `h_k = ∑_j (-1)^j C(k+j-d, j) f_(k+j)` for `k ≥ d`. The following are equivalent: (1) `h_k ≥ 0` for all `k`, `∂_(k+1)(h_k) ≤ h_(k-1)` for `1 ≤ k < d`, and `∂_d(h_k) ≤ h_(k-1) - h_k` for `k ≥ d`, where `∂_r(m)` is the bound of Kruskal and Katona for the shadow of `m` sets with `r` elements; (2) `f` is the f-vector of the nerve of finitely many convex sets in `ℝ^d`; (3) the same with nonempty compact convex sets; (4) `f` is the f-vector of a finite `d`-collapsible complex; (5) `f` is the f-vector of a finite complex that is `d`-Leray over a given field. |
| Exercise 8.1.1, p. 198 | `exercise_8_1_1` | Every nonempty compact set in `ℝ^d` has a unique lexicographically smallest point. |
| Section 8.1, the upper bound theorem for families of convex sets, p. 198 | `page_198_upper_bound_theorem` | Let `d ≤ r ≤ n`. If no `r + 1` of `n` convex sets in `ℝ^d` have a common point, then the number of intersecting `(k + 1)`-tuples is at most the sum of `C(r-d, k+1-j) C(n-r+d, j)` over `j ≤ min(d, k + 1)`. Equality holds for `n - r + d` hyperplanes in general position and `r - d` copies of `ℝ^d`. |
| 8.2.1 Theorem, the colorful Carathéodory theorem, p. 199 | `theorem_8_2_1` | Let `M_1, …, M_{d+1}` be finite sets in `ℝ^d` whose convex hulls contain `0`. Then there are points `z_i ∈ M_i` such that `0` lies in the convex hull of `z_1, …, z_{d+1}`. The sets `M_i` need not be disjoint. |
| 8.3.1 Theorem, Tverberg's theorem, p. 200 | `theorem_8_3_1` | Every set of at least `(d + 1) (r - 1) + 1` points in `ℝ^d` contains `r` pairwise disjoint subsets whose convex hulls have a common point. |
| Section 8.3, the lower bound, p. 200 | `page_200_lower_bound` | For `d ≥ 1` and `r ≥ 1` there are `(d + 1) (r - 1)` points in `ℝ^d` without `r` pairwise disjoint subsets whose convex hulls have a common point. |
| Section 8.3, the numbers `T(d, r)`, p. 200 | `HasTverbergPartition`, `tverbergNumber`, `page_200_tverberg_number` | `T(d, r)` is the smallest `t` such that every set of at least `t` points in `ℝ^d` has `r` pairwise disjoint subsets whose convex hulls have a common point. For `d ≥ 1` and `r ≥ 1` it is `(d + 1)(r - 1) + 1`; in particular `T(d, 2) = d + 2`, which is Radon's lemma. |
| Section 8.3, products, p. 200 | `page_200_products` | `T(d, r₁ r₂) ≤ T(d, r₁) T(d, r₂)`. |
| Section 8.3, the weak bound, p. 200 | `page_200_weak_bound` | `T(d, r) ≤ (r - 1) (d + 1)^2 + 1`. |
| 8.3.2 Proposition, cone version, p. 201 | `proposition_8_3_2` | At least `(d+1)(r-1)+1` points of `ℝ^{d+1}` with `0` not in their convex hull have `r` disjoint subsets such that the cones generated by them have a common point different from `0`. |
| Section 8.3, formula (8.1), p. 202 | `formula_8_1` | For `r ≥ 1` there are linear maps `φ_1, …, φ_r` from `ℝ^(d+1)` to `ℝ^((d+1)(r-1))` such that `φ_1(u_1) + ⋯ + φ_r(u_r) = 0` if and only if `u_1 = ⋯ = u_r`. |
| 8.3.3 Theorem, the colored Tverberg theorem, p. 203 | `theorem_8_3_3` | For all `d` and `r ≥ 2` there is a number `t` such that for any `d + 1` pairwise disjoint color classes with `t` points each in `ℝ^d` there are `r` pairwise disjoint rainbow sets whose convex hulls have a common point; `t = 2 r - 2` has this property. |
| Section 8.3, the numbers `T_col(d, r)`, the plane, p. 203 | `HasRainbowTverbergSets`, `coloredTverbergNumber`, `page_203_plane` | `T_col(d, r)` is the smallest `t` such that any `d + 1` color classes of `t` points in `ℝ^d` have `r` pairwise disjoint rainbow sets whose convex hulls have a common point. In the plane `T_col(2, r) = r`. |
| Section 8.3, bounds for `T_col(d, r)`, p. 203 | `page_203_bounds` | For all `d` and `r ≥ 2` one has `T_col(d, r) ≤ 2 r - 2`, and so `T_col(d, r) ≤ 2 r - 1`. If `r` or `r + 1` is a prime number and `d ≥ 1`, then `T_col(d, r) = r`. |
| Section 8.3, Tverberg partitions and edge colorings, pp. 204–205 | `page_204_edge_colorings`, `page_204_components` | Let `G` be a finite graph in which all vertices have degree `3`, and let `X ⊆ ℝ^V` be the set of the points `e_u + e_v` for the edges `uv`. If `G` is connected, then its edges can be colored by three colors if and only if `X` has a Tverberg `3`-partition. In general `X` has such a partition if and only if the edges of some component of `G` can be colored by three colors. |
| Section 8.3, two rainbow sets, a theorem of Lovász, p. 205 | `page_205_two` | `T_col(d, 2) = 2` for `d ≥ 1`. |
| Section 8.3, the bound of Vučić and Živaljević, p. 205 | `page_205_many_partitions` | For a prime number `r` and `(d+1)(r-1) + 1` points in `ℝ^d` there are at least `(1/(r-1)!) (r/2)^((d+1)(r-1)/2)` partitions of the set of indices into `r` nonempty sets such that the convex hulls of the corresponding points have a common point. The points need not be in general position. |
| Section 8.3, divisible points and halfspaces, p. 205 | `page_205_halfspaces` | Every closed halfspace that contains an `r`-divisible point of `X` contains at least `r` points of `X`. |
| Section 8.3 and Exercise 8.3.6, pp. 205–206 | `page_205_centerpoints` | For `r = ⌈∣X∣/(d+1)⌉`, Tverberg's theorem gives `r`-divisible points of a nonempty finite set `X ⊆ ℝ^d`, and each of them is a centerpoint of `X`. |
| Section 8.3, many points in every halfspace, a result of Avis, p. 205 | `page_205_avis` | For `d ≥ 3` and `r ≥ 2` there are finite sets `X ⊆ ℝ^d` with arbitrarily many points and a point `x` that is not `r`-divisible, although every closed halfspace that contains `x` contains at least `r` points of `X`. |
| Section 8.3, divisible points in the plane, p. 205 | `page_205_plane`, `page_205_pentagon` | For a set `X` of at least `3r` points in the plane, `x` is `r`-divisible if and only if every closed halfplane that contains `x` contains at least `r` points of `X`. For five points and `r = 2` the two properties are not equivalent. |

**Not formalized:** the remarks on algorithms (pp. 199 and 201) and on the minimum of a generic linear
function (p. 196); the other quoted results and the open questions on Tverberg partitions, among them
that it is NP-complete to decide whether there is a `3`-partition (pp. 203–205); the exercises that are
not in the table.

### Chapter 9: Geometric selection theorems

The first and the second selection lemma, the theorem of Erdős and Simonovits on complete multipartite hypergraphs, order types, the same-type lemma, the positive-fraction Erdős–Szekeres theorem, the weak regularity lemma for hypergraphs, the positive-fraction selection lemma, and the regularity lemma for graphs.

| Item | Lean | Statement |
| --- | --- | --- |
| Section 9.1, the `X`-simplices, p. 208 | `page_208_simplices` | The `X`-simplices of a set of `n` points are the convex hulls of its subsets with `d + 1` points, counted by these subsets; their number is `C(n, d+1)`. If any `d + 1` points are affinely independent, then different subsets have different convex hulls. |
| 9.1.1 Theorem, the first selection lemma, p. 208 | `theorem_9_1_1` | For every set `X` of `n ≥ d + 1` points in `ℝ^d` some point lies in at least `c_d C(n, d + 1)` of the `X`-simplices, where `c_d > 0` depends on `d` only: `c_d = (d + 1)! / (4 (d + 1))^(d + 1)`. |
| Section 9.1, a general form of the argument in the second proof of the first selection lemma, p. 209 | `page_209_second_proof` | For a closure operator for which a theorem of Tverberg's type and a fractional Helly theorem hold, both of them hypotheses of the statement, there is a point in the hulls of a positive fraction of the sets of `a` points. |
| 9.1.2 Lemma, points on spanned hyperplanes, p. 209 | `lemma_9_1_2` | For a set `X` of `n ≥ d + 1` points in general position in `ℝ^d` every point lies on at most `d n^(d−1)` of the hyperplanes spanned by `d` points of `X`, and on the boundary of at most `d n^d` of the `X`-simplices. |
| Section 9.1, a point in the interior of many simplices, p. 209 | `page_209_interior` | For every `d` there are `c > 0` and `n₀` such that for every set `X` of `n ≥ n₀` points in general position some point lies in the interior of at least `c C(n, d+1)` of the `X`-simplices. |
| 9.2.1 Theorem, the second selection lemma, p. 211 | `theorem_9_2_1` | For every `d` there are `c > 0` and `s ≤ (2d+1)^(d+1)` such that for every set `X` of `n` points in `ℝ^d` and every family of `α C(n, d+1)` of the `X`-simplices some point lies in at least `c α^s C(n, d+1)` members of the family. |
| Section 9.2, exponents in the second selection lemma, p. 211 | `page_211_exponent` | The exponent `s = t^(d+1) − d` is possible for every `t ≥ d + 1` such that `t` or `t + 1` is a prime number; for `d = 1, 2, 3` this gives `3`, `25`, `253`. |
| Section 9.2, dense systems of triples, p. 212 | `page_212_triples` | For every `n ≥ 3` there is a system of more than half, in fact of at least `5/9`, of all triples of an `n`-element set such that no four elements have all their triples in the system. |
| Section 9.2, complete multipartite subhypergraphs, p. 212 | `page_212_multipartite` | For all `d` and `t ≥ 1` there is `C` such that every `(d+1)`-uniform hypergraph with `n ≥ 1` vertices and at least `C n^(d+1−1/t^d)` edges contains a complete `(d+1)`-partite hypergraph with `t` vertices in each class. |
| 9.2.2 Theorem, the theorem of Erdős and Simonovits, p. 213 | `theorem_9_2_2` | For all `d` and `t ≥ 1` there are `C` and `c > 0` such that every `(d+1)`-uniform hypergraph with `n` vertices and `α C(n, d+1)` edges, `C n^(−1/t^d) ≤ α ≤ 1`, contains at least `c α^(t^(d+1)) n^((d+1)t)` copies of the complete `(d+1)`-partite hypergraph with `t` vertices in each class. |
| Section 9.2, hypergraphs of positive density, p. 213 | `page_213_density` | For all `d`, `t ≥ 1` and `β > 0` there are `γ > 0` and `n₀` such that every `(d+1)`-uniform hypergraph with `n ≥ n₀` vertices and at least `β C(n, d+1)` edges contains at least the fraction `γ` of all copies of the complete `(d+1)`-partite hypergraph with `t` vertices in each class. |
| Section 9.3, the orientation of `d + 1` points, p. 216 | `page_216_orientation`, `page_216_sides`, `page_216_plane` | The orientation is the sign of the determinant with the columns `p i − p 0`. It is `0` if and only if the points lie on a hyperplane. Two points have the same orientation with respect to `d` affinely independent points if and only if they lie on the same side of the hyperplane through them. In the plane it is the sign of the signed area. |
| Section 9.3, order types, p. 216 | `page_216_order_type` | `orderType p` assigns the orientation to all `(d+1)`-tuples of indices; two sequences have the same order type if and only if the orientations agree for all increasing tuples of indices. |
| Section 9.3, same-type transversals, p. 217 | `page_217_same_type` | `HasSameTypeTransversals Y`: any two transversals of the sets `Y 1, …, Y m` have the same orientation for every increasing `(d+1)`-tuple of indices. |
| Section 9.3, the number of order types, p. 217 | `page_217_number_of_order_types` | At most `2^C(m, d+1)` order types occur for sequences of `m` points in general position in `ℝ^d`. |
| Section 9.3, subsets of a given size, p. 217 | `page_217_subsets` | For all `d`, `m`, `s` there is `N` such that `m` disjoint sets of at least `N` points in `ℝ^d` with union in general position contain subsets of `s` points with same-type transversals. |
| 9.3.1 Theorem, the same-type lemma, p. 217 | `theorem_9_3_1` | Disjoint finite sets `X 1, …, X m` in `ℝ^d` with union in general position contain subsets `Y i ⊆ X i` with same-type transversals and with at least `c(d,m) ∣X i∣` points, where `c(d,m) = 2^(−(2^d − 1) C(m−1, d))`. |
| 9.3.2 Lemma, transversals and separation, p. 218 | `lemma_9_3_2`, `lemma_9_3_2_separated`, `lemma_9_3_2_same_type`, `lemma_9_3_2_not_compact` | For `d + 1` nonempty compact convex sets in `ℝ^d` no hyperplane meets all sets if and only if every nonempty proper subfamily can be strictly separated from the remaining sets by a hyperplane. That separation implies the first property holds for arbitrary sets. If no hyperplane meets the convex hulls of all of `d + 1` finite sets, then these sets have same-type transversals. The sets `(−∞, 0]` and `(0, ∞)` show that compactness is needed. |
| 9.3.3 Theorem, the positive-fraction Erdős–Szekeres theorem, p. 220 | `theorem_9_3_3` | Let `k ≥ 2` and `n = C(2k−4, k−2) + 1`. Every set `X` of at least `n` points in the plane, no three on a line, contains `k` disjoint subsets with at least `c ∣X∣` points each such that every transversal is convex independent, where `1/c = 2 n 2^(3 C(n−1, 2))`. |
| Exercise 9.3.1 (a), general position, p. 221 | `exercise_9_3_1_a` | A sequence of at least `d + 1` points in `ℝ^d` is in general position if and only if its order type does not take the value `0` on increasing tuples of indices. |
| Exercise 9.3.1 (b), points in convex hulls, p. 221 | `exercise_9_3_1_b`, `exercise_9_3_1_b_simplex` | For sequences that contain `d + 1` affinely independent points the order type determines which points lie in the convex hull of which others. For a simplex the criterion is given by the orientations after the replacement of one vertex, also for the interior. |
| Exercise 9.3.1 (c), convex independence, p. 221 | `exercise_9_3_1_c` | For sequences that contain `d + 1` affinely independent points the order type determines whether the points are convex independent. |
| Section 9.4, the density of a hypergraph, p. 223 | `page_223_density` | For a `k`-partite hypergraph `H` with one vertex of each class in every edge, `density H Y` is the number of edges with all vertices in the sets `Y 1, …, Y k`, divided by the product of the numbers `∣Y i∣`. |
| 9.4.1 Theorem, the weak regularity lemma for hypergraphs, p. 223 | `theorem_9_4_1` | Let `H` be a `k`-partite hypergraph with `n` vertices in each class and density at least `β > 0`, and let `0 < ε ≤ 1/2`. Then there are subsets `Y i` of the classes, all of the same size `s ≥ β^(1/ε^k) n` and with density at least `β`, such that for all `Z i ⊆ Y i` with `∣Z i∣ ≥ ε s` some edge has all vertices in the sets `Z i`. This holds for every `n`. |
| Section 9.4, averages over subsets of all classes, p. 225 | `page_225_averaging` | For `1 ≤ r i ≤ ∣Y i∣` the mean of the densities on the sets `R i`, over all choices of subsets `R i ⊆ Y i` with `r i` elements, is the density on the sets `Y i`. |
| Section 9.4, Szemerédi's regularity lemma, p. 226 | `page_226_regularity` | For all `ε > 0` and `k₀` there is `K` such that the vertex set of every graph with `n ≥ k₀` vertices has a partition into `k` classes, `k₀ ≤ k ≤ K`, whose sizes differ by at most one, such that at most `ε k²` ordered pairs of different classes are not `ε`-regular. |
| Exercise 9.4.1, averages over subsets of one class, p. 227 | `exercise_9_4_1` | For `1 ≤ r ≤ ∣Y i∣` the mean of the densities after the replacement of `Y i` by a subset of `r` elements, over all these subsets, is the density on the sets `Y 1, …, Y k`. |
| 9.5.1 Theorem, the positive-fraction selection lemma, p. 228 | `theorem_9_5_1` | For every `d` there is `c > 0` such that for all finite sets `X 1, …, X (d+1)` of the same size in `ℝ^d` there are a point `a` and subsets `Z i ⊆ X i` with `∣Z i∣ ≥ c ∣X i∣` such that `a` lies in the convex hull of every transversal of the sets `Z i`. |

**Not formalized:** the bounds for `c_d` (pp. 207, 208 and 210) and for the exponent in the plane (p. 211); the
quoted theorems related to the same-type lemma and to 9.3.3 (pp. 220–221); the quoted results on hypergraphs
(pp. 226–227); the quoted constant `1/12` for 9.5.1 in the plane (pp. 228–229); the exercises that are not in
the table.

### Chapter 10: Transversals and epsilon nets

Transversals and packings with their fractional forms, epsilon nets, weak epsilon nets, the
`(p, q)`-theorem, and line transversals in the plane.

| Item | Lean | Statement |
| --- | --- | --- |
| Section 10.1, transversals and packings, pp. 231–232 | `page_232_transversal_packing` | A transversal of the system `E(H)` is a set that meets all members, and `τ` is the smallest cardinality of a transversal: `τ ≤ k` if and only if some set of at most `k` points meets all members. A packing is a system of pairwise disjoint members, and `ν` is the largest cardinality of a packing: `ν ≥ k` if and only if there are `k` pairwise disjoint members. |
| Section 10.1, the basic inequality, p. 232 | `page_232_packing_le_transversal` | `ν(F) ≤ τ(F)` for every system `F` of sets. |
| Section 10.1, fractional transversals and packings, pp. 232–233 | `page_233_fractional_numbers` | For finitely many nonempty subsets `U i` of a finite ground set, `τ*` is the infimum of the total weights `∑ φ(x)` of the functions `φ : X → [0, 1]` that have the sum at least `1` over every set, and `ν*` is the supremum of the total weights `∑ ψ(i)` of the functions `ψ` with values in `[0, 1]` such that for each point the weights of the sets that contain it have the sum at most `1`. |
| Section 10.1, lines in general position, p. 232 | `page_232_lines` | For `n ≥ 1` lines in the plane such that any two meet and no point lies on three of them, `ν = 1`, and `τ ≤ k` implies `n ≤ 2k`. Such lines exist for every `n`. |
| 10.1.1 Theorem, the equality, p. 233 | `theorem_10_1_1` | For finitely many nonempty sets `ν* = τ*`, and there are an optimal fractional transversal and an optimal fractional packing. The ground set may be infinite. |
| Section 10.1, the inequalities between the integral and the fractional numbers, p. 233 | `page_233_inequalities`, `page_233_triangle` | `ν ≤ ν*` and `τ* ≤ τ` for finitely many nonempty edges; for the triangle, the three sets of two points of a set of three points, `ν = 1`, `τ = 2` and `ν* = τ* = 3/2`. |
| 10.1.1 Theorem, the rational solutions, p. 233 | `theorem_10_1_1_rational` | For finitely many nonempty sets the number `ν* = τ*` is rational, and there are an optimal fractional transversal and an optimal fractional packing with rational weights. |
| 10.1.2 Proposition, duality of linear programming, p. 233 | `proposition_10_1_2` | If `P = {x ≥ 0, Ax ≥ b}` and `D = {y ≥ 0, yA ≤ c}` are not empty, then the minimum of `cx` over `P` and the maximum of `yb` over `D` are attained and equal. This holds over every linearly ordered field. |
| Section 10.1, finitely many sets on an infinite ground set, p. 234 | `page_234_infinite_ground_set` | For finitely many nonempty subsets `U i` of an arbitrary set `X` there is a finite set `Y ⊆ X`, with one point from every class of points that lie in the same sets `U i`, such that the traces on `Y` are nonempty and have the same fractional transversal number and the same fractional packing number. |
| Section 10.1, the intervals `[i, ∞)`, p. 234 | `page_234_intervals` | For the intervals `[i, ∞)`, `i = 1, 2, …`, the largest size of a fractional packing with finitely many nonzero weights is `1`, but no weights on finitely many points, and no finite Borel measure on the line, give every interval at least the weight `1`. |
| Section 10.1, fractional numbers of infinite families, pp. 234–235 | `page_234_infinite_families` | For an arbitrary family of nonempty sets `ν*` is defined with weights in `[0, 1]` on finitely many members, and `τ*` is the infimum of `μ(X)` over the Borel measures `μ` that give every member at least the measure `1`. |
| Section 10.1, Kőnig's edge-covering theorem, p. 235 | `page_235_koenig` | `ν(F) = τ(F)` for the system `F` of the edges of a finite bipartite graph. The vertices are divided into two classes, and every edge has exactly one vertex in each class. |
| Section 10.1, Aharoni's theorem, p. 235 | `page_235_aharoni` | `τ(F) ≤ 2 ν(F)` for every finite tripartite 3-uniform hypergraph. The vertices are divided into three classes, and every edge has exactly one vertex in each class. This is the case `k = 3` of Ryser's conjecture. |
| Section 10.1, compact sets of measure `1/2`, p. 235 | `page_235_compact_sets` | For the compact subsets of `[0, 1]` of Lebesgue measure `1/2` every fractional packing with finitely many nonzero weights has size at most `2`. Every finite set of points is disjoint from some member, so no fractional transversal has weights on finitely many points only. |
| Section 10.1, duality in compact spaces, a theorem of Kalai and Matoušek, p. 235 | `page_235_compact_duality` | For every family of closed sets in a compact Hausdorff space `ν* = τ*`. If this number is finite, then `τ*` is attained by a regular Borel measure. |
| Section 10.1, the greedy algorithm for set covers, a theorem of Chvátal and Lovász, pp. 235–236 | `page_236_set_cover` | If a finite set `X` is covered by `k` sets of a system, then the greedy algorithm finds a cover with at most `(1 + ln ∣X∣) k` sets. |
| Section 10.1, the greedy bound, and Exercise 10.1.4(b), p. 236 | `page_236_greedy` | For finitely many nonempty sets of maximum degree `Δ` the greedy algorithm finds a transversal with at most `τ* (1 + 1/2 + ⋯ + 1/Δ) ≤ τ* (1 + ln Δ)` points. |
| 10.2.1 Definition, p. 237 | `definition_10_2_1` | Let `F` be a system of subsets of a finite set `X`. A set `N ⊆ X` is an `ε`-net for `F` if it meets all members with at least `ε ∣X∣` elements. |
| 10.2.2 Definition, p. 237 | `definition_10_2_2` | A set `N` is an `ε`-net for the system `F` with respect to the probability measure `μ` if it meets all members of measure at least `ε`; the same for nonnegative weights on finitely many points. |
| 10.2.3 Definition, the Vapnik–Chervonenkis dimension, p. 238 | `HasVCDimLE`, `definition_10_2_3` | The dimension is at most `d` if every finite shattered set has at most `d` elements. For a finite system of finite sets this is `Finset.vcDim` of Mathlib. The dimension is infinite if and only if there are shattered sets of every finite size. |
| Section 10.2, half-planes, p. 238 | `page_238_half_planes` | The system of the closed half-planes has the Vapnik–Chervonenkis dimension `3`. |
| Section 10.2, convex sets in the plane, p. 238 | `page_238_convex_sets` | The system of the convex sets in the plane has infinite Vapnik–Chervonenkis dimension, and so has the system of the convex hulls of the finite sets. |
| 10.2.5 Lemma, the shatter function lemma, p. 239 | `lemma_10_2_5` | If the Vapnik–Chervonenkis dimension of the system `F` is at most `d`, then for every set `Y` of `m` points the number of the different sets `S ∩ Y`, `S ∈ F`, is at most `C(m,0) + C(m,1) + ⋯ + C(m,d)`. |
| Section 10.2, the explicit bound, p. 239 | `page_239_estimate` | `C(m, 0) + C(m, 1) + ⋯ + C(m, d) ≤ (e m / d)^d` for `1 ≤ d ≤ m`. The condition `d ≤ m` is needed: for `d = 4` and `m = 1` the left side is `2` and the right side is less than `1`. |
| 10.2.4 Theorem, the epsilon net theorem, p. 239 | `theorem_10_2_4`, `theorem_10_2_4_compact`, `theorem_10_2_4_weights` | For `d ≥ 1` and `r ≥ 2` a system `F` of dimension at most `d` has a `1/r`-net of at most `94 d r ln r` points with respect to a probability measure `μ` if (1) `F` is a countable system of measurable sets, or (2) `F` consists of closed sets in a compact space and `μ` is a Borel measure, or (3) `μ` is given by weights on finitely many points; then the points of the net have positive weights. |
| 10.2.4 Theorem, a condition on the system, p. 239 | `theorem_10_2_4_condition` | There are a probability measure and a system of measurable sets of dimension at most `1` and measure `1` such that no countable set meets all members. |
| Section 10.2, the shatter function, p. 239 | `page_239_shatter_function` | `π_F(m)` is the largest number of different sets `S ∩ Y`, `S ∈ F`, for a set `Y` of `m` points. Either the dimension is infinite and `π_F(m) = 2^m` for all `m`, or it is at most `d` for some `d` and `π_F(m) ≤ C(m,0) + ⋯ + C(m,d)` for all `m`. |
| 10.2.6 Lemma, p. 240 | `lemma_10_2_6` | If `n` independent random variables have the value `1` with probability `p` and otherwise `0`, and `np ≥ 8`, then their sum is at least `np/2` with probability at least `1/2`. |
| 10.2.7 Corollary, p. 242 | `corollary_10_2_7` | A finite system of nonempty sets of dimension at most `d`, `d ≥ 1`, has a transversal of at most `94 d t ln t` points, where `t = max(τ*, 2)`. |
| 10.3.1 Lemma, p. 244 | `lemma_10_3_1` | For `d ≥ 1` the system of the closed half-spaces of `ℝ^d` has the Vapnik–Chervonenkis dimension `d + 1`. |
| 10.3.2 Proposition, p. 244 | `proposition_10_3_2` | The system of the sets `{x ∈ ℝ^d : p(x) ≥ 0}` for the polynomials `p` of degree at most `D` has the dimension at most `C(d + D, d)`. |
| Section 10.3, balls, p. 245 | `page_245_balls` | The system of the closed balls in `ℝ^d` has the dimension at most `d + 2`, and in fact at most `d + 1`. |
| 10.3.3 Proposition, p. 245 | `proposition_10_3_3` | For `k ≥ 2`, systems `F_1, …, F_k` of dimension at most `d` and a Boolean function `Φ` of `k` variables, the sets `{x : Φ(x ∈ S_1, …, x ∈ S_k)}`, `S_i ∈ F_i`, form a system of dimension at most `8 k d ln k`. |
| Section 10.3, semialgebraic sets, p. 245 | `page_245_semialgebraic` | The subsets of `ℝ^d` that are defined by a fixed Boolean function of `k ≥ 2` inequalities `p_i(x) ≥ 0`, with polynomials of degree at most `D`, form a system of dimension at most `8 k C(d + D, d) ln k`. |
| 10.3.4 Lemma, p. 246 | `lemma_10_3_4` | The dual system of a system `F` of subsets of `X` has a point for every member of `F` and for every `x ∈ X` the set of the members that contain `x`. If `F` has the Vapnik–Chervonenkis dimension at most `d`, then the dimension of the dual system is less than `2^(d + 1)`. |
| Section 10.3, visibility regions, p. 247 | `page_247_visibility` | Let `X` be a compact set in the plane. The visibility region `V(x)` is the set of the points `y ∈ X` for which the segment `xy` is contained in `X`. It is closed, and `y ∈ V(x)` if and only if `x ∈ V(y)`. A set guards `X` if and only if it meets all regions `V(x)`, `x ∈ X`. |
| 10.3.5 Theorem, art galleries, p. 247 | `theorem_10_3_5` | Let `X` be a compact set in the plane of Lebesgue measure `1` with connected complement, let `r ≥ 2`, and let every `V(x)`, `x ∈ X`, have measure at least `1/r`. Then at most `C r ln r` points of `X` see all of `X`, where `C = 94 · 2^40`. |
| Section 10.3, the dimension of visibility regions, p. 249 | `page_249_dimension` | For a compact set `X` in the plane with connected complement the system of the regions `V(x)`, `x ∈ X`, has the dimension at most `2^40`, which is about `10^12`. |
| Section 10.4, half-planes that meet a disk, pp. 251–252 | `page_252_disk` | For every disk in the plane there are three points outside the disk such that every closed half-plane that meets the disk contains one of them. For a measure concentrated on the disk they form an `ε`-net for the closed half-planes, for every `ε > 0`. |
| Section 10.4, complete systems, p. 252 | `page_252_complete_systems` | If `F` shatters the finite set `A`, then a subset of `A` that meets all members with at least half of the elements of `A` has at least half of the elements of `A`. The dimension of `F` is finite if and only if for every `ε > 0` the restrictions of `F` to the nonempty finite sets have `ε`-nets of bounded size. |
| 10.4.1 Definition, p. 253 | `IsWeakNet` | Let `X` be a finite set of points in `ℝ^d`. A set `N` of points of `ℝ^d`, not necessarily of `X`, is a weak `ε`-net for `X` if it meets every convex set that contains at least `ε ∣X∣` points of `X`. |
| 10.4.2 Theorem, the weak epsilon net theorem, p. 253 | `theorem_10_4_2` | For every `ε > 0` and every nonempty finite set `X ⊆ ℝ^d` there is a weak `ε`-net of size at most `f(d, ε) = (2 (d + 1))^d / ε^(d + 1)`, a number that does not depend on `X`. |
| 10.4.3 Corollary, p. 253 | `corollary_10_4_3` | Let `μ` be a probability measure concentrated on finitely many points of `ℝ^d`, given by the weights `w x ≥ 0` of the points `x ∈ X` with the sum `1`. For every `ε > 0` there is a set of at most `f(d, ε) = (2 (d + 1))^d / ε^(d + 1)` points that meets every convex set of measure at least `ε`. |
| 10.4.4 Corollary, p. 254 | `corollary_10_4_4` | A finite system of nonempty convex sets in `ℝ^d` has a transversal of at most `f(d, 1/τ*)` points, where `f(d, ε) = (2 (d + 1))^d / ε^(d + 1)` is the bound in 10.4.2. |
| 10.5.1 Theorem, the `(p, q)`-theorem, p. 256 | `theorem_10_5_1` | For `p ≥ q ≥ d + 1` there is a number `HD`, namely `(2 (d + 1))^d ((d + 1) C(d (p - 1) + 1, d + 1))^(d + 1)`, such that every finite family of nonempty convex sets in `ℝ^d` with the `(p, q)`-condition has a transversal of at most `HD` points. For compact sets the same holds for infinite families. |
| Section 10.5, the condition `q ≥ d + 1`, p. 256 | `page_256_hyperplanes` | For `d ≥ 1` and every `n` there are `n` hyperplanes in `ℝ^d` that satisfy the `(d, d)`-condition, and every transversal of them has at least `n/d` points. |
| Section 10.5, sets of large measure, p. 256 | `page_256_measure` | Measurable sets of measure more than `1/2` for a probability measure satisfy the `(4, 3)`-condition, and those of measure more than `c` satisfy the `(p, 3)`-condition if `pc ≥ 2`. Conversely, for every finite family of nonempty convex sets in the plane with the `(4, 3)`-condition there is a probability measure on finitely many points for which all members have measure at least `1/105`. |
| 10.5.2 Lemma, bounded `ν*`, p. 256 | `lemma_10_5_2` | For a finite family of nonempty convex sets in `ℝ^d` with the `(p, d + 1)`-condition, `p ≥ d + 1`, the number `ν*` is at most `(d + 1) C(d (p - 1) + 1, d + 1)`. |
| Section 10.5, exact values, a theorem of Hadwiger and Debrunner, and Exercise 10.5.2, p. 256 | `page_256_exact_values` | If `p ≥ q ≥ d + 1` and `p (d - 1) < (q - 1) d`, where `d ≥ 1`, then `HD_d(p, q) = p - q + 1`. |
| Section 10.5, the bound from the fractional Helly theorem alone, p. 258 | `page_258_logarithm` | `n` nonempty convex sets in `ℝ^d` with the `(p, d + 1)`-condition, `p ≥ d + 1`, have a transversal of at most `C ln n + 1` points, where `C = (d + 1) C(d (p - 1) + 1, d + 1)`; the points are chosen one after another. |
| Section 10.6, the general scheme, p. 259 | `page_259_scheme` | If a fractional Helly theorem and a bound of `τ` in terms of `τ*` hold for a class of sets, both of them hypotheses of the statement, then the class satisfies a `(p, q)`-theorem. |
| 10.6.1 Theorem, the `(p, q)`-theorem for hyperplane transversals, in the plane, p. 259 | `theorem_10_6_1_plane` | For every `p ≥ 3` there is a number `C` such that for every finite family of nonempty convex sets in the plane, among any `p` of which there are three with a line transversal, at most `C` lines are enough to meet all sets. |
| 10.6.2 Lemma, the fractional Helly theorem for line transversals, p. 260 | `lemma_10_6_2` | If at least `α C(n, 3)` of the triples of `n ≥ 3` convex sets in the plane have a line transversal, `α > 0`, then some line meets at least `α n / 12` of the sets. |
| Section 10.6, no Helly theorem for line transversals, p. 261 | `page_261_no_helly` | For every `n ≥ 3` there are `n` pairwise disjoint segments in the plane such that any `n - 1` of them have a line transversal, but all `n` of them do not. This is Exercise 5.1.9(c), p. 82. |
| 10.6.3 Lemma, a weak epsilon net of lines, p. 261 | `lemma_10_6_3` | For `n` lines in the plane, repetitions allowed, and `r ≥ 1` there are at most `K r²` lines such that every connected set that meets more than `n / r` of the given lines meets one of them. |
| Section 10.6, transversal numbers for lines, p. 261 | `page_261_transversal_numbers` | For finite families of nonempty convex sets in the plane the least number of lines that meet all sets is at most `K (τ*)²`, where `τ*` is the fractional transversal number for lines. |
| Section 10.6, transversal numbers and fractional Helly theorems, in part, p. 262 | `page_262_leray` | Finite families with a `d`-Leray nerve have a fractional Helly property for `(d + 1)`-tuples (Alon, Kalai, Matoušek and Meshulam). A class of sets with a fractional Helly property and a selection property satisfies a `(p, q)`-theorem; the quoted theorem has instead a fractional Helly property for the intersections of members. |

**Not formalized:** the quoted results on the constant in 10.2.4, on lower bounds and on ε-approximations
(pp. 239–243); the quoted results on art galleries (pp. 247–250); the quoted bounds for weak epsilon nets
(pp. 253–254); the quoted bounds for `(p, q)`-problems (p. 258); 10.6.1 in dimension `d ≥ 3` (p. 259);
that a fractional Helly property of all intersections of members is enough for a `(p, q)`-theorem (p.
262); the other quoted results; the exercises that are not in the table.

### Chapter 11: Attempts to count k-sets

`k`-sets and `k`-facets in every dimension, halving facets and the Lovász lemma, and planar `k`-sets and halving edges.

| Item | Lean | Statement |
| --- | --- | --- |
| Section 11.1, definition of `k`-sets, p. 265 | `page_265_k_sets` | A `k`-set of a finite set `X` in `ℝ^d` is a subset `X ∩ H` with `k` points, for an open half-space `H`. |
| Section 11.1, definition of `k`-facets, p. 266 | `page_266_k_facets` | For points in general position in `ℝ^d`, `d ≥ 1`, a set `T` of `d` of the points lies on a hyperplane `f = 0` that contains no other point. A `k`-facet is `T` with one of the two sides, such that exactly `k` points are on this side. |
| Section 11.1, orientation, p. 266 | `page_266_orientation` | The two sides of the hyperplane through affinely independent points `a_1, …, a_d` are given by the sign of the determinant with the rows `(a_1, 1), …, (a_d, 1), (x, 1)`. |
| Section 11.1, `k`-sets and `k`-edges in the plane, p. 266 | `page_266_plane` | For a finite set in the plane the number of `k`-facets is the number of directed `k`-edges, and the `k`-sets are the sets of `k` points that are cut off by a line, in the sense of the planar statements of this chapter. |
| Section 11.1, halving facets, p. 266 | `page_266_halving_facets` | For `n` points in general position in `ℝ^d` there are halving facets only if `n = 2k + d` for some `k`. Then a set of `d` points is a halving facet if and only if it is a `k`-facet with both orientations, and there are twice as many `k`-facets as halving facets. |
| Section 11.1, halving edges, p. 266 | `page_266_halving_edges` | Two points of a finite set in the plane are a halving facet if and only if they are a halving edge. |
| Section 11.1, `0`-facets, p. 266 | `page_266_zero_facets` | For at least `d + 1` points in general position in `ℝ^d`, `d ≥ 1`, the facets of the convex hull are the convex hulls of the `0`-facets, and there are as many facets as `0`-facets. |
| Section 11.1, the numbers `KFAC_d(n, k)` and `HFAC_d(n)`, pp. 266–267 | `page_266_maximal_numbers` | The largest numbers of `k`-facets and of halving facets of `n` points in general position in `ℝ^d` are attained, and `2 HFAC_d(n) = KFAC_d(n, (n-d)/2)` if `n - d ≥ 0` is even. |
| Section 11.1, `k`-sets and general position, p. 266 | `page_266_perturbation` | Finitely many points in `ℝ^d` can be moved by less than `ε` into general position such that every `k`-set, for every `k`, is preserved. So the largest number of `k`-sets of `n` points is attained by points in general position. |
| Section 11.1, `k`-sets and cells, p. 266 | `page_266_k_sets_and_cells` | A set is a `k`-set of `n` points in `ℝ^D`, `D ≥ 1`, if and only if it consists of the points above the dual hyperplanes of the points of a cell of level `k` of the dual arrangement, or of the points below these hyperplanes for a cell of level `n-k`. The number of `k`-sets is at least the number of the cells of level `k`, at least the number of the cells of level `n-k`, and at most the sum of both. |
| Section 11.1, `k`-facets and vertices, p. 266 | `page_266_k_facets_and_vertices` | Let `n` points in `ℝ^D`, `D ≥ 1`, and their projections to the first `D-1` coordinates be in general position. Then the dual arrangement is simple, and the `k`-facets correspond to the vertices of level `k` and the vertices of level `n-k-D`; the number of `k`-facets is the sum of the numbers of these vertices. |
| Section 11.1, good coordinates, p. 266 | `page_266_coordinates` | Finitely many points in general position in `ℝ^D`, `D ≥ 1`, can be moved by a linear automorphism such that also the projections to the first `D-1` coordinates are in general position. |
| Section 11.1, `k`-sets by `k`-facets, p. 267 | `page_267_k_sets_by_k_facets` | A set `X` of `n ≥ 1` points in general position in `ℝ^d`, `d ≥ 1`, has at most `2d n^{d-1} + ∑_{j<d, j≤k} KFAC(X, k-j)` `k`-sets. |
| Section 11.1, a bound for `k`-facets, p. 267 | `page_267_upper_bound` | `KFAC_d(n, k) ≤ 12 n^⌊d/2⌋ (k+1)^⌈d/2⌉` for all `d`, `n` and `k`. |
| Section 11.1, the average level, p. 267 | `page_267_average_level` | A simple arrangement of `n ≥ D` hyperplanes in `ℝ^D`, `D ≥ 1`, has `C(n, D)` vertices, all of level at most `n-D`. The average of the numbers of vertices of the levels `0, …, n-D` is `C(n, D-1)/D`, and the average over the levels `0, …, n` is at most `n^{D-1}`. |
| Section 11.1, the average number of `k`-facets, p. 267 | `page_267_average_k_facets` | For a set `X` of `n ≥ d` points in general position in `ℝ^d`, `d ≥ 1`, the sum of `KFAC(X, k)` over `k = 0, …, n-d` is `2 C(n, d)`, and the average is `2 C(n, d-1)/d`. |
| 11.1.1 Theorem, the theorem of Agarwal, Aronov, Chan and Sharir, p. 267 | `theorem_11_1_1` | If `HFAC_d(n) = O(n^{d-c})` for a constant `c > 0`, then there is a constant `C` such that `KFAC_d(n, k) ≤ C n^⌊d/2⌋ (k+1)^{⌈d/2⌉-c}` for all `n` and `k`. |
| Section 11.1, the lower bound for `k`-facets, p. 267 | `page_267_lower_bound` | For `d ≥ 1`, `k ≤ n/2` and `k ≤ n-d` it is `KFAC_d(n, k) ≥ c n^⌊d/2⌋ (k+1)^(⌈d/2⌉-1)` with `c = 1/((2d)^⌊d/2⌋ ⌊d/2⌋! (⌈d/2⌉-1)!)`. The upper bound is `12 (k+1)` times the same product of powers. |
| Section 11.1, the condition for the lower bound, p. 267 | `page_267_condition` | `KFAC_d(n, k) = 0` for `k > n-d`. For example, `KFAC_3(3, 1) = 0`. |
| Section 11.1, bounds for planar `k`-sets and `k`-edges, p. 269 | `page_269_planar_bounds` | A set of `n` points in general position in the plane has at most `8 (k + 1)^(1/3) n` directed `k`-edges and, for `1 ≤ k < n`, at most `8 k^(1/3) n` subsets of `k` points that are cut off by a line. This is the bound of Dey. It implies the bounds `8 (k + 1)^(1/2) n` and `8 k^(1/2) n` of Lovász and of Erdős, Lovász, Simmons and Straus. |
| 11.1.1, the constants of the proof, p. 269 | `page_269_constant` | For every `d` there is a constant `C` such that for all `c ≥ 0` and `B` the bound `HFAC_d(n) ≤ B n^{d-c}` for all `n` implies `KFAC_d(n, k) ≤ C B n^⌊d/2⌋ (k+1)^{⌈d/2⌉-c}` for all `n` and `k`. |
| Section 11.1, bounds in every dimension, p. 270 | `page_270_every_dimension` | For every `d ≥ 1` there are a natural number `s` with `1 ≤ s ≤ (2d-1)^d` and a constant `C` such that `HFAC_d(n) ≤ C n^{d-1/s}` and `KFAC_d(n, k) ≤ C n^⌊d/2⌋ (k+1)^{⌈d/2⌉-1/s}` for all `n` and `k`. |
| Section 11.1 and Exercise 11.3.2, `k`-edges for several values of `k`, p. 270 | `page_270_several_levels` | For `n` points in general position in the plane and a finite set `K` of positive integers, the number of the directed `k`-edges with `k ∈ K` is at most `12 n (∑ k)^(1/2)` and at most `11 n (∣K∣ ∑ k)^(1/3)`, with sums over `k ∈ K`. |
| Exercise 11.1.1, p. 272 | `exercise_11_1_1` | `KFAC_d(n, k) ≤ 2 HFAC_d(2n + d)` for all `d`, `n` and `k`. |
| Exercise 11.1.2, p. 272 | `exercise_11_1_2_topmost`, `exercise_11_1_2` | In a simple arrangement every vertex is the topmost point of exactly one cell, for every generic height. For points in general position in `ℝ^d`, `d ≥ 1`, the number of `k`-facets is at most twice the sum of the numbers of `j`-sets for `k ≤ j ≤ k + d - 1`. |
| Section 11.2, vertices of the middle level on a line, p. 273 | `page_273_middle_vertices` | In an arrangement of `2k + 2` nonvertical lines in general position in the plane every line contains a vertex of the middle level, which is the level `k`. The number of these vertices on a line is odd. |
| Section 11.2, the construction of lines, pp. 273–274 | `page_273_lines` | For every `m ≥ 1` there are `2^m` nonvertical lines in general position in the plane with at least `(m+1) 2^{m-2}` vertices of the middle level, and each of the lines contains such a vertex. |
| Section 11.2, `n log n` halving edges, pp. 273–274 | `page_273_halving_edges` | For every `m ≥ 1` there are `2^m` points in general position in the plane with at least `(m+1) 2^{m-2}` halving edges. For every even `n` there are `n` points in general position in the plane with at least `(n log₂ n)/8` halving edges. |
| Section 11.2, monotonicity, p. 274 | `page_274_monotone` | `HFAC_2(m) ≤ HFAC_2(n)` for `m ≤ n` and even `n`. |
| Section 11.2, the size of the better bound, p. 274 | `page_274_growth` | For every `c > 0` the number `n e^{c √(log n)}` is of smaller order than `n^{1+δ}` for every `δ > 0` and of larger order than `n (log n)^C` for every `C`. |
| Section 11.2, the better lower bound, p. 274 | `page_274_lower_bound` | There is a `c > 0` such that `HFAC_2(n) ≥ n e^{c √(log n)}` for all sufficiently large even `n`. |
| Section 11.2, the construction of Tóth, pp. 274–276 | `page_276_lines` | For every `m` there are `2·6^m·8^{1+2+⋯+(m-1)}` nonvertical lines in general position in the plane and a set of `8^m·8^{1+2+⋯+(m-1)}` vertices of the middle level, at most `8^m` of them on each line. |
| Section 11.2, `n e^{c √(log n)}` halving edges, pp. 274–276 | `page_276_halving_edges` | For `n = 2·6^m·8^{1+2+⋯+(m-1)}` there are `n` points in general position in the plane with at least `(n/2) (4/3)^m` halving edges. For every even `n` there are `n` points in general position in the plane with at least `n e^{√(log n)/5}/8` halving edges. |
| 11.3.1 Lemma, the interleaving lemma, p. 277 | `lemma_11_3_1` | Let `n` points in `ℝ^d` be in general position, `n - d` even, and let the hyperplane `h` contain `d - 1` of them, the set `T`, and no other point. The sides of `h` contain different numbers of points. If `r` points on the side with fewer points complete `T` to a halving facet, then `r + 1` points on the other side do. |
| 11.3.2 Corollary, the Lovász lemma, p. 278 | `corollary_11_3_2` | Let `n` points in `ℝ^d` be in general position. A line that is not parallel to any halving facet meets the relative interiors of at most `C(n, d-1) ≤ n^{d-1}` halving facets, and of at most `C(n, d-1)/2` if `d ≥ 2`. |
| 11.3.3 Theorem for `d = 2`, p. 279 | `theorem_11_3_3_plane` | A set of `n` points in general position in the plane has at most `4 n^(3/2)` halving edges. |
| 11.3.3 Theorem, p. 279 | `theorem_11_3_3` | Let `d ≥ 2`, and let `s > 0` be an exponent for which the second selection lemma 9.2.1 holds in dimension `d-1`. Then `HFAC_d(n) = O(n^{d-1/s})`. |
| Section 11.3 and Exercise 11.3.4 (d), balanced lines, p. 280 | `IsBalancedLine`, `page_280_balanced_lines` | A line is balanced if it contains exactly one red and one blue point and if on each side the number of the red points is equal to the number of the blue points. For disjoint sets of `n` red and `n` blue points in the plane, no three of all points on a line, there are at least `n` balanced lines. |
| 11.4.1 Theorem, the theorem of Dey, p. 283 | `halvingEdges`, `theorem_11_4_1` | A set of `n` points in general position in the plane has at most `4 (n/2)^(1/3) n ≤ 4 n^(4/3)` halving edges, that is, pairs of points of the set such that the line through them has the same number of points of the set on both sides. |
| Section 11.4, the graph of halving edges, p. 283 | `page_283_halving_graph` | For a finite set `X` in the plane two points are adjacent in `halvingGraph` if and only if they are the ends of a halving edge of `X`. |
| 11.4.2 Theorem with the identity (11.2), p. 283 | `theorem_11_4_2` | For an even number `n` of points in general position in the plane, `cr(X) + ∑_x C((deg x + 1)/2, 2) = C(n/2, 2)`. Here `deg x` is the number of halving edges at `x`, and `cr(X)` is the number of pairs of halving edges that cross. |
| Section 11.4, odd degrees, p. 284 | `page_284_odd_degrees` | For an even number of points in general position in the plane every point lies on an odd number of halving edges. |
| Section 11.4, order types, p. 284 | `page_284_order_type` | If two families of points in general position in the plane have the same order type, then they have the same halving edges, and the same pairs of halving edges cross. |
| Section 11.4, convex position, p. 284 | `page_284_convex_position` | For an even number `n` of points in general position and in convex position in the plane there are `n/2` halving edges, each point lies on one of them, and any two of them cross. |
| Section 11.4, the motion of the points, p. 284 | `page_284_motion` | Any two families of `n` points in general position in the plane are connected by finitely many steps. In each step the order type does not change, or there is a mutation: exactly one triple of points changes its orientation. |
| Section 11.4, the effect of a mutation is local, p. 284 | `page_284_mutation` | A mutation at the points `x`, `y`, `z` does not change the halving edges with an end outside of `{x, y, z}` and the crossings of two such edges. |
| Section 11.4, the point that passes over a segment, p. 284 | `page_284_passing_point` | In every mutation in the plane one of the three points passes over the segment between the other two points. This is the point that lies between the other two at the moment of collinearity. |
| Section 11.4, the types of mutations, p. 285 | `page_285_types` | Let `z` pass over the segment between `x` and `y`. The halving edge `{x, y}` is replaced by `{x, z}` and `{y, z}`, or conversely, or there is no halving edge between the three points and the graph and the number of crossings do not change. |
| Section 11.4, the changes in a mutation, p. 285 | `page_285_changes` | Let `z`, of degree `2r+1`, pass over the halving edge `{x, y}`, for an even number of points. Then `deg z` increases by `2`, the other degrees do not change, and `cr(X)` decreases by `r+1`. |
| Sections 11.1 and 11.4, halving triangles in space, p. 286 | `page_286_halving_triangles` | Any `n` points in general position in `ℝ³` have at most `60 n^(5/2)` halving triangles, so `HFAC_3(n) ≤ 60 n^(5/2)`, and `KFAC_3(n, k) ≤ C n (k+1)^(3/2)` with an absolute constant `C`. |
| Section 11.4, convex and concave chains, pp. 287–288 | `page_288_chains` | The halving edges of `n = 2m` points in general position can be divided into at most `n/2` classes, each on the graph of a convex function, and also into at most `n/2` classes on graphs of concave functions. So at most `n²/2` ordered pairs of halving edges cross. |

**Not formalized:** the other quoted results on pp. 269–271, 280 and 285–286, among them the exact maxima
for small `n`; the exercises that are not in the table.

### Chapter 12: Two applications of high-dimensional polytopes

Parameters of graphs, perfect graphs with the polytope `P(G)`, and matching polytopes. The inequalities of Brunn and Minkowski and of Prékopa and Leindler. Order polytopes and chain polytopes, and sorting of partially ordered sets.

| Item | Lean | Statement |
| --- | --- | --- |
| Section 12.1, graph parameters, p. 290 | `page_290_graph_parameters` | The clique number `ω(G)`, the independence number `α(G) = ω(Gᶜ)`, the chromatic number `χ(G)`, the complement and the induced subgraphs of a finite graph; `χ(G) ≥ ω(G)`. |
| Section 12.1, perfect graphs, p. 290 | `page_290_perfect_graph` | A finite graph `G` is perfect if `χ(G′) = ω(G′)` for every induced subgraph `G′`. Induced subgraphs of perfect graphs are perfect, and perfectness is invariant under isomorphisms. |
| Section 12.1, large chromatic number, p. 290 | `page_290_large_chromatic_number` | For each `n` there is a graph with clique number `2` and chromatic number greater than `n`. |
| Section 12.1, odd cycles, p. 291 | `page_291_odd_cycles`, `page_291_odd_cycles_induced` | For `k ≥ 2` the cycle with `2k + 1` vertices has clique number `2` and chromatic number `3`. It is not perfect, and its complement is not perfect. So neither a perfect graph nor its complement has such a cycle as an induced subgraph. |
| The weak perfect graph conjecture, a theorem of Lovász, p. 291 | `page_291_weak_perfect_graph` | A graph is perfect if and only if its complement is perfect. |
| 12.1.1 Definition, the polytope `P(G)`, p. 291 | `definition_12_1_1` | The points `x ∈ ℝ^V` with `x_v ≥ 0` for all vertices `v` and `x(K) ≤ 1` for all cliques `K`, where `x(K)` is the sum of the coordinates over `K`. This set is a convex polytope. |
| Section 12.1, observations on `P(G)`, p. 291 | `page_291_observations` | `P(G)` lies in `[0, 1]^V` and contains the characteristic vectors of the independent sets. Each integral vector in `P(G)` is the characteristic vector of an independent set. |
| Section 12.1, weights, pp. 291–292 | `page_292_weights` | For weights `w : V → ℕ`, `ω(G, w)` is the largest weight of a clique, and `χ(G, w)` is the smallest number of independent sets that cover every vertex `v` exactly `w(v)` times. Always `ω(G, w) ≤ χ(G, w)`. If `w` is the characteristic function of a set, then these are the numbers of the induced subgraph. |
| 12.1.2 Theorem, p. 292 | `theorem_12_1_2` | For a finite graph `G` the following are equivalent: `G` is perfect; `ω(G, w) = χ(G, w)` for all weights `w : V → ℕ`; all vertices of `P(G)` are integral; the complement of `G` is perfect. |
| Section 12.1, the vertices of `P(G)`, p. 292 | `page_292_vertices` | The characteristic vectors of the independent sets are vertices of `P(G)`. There are no other vertices if and only if `G` is perfect. |
| Section 12.1, the clique in the proof of 12.1.2, p. 293 | `page_293_clique` | If all vertices of `P(G)` are integral and `G` has a vertex, then there is a clique that meets every independent set of the largest size `α(G)`. |
| Section 12.1, `STAB(G)` and `QSTAB(G)`, p. 293 | `page_293_independent_set_polytope` | `P(G)` is the convex hull of the characteristic vectors of the independent sets of `G` if and only if `G` is perfect. |
| Section 12.1, the matching polytope, p. 294 | `page_294_matching_polytope` | The matching polytope of a graph is the convex hull of the characteristic vectors of its matchings. Its points satisfy the inequalities of Edmonds: `x_e ≥ 0`; the sum over the edges at a vertex is at most `1`; the sum over the edges in a set `S` of vertices is at most `(∣S∣ - 1) / 2` if `∣S∣` is odd. |
| Section 12.1, matchings of bipartite graphs, p. 294 | `page_294_bipartite` | For a bipartite graph the inequalities `x_e ≥ 0` for the edges and `∑ x_e ≤ 1` for the edges at each vertex describe the matching polytope. |
| Section 12.2, the equivalent radius, pp. 296–297 | `slice`, `equivalentRadius`, `page_297_equivalent_radius` | The slice of `C ⊆ ℝ^(n+1)` by `{x₁ = t}` has a volume `v(t)`; the ball of radius `r(t)` in `ℝ^n`, `n ≥ 1`, has the same volume. |
| 12.2.2 Theorem, the Brunn–Minkowski inequality, p. 297 | `theorem_12_2_2` | `vol(A + B)^(1/n) ≥ vol(A)^(1/n) + vol(B)^(1/n)` for nonempty compact sets `A` and `B` in `ℝ^n`, `n ≥ 1`. |
| 12.2.1 Theorem, Brunn's inequality for slice volumes, p. 297 | `theorem_12_2_1` | Let `C` be a compact convex set in `ℝ^(n+1)`, `n ≥ 1`, and let `v(t)` be the volume of the slice of `C` at `t`. The function `v(t)^(1/n)`, and so the equivalent radius `r(t)`, is concave on the projection of `C` on the first axis. It follows that `v(t) ≥ min (v(t₁)) (v(t₂))` for `t₁ < t < t₂`. |
| Section 12.2, from the Brunn–Minkowski inequality to slices, pp. 297–298 | `page_297_slices` | If the nonempty convex sets `A` and `B` of `ℝ^n` are placed in the hyperplanes `{x₁ = 0}` and `{x₁ = 1}` of `ℝ^(n+1)`, then the slice of the convex hull of the union at `t ∈ [0, 1]` is `(1 - t) A + t B`. |
| Section 12.2, the Prékopa–Leindler inequality, p. 300 | `page_300_prekopa_leindler` | Let `0 < t < 1`, and let `f`, `g`, `h` be nonnegative measurable functions on `ℝ^n` with `h((1 - t) x + t y) ≥ f(x)^(1 - t) g(y)^t` for all `x`, `y`. Then `∫ h ≥ (∫ f)^(1 - t) (∫ g)^t`. Only `h` has to be measurable; for the other functions the lower integral is taken. The values and the integrals may be infinite. |
| Section 12.2, the dimension-free form of the Brunn–Minkowski inequality, p. 300 | `page_300_dimension_free` | `vol((1 - t) A + t B) ≥ vol(A)^(1 - t) vol(B)^t` for measurable sets `A`, `B` in `ℝ^n` and `0 < t < 1`. |
| Section 12.3, sorting without information, p. 302 | `page_302_sorting_without_information` | For a set of `n` elements without given comparisons every sorting procedure needs at least `n log₂ (n / e)` comparisons for some linear ordering, and there is a procedure with at most `6 n log₂ n` comparisons. |
| Section 12.3, linear extensions, pp. 302–303 | `page_303_linear_extensions` | The set `E(r)` of the linear extensions of a partial ordering `r` of a finite set is not empty, and it has only one element if and only if `r` is linear. A set of `n` elements has `n!` linear orderings. |
| Section 12.3, the outcome of a comparison, p. 303 | `page_303_add_pair` | `r + (a, b)` is the transitive closure of `r ∪ {(a, b)}`. If `a` and `b` are incomparable, then it is a partial ordering, and `e(r + (a, b)) + e(r + (b, a)) = e(r)` for the numbers of linear extensions. |
| Section 12.3, the lower bound for sorting, p. 303 | `page_303_lower_bound` | Every sorting procedure for `r`, given by a comparison tree, needs at least `log₂ e(r)` comparisons for some linear extension of `r`. |
| 12.3.1 Theorem, efficient comparison, p. 303 | `theorem_12_3_1` | If `r` is not linear, then there are elements `a` and `b` with `δ ≤ e(r + (a, b)) / e(r) ≤ 1 - δ`, where `δ = e⁻² ≈ 0.135`. |
| Section 12.3, sorting by efficient comparisons, p. 303 | `page_303_sorting` | If 12.3.1 holds with a constant `0 < δ < 1` for the partial orderings of a finite set, then each of them can be sorted with at most `⌈log_{1/(1-δ)} e(r)⌉` comparisons. This holds with `δ = e⁻²`, and `6 log₂ e(r)` comparisons are enough. |
| Section 12.3, the constant `1/3`, p. 303 | `page_303_one_third` | The ordering of three elements with one relation has three linear extensions. For it the statement of 12.3.1 holds with the number `δ` if and only if `δ ≤ 1/3`. |
| 12.3.2 Definition, the order polytope, p. 303 | `definition_12_3_2` | The points `x ∈ [0, 1]^X` with `x_a ≤ x_b` for all `a ≤ b`. This set is compact and convex, and it is the convex hull of a finite set. |
| 12.3.1 Theorem with the constant of the book, p. 303 | `theorem_12_3_1_constant` | If `r` is not linear, then there are elements `a` and `b` with `δ ≤ e(r + (a, b)) / e(r) ≤ 1 - δ`, where `δ = 1/(2e) ≈ 0.184`. |
| Section 12.3, sorting with the constant of the book, p. 303 | `page_303_sorting_constant` | Every partial ordering `r` of a finite set can be sorted with at most `⌈log_{1/(1-δ)} e(r)⌉` comparisons, where `δ = 1/(2e)`, and with at most `⌈(7/2) log₂ e(r)⌉` comparisons. |
| 12.3.3 Observation, the vertices of the order polytope, p. 304 | `observation_12_3_3` | The vertices are the characteristic vectors of the up-sets, and the order polytope is their convex hull. |
| 12.3.4 Observation, the volume of the order polytope, p. 304 | `observation_12_3_4_i`, `observation_12_3_4_ii` | For a linear ordering of `n` elements the order polytope is the convex hull of `n + 1` affinely independent points and has the volume `1 / n!`. For a partial ordering `r` the simplices of the linear extensions cover the order polytope and have disjoint interiors, and the volume is `e(r) / n!`. |
| Section 12.3, heights, pp. 304–305 | `page_305_height` | The position of `a` in a linear ordering is the number of the elements `x ≤ a`. The height of `a` in a partial ordering is the mean of its positions in the linear extensions. |
| 12.3.5 Lemma, the centre of gravity of the order polytope, p. 305 | `lemma_12_3_5` | The centre of gravity has the coordinates `h(a) / (n + 1)`, where `h(a)` is the height of `a`. |
| Section 12.3 and Exercise 12.3.1, close heights, p. 305 | `page_305_close_heights` | If `r` is not linear, then there are two different elements whose heights differ by less than `1`. Any two such elements are incomparable and satisfy the inequalities of 12.3.1 with `δ = e⁻²`. |
| Section 12.3, the two parts of the order polytope, p. 305 | `page_305_slices` | The hyperplane `x_a = x_b` divides the order polytope of `r` into those of `r + (a, b)` and `r + (b, a)`. |
| Section 12.3, close heights with the constant of the book, p. 305 | `page_305_close_heights_constant` | Any two different elements whose heights differ by less than `1` satisfy the inequalities of 12.3.1 with `δ = 1/(2e)`. |
| Section 12.3, a hyperplane near the centre of gravity, pp. 305–308 | `page_306_convex_bodies` | Let `P` be a compact convex set of dimension `n` and `φ` a linear form that maps `P` onto `[-1, 1]` and whose value at the centre of gravity of `P` has absolute value at most `1/(n + 1)`. The hyperplane `{φ = 0}` divides `P` into two parts, and each of them has at least the part `1/(2e)` of the volume. |
| Section 12.3, the chain polytope, p. 309 | `page_309_chain_polytope` | The convex hull of the characteristic vectors of the antichains of a finite partially ordered set is the polytope of the independent sets of the comparability graph. It consists of the points with nonnegative coordinates whose sums over chains are at most `1`. The comparability graph is perfect. |
| Section 12.3, the volume of the chain polytope, p. 309 | `page_309_volume` | The chain polytope of a partial ordering `r` of `n` elements has the volume `e(r) / n!` of the order polytope. There is a bijection of `ℝ^n` that preserves the volume and maps the order polytope onto the chain polytope. |

**Not formalized:** the other direction of the strong perfect graph conjecture, which is a theorem of
Chudnovsky, Robertson, Seymour and Thomas (p. 291), the remarks on computational complexity and
algorithms and the function `ϑ` of Lovász (pp. 290–293), the theorem of Edmonds that the odd set
inequalities describe the matching polytope of every graph, and totally unimodular matrices (p. 294);
Lemma 12.2.3 and the proof of 12.2.2 with brick sets (pp. 298–300), since 12.2.2 is proved here with the
Prékopa–Leindler inequality; mixed volumes (p. 301); 12.3.1 with the larger constants that are quoted (p.
308), Fredman's bound, algorithms for the volume and for sorting, and the graph entropy (pp. 308–309);
the other exercises.

### Chapter 13: Volumes in high dimension

Volumes of balls, nets on the sphere, sections of the cube, polytopes with few vertices in a ball, and simplices in a ball and about a ball; intersections of slabs and the Blaschke–Santaló inequality; ellipsoids and John's lemma, and a parallelotope around a convex body.

| Item | Lean | Statement |
| --- | --- | --- |
| Section 13.1, the volume of the ball, pp. 311–312 | `page_312_ball_volume` | The volume of the unit ball of `ℝ^n` is `π^(n/2) / Γ(n/2 + 1)`, and it is `π^⌊n/2⌋` divided by the product of the numbers `n/2 - i` with `0 ≤ i < ⌈n/2⌉`. |
| Section 13.1, the ball in the unit cube, p. 312 | `page_312_ball_in_cube` | The ball of radius `1/2` around the centre of the cube `[0, 1]^n` lies in the cube. The volume of the cube is `1`, and that of the ball is `α / 2^n`, where `α` is the volume of the unit ball. |
| Section 13.1, numerical values, p. 312 | `page_312_values` | The volume of the ball in the unit cube is between `0.52` and `0.53` for `n = 3` and less than `10^(-3)` for `n = 11`. For `n = 20` the ratio of the volumes of the cube and the ball is between `40` and `41` million. |
| Section 13.1, the order of the volume, p. 312 | `page_312_asymptotics` | The volume of the ball in the unit cube is at most `(π e / (2 n))^(n/2)` for all `n`, and it is asymptotically equal to `(π e / (2 n))^(n/2) / √(π n)`. |
| Section 13.1, the ball of volume `1`, p. 312 | `page_312_unit_volume_ball` | For `n ≥ 1` exactly one ball around the origin of `ℝ^n` has volume `1`. Its radius divided by `√n` tends to `1 / √(2 π e)`, and this number lies between `0.241` and `0.242`. |
| Section 13.1, balls that enclose a ball, p. 313 | `page_313_enclosed_ball` | For `n ≥ 1` the ball of radius `(√n - 1) / 2` around the centre of the unit cube touches the balls of radius `1/2` around all vertices of the cube. It is contained in the cube if and only if `n ≤ 4`. |
| Section 13.1, sections of the ball of volume `1`, p. 313 | `page_313_ball_sections` | In `ℝ^(n+1)` all sections of the ball of volume `1` by hyperplanes through its centre have the same `n`-dimensional volume `s_n`, and `s_n` tends to `√e`. |
| Section 13.1, the vectors `±e_i`, p. 313 | `page_313_basis_dense` | Every point of the unit sphere of `ℝ^n` is at distance at most `√(2 - 2 / √n)`, hence at most `√2`, from one of the `2 n` vectors `e_i` and `-e_i`. |
| Section 13.1, nets in metric spaces, pp. 313–314 | `page_314_nets` | Let `η ≥ 0`. In a metric space every maximal set with distances greater than `η` is `η`-dense, and every set with distances greater than `η` is contained in a maximal one. |
| Section 13.1, Ball's theorem on sections of the cube, p. 313 | `page_313_cube_sections` | The section of the unit cube `[0, 1]^n` by a hyperplane has `(n - 1)`-dimensional volume at most `√2`. For `n ≥ 2` there is a hyperplane for which the volume is `√2`. |
| Section 13.1, the cube and a ball for the problem of Busemann and Petty, p. 313 | `page_313_cube_and_ball` | In every sufficiently high dimension there is a ball with centre `0` whose sections by hyperplanes through `0` all have larger volume than those of the cube `[-1/2, 1/2]^n`, while the volume of the ball is smaller than that of the cube. |
| 13.1.1 Lemma, p. 314 | `lemma_13_1_1` | A set `N ⊆ S^(n-1)` is an `η`-net if the distances of its points are greater than `η` and `N` is maximal by inclusion with this property. For `0 < η ≤ 1` every subset of `S^(n-1)` with distances greater than `η` has at most `(4 / η)^n` points, so this holds for every `η`-net. Every point of the sphere is at distance at most `η` from every `η`-net, and `η`-nets exist. |
| 13.2.1 Theorem, p. 315 | `theorem_13_2_1` | If a convex polytope `P` is contained in the unit ball `B` of `ℝ^n` and has at most `N` vertices, then `vol(P) / vol(B) ≤ (C ln(N/n + 1) / n)^(n/2)` with `C = 50`. |
| Formula (13.1), p. 315 | `formula_13_1` | In the situation of 13.2.1, `vol(P) / vol(B) ≤ (C ln N / n)^(n/2)` with `C = 10`. |
| Section 13.2, membership oracles, pp. 316–317 | `page_317_oracle`, `page_317_oracle_bodies` | Let `x_1, …, x_N` be points of `ℝ^n` and `K` the convex hull of those that lie in the unit ball `B`. Then the sets `K` and `B` contain the same points `x_i`, and `vol(B) ≥ (c n / ln(N/n + 1))^(n/2) vol(K)` with `c = 1/50`. For `1 ≤ n ≤ N` there is, with `c = 1/100`, also such a compact convex set `K` that contains the ball of radius `1 / √n`; if `n ≥ 2` and `N ≤ n^a`, then `vol(B) ≥ (n / (100 a ln n))^(n/2) vol(K)` for this set. |
| Section 13.2, the largest simplex in the ball, p. 317 | `page_317_largest_simplex`, `page_317_largest_simplex_iff` | Among the `n`-dimensional simplices in the unit ball of `ℝ^n` the regular inscribed simplex has the largest volume. For `n ≥ 1` a simplex has this volume only if it is regular and its vertices lie on the unit sphere. |
| 13.2.2 Lemma, p. 317 | `lemma_13_2_2`, `lemma_13_2_2_balls`, `enclosingRadius`, `inscribedRadius` | For `n ≥ 1` the circumradius of an `n`-dimensional simplex is at least `n` times its inradius. If the simplex contains a ball of radius `r` and lies in a ball of radius `R`, then `n r ≤ R`. |
| Section 13.2, the smallest simplex about the ball, p. 318 | `page_318_smallest_simplex`, `page_318_smallest_simplex_iff`, `page_318_regular_circumscribed` | Among the `n`-dimensional simplices that contain the unit ball of `ℝ^n` the regular circumscribed simplex, whose vertices have the distance `n` from the origin, has the smallest volume. For `n ≥ 1` it is the only one. |
| Section 13.2, the touching points, p. 318 | `page_318_touching_points` | If an `n`-dimensional simplex has the smallest volume among the simplices that contain the unit ball, `n ≥ 1`, then each facet touches the ball exactly in its centre of gravity. |
| Section 13.2, orthogonal neighbourhoods, p. 318 | `page_318_orthogonal_neighborhood` | The volume of the orthogonal `ρ`-neighbourhood of a `j`-dimensional simplex `F` in `ℝ^n` is `vol_j(F) ρ^(n - j)` times the volume of the unit ball of `ℝ^(n - j)`. |
| 13.2.3 Lemma, p. 318 | `lemma_13_2_3` | Let `S` be an `n`-dimensional simplex in the unit ball, `x ∈ S` and `1 ≤ k ≤ n`. Then `x` lies in the orthogonal `ρ`-neighbourhood of the convex hull of some `k` vertices of `S`, where `ρ² = ∑ 1 / i²`, summed over `k ≤ i ≤ n`. |
| Section 13.2, a bound for the radius in 13.2.3, p. 319 | `page_319_radius` | For `k ≥ 2` the number `ρ(n, k)²` of 13.2.3 is at most `1 / (k - 1)`. |
| Section 13.2, the number `M(k - 1)`, p. 319 | `page_319_regular_simplex` | A `(k - 1)`-dimensional simplex in the unit ball of `ℝ^n` has at most the `(k - 1)`-dimensional volume `M(k - 1) = (k / (k - 1))^((k - 1)/2) √k / (k - 1)!`. |
| Formula (13.2), p. 319 | `formula_13_2` | Let `P` be a convex polytope in the unit ball `B^n` with at most `N` vertices and `1 ≤ k ≤ n`. Then `vol(P) / vol(B^n)` is at most `C(N, k) M(k - 1) ρ(n, k)^(n - k + 1) vol(B^(n - k + 1)) / vol(B^n)`, with `M(k - 1)` as above and `ρ(n, k)` as in 13.2.3. |
| Section 13.2, Vaaler's theorem, p. 320 | `page_320_vaaler` | The section of the cube `[-1, 1]^N` by a linear subspace `V` of dimension `n` has `n`-dimensional volume at least `2^n`. |
| Section 13.2, slabs with normals of length at most `1`, p. 320 | `page_320_slabs` | Let `u_1, …, u_N` be vectors of `ℝ^n` of length at most `1`, and let `K` be the intersection of the slabs `{x ∣ ∣⟨u_i, x⟩∣ ≤ 1}`. Then `vol(B) / vol(K) ≤ ((C / n) ln(N/n + 1))^(n/2)` with `C = 12`, where `B` is the unit ball. |
| Section 13.2, the bound of Ball and Pajor for slabs, p. 320 | `page_320_ball_pajor`, `page_320_ball_pajor_le_two`, `page_320_ball_pajor_cube` | Let `K` be the intersection of the slabs `{x ∣ ∣⟨u_i, x⟩∣ ≤ 1}` for vectors `u_1, …, u_N` of `ℝ^n`, `n ≥ 1`, and let `R = ((1/n) ∑ ‖u_i‖^p)^(1/p)`. Then `vol(K)^(1/n) ≥ 2 / (√(p/2) R)` for `p ≥ 2`, and `vol(K)^(1/n) ≥ 2 / R` for `1 ≤ p ≤ 2`. For the standard basis `R = 1` and `vol(K)^(1/n) = 2`, which is less than `2 / √(p/2)` for `p < 2`. |
| Section 13.2, the Blaschke–Santaló inequality, p. 320 | `page_320_blaschke_santalo`, `page_320_blaschke_santalo_centroid`, `page_320_ball_volume` | Let `K` be a convex body in `ℝ^n` that is symmetric about the origin or has the origin as its centre of gravity. Then `vol(K) vol(K*) ≤ vol(B)²` for the polar body `K*` and the unit ball `B`. Moreover, `vol(B)² ≤ c₁^n / n!` with `c₁ = 2π`. |
| Section 13.2, from slabs to polytopes, p. 320 | `page_320_slabs_and_polytopes`, `page_320_polytopes_in_balls` | If `K` is the intersection of the slabs `{x ∣ ∣⟨u_i, x⟩∣ ≤ 1}` and `P` is the convex hull of the points `u_i`, then `vol(P) vol(K) ≤ vol(B)²`. With the bound for slabs this gives 13.2.1 with `C = 12`. |
| Section 13.2, the parallelotope algorithm, p. 321 | `page_321_parallelotope` | Let `K` be a compact convex set in `ℝ^n`, `n ≥ 1`, with interior points. One can choose vectors `v_1, …, v_n ≠ 0` and points `p_i, q_i ∈ K` where `⟨v_i, x⟩` has its minimum and its maximum on `K`, such that `v_i` is orthogonal to `q_j - p_j` for all `j < i`. For all such choices the `n` pairs of supporting hyperplanes bound a parallelotope `P`, the convex hull `Q` of the `2n` points satisfies `Q ⊆ K ⊆ P`, and `vol(P) ≤ n! vol(Q)`. |
| Section 13.3, a polytope from a `1`-net, pp. 322–323 | `page_323_net` | Let `k ≥ 1`. If every point of the unit sphere of `ℝ^k` is at distance at most `1` from a finite subset `V` of the sphere, then `conv(V)` contains the ball of radius `1/2`. There is such a set `V` with at most `4^k` points. |
| Section 13.3, polytopes that contain a large ball, p. 322 | `section_13_3` | For `n ≥ 2` and `2 n ≤ N ≤ 4^n` there is a polytope in the unit ball of `ℝ^n` that has `N` vertices and contains the ball of radius `c √(ln(N/n) / n)`, `c = 1/5`. |
| Section 13.3, 13.2.1 is tight, p. 322 | `section_13_3_tight` | For `n ≥ 2` and `2 n ≤ N ≤ 4^n` there is a polytope `P` with `N` vertices in the unit ball `B` of `ℝ^n` with `vol(P) / vol(B) ≥ (c ln(N/n + 1) / n)^(n/2)`, `c = 1/50`. |
| Exercise 13.2.1(a), p. 322 | `exercise_13_2_1_a` | The regular `n`-dimensional simplex inscribed in the unit ball, `n ≥ 1`, has the circumradius `1` and the inradius `1 / n`. |
| Exercise 13.2.1(b), p. 322 | `exercise_13_2_1_b` | For `n ≥ 1` there are regular `n`-dimensional simplices inscribed in the unit ball, and their volume is `((n + 1) / n)^(n/2) √(n + 1) / n!`. |
| Exercise 13.2.2, p. 322 | `exercise_13_2_2` | If the vertices of an `n`-dimensional simplex lie on the unit sphere and the tangent hyperplane at each vertex is parallel to the opposite facet, then the simplex is regular. |
| Exercise 13.2.3, p. 322 | `exercise_13_2_3` | If a facet of a simplex that contains the unit ball touches the ball in a point that is not the centre of gravity of the facet, then there is a simplex of smaller volume that contains the ball. That it arises by moving the hyperplane of the facet is not stated. |
| Section 13.3, the crosspolytope, p. 323 | `page_323_crosspolytope` | For `q ≥ 1` the convex hull of the vectors `e_i` and `-e_i` in `ℝ^q` contains the ball of radius `1 / √q`. |
| Section 13.3, the combined construction, pp. 323–324 | `page_324_combined` | Let `V_0` be a finite subset of the unit sphere of `ℝ^k` whose convex hull contains the ball of radius `1/2`. The copies of `V_0` in the `q` factors of `ℝ^k × … × ℝ^k` are together `q ∣V_0∣` points of the unit sphere, and their convex hull contains the ball of radius `1 / (2 √q)`. |
| 13.4.1 Theorem, John's lemma, with Exercise 13.4.2, p. 325 | `theorem_13_4_1` | Every compact convex set `K` in `ℝ^n` with interior points contains an ellipsoid whose image under the homothety with the ratio `n` from its centre contains `K`. If `K` is symmetric about the origin, then the centre is the origin and the ratio is `√n`. |
| Section 13.4, the ratio `n` for simplices, p. 325 | `page_325_simplex` | If an `n`-dimensional simplex contains an ellipsoid and lies in its image under the homothety with the ratio `t ≥ 0` from the centre, then `t ≥ n`. |
| Section 13.4, the ratio `√n` for the cube, p. 325 | `page_325_cube` | If the cube `[-1, 1]^n` contains an ellipsoid and lies in its image under the homothety with the ratio `t ≥ 0` from the centre, then `t ≥ √n`. |
| Section 13.4, the definition of ellipsoids, p. 325 | `page_325_ellipsoid` | Ellipsoids are the images of the unit ball `B^n` under the maps `x ↦ A x + c` with a nonsingular matrix `A`. |
| Section 13.4, formula (13.3), p. 325 | `formula_13_3` | For `a_1, …, a_n > 0` the image of `B^n` under the diagonal matrix with the entries `a_i` is the ellipsoid `∑ x_i² / a_i² ≤ 1`, and its volume is `a_1 ⋯ a_n vol(B^n)`. |
| Section 13.4, the normal form of an ellipsoid, p. 325 | `page_325_normal_form` | A translation followed by a linear isometry takes every ellipsoid to an ellipsoid `∑ x_i² / a_i² ≤ 1` with `a_1, …, a_n > 0`. |
| Section 13.4, the ellipsoid of largest volume, p. 325 | `page_325_maximal_ellipsoid` | A compact convex set `K` in `ℝ^n` with interior points contains exactly one ellipsoid of largest volume, and this ellipsoid has the properties in 13.4.1. |
| Section 13.4, John's theorem on the contact points, p. 327 | `page_327_contact_points` | Let `K` be a compact convex set in `ℝ^n`. The unit ball is the ellipsoid of largest volume in `K` if and only if it is contained in `K` and there are unit vectors `u_1, …, u_m` on the boundary of `K` and numbers `w_i > 0` with `∑ w_i u_i = 0` and `∑ w_i ⟨u_i, x⟩ u_i = x` for all `x`. |
| Section 13.4 and Exercise 13.4.3, the enclosing ellipsoid of smallest volume, p. 327 | `page_327_minimal_ellipsoid` | For every bounded set `X` in `ℝ^n` that is not contained in a hyperplane there is exactly one ellipsoid of smallest volume that contains `X`. |
| Exercise 13.4.1, p. 328 | `exercise_13_4_1` | For a nonsingular matrix `A` the ellipsoid `A B^n` is the set of all `x` with `xᵀ B x ≤ 1`, where `B = (A Aᵀ)⁻¹` is positive definite. There is an orthogonal matrix `T` such that `T B Tᵀ` is diagonal with entries `λ_i > 0`, and `T` takes the ellipsoid to `∑ λ_i x_i² ≤ 1`, with the semiaxes `λ_i^(-1/2)`. |

**Not formalized:** the quoted answer to the problem of Busemann and Petty in each dimension (p. 313); the
inverse Blaschke–Santaló inequality (pp. 317, 320–321); the quoted results on polytopes in `ℓ_p`-balls
and on the approximation of the ball by polytopes (pp. 320–321); the quoted results on algorithms for the
volume (pp. 316–317, 320–322), among them the bound `(c n / log n)^n` for deterministic algorithms; the
quoted results on the computation of ellipsoids (p. 327); the inequality for the volumes in Exercise
13.4.3(b) as a separate statement; the other exercises.

### Chapter 14: Measure concentration and almost spherical sections

Measures on the sphere, measure concentration on the sphere, for the Gaussian measure, for the cube and for permutations, the reverse isoperimetric inequality, medians, Lévy's lemma, the Laplace functional, averages of norms, spherical sections of ellipsoids, almost spherical sections of the cube and of symmetric convex bodies, the numbers of vertices and facets of symmetric polytopes, and Dvoretzky's theorem.

| Item | Lean | Statement |
| --- | --- | --- |
| Section 14.1, the surface measure of the sphere, pp. 330–332 | `page_332_surface_measure` | For `n ≥ 1` the uniform measure `P` on the unit sphere `S^(n-1)` of `ℝ^n` is a probability measure, it is invariant under all linear isometries, and for a measurable set `A ⊆ S^(n-1)` the number `P[A]` is the volume of the union of the segments from `0` to the points of `A`, divided by the volume of the unit ball. |
| Section 14.1, the band around the equator, p. 330 | `page_330_equator` | For `n ≥ 2` and a coordinate `x_i` there is `w` such that the band `-w ≤ x_i ≤ w` contains `90` percent of the sphere `S^(n-1)`, and every such `w ≥ 0` satisfies `7 / (10 √n) ≤ w ≤ 16 / (5 √n)`. |
| Section 14.1, formula (14.1), p. 331 | `formula_14_1` | `vol((A + B) / 2) ≥ √(vol(A) vol(B))` for nonempty compact sets `A` and `B` in `ℝ^n`. |
| 14.1.1 Theorem, measure concentration on the sphere, p. 331 | `theorem_14_1_1`, `theorem_14_1_1_dimension_one` | Let `A ⊆ S^(n-1)` be a measurable set with `P[A] ≥ 1/2`, and let `A_t` be its closed `t`-neighbourhood in the sphere. For all `n` and all `t ≥ 0` one has `1 - P[A_t] ≤ 2 (1 - t²/8)^(2n)` and `1 - P[A_t] ≤ 2 e^(-t² n / 4)`. For `n = 1`, `t = 19/10` and a set `A` of one point, `1 - P[A_t] = 1/2 > 2 e^(-t² n / 2)`. |
| 14.1.2 Lemma, p. 331 | `lemma_14_1_2` | If `x` and `y` are points of the unit sphere at distance at least `t ≥ 0` and `α, β ∈ [0, 1]`, then the midpoint of `α x` and `β y` has norm at most `1 - t²/8`. |
| 14.1.1 Theorem, the exponent of the text, p. 331 | `theorem_14_1_1_printed` | Let `A ⊆ S^(n-1)` be a set with `P[A] ≥ 1/2`, and let `t ≥ 0`. If `n ≥ 2` or `t ≤ 1`, then `1 - P[A_t] ≤ 2 e^(-t² n / 2)`. |
| Section 14.1, two sets on the sphere, p. 332 | `page_332_two_sets` | If the measurable sets `A, B ⊆ S^(n-1)`, `n ≥ 1`, have distance at least `t`, then `P[A] P[B] ≤ (1 - t²/8)^(2n)`. If `P[A] ≥ α > 0`, then `1 - P[A_t] ≤ e^(-t² n / 4) / α`. |
| 14.2.1 Proposition, p. 333 | `proposition_14_2_1` | If `A ⊆ ℝ^d` is a nonempty compact set and `B` is a ball with `vol(B) = vol(A)`, then `vol(A_t) ≥ vol(B_t)` for all `t ≥ 0`. |
| Section 14.2, the isoperimetric inequality on the sphere, p. 333 | `page_334_sphere_isoperimetry`, `page_333_balls` | Let `C = {x ∈ S^(n-1) : ⟨v, x⟩ ≥ c}` with `‖v‖ = 1` be a spherical cap, and let `A ⊆ S^(n-1)` be a nonempty set with `P[C] ≤ P[A]`. Then `P[C_t] ≤ P[A_t]` for all `t ≥ 0`. For `n ≥ 2` and `0 < p < 1` there is a cap with `P[C] = p` for every unit vector `v`. The `r`-ball around `v` in the sphere is the cap with `c = 1 - r²/2`. |
| Section 14.2, the Gaussian measure, p. 334 | `page_334_gaussian_measure` | The measure `γ` on `ℝ^n` with the density `(2 π)^(-n/2) e^(-‖x‖²/2)` is a probability measure. It is the distribution of `(Z_1, …, Z_n)` for independent variables `Z_i` with the standard normal distribution, and it is invariant under all linear isometries. |
| Section 14.2, the measure of a cap, p. 334 | `page_334_cap` | `P[x_i ≥ sin θ] ≤ (cos θ)^(n-1) / 2` on the sphere `S^(n-1)` for `0 ≤ θ ≤ π/2`. |
| Section 14.2, concentration for a hemisphere, p. 334 | `page_334_hemisphere` | For the hemisphere `C = {x ∈ S^(n-1) : x_i ≤ 0}`, `n ≥ 2`, one has `1 - P[C_t] ≤ 2 e^(-t² n / 2)` for all `t ≥ 0`. |
| 14.2.2 Theorem, concentration of the Gaussian measure, p. 334 | `theorem_14_2_2` | If `A ⊆ ℝ^n` is measurable and `γ(A) ≥ 1/2`, then `γ(A_t) ≥ 1 - 2 e^(-t²/4)` for all `t ≥ 0`, and `γ(A_t) ≥ 1 - 2^(θ/(1-θ)) e^(-θ t²/2)` for every `θ` with `0 < θ < 1`. |
| Section 14.2, the isoperimetric inequality for the Gaussian measure, p. 334 | `page_334_gaussian_isoperimetry` | Let `A ⊆ ℝ^n`, let `H` be a half-space `{x : ⟨v, x⟩ ≤ c}` with `‖v‖ = 1`, and let `γ(H) ≤ γ(A)`. Then `γ(H_t) ≤ γ(A_t)` for all `t ≥ 0`. For `0 < γ(A) < 1` there is a half-space with `γ(H) = γ(A)` for every unit vector `v`. |
| 14.2.2 Theorem, the exponent of the text, p. 334 | `theorem_14_2_2_printed` | If `γ(A) ≥ 1/2`, then `γ(A_t) ≥ 1 - e^(-t²/2)` for all `t ≥ 0`, and even `γ(A_t) ≥ 1 - e^(-t²/2) / 2`. |
| Section 14.2, the measure of a cap from below and above, p. 334 | `page_334_cap_estimates`, `page_334_cap_constant` | Let `n ≥ 3` and `C(τ) = {x ∈ S^(n-1) : x_i ≥ τ}`. If `0 ≤ τ ≤ √(2/n)`, then `1/13 ≤ P[C(τ)] ≤ 1/2`. If `√(2/n) ≤ τ < 1`, then `(1 - τ²)^((n-1)/2) / (6 τ √n) < P[C(τ)] < (1 - τ²)^((n-1)/2) / (2 τ √n)`. For `n = 13` and `τ = √(2/n)` the measure is less than `1/12`. |
| Section 14.2, Lipschitz functions for the Gaussian measure, p. 335 | `page_335_gaussian_lipschitz` | If `f : ℝ^n → ℝ` has the Lipschitz constant `1`, then `γ[∣f - E f∣ ≥ t] ≤ 2 e^(-t²/2)` for all `t ≥ 0`. |
| Section 14.2, the sphere from the Gaussian measure, p. 335 | `page_335_sphere` | If `f` is a function on `S^(n-1)`, `n ≥ 1`, with the Lipschitz constant `1`, then `P[∣f - E f∣ ≥ t] ≤ 2 e^(-t² n / 12)` for all `t ≥ 0`. |
| 14.2.3 Theorem, measure concentration for the cube, p. 335 | `theorem_14_2_3` | Let `A ⊆ {0, 1}^n` have at least `2^(n-1)` elements, and let `A_t` be the set of the words that differ from some word of `A` in at most `t` places. Then `1 - P[A_t] ≤ e^(-t²/(2n))` for all `t ≥ 0`. |
| Section 14.2, concentration for permutations, p. 335 | `page_335_permutations` | Let `A` contain at least half of the permutations of `n` elements, and let `A_t` be the set of the permutations that differ from some member of `A` in at most `t` places. Then `1 - P[A_t] ≤ e^(-t²/(8n))` for all `t ≥ 0`. For `t ≥ 3 √n / 2` this is at most `e^(-(t - 3 √n)²/(8n))`. |
| Section 14.2, concentration on the torus, p. 335 | `page_335_torus`, `page_335_torus_lipschitz` | Let `A` be a measurable subset of the `n`-dimensional torus, the product of `n` circles of radius `1` in `ℝ^(2n)`, with `P[A] ≥ 1/2`. Then `1 - P[A_t] ≤ e^(-t²/(4π))` for all `t ≥ 0`, for the Euclidean distance of `ℝ^(2n)`. A function `f` with the Lipschitz constant `L` satisfies `E e^(s (f - E f)) ≤ e^(π L² s²)` for all real `s`. |
| Section 14.2, concentration on the group of rotations, p. 335 | `page_335_rotations`, `page_335_rotations_opNorm`, `page_335_rotations_lipschitz` | Let `A` be a measurable subset of `SO(n)` with `P[A] ≥ 1/2` for the Haar probability measure. Then `1 - P[A_t] ≤ e^(-t² (n - 2)/32)` for all `t ≥ 0`, for the Hilbert–Schmidt distance and for the distance given by the operator norm. If `n ≥ 3` and `f` has the Lipschitz constant `L` for the Hilbert–Schmidt distance, then `E e^(s (f - E f)) ≤ e^(2 L² s²/(n - 2))` for all real `s`. |
| Section 14.2, the isoperimetric inequality for the Hamming cube, p. 335 | `page_335_harper`, `page_335_ball_neighbourhood`, `page_335_harper_segments` | Let `B` be the `r`-ball around `v` in `{0, 1}^n`, and let `A ⊆ {0, 1}^n` be a set with `P[A] ≥ P[B]`. Then `P[A_t] ≥ P[B_t]` for all natural numbers `t`, and `B_t` is the `(r + t)`-ball around `v`. Among the sets with a given number of elements the initial segments of the simplicial order have the smallest `t`-neighbourhoods. |
| Section 14.2, concentration for the cube from the isoperimetric inequality, p. 335 | `page_335_cube_sharp` | With `A` and `A_t` as in 14.2.3, `1 - P[A_t] ≤ e^(-2t²/n)` for all natural numbers `t`. |
| Section 14.2, the Gaussian measure and the inequality of Prékopa and Leindler, p. 336 | `page_336_gaussian_integral` | `γ(A) ∫ e^(d(x, A)²/4) dγ ≤ 1` for every measurable set `A ⊆ ℝ^n`. |
| 14.3.1 Lemma, p. 337 | `med`, `lemma_14_3_1` | The median `med(f)` is the supremum of the numbers `t` with `P[f ≤ t] ≤ 1/2`. For a measurable function `f` one has `P[f < med(f)] ≤ 1/2` and `P[f > med(f)] ≤ 1/2`. |
| Section 14.2, the reverse isoperimetric inequality, p. 337 | `page_337_reverse_isoperimetric`, `page_337_reverse_isoperimetric_symmetric` | Every compact convex set `C` in `ℝ^n` with interior points has an affine image of volume `1` whose surface area is at most that of the regular `n`-dimensional simplex of volume `1`. If `C = -C`, then `C` has a linear image of volume `1` whose surface area is at most that of the unit cube `[0, 1]^n`. |
| Section 14.2, the surface areas of the simplex and of the cube, p. 337 | `page_337_simplex`, `page_337_cube`, `page_337_extremal` | For `n ≥ 1` there are regular simplices of volume `1` in `ℝ^n`, and their surface area is `n^(3/2) (n + 1)^((n + 1)/(2n)) / (n!)^(1/n)`. The surface area of the unit cube is `2n`. An affine image of volume `1` of the simplex or of the cube has at least the same surface area, so both bounds are best possible. |
| 14.3.2 Theorem, Lévy's lemma, p. 338 | `theorem_14_3_2` | If `f` is a function on `S^(n-1)`, `n ≥ 1`, with the Lipschitz constant `1`, then `P[f > med(f) + t] ≤ 2 e^(-t² n / 4)` and `P[f < med(f) - t] ≤ 2 e^(-t² n / 4)` for all `t ≥ 0`. |
| Section 14.3, the example after Lévy's lemma, p. 338 | `page_338_percent` | Such a function differs from its median by at most `5 / √n` on `99` percent of the sphere. |
| 14.3.3 Proposition, p. 338 | `proposition_14_3_3` | For such a function `∣med(f) - E f∣ ≤ 4 √(π/n) ≤ 12 / √n`. |
| 14.3.2 Theorem, the exponent of the text, p. 338 | `theorem_14_3_2_printed` | If `f` is a function on `S^(n-1)`, `n ≥ 1`, with the Lipschitz constant `1`, then `P[f > med(f) + t] ≤ 2 e^(-t² n / 2)` and `P[f < med(f) - t] ≤ 2 e^(-t² n / 2)` for `0 ≤ t ≤ 1`, and for all `t ≥ 0` if `n ≥ 2`. |
| Section 14.3, the example with the constant of the text, p. 338 | `page_338_percent_printed` | Such a function differs from its median by at most `3.5 / √n` on `99` percent of the sphere, for all `n ≥ 1`. |
| Section 14.3, random rotations, p. 339 | `page_339_random_rotation` | Let `u` be a fixed point of `S^(n-1)`. If `ρ` is a random element of `O(n)`, or of `SO(n)` with `n ≥ 2`, with respect to the Haar probability measure, then `ρ u` is uniformly distributed on the sphere. |
| Section 14.3, a random rotation step by step, p. 339 | `page_339_stepwise`, `page_339_stepwise_special` | A probability measure on `O(n)` is the Haar measure if and only if each column `a_(k+1)` of a random matrix, given `a_1, …, a_k`, is uniformly distributed on the unit sphere of the orthogonal complement of `a_1, …, a_k`. For the Haar measure on `SO(n)` this distribution of `a_(k+1)` holds for `k ≤ n - 2`. |
| 14.3.4 Proposition, p. 339 | `proposition_14_3_4` | If `f` is a function on `S^(n-1)`, `n ≥ 1`, with the Lipschitz constant `1`, and `0 < δ ≤ 1`, then `∣f - med(f)∣ ≤ δ` on `S^(n-1) ∩ L` for a linear subspace `L` of dimension at least `δ² n / (16 ln(20 / δ)) - 1`. |
| 14.3.4 Proposition, the constants of the text, p. 339 | `proposition_14_3_4_printed` | If `f` is a function on `S^(n-1)`, `n ≥ 1`, with the Lipschitz constant `1`, and `0 < δ ≤ 1`, then `∣f - med(f)∣ ≤ δ` on `S^(n-1) ∩ L` for a linear subspace `L` of dimension at least `δ² n / (8 ln(8 / δ)) - 1`. |
| Section 14.3, the Laplace functional and concentration, p. 340 | `laplaceFunctional`, `page_340_laplace` | Suppose that `E(l) ≤ e^(a l² / 2)` for all `l > 0`, where `a > 0`. Then `P[f ≥ E f + t] ≤ e^(-t² / (2 a))` for every integrable function `f` with Lipschitz constant `1` and every `t ≥ 0`. |
| Section 14.3, spaces of diameter at most `1`, p. 341 | `page_341_diameter` | The Laplace functional satisfies `E(l) ≤ e^(l² / 8) ≤ e^(l² / 2)`. |
| Section 14.3, products of `n` spaces, p. 341 | `page_341_product` | Let `P` be the product of the probability measures `P_i` on `n` spaces of diameter at most `1`, and let `f` be a measurable function on the product that has the Lipschitz constant `1` for the sum of the metrics. Then `P[f ≥ E f + t] ≤ e^(-2 t² / n) ≤ e^(-t² / (2 n))` for all `t ≥ 0`. |
| Section 14.3, the Laplace functional of a product, p. 341 | `page_341_laplace_product` | `E(l) ≤ E_1(l) E_2(l)` for the Laplace functionals of the metric probability spaces `Ω_1` and `Ω_2` and of their product with the product measure and the sum of the metrics. |
| Section 14.4, almost spherical bodies, p. 341 | `page_341_almost_spherical` | A set `K` is `t`-almost spherical if there are a point `c` and `r > 0` such that `K` contains the ball of radius `r` around `c` and lies in the ball of radius `t r` around `c`. If `K` is a symmetric compact convex set with interior points, then the centre `c` can be taken to be the origin. |
| Section 14.4, almost ellipsoidal bodies, pp. 341–342 | `page_341_almost_ellipsoidal` | A set `K` is `t`-almost ellipsoidal if it contains an ellipsoid whose image under the homothety with the ratio `t` from its centre contains `K`. For `t > 0` this means that a linear isomorphism takes `K` to a `t`-almost spherical set. |
| 14.4.1 Lemma, spherical sections of ellipsoids, p. 342 | `lemma_14_4_1` | For every ellipsoid `E` in `ℝ^n` with `n ≥ 2k - 1` there is a `k`-flat `L` through the centre of `E` such that `E ∩ L` is a ball in `L`. |
| Section 14.4, sections of the cube, p. 343 | `page_343_cube_sections` | The section of the cube `[-1, 1]^n` by a linear subspace is a convex polytope with at most `2n` facets. |
| 14.4.2 Lemma, p. 343 | `lemma_14_4_2` | A `2`-almost spherical convex polytope in `ℝ^k`, `k ≥ 1`, has at least `e^(k/8)` facets. The same holds for `2`-almost ellipsoidal polytopes. |
| Section 14.4, the upper bound for the cube, p. 343 | `page_343_upper_bound` | A `2`-almost spherical section of the cube `[-1, 1]^n` by a `k`-dimensional linear subspace has `k ≤ 8 ln(2n)`. |
| Section 14.4, almost spherical polytopes with few facets, p. 343 | `page_343_few_facets` | For every `k` there is a convex polytope `P` in `ℝ^k` with `B^k ⊆ P ⊆ 2 B^k` that has at most `4^k` facets. |
| Section 14.4, symmetric polytopes as sections of cubes, pp. 343–344 | `page_343_symmetric_polytopes` | For a `k`-dimensional convex polytope `P = -P` in `ℝ^k` with at most `2n` facets there is an injective linear map from `ℝ^k` to `ℝ^n` that takes `P` to the section of the cube `[-1, 1]^n` by the image of the map. |
| Section 14.4, almost ellipsoidal sections of the cube, p. 344 | `page_344_ellipsoidal_sections` | For `4^k ≤ n` the cube `[-1, 1]^n` has a `2`-almost ellipsoidal section by a `k`-dimensional linear subspace. |
| Section 14.4, almost spherical sections of the cube, p. 344 | `page_344_spherical_sections` | For every `n ≥ 1` the cube `[-1, 1]^n` has a `2`-almost spherical section by a linear subspace of dimension at least `(ln n) / 5`. |
| Section 14.4, almost spherical bodies and norms, p. 344 | `page_344_almost_spherical` | A symmetric compact convex set `K` with interior points is `t`-almost spherical, `t > 0`, if and only if there is `a > 0` with `a ≤ ‖x‖_K ≤ t a` for all unit vectors `x`. |
| Section 14.4, bodies and norms, p. 344 | `page_344_norm` | The symmetric compact convex sets with interior points in `ℝ^n` are the unit balls of the norms on `ℝ^n`: the gauge of such a set `K` is a norm with the unit ball `K`, and every norm is the gauge of its unit ball. |
| 14.4.3 Observation, p. 345 | `observation_14_4_3` | If a symmetric convex body `K` contains the ball of radius `R > 0` around the origin, then `‖x‖_K ≤ ‖x‖ / R` for all `x`, and the function `x ↦ ‖x‖_K` has the Lipschitz constant `1 / R`. |
| 14.4.4 Proposition, p. 345 | `proposition_14_4_4` | Let `K` be a symmetric convex body in `ℝ^n`, `n ≥ 1`, that contains `B^n`, and let `m` be the median of its norm on `S^(n-1)`. Then `K` has a `2`-almost spherical section of dimension at least `n m² / (144 ln(60 / m)) - 1`. |
| 14.4.5 Theorem, p. 345 | `theorem_14_4_5` | Under the assumptions of 14.4.4 there is a `2`-almost spherical section of dimension at least `β n m²`, `β = 1/7000`, and of dimension at least `1`. |
| Section 14.4, nets and norms, pp. 345–346 | `page_346_net` | If a norm satisfies `7/8 a ≤ ‖y‖_K ≤ a` for all points `y` of a `1/5`-net on `S^(n-1)`, then `5/8 a ≤ ‖x‖_K ≤ 5/4 a` for all `x ∈ S^(n-1)`. |
| Section 14.4, the Banach–Mazur distance, p. 346 | `page_346_banach_mazur`, `page_346_metric`, `page_346_bounds` | For symmetric convex bodies in `ℝ^n`, `n ≥ 1`, let `d(K_1, K_2)` be the smallest `t > 0` with `T(K_1) ⊆ K_2 ⊆ t T(K_1)` for an invertible linear map `T`. The logarithm of `d` is a metric on the classes of linearly equivalent bodies, `d(K, B^n) ≤ √n`, and `d(K_1, K_2) ≤ n`. A body `K` is `t`-almost ellipsoidal if and only if `d(K, B^n) ≤ t`. |
| Section 14.4, sections of the crosspolytope from random signs, p. 346 | `page_346_random_signs` | Let `A` be a random matrix with `n` rows and `k ≤ n/200` columns whose entries are independent and equal to `1` or `-1` with probability `1/2` each. With probability at least `1 - 3 e^(-n/50)` the image of `ℝ^k` under `A` has dimension `k`, and the section of the `n`-dimensional crosspolytope by it is `13`-almost spherical. |
| Section 14.4, Kashin's theorem, p. 346 | `page_346_kashin` | Let `B` be the crosspolytope in `ℝ^n`. For a random rotation `ρ`, an element of `SO(n)` or of `O(n)`, the set `B ∩ ρ(B)` is `32`-almost spherical with positive probability. |
| Section 14.4, sections of the crosspolytope of dimension `n/2`, p. 346 | `page_346_half` | The `n`-dimensional crosspolytope has a `32`-almost spherical section of dimension `⌊n/2⌋`. |
| Exercise 14.4.1, p. 347 | `exercise_14_4_1` | `K ⊆ B^n` if and only if `B^n ⊆ K*`. If `B^n ⊆ K ⊆ t B^n` with `t > 0`, then `t⁻¹ B^n ⊆ K* ⊆ B^n`. |
| 14.5.1 Theorem, p. 347 | `theorem_14_5_1` | For an `n`-dimensional convex polytope `P = -P` in `ℝ^n` with `f_0` vertices and `f_(n-1)` facets, `ln f_0 · ln f_(n-1) ≥ n / 16`. |
| 14.5.2 Lemma, p. 348 | `lemma_14_5_2` | Let `P = -P` be an `n`-dimensional convex polytope in `ℝ^n`, `n ≥ 1`, and let `P*` be the dual polytope. The medians of the two norms on the sphere `S^(n-1)` satisfy `med(f_P) med(f_{P*}) ≥ 1`. |
| Exercise 14.5.1, p. 348 | `exercise_14_5_1` | There are constants `c, C > 0` such that for every `n ≥ 1` some `n`-dimensional convex polytope `P = -P` has both `ln f_0` and `ln f_(n-1)` between `c √n` and `C √n`. |
| Exercise 14.5.2, p. 348 | `exercise_14_5_2_a`, `exercise_14_5_2_b`, `exercise_14_5_2_b_negative` | For a symmetric compact convex set `K` with interior points `‖x‖_K ‖x‖_{K*} ≥ 1` for all unit vectors `x`. If `f` and `g` are measurable functions on `S^(n-1)`, `n ≥ 1`, with `f ≥ 0` and `f(x) g(x) ≥ 1` for all `x`, then `med(f) med(g) ≥ 1`. On `S^0` there are functions `f, g < 0` with `f(x) g(x) = 1` for all `x` and `med(f) med(g) = 1/2`. |
| 14.6.1 Theorem, Dvoretzky's theorem, p. 348 | `theorem_14_6_1`, `theorem_14_6_1_explicit` | For all `k` and `ε > 0` there is `N` such that every symmetric convex body in `ℝ^n`, `n ≥ N`, has a `(1 + ε)`-almost spherical section by a `k`-dimensional linear subspace. For `0 < ε ≤ 1` this holds for all `n` and `k` with `k ≤ ε² ln n / (2500000 ln(17 / ε))`. |
| 14.6.2 Lemma, the lemma of Dvoretzky and Rogers, p. 349 | `lemma_14_6_2` | Let `K` be a symmetric convex body in `ℝ^n`, `n ≥ 2`, and `m = ⌊n / log₂ n⌋`. There are an `m`-dimensional linear subspace `Z`, an orthonormal basis `u_1, …, u_m` of `Z` and an invertible linear map `T` such that the norm of the body `T(K) ∩ Z` is at most the Euclidean norm on `Z` and at least `1/2` at each `u_i`. |
| 14.6.3 Lemma, p. 351 | `lemma_14_6_3` | For vectors `v_1, …, v_n` in a normed space the average of `‖σ_1 v_1 + ⋯ + σ_n v_n‖` over all sequences of signs `σ_i ∈ {-1, 1}` is at least `max ‖v_i‖`. |
| Section 14.6, the parallelotope is no worse than the cube, p. 351 | `page_351_parallelotope` | Let `u_1, …, u_n` be an orthonormal basis of `ℝ^n`, `n ≥ 1`, and let `p` be a seminorm with `p(u_i) ≥ 1/2` for all `i`, such as the norm given by the parallelotope `P`. The average of `p` on the sphere is at least the average of `f_C(x) = 1/2 max ∣⟨u_i, x⟩∣`, the norm given by the cube of side `4`. |
| 14.6.4 Lemma, pp. 351–352 | `lemma_14_6_4` | For all `n ≥ 1` the average of `f_C(x) = 1/2 max ∣x_i∣` on the unit sphere of `ℝ^n` is at least `c √(ln n / n)` with `c = 1/64`. |
| 14.6.2, the lemma of Dvoretzky and Rogers with dimension `n/2`, p. 352 | `page_352_dvoretzky_rogers` | Let `K` be a symmetric convex body in `ℝ^n` and `m = ⌈n/2⌉`. There are an `m`-dimensional linear subspace `Z`, an orthonormal basis `u_1, …, u_m` of `Z` and an invertible linear map `T` such that the norm of the body `T(K) ∩ Z` is at most the Euclidean norm on `Z` and at least `1/√2` at each `u_i`. |
| Section 14.6, almost ellipsoidal sections from the Gaussian mean, p. 353 | `page_353_gaussian_sections` | Let `K` be a symmetric convex body in `ℝ^n` with `‖x‖_K ≤ b ‖x‖`, let `M` be the mean of `‖x‖_K` for the standard Gaussian measure, and `0 < ε ≤ 1`. If `k ln(17 / ε) + ln 2 < ε² M² / (128 b²)`, then `K` has a `(1 + ε)`-almost ellipsoidal section of dimension `k`. |
| 14.6.1, the dependence on `ε`, p. 353 | `page_353_dependence` | There is a constant `C` such that for all `k`, `0 < ε ≤ 1` and `n ≥ e^(C k/ε²)` every symmetric convex body in `ℝ^n` has a `(1 + ε)`-almost spherical section by a `k`-dimensional linear subspace. |
| 14.6.1 for bodies without symmetry, p. 353 | `page_353_nonsymmetric` | There is a constant `C` such that for all `k`, `0 < ε ≤ 1` and `n ≥ e^(C k/ε²)` the following holds. Every compact convex set in `ℝ^n` with the origin in its interior has a section by a `k`-dimensional linear subspace that lies between the balls of radius `r` and `(1 + ε) r` around the origin, for some `r > 0`. |
| Section 14.6, sections of the balls of `ℓ_p`, p. 353 | `page_353_lp_balls` | Let `ε > 0` and `c = min(ε, 1)²/3500`. The unit ball of the norm of `ℓ_p` on `ℝ^n` has `(1 + ε)`-almost spherical sections of all dimensions `k ≤ c n` if `1 ≤ p ≤ 2`, and of all dimensions `k ≤ c n^(2/p)` if `2 ≤ p < ∞`. |
| Exercise 14.6.2, p. 353 | `exercise_14_6_2` | The unit ball of the norm of `ℓ_1` on `ℝ^n` has `2`-almost spherical sections of all dimensions `k ≤ n/3500`. |

**Not formalized:** almost spherical sections of projections, and the estimates by type and cotype (p.
353); the other quoted results; the other exercises.

### Chapter 15: Embedding finite metric spaces into normed spaces

Embeddings and distortion, the spaces `ℓ_p` and their finite subsets, the Johnson–Lindenstrauss lemma, graphs without short cycles, lower bounds for the distortion by counting, the Hamming cube and the short diagonals lemma, the Laplace matrix, expanders and their distortion, the cone of squared Euclidean metrics, distances to a set, embeddings into `ℓ_∞`, Bourgain's embedding, and sparsest cuts.

| Item | Lean | Statement |
| --- | --- | --- |
| 15.1.1 Definition, `D`-embeddings and distortion, p. 356 | `definition_15_1_1` | A map `f : X → Y` between metric spaces is a `D`-embedding, `D ≥ 1`, if for some `r > 0` always `r ρ(x, y) ≤ σ(f(x), f(y)) ≤ D r ρ(x, y)`. The distortion of `f` is the infimum of these `D`; if it is finite, `f` is a `D`-embedding for the infimum itself. |
| Section 15.1, the distortion and Lipschitz constants, p. 356 | `page_356_lipschitz_constants` | The distortion of an injective map `f` on a metric space with at least two points is `‖f‖_Lip ‖f⁻¹‖_Lip`. |
| Section 15.1, metric spaces with four points, p. 356 | `page_356_quadrilateral`, `page_356_star`, `page_356_equal_distances` | The graph metrics of the cycle of length `4` and of the star with three leaves have no isometric embedding into a Euclidean space; the distortion is at least `√2` and `2 / √3`. Four points with equal positive distances do not lie in the plane. |
| Section 15.1, the spaces `ℓ_p^d` and `ℓ_p`, p. 357 | `page_357_finite_dimensional`, `page_357_sequence_space`, `page_357_embedding` | The norms of `ℓ_p^d` for `1 ≤ p < ∞`, of `ℓ_∞^d` and of the Euclidean space `ℓ_2^d`; the space `ℓ_p` of the sequences with convergent `∑ ∣x_i∣^p`; continuation with zeros embeds `ℓ_p^d` isometrically into `ℓ_p`. |
| Section 15.1, finite subsets of `ℓ_p`, p. 357 | `page_357_finite_subsets` | For `1 ≤ p < ∞` every `n` points of `ℓ_p` have a copy with the same distances in `ℓ_p^N`, `N = C(n, 2)`. For points of a Euclidean space, `N = n - 1` is enough. |
| Section 15.2, the regular simplex, p. 358 | `page_358_simplex` | There are `n + 1` points with equal positive distances in the Euclidean space of dimension `n`, but not in dimension `k < n`. |
| 15.2.1 Theorem, the Johnson–Lindenstrauss lemma, p. 358 | `theorem_15_2_1` | Let `n` points of a Euclidean space of any dimension be given and let `0 < ε ≤ 1`. For every `k ≥ 41 ε⁻² ln n` some linear map to `ℓ_2^k` is a `(1 + ε)`-embedding of the points; in particular this holds for some `k ≤ 43 ε⁻² ln n`. |
| 15.2.2 Lemma, the length of a projection, p. 359 | `projLength`, `lemma_15_2_2` | Let `f(x)` be the length of the projection of a random point of `S^(n-1)` on the first `k` coordinates, and let `m` be the median of `f`. Then `P[f ≥ m + t]` and `P[f ≤ m - t]` are at most `2 e^(-t² n / 4)` for all `t ≥ 0`. If `k ≥ 10 ln n` and `n` is large, namely `n ≥ e^40`, then `m ≥ √(k / n) / 2`; for `k ≥ 20 ln n` this holds for all `n ≥ 3`. |
| Section 15.2, random subspaces, p. 359 | `page_359_random_subspace`, `page_359_random_projection` | The projection of a fixed unit vector on a random rotation `g L` of a subspace `L` of `ℝ^n` has the same distribution of lengths as the projection of a random unit vector on `L`. For `n` points of `ℝ^n`, `n ≥ 3`, `0 < ε ≤ 1` and `dim L = k ≥ 20 ln n`, the projection on `g L` is a `(1 + ε)`-embedding with the exception of an event of probability at most `2 n² e^(-ε² k / 144)`; for `432 ε⁻² ln n < k ≤ n` some subspace of dimension `k` has this property. |
| 15.2.2 Lemma, the constants of the text, p. 359 | `lemma_15_2_2_printed` | With `f` and `m` as in 15.2.2, `P[f ≥ m + t]` and `P[f ≤ m - t]` are at most `2 e^(-t² n / 2)` for all `t ≥ 0`. If `k ≥ 10 ln n`, then `m ≥ √(k / n) / 2`, for all `n ≥ 1`. |
| Section 15.2, the order of the median, p. 360 | `page_360_median` | For all `k ≤ n` the median in 15.2.2 differs from `√(k / n)` by at most `10 / √n`. |
| Section 15.2, independent random unit vectors, p. 360 | `page_360_unit_vectors` | For independent random unit vectors `θ_1, …, θ_k` in `ℝ^d` and `0 < ε ≤ 1`, the map `x ↦ (⟨θ_1, x⟩, …, ⟨θ_k, x⟩)` is a `(1 + ε)`-embedding of `n` given points with the exception of an event of probability at most `n² e^(-99 ε² k / 2000)`. |
| Section 15.2, random matrices, p. 361 | `page_361_normal_entries`, `page_361_random_signs` | The same estimate for the map `x ↦ X x` of a random matrix `X` with `k` rows whose entries are independent, either with the distribution `N(0, 1)` or equal to `1` and `-1` with probability `1/2` each. |
| Section 15.2, the constant in the dimension, p. 361 | `page_361_constant` | For `0 < ε < 1/2` and `k > 8 ε⁻² ln n / (1 - 2 ε)` some linear map to `ℓ_2^k` is a `(1 + ε)`-embedding of `n` given points of a Euclidean space. |
| Section 15.3, the number `m(ℓ, n)`, p. 362 | `page_362_extremal_number` | `m(ℓ, n)` is the largest number of edges of a graph with `n` vertices in which every cycle has more than `ℓ` edges. It is increasing in `n` and decreasing in `ℓ`. |
| Section 15.3, triangle-free graphs, p. 362 | `page_362_two_three` | `m(2, n) = n (n - 1) / 2` and `m(3, n) = ⌊n / 2⌋ ⌈n / 2⌉`. |
| Section 15.3, bipartite subgraphs, p. 363 | `page_363_bipartite_subgraph` | Every finite graph has a bipartite subgraph with at least half of the edges, and `m(2 k + 1, n) ≥ m(2 k, n) / 2`. |
| 15.3.1 Lemma, the upper bound, p. 363 | `lemma_15_3_1` | `m(ℓ, n) ≤ n^(1 + 1 / ⌊ℓ / 2⌋) + n` for `ℓ ≥ 2`. |
| Section 15.3, the orders for small `ℓ`, p. 363 | `page_363_four_five`, `page_363_six_seven` | For `n ≥ 2` the numbers `m(4, n)` and `m(5, n)` are between `n^(3/2) / 32` and `2 n^(3/2)`, and `m(6, n)` and `m(7, n)` are between `n^(4/3) / 64` and `2 n^(4/3)`. |
| 15.3.2 Lemma, the probabilistic lower bound, p. 364 | `lemma_15_3_2` | `m(ℓ, n) ≥ n^(1 + 1 / (ℓ - 1)) / 9` for `ℓ ≥ 3` and `n ≥ 2`. |
| 15.3.3 Proposition, distortion versus dimension, p. 364 | `proposition_15_3_3` | If every metric space with `n` points has a `D`-embedding into a normed space of dimension `d` and `D < ℓ`, then `d ≥ m(ℓ, n) / (n log₂ (16 D ℓ / (ℓ - D)))`. |
| 15.3.4 Corollary, the dimension for a fixed distortion, p. 365 | `corollary_15_3_4` | For every `D < 3` there is `c > 0` such that for all `n ≥ 2` a normed space of finite dimension into which all metric spaces with `n` points have a `D`-embedding has dimension at least `c n`. For `D < 5` the bound is `c n^(1/2)`, and for `D < 7` it is `c n^(1/3)`. |
| 15.3.5 Proposition, embeddings into Euclidean spaces, p. 366 | `proposition_15_3_5` | For every `n ≥ 3` there is a metric space with `n` points such that every embedding into a Euclidean space of any dimension has a distortion of at least `ln n / (64 ln ln n)`. |
| Section 15.3, the Moore bounds, p. 366 | `page_366_moore_bounds` | A graph with all degrees at least `δ` has at least `1 + δ ∑_{i<k} (δ - 1)^i` vertices if its girth is at least `2 k + 1`, and at least `2 ∑_{i<k} (δ - 1)^i` vertices if its girth is at least `2 k` and `δ ≥ 1`. |
| Section 15.3, points with equal distances, p. 368 | `page_368_equal_distances` | If the metric space of `n` points with all distances `1` has a `D`-embedding into a normed space of dimension `d`, then `n ≤ (1 + 2 D)^d`, and `D ≥ n^(1/d) / 3` for `d ≥ 1`. |
| Section 15.4, sums of squared distances, p. 370 | `page_370_ratio` | For sets `E`, `F` of pairs of points of a finite metric space let `R(ρ) = √(ρ²(F) / ρ²(E))`, where `ρ²(E)` is the sum of `ρ(u, v)²` over `E`. If `σ` are the distances of the images under a `D`-embedding, then `R(σ) ≥ R(ρ) / D`. An inequality `σ²(F) ≤ c σ²(E)` holds for all maps to Euclidean spaces if it holds for all maps to the real line. |
| 15.4.1 Theorem, the Hamming cube, p. 370 | `theorem_15_4_1`, `page_370_inclusion` | A `D`-embedding of the Hamming cube of dimension `m` into a Euclidean space has `D ≥ √m`. For `m ≥ 1` the inclusion of `{0, 1}^m` in `ℓ_2^m` has the distortion `√m`. |
| 15.4.2 Lemma, the short diagonals lemma, p. 371 | `lemma_15_4_2` | For arbitrary points `x_1, x_2, x_3, x_4` in a Euclidean space the sum of the squares of the two diagonals `x_1 x_3` and `x_2 x_4` is at most the sum of the squares of the four sides. The statement holds in every real inner product space. |
| Section 15.5, the edge expansion, p. 373 | `page_373_edge_expansion` | For a graph with at least two vertices `Φ(G)` is the minimum of `e(A, V ∖ A) / ∣A∣` over the sets `A` of vertices with `1 ≤ ∣A∣ ≤ ∣V∣ / 2`. |
| Section 15.5, families of expanders, p. 373 | `page_373_expander_family`, `page_373_existence` | A family of `r`-regular expanders consists of `r`-regular graphs with `Φ(G_i) ≥ ε > 0` for all `i` whose numbers of vertices tend to infinity. Such families exist for some `r ≥ 3`. |
| Section 15.5, the square grid, p. 373 | `page_373_grid` | The edge expansion of the `n × n` grid is at most `3 / n` for `n ≥ 2`, and it tends to `0`. |
| Section 15.5, the Laplace matrix of a graph, p. 374 | `page_374_laplace_matrix` | The Laplace matrix `L` has the degrees on the diagonal, the entry `-1` for the pairs of adjacent vertices and `0` otherwise. It is symmetric and positive semidefinite, `xᵀ L x` is the sum of `(x_u - x_v)²` over the edges `uv`, and `0` is its smallest eigenvalue, with the all-ones vector as an eigenvector. |
| Section 15.5, the second eigenvalue, p. 374 | `page_374_second_eigenvalue`, `page_375_eigenvalue_inequality` | The second smallest eigenvalue `μ₂(G)` of the Laplace matrix `L` is the minimum of `xᵀ L x` over the unit vectors `x` with `∑ x_v = 0`, and it is attained at an eigenvector. So `xᵀ L x ≥ μ₂(G) ‖x‖²` for all `x` with `∑ x_v = 0`, which is (15.3). Moreover `μ₂(G) > 0` if and only if `G` is connected. |
| Section 15.5, the second eigenvalue and the edge expansion, p. 374 | `page_374_expansion_bound` | `μ₂(G) ≤ 2 Φ(G)` for every graph with at least two vertices. |
| Section 15.5, existence of expanders, p. 374 | `page_374_existence` | There are `r ≥ 3` and `β > 0` such that for every large `k` there is an `r`-regular graph with `n` vertices, `10^k ≤ n < 10^(k+1)`, and with `μ₂(G) ≥ β`. |
| 15.5.1 Theorem, expanders are badly embeddable into `ℓ_2`, p. 375 | `theorem_15_5_1` | Let `G` have `n ≥ 2` vertices, degrees at most `r` and `μ₂(G) ≥ β > 0`. Every `D`-embedding of the metric space of `G` into a Euclidean space satisfies `D > c log n` with `c = √(β / (8 r)) / log (r + 1)`. |
| Section 15.5, metric spaces with `n` points for all `n`, p. 375 | `page_375_all_sizes` | There is `c > 0` such that for every `n ≥ 2` some metric space with `n` points has distortion at least `c log n` for all maps to Euclidean spaces and to `ℓ_1`. |
| Section 15.5, the largest ratio, p. 376 | `page_376_maximal_ratio` | For a connected graph with the edge set `E` and the set `F` of all pairs of vertices, the largest value of `√(σ²(F) / σ²(E))` for the distances `σ` of points of a Euclidean space is `√(n / μ₂(G))`. It is attained on the line, for the coordinates of an eigenvector. |
| 15.5.2 Proposition, lower bounds by weights are tight, p. 376 | `proposition_15_5_2` | For a metric `ρ` on a finite set with at least two points let `D` be the least number for which there is a `D`-embedding into a Euclidean space; it exists. There are weights `η, φ ≥ 0` on the pairs of points with `R_(η,φ)(ρ) ≥ D`, and `R_(η,φ)(σ) ≤ 1` for the distances `σ` of points of a Euclidean space. |
| Section 15.5, the metric cone, p. 377 | `page_377_metric_cone` | The points of `ℝ^N`, `N = C(∣V∣, 2)`, that satisfy `x ≥ 0` and all triangle inequalities form a convex polyhedron with interior points, and those with positive coordinates are the metrics on `V`. |
| 15.5.3 Observation, the cone of squared Euclidean metrics, p. 377 | `observation_15_5_3` | The functions `‖f(u) - f(v)‖²` for the maps `f` of a finite set to Euclidean spaces form a convex cone. It is also a closed set. |
| Section 15.5, the semidefinite criterion, p. 378 | `page_378_semidefinite_criterion` | A finite metric space has a `D`-embedding into a Euclidean space if and only if some positive semidefinite matrix `Q` satisfies `ρ(u, v)² ≤ q_uu + q_vv - 2 q_uv ≤ D² ρ(u, v)²` for all `u, v`. |
| Section 15.5, squared metrics and `ℓ_1`, p. 379 | `page_379_squared_metrics`, `page_379_l1` | The distances of finitely many points of `ℓ_1` are squares of Euclidean distances. For `G`, `r`, `β` as in 15.5.1 every `D`-embedding of the metric space of `G` into `ℓ_1` satisfies `D > c log n` with `c = β / (4 r log (r + 1))`, and the same bound holds for approximations by squares of Euclidean distances. |
| Section 15.6, the distance to a set, p. 385 | `page_385_distance_to_set` | For a subset `A` of a metric space `V` the function that sends `v` to the distance of `v` from `A` does not expand distances: `∣ρ(u, A) - ρ(v, A)∣ ≤ ρ(u, v)`. |
| 15.6.1 Proposition, Fréchet's embedding, p. 385 | `proposition_15_6_1` | For the points `v_1, …, v_n` of a finite metric space `V` the map `u ↦ (ρ(u, v_1), …, ρ(u, v_n))` is an isometric embedding into `ℓ_∞^n`. There is also an isometric embedding into `ℓ_∞^(n-1)`. |
| 15.6.2 Theorem, embeddings into `ℓ_∞`, p. 386 | `theorem_15_6_2` | For `D = 2 q - 1`, `q ≥ 1`, every metric space with `n` points has a `D`-embedding into `ℓ_∞^d` for some `d ≤ 26 q n^(1/q) ln n`. |
| 15.6.3 Lemma, the density for a pair of points, p. 387 | `lemma_15_6_3` | Let `p = n^(-1/q)` and `D = 2 q - 1`. For all points `u, v` there is `j ∈ {1, …, q}` such that a random set `A` with the point probability `min(1/2, p^j)` satisfies `∣ρ(u, A) - ρ(v, A)∣ ≥ ρ(u, v) / D` with probability at least `p / 12`. |
| 15.7.1 Theorem, Bourgain's embedding, p. 389 | `theorem_15_7_1` | Every metric space with `n` points has an embedding into a Euclidean space with distortion at most `48 (⌊log₂ n⌋ + 1)`, which is at most `140 ln n` for `n ≥ 2`. |
| 15.7.2 Lemma, the contributions of the densities, p. 389 | `lemma_15_7_2` | Let `q = ⌊log₂ n⌋ + 1`. For all points `u, v` there are `Δ_1, …, Δ_q ≥ 0` with the sum `ρ(u, v) / 4` such that for every `j` a random set `A` with the point probability `2^(-j)` satisfies `∣ρ(u, A) - ρ(v, A)∣ ≥ Δ_j` with probability at least `1 / 12`. |
| 15.7.3 Lemma, convex combinations of line pseudometrics, p. 390 | `lemma_15_7_3` | If line pseudometrics `ν_i(u, v) = ∣φ_i(u) - φ_i(v)∣ ≤ ρ(u, v)` and numbers `α_i ≥ 0` with the sum `1` satisfy `∑ α_i ν_i ≥ ρ / D`, then the map with the coordinates `√α_i φ_i` is a `D`-embedding into `ℓ_2^N`. |
| Section 15.7, embeddings into `ℓ_p`, p. 391 | `page_391_other_exponents`, `page_391_dimension` | The distortion `48 (⌊log₂ n⌋ + 1)` for every `ℓ_p`, `1 ≤ p < ∞`. With `q = ⌊log₂ n⌋ + 1` and distortion at most `144 q` the dimension `q ⌈96 ln n⌉` is enough. For `p = 2` and distortion at most `96 q` every dimension `k ≥ 41 ln n` is enough. |
| Section 15.7, sparse cuts and the edge expansion, p. 391 | `cutDensity`, `page_391_edge_expansion` | The density of a cut `(A, B)` is `e(A, B) / (∣A∣ ∣B∣)`. If the density is at most `C` times the density of every other cut, then `e(A, B) / min(∣A∣, ∣B∣)` is at most `2 C` times the edge expansion. |
| Section 15.7, cut pseudometrics, p. 392 | `page_392_cut_pseudometrics` | Every line pseudometric on a finite set `V` is a sum of at most `∣V∣ - 1` cut pseudometrics with positive coefficients. |
| Section 15.7, the sparsest cut, p. 392 | `edgeDistanceRatio`, `page_392_cut_from_embedding`, `page_392_sparsest_cut` | For a pseudometric `ρ` on the vertices of a graph let `R_1(ρ)` be the sum of the distances over the edges divided by the sum over all pairs. A `D`-embedding of `ρ ≠ 0` into `ℓ_1^d` gives a cut with a density of at most `D R_1(ρ)`. The minimum of `R_1` is attained, and the least density of a cut is between this minimum and its product with `48 (⌊log₂ n⌋ + 1)`. |

**Not formalized:** the extension of Lipschitz maps (p. 361); the constructions of graphs without short
cycles for `ℓ ≥ 8` (pp. 363, 367); the Moore bound for the average degree, normed spaces that depend on
the metric space, and the distortion for a fixed dimension (pp. 367–368); random and explicit expanders,
the edge expansion of planar graphs, and the lower bound for `μ₂` in terms of the edge expansion (pp.
373–374); the running time for computing the least distortion (pp. 378–379); the quoted results and the
conjecture on p. 379; the running times of the algorithms (pp. 391–392); trees, planar graphs and the
other quoted results (pp. 391–398); the other exercises.

## Differences from the book

"Correction by the author" means that the list *Errata and remarks* of J. Matoušek for this book,
<https://kam.mff.cuni.cz/~matousek/dg-err.html>, has the same correction, or a weaker or stronger form of it that
is described.

**Section 5.7, pp. 115–119 (reading).** The faces of a Voronoi diagram are the nonempty intersections of one or
more regions. A face that belongs to several regions is counted once. The space `ℝ^{d+1}` is the product
`ℝ^d × ℝ`. The hyperplane `e(p)` touches the paraboloid at the point above `p` in the sense that the paraboloid
lies above `e(p)` and meets it in this point only.

**5.7.4 (lower bound).** The points of Exercise 5.7.2 are used with other distances on the lines, for all
dimensions `d ≥ 1` and all `n ≥ d + 1`; for even `d` one group consists of a single point.

**Section 5.7, p. 120, farthest-point diagram (difference).** The book lets the nonempty regions correspond to
the points on the surface of the convex hull. They correspond to its vertices: for three points on a line the
middle one lies on the surface of the hull and is never a farthest point.

**Section 5.7, p. 120, optimality (reading).** The triangulations that are compared use all points as vertices.

**Section 5.7, p. 121, power diagrams (reading).** The subspace of a section is given as the image of an
isometric affine map from `ℝ^m`, so that the section is a power diagram in `ℝ^m`.

**Section 5.7, p. 122, diagrams of higher order (difference).** The projections of the facets of a level are in
general smaller than the regions. For three points on a line and `k = 2` there are two regions, and the level
has four edges. The level of a point is the number of the hyperplanes below it, so the diagram of order `k`
belongs to the level `n - k`; counted from above it is the level `k - 1` for the facets. For points in special
position a region can belong to no facet: for the vertices of a square and two opposite ones the region is the
centre.

**Section 4.1, p. 43 (reading).** `K(m, n)` counts vertices on p. 43 and edges in Exercise 4.3.3. The upper
bound is proved for edges; the largest number of vertices of `m` cells is at most the largest number of edges.
If an arrangement of `n` lines has fewer than `m` cells, the maximum is taken over at most `m` cells.

**Section 4.1, p. 43 (correction).** `I(m, n) ≤ K(m, 2n)/2` holds for `n ≥ 2` and `m ≤ n(7n-3)/2`, and for no
other `m, n ≥ 1`. For `n ≥ 2` the second condition holds for all `m ≤ 2n² + n + 1`, the largest number of cells
of `2n` lines; so for `m` different cells, as in the text, only `n ≥ 2` is needed. For `n = 1` there are `m`
incidences, but the cells of two lines have only one vertex each. For large `m` the number `K(m, 2n)` is at most
`4 C(2n, 2)`, while `I(m, n) ≥ m`. In the construction of the text, a point on only one line gives no vertex,
and several such points can lie in the same cell; these cells are replaced by others. For the same reason the
lower bound for `K(m, n)` has the condition `m ≤ n²`; for `n ≥ 2` it includes all `m` up to the largest number
of cells of `n` lines.

**Exercise 4.3.3 (proof).** The bound is proved by a cutting and the zone theorem in its triangles, as in
Exercise 6.4.3, and not by the crossing number.

**6.4.1 (reading).** The hyperplane need not be in general position and may belong to the arrangement, and `n ≥
1`, because the zone for `n = 0` consists of one cell. A face is counted once, also if it belongs to several
cells. The constant `24^d (d-1)!` is explicit.

**6.4.1 (proof).** On p. 149 the two segments may run through different cells; for such a choice the tetrahedron
spanned by them does not lie in one cell. The proof here uses instead that the points
with prescribed signs form a convex set: in general position a face sees the hyperplane `g` if and only if `g`
contains a point with the signs of the face for the hyperplanes that do not contain it. For arrangements that
are not simple the hyperplane is replaced by two parallel hyperplanes close to it, and the arrangement is then
moved into general position.

**Section 6.4, p. 150 (difference).** The number of vertices is compared with the number of `2`-faces directly,
by the lowest and the highest points of the `2`-faces for a generic height, and not by way of the `3`-faces.

**4.2.2 (correction).** The theorem is stated for `n ≥ 4`. For `n = 3` it does not hold, since three points have
at most three unit distances and `log log 3 > 0`. The case `n = 2` is left out because `log log 2` is negative.
The logarithms are natural; the constant can then be any number less than `log 2` for large `n`, and the text's
“close to 1” (p. 53) refers to logarithms to base 2.

**4.2.3 (reading).** The representations are pairs of integers; their order and signs are taken into account.

**4.2.4 (proof).** The theorem is derived from the prime number theorem for arithmetic progressions in TauCeti.

**Exercise 4.2.1 (correction by the author).** The conditions should read `n² ≥ m` and `m² ≥ n`. The bound is
proved for all `m` and `n`, without a condition.

**4.5.3 and 6.5.3 (reading).** A subdivision is a finite family of generalized simplices with interior points
and disjoint interiors that covers the space. Two members need not meet in a common face. The number `r ≥ 1` is
real and may be larger than `n`, and in 6.5.3 the family of the hyperplanes may contain repetitions, which are
counted with their multiplicities.

**4.5.3 and 6.5.3 (proof).** Both are proved as in Section 6.5, for all dimensions at once, with the
bottom-vertex triangulation also for `d = 2`. The conditions of general position and the unbounded cells are
treated by a limit: the family is approximated by families in general position together with simplices that grow
to the whole space, and a subsequence of the cuttings converges, since the number of their members is bounded.

**4.6.1 (reading and correction).** The cells of the arrangement of the sample are divided by the vertical
decomposition, not by arbitrary diagonals, and a trapezoid with four sides is divided into two triangles. The
number `s` of the draws is any integer with `s ≥ 6 r ln n`. For `n = 1` no draw is needed under this condition,
and the statement does not hold for `r > 1`. The bound `n²` for the number of the unbounded triangles in the
footnote on p. 72 is too small: two lines have four unbounded cells, so the pairs of lines alone give `2n(n-1)`
of them. In the formal proof all trapezoids are counted together.

**4.7.1 and Section 4.7, pp. 73–75 (reading and corrections).** The lines are not vertical. The
`q`-simplification has at most `⌈t/q⌉ + 2` edges; the bound `t/q + 2` does not hold for `t = 9` and `q = 4`. If
one of the levels `k - ⌈q/2⌉` and `k + ⌈q/2⌉` does not exist, then the statement (iii) says that at most `k +
⌈q/2⌉` lines lie strictly below a point of the simplification and that more than `k - ⌈q/2⌉` lines lie below it
or pass through it. For `q = ⌈n/(10r)⌉` one has `10q ≥ n/r`, so the bound `10q` for the lines that meet a
trapezoid is not sufficient. The bound `4q + 2` is proved; it is at most `n/r` for `n > 10r`. For `n ≤ 10r` the
vertical decomposition of the whole arrangement is taken. In the reduction to general position the half-planes
that bound the triangles are normalized, and the cuttings for the perturbed lines converge along a subsequence.

**6.5.2 and (C0)–(C3) in the plane (reading and corrections).** General position means that all lines have
different slopes and that no two crossings lie on a vertical line. It is not sufficient that no three lines have
a common point: the lines `y = 0`, `y = -x` and `y = x + 2` give the trapezoid `x ≥ 0`, `0 ≤ y ≤ x + 2` with the
vertex `(0, 2)`, and the line `y = 2x + 2` passes through this vertex, so (C1) does not hold. The defining set
`D(Δ)` consists of the lines that touch `Δ`. These are the lines through the vertices of `Δ`, unless `Δ` is a
half-plane. A half-plane has no vertex, and with `D(Δ) = ∅` the condition (C2) would not hold for `S = ∅`.

**6.5.1 (proof for lines).** The statement for arbitrary lines is derived from the stronger bound `512 u²`. The
proof with a random sample gives the trapezoids for lines in general position.

**6.5, bottom-vertex triangulation of an arrangement (reading).** The box is a bounded polyhedron whose walls
are in general position with the hyperplanes, and the height is a linear form that is not constant on any line
of the arrangement; then no face has two lowest vertices. The constants in (C0) and (C3) depend on `d` and on
the number of the walls. The proof of the locality condition (C2), for which the book gives a reference, uses
that a point of a convex set is its lowest point if this holds close to the point.

**Section 4.1, pp. 42 and 45, distances in the square grid (reading and proof).** The logarithm is the natural
one, and `n ≥ 2`, since `log 1 = 0`. For `n` that is not a square, `g(n)` is bounded by the least grid with at
least `n` points. That the bound is attained for the grid is read as: the number of its distances has the order
`n/√(log n)`. The squares of these distances are sums of two squares, and the proof needs both bounds for the
number of such integers up to `x`, `c x/√(1 + log x)` and `62 x/√(1 + log x)`. The upper bound is elementary:
the reciprocals of the integers up to `N` whose prime factors are all of the form `4k + 1` have a sum of at most
`√(1 + 2 log N)`, by comparison with the character modulo 4. The lower bound uses in addition 4.2.4 for the
primes `4k + 1`.

**4.4.1 (constant and proof).** The constant is explicit. In the proof every circle is cut open at its leftmost
point, which is removed, and only the arcs between consecutive points on the remaining curve serve as edges. So
two points are joined by at most one arc of each circle, and circles with at most two points need no separate
treatment.

**Section 6.3 (reading).** The hyperplanes are nonvertical, that is, graphs over the first coordinates. A vertex
is a point that is the intersection of some of the hyperplanes. The arrangement may be not simple in 6.3.1, for
the faces of all dimensions and for the level as a surface; the level of a vertex on more than `d` hyperplanes
counts only the hyperplanes strictly below it.

**6.3.1 (difference).** The constant is explicit. The proof takes every hyperplane with probability `1/(k+1)`,
as the text does for `d = 2`, and needs no condition on `k` and `n`. Inequality (6.2) and 6.3.2, which the text
uses for samples of fixed size, are separate statements.

**6.3.1, tightness (proof).** The text takes an arrangement whose lowest cell has many vertices and replaces
every hyperplane by `k` close parallel ones. Here one arrangement serves for all `k`: the hyperplanes dual to
`n` points of a moment curve with reflected last coordinate. A hyperplane through `D` of the points has the
other points above it whose parameters lie in `⌈D/2⌉` of the `D + 1` intervals between the parameters of the `D`
points, and this gives the number of the vertices of every level.

**6.3.2 (difference).** The statement holds for all `d ≥ 1`, with the constant `e⁻¹ 2^{-d}`; the estimate in the
text is for `d ≥ 2`.

**Section 4.7, p. 73 (reading).** The level `k` is described as the union of the closed edges of level `k`. For
lines that are not in general position the number of edges of all levels is at most `n²`, and equality need not
hold.

**4.1, finite projective planes in the plane (reading).** The points must not all be placed on one straight
line: then the points of every line would be collinear.

**4.5.2 (constants).** The constant is `r + s` in both parts, for all `r, s ≥ 1`; the condition `r ≤ s` is not
needed. The library has the bound `(s-1)^(1/r) m n^(1-1/r) + (r-1) n`, which gives 4.5.1 without further
constants.

**Section 5.3, p. 88 (reading).** A planar graph is a graph that has a drawing in the plane in which the edges
are arcs that meet only in common ends. The dual graph of the graph of a polytope of dimension three has the
facets as its vertices, and two facets are adjacent if they have a common edge.

**5.3.5 (reading).** The numbers of the dimensions are stated with `dim F + 1`, and `0` for the empty face.

**Section 5.3, p. 93 (reading).** The bound is stated for all linear functions that are bounded above on the
polyhedron, so the topmost vertex need not be unique. The dimension of the polyhedron takes the place of the
dimension of the space.

**5.6.1–5.6.3 (reading).** A Gale transform of points in `ℝ^d` is a sequence in `ℝ^q` for some `q`, not only for
`q = n - d - 1`; the points need not span `ℝ^d` where this is not stated. Points lie in a common hyperplane if
they do not affinely span the space.

**Section 5.6, p. 112, and 5.6.4 (reading).** The points of an affine Gale diagram lie in a hyperplane `h` of
`ℝ^q` that does not contain the origin. The text identifies `h` with `ℝ^(q-1)`. The second part of 5.6.4 is
stated for `h` of dimension at least one, since a point has no oriented hyperplanes.

**Section 5.6, p. 113 (reading).** The nine points are given by coordinates; the condition is that the same
triples are collinear, which includes the lines with four points.

**Section 6.2, pp. 132–135 (reading).** For the arrangements in the affine plane a pseudoline is the graph of a
continuous function `ℝ → ℝ`. The pseudolines are numbered from bottom to top as they appear on the left, as on
p. 133, and this numbering is part of the definition: for `i < j` the pseudoline `i` is below `j` on the left of
their only common point and above `j` on the right of it. An isomorphism class is represented by the orders of
the crossings on the `n` pseudolines, so the number of classes is the number of these families of orders. The
homeomorphism on p. 133 is required to preserve the two sides of each pseudoline. Then its existence is
equivalent to affine isomorphism.

**Section 6.2, pp. 134–135 (constants).** The bounds `2^{Ω(n²)}` and `2^{O(n log n)}` have the explicit forms
`2^{n²/81}` for `n ≥ 5` and `n^{18n}` for all `n`. The first uses the lines `y = a`, `y = x - b` and `y = 2x -
c`, which have `m²` triple points if `a, b < m` and `c < 3m`. The arrangement is given by the abscissas of its
crossings: whenever these satisfy the condition for triples on p. 133, there is a wiring diagram with these
crossings.

**Section 6.2, p. 139 (reading).** The matrix is considered for simple arrangements, where every pseudoline has
`n - 1` crossings; the last column of the matrix with `n` columns is zero. For three pseudolines with a common
point the matrix is not defined without a further convention. The bound for all arrangements uses words in place
of the rows: a crossing on the pseudoline `i` with `a` pseudolines of smaller and `b` of larger number
contributes a lattice path from `(0, 0)` to `(a, b)` whose first step is `(1, 1)` if `a` and `b` are positive.
The number of these words is a Delannoy number, and the product of these numbers for the `n` pseudolines is at
most `2^{(n-1)²}`.

**Section 6.2, p. 134 (reading).** The arrangement of nine pseudolines is one in the projective plane.
Pseudolines are given by pseudocircles in the unit sphere of `ℝ^3` that are symmetric about the origin.
Stretchable means that a homeomorphism of the sphere carries the arrangement to one of great circles. For
vectors the theorem of Pappus gives a ninth dependent triple.

**Section 5.1, pp. 79–80 (reading).** The points dual to the lines that meet a polygon fill the complement of
the interior of the dual polygon; its boundary belongs to the lines that touch the polygon.

**Section 5.1, duals of flats (reading).** The dual of a flat `f` is defined as the set of all `y` with `⟨x, y⟩
= 1` for all `x ∈ f`. `page_79_lifting` identifies it with the construction by orthogonal complements in
`ℝ^{d+1}`.

**5.4.5 (proof and cases).** The number is obtained from the h-vector of the cyclic polytope. For `d = 1` the
statement concerns the convex hull of `n` points of a line.

**5.5.2 and 5.5.3 (reading).** The dimension is at least `1`, and for `d = 1` the number `f_{-1}` is `1`. The
proof of 5.5.3 uses the h-vector of the simplicial polytope.

**Section 5.5, p. 101 (reading).** When at least `⌈d/2⌉` edges go down from a vertex, it is the highest vertex
of a face of dimension `⌈d/2⌉`; when at least `⌈d/2⌉` edges go up, it is the lowest vertex of such a face.

**Section 6.1 (reading).** An arrangement is a finite family of affine forms, and `n` is the number of the
forms. Repeated forms and constant forms are allowed where no general position is assumed.

**6.1.1, second proof, p. 128 (difference).** The proof uses that no line of the arrangement is horizontal. For
`n ≥ d + 1` this follows if all vertices have different heights, and `page_128_second_proof` is stated for this
case. For fewer hyperplanes the conditions of the text, no horizontal hyperplane and different heights of the
vertices, do not imply it in general: for the coordinate planes of `ℝ³` and the height `x + y` the cell `x, y, z
> 0` has no unique lowest point.

**6.2.1 (difference).** The bounds are proved for `n ≥ d` with the constants `48e ≈ 130.5` for the faces and
`32e ≈ 87` for the sign patterns and for the cells (p. 135). These are larger than the printed constant `50`.
The explicit bounds `2(2D)^d ∑_{i ≤ d} 2^i C(4n+1, i)` for the faces and `2(2D)^d ∑_{i ≤ d} 2^i C(n, i)` for the
cells are not formalized. The proof counts the components of the complement of the hypersurfaces `p_i = ±δ_i`,
`p_i = ±ε_i` in a box, for generic shifts.

**Zero patterns, p. 136 (reading).** The polynomials may be zero; the proof does not need the assumption that
they are different from zero.

**6.5, random samples (reading).** Expectations over random subsets of an `n`-element set `V` are the finite
sums over all `S ⊆ V` with the weights `p^|S| (1 - p)^(n - |S|)`.

**6.5.1 and 6.5.2 (abstract form).** Both are stated for maps `𝒯`, `D`, `I` that satisfy the axioms (C0)–(C3) of
p. 158, with `|D(Δ)| ≤ m` and `|𝒯(S)| ≤ A(|S|^k + 1)`. The bound in (C0) for the number of regions with a given
defining set is not needed.

**6.5.1 (proof).** The sample size `r = a u log(u+1)` can exceed `n/2`, where 6.5.2 does not apply. In this case
all of `V` is taken, and its regions have no conflicts.

**6.5, two-level decomposition (reading).** The simplices of the refinement cover, and their interiors may
overlap. They come from Carathéodory's theorem, applied to the vertices of the intersection of two simplices.

**4.3.1 and 4.4.2 (reading).** Edges with a common end may cross in a drawing. The number of crossings, the
number of pairs of edges that cross and the number of crossing pairs of edges without a common end are different
numbers, each at most the preceding one. The lower bounds are proved for the last one, and hence hold for all
three. In the average over random sets of vertices only for these pairs is the factor `p⁴`.

**4.3.1 and 4.4.2 (proof).** That a drawing in which edges without a common end do not cross has at most `3|V|`
edges is derived from the van Kampen–Flores theorem and the bound `3|V| - 6` for graphs without `K_5` as a
minor.

**4.4.2 (reading).** The constants are explicit: `1/64` in the main term and `1` in the term `O(k²|V|)`. Loops
are excluded.

**1.2.4, first part (difference).** One of the sets may be empty only if the other one is not the whole space:
there is no hyperplane for `∅` and `ℝ^d`. `theorem_1_2_4_weak` is for two nonempty sets, `theorem_1_2_4_weak'`
for `d ≥ 1` and sets different from `ℝ^d`.

**Remark after 1.4.3, p. 15 (reading).** The sets of odd size are assumed to be disjoint. If two of them have a
common point, a bisecting hyperplane can contain this point for both sets, and then it need not be determined by
`d` points.

**Section 1.4, p. 14 (reading).** An `α`-centerpoint of `X` is defined with `α|X|` points in the closed
halfspaces. That there need not be one for `α > 1/(d+1)` requires `d ≥ 1`.

**Section 2.2, p. 21 (reading).** The matrices of the other bases of the lattice with basis matrix `Z` are the
products `Z U`.

**General conventions.** `ℝ^d` is `EuclideanSpace ℝ (Fin d)` or, for statements that do not depend on the
coordinates, a finite-dimensional real vector space. Points are given as finite sets or as families; in a family
a point may occur more than once. Hyperplanes are given by a linear form and a number, so the statements on them
need `d ≥ 1`. Indices start at 0.

**1.2.4 (reading).** In the strict form both sets are nonempty.

**Section 1.2, p. 6 (correction by the author).** The printed remark on the convex hull of a closed set does not
hold: the hull of a line and a point outside it is not closed. `page_6_halfspaces` is for the closure of the
hull, `page_6_halfspaces_compact` for closed convex sets and for hulls of compact sets.

**Section 1.2, pp. 8–9, the theorem of Bonnice and Klee (correction by the author).** The affinely independent
points are points of `conv X`, not of `X`. With points of `X` itself the theorem says nothing, since these `k +
1` points can be taken as `Y`, and it does not contain Steinitz' theorem: the centre of a square is not in the
interior of a triangle with vertices of the square.

**2.1.1, 2.2.1 (reading).** The convex set need not be bounded; its volume may be infinite. In 2.1.3 the
numerator `m = 0` is allowed.

**2.1.3 (correction by the author).** The number `m` may be `0`, for example for `N = 1` and `α < 1/2`; `n` and
`N` are at least `1`.

**Section 2.2, p. 23, the lattice constant (corrections by the author and difference).** The set `C` is a star
body with the origin in its interior, and the inequality in the characterization of `D = D(C)` is `det Λ < D`
instead of `det Λ > D`. Since `D` is the ratio `vol(C)/Δ(C)`, the condition is read as `D det Λ < vol(C)`. The
text defines `Δ(C)` by the lattices with `Λ ∩ C = {0}`. For compact `C` this minimum is not attained: for `C =
[-1, 1]` these are the lattices `tℤ` with `t > 1`. Here the condition is that no point of `Λ` except the origin
lies in the interior of `C`. That the minimum is attained does not need that `C` is star-shaped. For the best
constant `C` is a star body in the strict sense: for `x ∈ C` the points `t x`, `0 ≤ t < 1`, are interior points.
Convex bodies have this property.

**Section 2.2, p. 23, lattice packings (reading).** The formula for the density is for convex sets `C` that are
symmetric about the origin. The density is a limit of the covered part of balls or cubes about the origin.

**Section 2.2, p. 23, the Minkowski–Hlawka theorem (reading).** Star-shaped means star-shaped about the origin.
The bound `2ζ(d)` is for `d ≥ 2`, since the series diverges for `d = 1`.

**Section 2.2, p. 24, the flatness theorem (constant and proof).** The text does not name a constant `c(d)`. The
proof uses Minkowski's second theorem for the difference body `K - K` and gives `c(d) = d(d+1)(d!)²/2^d`.

**Section 2.2, p. 24 (difference).** Minkowski's second theorem needs that `C` is symmetric about the origin;
the text asks only that the origin is an interior point. A triangle is a counterexample without the symmetry.

**Chapter 3 (reading).** General position means that no three points lie on a line; for cups and caps the first
coordinates are also different. The bound (3.1) is for `k, l ≥ 2`. A point lies above a cup if it lies above a
point of the convex hull of the cup with the same first coordinate.

**Section 3.1, p. 33, higher dimensions (reading and constants).** General position in `ℝ^d` means that any at
most `d + 1` points are affinely independent. The bound of Károlyi is stated for `d ≥ 2` and `k ≥ d + 1`; for `k
≤ d + 1` every `k` points in general position are convex independent. The lower bound is a statement on every
number `N` with the property of `n_d(k)`, and one can take `c = ln 2 / 6` for all `d`. It is stated for `k ≥ 2`,
since `n_d(1) = 1`.

**Section 3.1, p. 33, convex sets (reading and proof).** The sets are arbitrary convex sets, not necessarily
closed or bounded. The proof uses Ramsey's theorem for triples and Helly's theorem on a line, for the arcs of
the directions in which some point of one set lies beyond another set. The directions belong to an ultrapower of
the circle, since disjoint convex sets need not be strictly separated by a line. No bound for the number of sets
is given.

**Section 3.1, pp. 33–34, dense sets (reading and proof).** For the lower bound the points need not be in
general position. The proof replaces the probabilistic argument by an average over finitely many families of
strips along parabolas. The optimality is stated for `c ≥ 8`; for `c < 1/3` no set of two or more points is
`c`-dense, by the bound for the ratio of the distances on p. 33. The examples are `8`-dense, and `C = 656` is
possible. They are subsets of a square in the integer lattice, perturbed according to the binary digits of the
coordinates.

**Section 3.2, p. 37, holes with `2d + 1` points (proof).** The proof takes `4d + 1` convex independent points
whose convex hull contains as few points of the set as possible, and divides them by a hyperplane through `d`
points inside, or through all points inside if there are fewer.

**Section 3.2, pp. 37–38, Horton sets in `ℝ^d` (correction).** The text has `k ≥ 2^(d-1) (P + 1)`. For `d = 2`
this would exclude `6`-holes, but by the theorem of Gerken and Nicolás all large sets in general position in the
plane have `6`-holes (this theorem is not formalized here). The proof gives `k > 2^(d-1) (P + 1)`, which for `d
= 2` is the seven-hole theorem.

**Section 3.2, p. 38, Horton sets in `ℝ^d` (reading and proof).** The points are numbered from `0`, which only
permutes the residue classes. In Lean `IsHortonOfDim d` is the property for sets in `ℝ^(d+1)`. In place of
closed sets the proof shows that the convex hull of any more than `2^(d-1) (P + 1)` points of a Horton set has a
point of the set in its interior; the residue classes of this point are chosen by the Chinese remainder theorem.
The idea is that of a proof of B. Bukh, T.-W. Chao and R. Holzman.

**Section 3.2, p. 38, holes modulo `q` (reading).** The text has no condition on `q`, and part (a) of Exercise
3.2.6 has `q ≥ 2`; the statement is proved for `q ≥ 1`. The sufficiently large number depends on `q` and `k`,
and no bound for it is given. The weaker condition `k ≥ 5q/6 + O(1)` of Károlyi, Pach and Tóth is not covered.

**Section 3.2, p. 38, almost convex sets (reading and proof).** General position is a separate hypothesis. The
points are described by the direction from a vertex of the convex hull and by the inverse of the distance from a
line through this vertex, so that a hole at this vertex is a cup without points above it.

**Section 3.2, p. 37, `5`-holes among ten points (proof).** The proof is a verified finite computation. Ten
points are ordered by their directions from a vertex of the convex hull. A refutation with 121 steps, from 374
relations between the orientations of triples of points, shows that there is no order type without a `5`-hole;
the kernel of Lean checks it. The nine points of Exercise 3.2.2 are `(0, 0)`, `(3, 1)`, `(5, 1)`, `(5, 2)`, `(7,
2)`, `(8, 0)`, `(4, 3)`, `(6, 6)`, `(6, 8)`.

**3.2.1, p. 35 (explicit bound).** The proposition is stated for sets of at least `37 = C(7, 4) + 2` points, by
the upper bound for `n(6)` on p. 32. The text does not name a number.

**4.1.1 and Section 4.1 (reading).** The bounds are given with explicit constants. Lines are affine subspaces of
dimension one, and unit distances are counted as unordered pairs of points. The faces of an arrangement of lines
are given by sign vectors.

**Section 4.3 (reading).** Edges of a drawing are arcs that do not contain other vertices. Lemma 4.3.2 is stated
for each drawing and for pairs of edges that cross, which gives the bound for the number of crossings.

**5.2.1 and 5.3.1 (reading).** Trivial inequalities are allowed among those of an H-polyhedron. The empty set
and the polytope are faces. In the library the empty set has the dimension 0, so the grading of the face lattice
is stated by `dim F + 1`.

**5.4.3, 5.4.4, 5.5.1 (reading).** The dimension is at least 2; in dimension one the inner points of the moment
curve are not vertices.

**Section 5.5 (reading).** The h-vector is that of a simplicial polytope that is dual to the simple polytope of
the text. The g-theorem is stated with the numbers of monomials in a set that is closed under divisors.

**Section 5.7, pp. 120–121 (reading).** For the triangulation any `d + 1` points are affinely independent and no
`d + 2` lie on a sphere. A flip is called improving if it lowers the piecewise linear function with the values
`‖p‖²`. The text flips the diagonal of a convex quadrilateral whose two triangles are not the Delaunay
triangulation of its vertices; that these flips are improving is not stated separately.

**Section 6.2, pp. 132, 137 (reading).** For the incidence bound two curves have at most one common point; they
need not cross. In the representation theorem the pseudospheres lie in the unit sphere of `ℝ^(n+1)` for rank `n
+ 1`. The rank is the number of steps of a longest chain of covectors that begins with `0`; the printed text
counts the members of the chain, which gives one more.

**Section 6.2, p. 130, and Section 6.4, p. 150, segments (reading).** The segments are arbitrary: they may
overlap, have common ends, and consist of one point. As in the text, the faces are the connected components of
the classes of points that lie in the same segments, so the end of a segment with more than one point is not a
vertex if it lies on no other segment. The complexity of a cell is the number of the vertices and edges that are
contained in its boundary. The zone of a segment `g` consists of the faces in the closures of the cells that
meet `g`. This is the notion for which the zone of a point is its cell, as p. 150 says; the points that can be
seen from a point of a cell that is not convex need not form the whole cell.

**Section 6.4, p. 150, the zone of a segment (proof).** The segment `g` is moved by a small translation, so that
it meets the same cells and avoids a chosen point of every vertex and edge of the zone. Then a thin
neighbourhood of `g` is removed from the segments. Every segment leaves at most two parts, and all cells of the
zone become parts of one cell of these `2n` segments.

**Section 7.1 (reading).** The number of pieces of a lower envelope is defined by witness points: it is the
largest `ℓ` for which there are points `x_1 < … < x_ℓ` such that above every `x_k` exactly one curve or segment
is lowest, and the lowest ones above `x_k` and `x_{k+1}` are different. Segments are not vertical and have two
different ends; they may overlap. That the envelope of segments has order `3` is proved from the signs of an
affine function at three points, without the steep rays of p. 167.

**7.2.1 (reading).** The construction is first carried out for words. The word that corresponds to the lower
envelope is described by the left ends of the fans and by the segments that are lowest elsewhere. The number
`e_k(m)` is the length of this word, that is, the number of pieces of the envelope; the book counts vertices and
end points.

**7.2.1 for segments (proof).** For each token of the word there is a point at which the segments of the token
are strictly below the other segments that are defined there. These are finitely many strict inequalities, and
they persist if the segments are changed by a small amount. For the composition a function `λ x` with a large
number `λ` is added to the fans with many segments, so that their slopes are nearly equal, and small affine
copies of the other fans are placed at their left ends. For the details of this step the book refers to the
literature.

**Section 7.1, p. 165, and Exercise 7.3.1 (c) (reading and proof).** The cell and its complexity are as in
Section 6.4 above. The constant on p. 165 is `3`; it comes from the bound for the number of edges of a planar
graph whose vertices are the ends of the segments and the crossings. For the exercise a point of the cell is
joined by disjoint curves to points on the sides of the boundary, which gives a cyclic order of these points
also if the boundary is not connected. The symbols of the sequence are the `2n` sides of the segments, each
divided into two parts at its first point, and the sequence has order `3`. The constant `2558` is not optimized.

**Section 7.3, p. 177 (difference).** The two conjectures of the book are stated as theorems. They were proved
by A. Marcus and G. Tardos, *Excluded permutation matrices and the Stanley–Wilf conjecture*, J. Combin. Theory
Ser. A 107 (2004), 153–160. The constants are those of this proof and of Klazar's reduction; the constant for
`σ` depends only on `k`.

**Section 7.4, p. 181 (difference).** The bound `ψ(m, n) ≤ (4 k - 4) r m + (4 k - 2) n` for `m = A_k(r)` is
stated for `k ≥ 2`. For `k = 1` and `r = n` it would give `λ_3(n) = ψ(2 n, n) ≤ 2 n`, but `a b a c a c b c` is a
Davenport–Schinzel sequence of order `3` with `3` symbols and length `8`.

**Exercise 7.4.1 (d) (proof).** The bound for `λ_s(n)` is derived from the one for `ψ_s(m, n)` by a division of
the sequence into parts with the same number of different symbols.

**Section 7.5 (reading).** No triangle is vertical. The projection of the lower envelope is described by the
function that assigns to a point the set of the lowest triangles above it. A vertex is a point close to which
this function is not constant in any direction. The polygons are the connected components of the set of the
points close to which the function is constant, and the edges are the components of the set of the remaining
points. If triangles overlap in one plane, then the boundaries of the overlaps are counted as well.

**Section 7.5, p. 183 (reading).** The book leaves the conditions of general position to the reader. Only the
two conditions in the table are used. In the second one the lines through the projections of the edges are
considered, not only the projections.

**7.5.1 (proof).** The bound is proved for all positions without a perturbation. Instead of the vertices, the
directions of the edges that start at the inner vertices are counted; their number satisfies the recurrence
(7.1) in all positions. The vertices are charged along edges of level `1` as in the book, and the crossings near
a wall are counted in parallel planes on both sides. The solution of the recurrence uses `n σ(j) ≤ 2 j σ(n)` for
`1 ≤ j ≤ n`, which follows from `σ(m) + σ(n) ≤ σ(m + n)`. The polygons and edges are counted directly, without
the Euler relation; on p. 182 the term `n σ(n)` is therefore added to the number of vertices.

**7.6.1 (difference).** The bound is derived from Exercise 7.4.1 (d). The curves need not cross at their common
points, and more than two curves may have a common point; a vertex is a point of the envelope that belongs to at
least two of the curves.

**Section 7.7, p. 190 (reading).** The polynomial `q` in the definition of an algebraic surface patch is not
`0`; for `q = 0` every closed semialgebraic set would be a patch.

**Section 7.7, pp. 189–190 (reading).** The Boolean formula is given by its truth function. In Tarski's theorem
the formulas are those of the first-order language of ordered rings with real parameters.

**Section 8.1, p. 197 (reading).** The nerve contains the empty face, and a collapse ends with the complex
without faces. Leray complexes are defined over every commutative ring.

**Section 8.1, p. 197, the exact form (difference).** The number of intersecting `(d + 1)`-tuples is the largest
possible one for the family in the text; the book has "smallest". The smallest number for convex sets is `C(m, d
+ 1)`, for `m` copies of `ℝ^d` and `n - m` empty sets; this remark is not formalized.

**Section 8.1, p. 197, the theorem of Eckhoff and Kalai (reading and proof).** The text mentions a
characterization of the f-vectors without the conditions; they are stated here with the numbers `h_k`. The
f-vector does not count the empty face, and the complexes in the statement contain it. The field in the
condition on Leray complexes is arbitrary, so the f-vectors do not depend on it. The proof differs from the one
of Kalai. For the necessity the faces of the Alexander dual with few elements form a Cohen–Macaulay complex, and
Macaulay's theorem on its h-vector gives the inequalities. For the sufficiency the convex sets are intersections
of boxes with slabs around hyperplanes in general position; their nerve is given by initial segments of the
colexicographic order.

**Section 8.1, p. 198, the upper bound theorem (reading).** Terms with `j > k + 1` in the printed sum are `0`.

**8.1.2 (reading).** The index set `I` is not empty, since `ℝ^d` has no lexicographically smallest point for
`d ≥ 1`.

**8.2.1 (reading).** One point `z_i ∈ M_i` is chosen for each `i`. For pairwise disjoint sets these points form
a set `S` with exactly one point of each `M_i`, as in the book. The sets may also overlap; then the chosen
points need not be different, and a set `S` with `d + 1` points need not exist.

**Section 8.3, p. 200 (proof).** The bound for products and the bound `(r - 1)(d + 1)² + 1` follow here from the
value of `T(d, r)`; the text obtains them without Tverberg's theorem.

**Formula (8.1), p. 202 (reading).** The existence of the maps is stated; the proof uses the maps of the text up
to the choice of coordinates in the target.

**Section 8.3 (reading).** The values of `T(d, r)` and `T_col(d, r)` are for `d ≥ 1`. Color classes have exactly
`t` points. Theorem 8.3.3 is proved with `t = 2r - 2`, and `T_col(d, r) = r` if `r` or `r + 1` is a prime
number, which is stronger than the bounds that are quoted in the text. On p. 205 `T(2, r)` is read as
`T_col(2, r)`. The bound on p. 205 for the number of Tverberg partitions is proved first for points in strong
general position, where a family of `r` disjoint sets with intersecting hulls contains all points; the other
configurations are limits of these.

**9.1.1 (reading).** The `X`-simplices are counted by the subsets with `d + 1` points. The constant holds for
all `n ≥ d + 1` and comes from a different proof; the first proof of the book gives about `(d+1)^(-(d+1))` for
large `n`, which is larger for `d ≤ 7`.

**Section 9.1, second proof, p. 209 (reading).** The argument is stated for general closure operators; the two
theorems that it uses, one of Tverberg's type and a fractional Helly theorem, are hypotheses there. In `ℝ^d`
they hold for `m = d + 1` and `a = d (d + 1) + 1`. The conclusion is then about sets of `a` points, not of
`d + 1` points; the passage to simplices, by Carathéodory's theorem, is not part of this statement.
`theorem_9_1_1` has no such hypotheses.

**9.1.2 (reading).** The hyperplanes and the `X`-simplices are counted by the sets of `d` and of `d + 1` points
that span them.

**9.2.1 (exponent).** The proof follows the book, with the colored Tverberg theorem for `t` points of each
color, where `t ≥ d + 1` and `t` or `t + 1` is prime. The exponent `t^(d+1) − d` is smaller than the printed
bound `(4d+1)^(d+1)`. If the number of points is small compared with a power of `1/α`, then a point of `X` lies
in sufficiently many of the simplices.

**9.2.2 (reading).** A copy of the complete `(d+1)`-partite hypergraph is a set of edges, and `α ≤ 1` is
assumed, since `α` is not determined if there are fewer than `d + 1` vertices. The number `d = 0` is included.

**9.3.1 (reading).** The sets are disjoint and their union is in general position, as in the footnote on p. 217.
For `d + 1` sets the halving step is applied to the `2^d − 1` pairs of complementary nonempty sets of indices,
which gives the constant `2^(−(2^d − 1))`.

**9.3.2 (correction by the author).** The separation of the sets is stated for nonempty compact convex sets. For
arbitrary convex sets it does not hold: no hyperplane of `ℝ^1`, that is, no point, belongs to both `(−∞, 0]` and
`(0, ∞)`, but these sets cannot be strictly separated. The other parts of the lemma need no compactness.

**9.3.3 (reading).** The theorem is stated for `k ≥ 2`; the book assumes `k ≥ 4`.

**9.4.1 (reading).** The edges are given as tuples with one vertex of each class. The theorem is stated for `ε ≤
1/2` and for every `n`; the book assumes `ε < 1/2` and that `n` is large.

**9.4.1 (proof).** On p. 225 the term `(1−ε)^(1−ε^k)` is replaced by `1−ε`, which is smaller. With the original
term the factor of `e(Y 1, …, Y k)` is `1 − (1−ε)^(1−ε^k) − ε^(1−ε^k) + ε^(k−ε^k)`. It is positive: `x^(1−δ) ≤
(1−δ) x + δ` for `x > 0` and `δ = ε^k`, so the two middle terms are together at most `1 + ε^k`, and the last
term is larger than `ε^k`.

**9.5.1 (reading).** The sets `X i` need not be disjoint, and their union need not be in general position. The
proof for points in general position moves the common point `a` such that it is in general position with respect
to the given points, before the same-type lemma is applied. Points in arbitrary position are treated as limits
of points in general position.

**Section 9.4, p. 226 (reading).** The regularity lemma has no exceptional class; the sizes of the classes
differ by at most one.

**Section 8.3, p. 204, edge colorings (reading).** The book mentions a suitable point set. The set of the points
`e_u + e_v` is used here. A Tverberg `3`-partition of this set gives an edge coloring of at least one component
of the graph, so the graph is assumed to be connected.

**Section 8.3, p. 205, halfspaces and divisible points (difference).** The equivalence in the plane is stated
for sets of at least `3r` points; `page_205_pentagon` shows that a condition of this kind is needed. The example
for `d ≥ 3` is constructed here and is not taken from the paper of Avis. Its sets are as large as one likes, so
no condition on the size gives the equivalence in higher dimensions.

**Section 10.1 (reading).** The members are nonempty, since the empty set has no transversal. The numbers `τ`
and `ν` may be infinite. Weights in `[0, 1]` and nonnegative weights give the same fractional numbers. The
members are given as a family, so a set may occur more than once.

**Section 10.1, pp. 234–235, compact spaces (reading).** `ν*` and `τ*` have values in `[0, ∞]`. In
`page_235_compact_duality` the weights are nonnegative, without an upper bound. For nonempty sets this is the
same as weights in `[0, 1]`. If the empty set is a member, then both numbers are infinite here, whereas weights
in `[0, 1]` can give a finite `ν*`.

**10.2.2–10.2.4 (reading).** An `ε`-net need not be measurable, and its points need not lie in the support of
the measure, except in the third part of 10.2.4. The Vapnik–Chervonenkis dimension is used in the form "at most
`d`".

**10.2.4 (difference).** The theorem does not hold for all systems of measurable sets. On the set of the
countable ordinal numbers take the measure that is `0` on the countable sets and `1` on their complements, and
the system of the final segments. It has dimension `1`, all members have measure `1`, and no countable set meets
all of them. The errata of the author also ask for a further condition and name the Borel measures on complete
separable metric spaces. A condition on the system is needed for these as well if the continuum hypothesis
holds: then `[0, 1]` has a well-ordering in which every point has only countably many predecessors, and its
final segments are Borel sets of Lebesgue measure `1` with the same properties; this remark is not formalized.
The theorem is proved for countable systems, for closed sets in compact spaces, and for measures concentrated on
finitely many points. It holds for `d ≥ 1`, and the constant is `94`.

**10.2.5, p. 239 (difference).** The estimate `(em/d)^d` is stated for `1 ≤ d ≤ m`; it does not hold for `d = 4`
and `m = 1`. The Vapnik–Chervonenkis dimension is used in the form "at most `d`", so an infinite dimension needs
no convention.

**10.2.7 (difference).** The bound is stated with `max(τ*, 2)` in place of `τ*`. For the subsets of `n - 1`
elements of a set of `n` elements the dimension is `1`, `τ = 2` and `τ* = n/(n - 1)`, so `τ* ln τ*` tends to
`0`.

**10.3.1 (reading).** A half-space has a nonzero normal vector, hence `d ≥ 1`.

**10.3.3 (reading).** The expression is an arbitrary Boolean function of `k ≥ 2` memberships. For `k = 1` the
logarithm is `0`.

**10.3.5 (reading).** A gallery is a compact set, and it is simply connected if its complement is connected, as
in the book. There is no condition on the boundary. That the quadrilateral in the last step of the proof has no
holes is proved without the Jordan curve theorem, by the intermediate value theorem on the complement of the
gallery.

**10.4.1, 10.4.2 (difference).** The set `X` is not empty; for the empty set the empty convex set has to be met.

**10.5.1 (reading).** The convex sets are nonempty, and for infinite families compact.

**10.4.4, 10.5.2 (reading).** The convex sets are nonempty, since the empty set has no transversal.

**Section 10.5, p. 256, exact values (reading).** The families have at least `p` members. A family of `p - 1`
pairwise disjoint sets satisfies the `(p, q)`-condition for trivial reasons and has no transversal with fewer
than `p - 1` points.

**Section 10.5, p. 256 (difference).** The sets of large measure are assumed to be measurable. In the converse
statement the members have measure at least `1/105`.

**Section 10.6, p. 259 (reading).** The text describes a general scheme. Its two ingredients, a fractional Helly
theorem and a bound of `τ` in terms of `τ*`, are the hypotheses of `page_259_scheme`.

**10.6.1–10.6.3 (reading).** A line meets a set if they have a common point. In 10.6.1 the sets are nonempty,
since no line meets the empty set. In 10.6.2 the number of sets is at least `3`. In 10.6.3 connected sets are
enough, and the lines are given as a family with indices, so that repetitions are allowed.

**10.6.2 (proof).** The proof on p. 260 uses that two disjoint convex sets have exactly four common tangents.
This holds for disjoint compact convex sets with interior points; two points have only one common supporting
line. The errata of the author assume in 10.6.1 and 10.6.2 that the sets are compact; this is not needed. The
formal proof replaces the sets by the convex hulls of finitely many points and uses for two sets with disjoint
projections to the first axis only one line, the line of largest slope that meets both sets. The two cases are
distinguished by the number of pairs with intersecting projections. This gives `β = α / 12` for all `n ≥ 3`.

**Section 10.6, no Helly theorem for line transversals (difference).** Exercise 5.1.9(c), p. 82, asks for `n + 1`
segments for each `n ≥ 1`. For `n = 1` there is no example, since two segments always have a line transversal.
The statement is proved for at least three segments.

**Section 10.6, p. 262 (difference).** The theorem of Alon, Kalai, Matoušek and Meshulam derives
`(p, q)`-theorems from a fractional Helly property of the class of all intersections of members. The property
for the members alone is not enough. `page_262_leray` has a selection property as an additional hypothesis, so
this theorem is covered only in part. The statement on `d`-Leray nerves has no such hypothesis.

**Chapter 11 (reading).** In `ℝ^d` general position means that any at most `d + 1` of the points are affinely
independent; in the plane this means that no three points lie on a line; for the chains the first coordinates
are also different. Halving edges are unordered pairs, `k`-edges are directed. In dimension `d` a `k`-facet is a
set of `d` points with a side of its hyperplane, and halving facets have no side. The number `HFAC_d(n)` is zero
if `n-d` is odd or negative. In 11.3.3 the second selection lemma in dimension `d-1` is an assumption on the
exponent `s`; the bounds for every dimension (p. 270) use 9.2.1 and have no such assumption. In 11.3.2 a line is
parallel to a halving facet if the hyperplane through the facet contains a parallel of the line. A mutation is a
change of the order type for exactly one triple of points. That `z` passes over the segment between `x` and `y`
is stated by the orientations of these three points with every other point. The numbers `HFAC_2(n)` are
nondecreasing for even `n`; for odd `n` there are no halving edges. In the construction of Tóth the lines
through a vertex are divided into two classes, with two distances in the bundles; the step to all even `n` also
uses bundles of parallel lines.

**Section 11.1, p. 267, the lower bound for `k`-facets (difference).** The text has the condition `k ≤ n/2`. For
`n < 2d` the condition `k ≤ n-d` is also needed, because there are no `k`-facets for `k > n-d`. The points are
those that show the tightness of 6.3.1, and their `k`-facets are counted directly.

**Section 11.1, p. 270, `k`-edges for several values of `k` (reading and proof).** The text takes `K` as a set
of integers between 1 and `n/2`. The upper limit is not needed, but `0 ∉ K` is: for `K = {0}` the sum is 0, and
there are at least three 0-edges for `n ≥ 3`. Both bounds follow from the number of crossings between edges for
different values of `k` and the crossing lemma. The first bound is not proved as in Exercise 11.3.2 but follows
from the second one, because `|K|² ≤ 2 ∑ k`.

**Section 11.3, p. 280, balanced lines (proof).** The text refers to a result on halving triangles of sets in
convex position. The proof here is elementary and follows the idea of D. Orden, P. Ramos and G. Salazar: the
points are ordered by their heights in a direction that turns, and the exchanges in this order are counted.
General position means here that no three points are on a line. The other parts of Exercise 11.3.4 are not
formalized.

**Section 11.4, pp. 286–288, halving triangles (proof).** The upper bound for the number of crossings is the one
of the text. For the lower bound at a point `p` the text decomposes the projected triangles into convex chains.
Here one direction divides the rays into halves, and the crossings between flat and steep segments are counted
by the signs at the ends of the common intervals; the terms at each vertex cancel up to a small rest by the
interleaving lemma. So the author's correction for p. 286, on the number `n_p` and on chains that end with a
bounded edge, is not needed.

**11.3.3 for `d = 2` (proof).** The bound follows here from the stronger Theorem 11.4.1; the separate argument
on p. 279 is not formalized.

**Section 11.4, p. 284 (reading).** The text calls the orientation of a triple positive for a right turn; here,
with the determinant of p. 216, it is positive for a left turn. This does not change when two order types agree.

**Section 11.1, p. 266 (difference).** With the duality of 5.1.4 the level of the dual point of a hyperplane is
the number of the points above the hyperplane. So a `k`-set above its hyperplane belongs to a cell of level `k`,
and a `k`-set below its hyperplane to a cell of level `n-k`; the text has the two cases in the other order. The
correspondence between `k`-sets and the cells of both levels is not one to one, because a set can be cut off
from above and from below; three points in general position in the plane have three `1`-sets and five cells of
level `1` or `2`. For the `0`-facets there are at least `d + 1` points; for exactly `d` points both orientations
of the simplex are `0`-facets.

**12.1.1, 12.1.2 (reading).** Graphs are finite, and the graph without vertices is perfect. All cliques, not
only the maximal ones, give inequalities. In 12.1.2 a vertex is integral if all its coordinates are integers.

**12.1.2 (proof).** The step from (ii) to (iii) does not use that the vertices of `P(G)` are rational. For `x ∈
P(G)` the vectors `⌊n x⌋ / n` are means of `n` characteristic vectors of independent sets and converge to `x`.
In the step from (iii) to (iv) the clique is found with the mean of the characteristic vectors of all largest
independent sets, and not with the facets of `P(G)`.

**Section 12.1, p. 294, bipartite graphs (proof).** A matrix with row sums and column sums at most `1` is a
block of a doubly stochastic matrix, for which Birkhoff's theorem holds.

**12.2.1, 12.2.2 (reading).** The dimension `n` is at least 1. In the Prékopa–Leindler inequality the functions
have values in `[0, ∞]`, and only `h` has to be measurable.

**12.3.1 (two constants and their proofs).** `theorem_12_3_1` has the constant `e⁻² ≈ 0.135` with a short proof,
and `theorem_12_3_1_constant` has the constant `1/(2e) ≈ 0.184` of the book. For the centre of gravity `c` of
the order polytope the number `c_b - c_a` is greater than `-1/(n + 1)`. By Grünbaum's theorem (Exercise 12.3.3)
the half-space with this direction and `c` on its boundary contains at least the part `(n/(n + 1))^n` of the
volume. A homothety whose centre is a vertex with `x_b - x_a = 1` moves this part into the half-space `x_a ≤
x_b`, and at least the part `(n/(n + 2))^n ≥ e⁻²` is left.

For the constant `1/(2e)` the book compares the slices of the order polytope with those of a double cone. Here
the same comparison is made for the part `G(t)` of the volume in the half-space `x_b - x_a ≥ t`: the `n`-th
roots of `G` and `1 - G` are concave, and the integral of `G` over `[-1, 1]` is determined by the centre of
gravity. The result is the bound `(1 - 1/n)^(n - 1)/2 ≥ 1/(2e)`.

**Section 12.3, p. 305 (correction by the author).** In the text the first coordinate of the centre of gravity
has the opposite sign; it is `(h(b) - h(a)) / (n + 1)`.

**Section 12.3, sorting (reading).** A sorting procedure is a binary tree with comparisons at the inner nodes
and orderings at the leaves. It sorts `r` if it finds every linear extension of `r`. Positions in a linear
ordering are counted from `1`.

**13.1.1 (reading).** An `η`-net is a maximal set with distances greater than `η`.

**Section 13.1, p. 312 (correction by the author).** The printed expression `(2 π e / n)^(n/2)` describes the
volume of the unit ball. For the ball of radius `1/2` in the unit cube it becomes `(π e / (2 n))^(n/2)`; the
numerical values in the text agree with this.

**Section 13.1, p. 313, sections of the cube (reading and proof).** The hyperplanes need not pass through the
centre of the cube, and the volume of a section is the `(n - 1)`-dimensional Euclidean Hausdorff measure. The
text quotes the bound `√2`. The proof follows K. Ball: Fourier transforms, Hölder's inequality and the bound
`√(2/s)`, `s ≥ 2`, for the integral of `|sin(π t) / (π t)|^s`. This bound is derived from a comparison of
truncated integrals.

**13.2.1 (proof and constant).** The proof uses averages of `k` vertices, with repetitions, following B. Maurey:
each point of the polytope is at distance at most `1 / √k` from such an average. This replaces the simplices of
13.2.2 and 13.2.3. The statement holds for all `n` and `N`; for `N ≤ n`, `n ≥ 1`, the volume of `P` is `0`.

**Section 13.2, pp. 316–317 (reading).** Algorithms are not modelled. The statements are about the points for
which an algorithm asks when the body is the unit ball: another convex body contains the same points among them,
and its volume is much smaller.

**Section 13.3 (reading).** The polytopes have exactly `N` vertices, all of them on the unit sphere. For this `n
≥ 2` is needed, since the sphere in dimension 1 has two points.

**Section 13.2, pp. 317–318 (reading and proof).** A simplex is regular if its edges have equal lengths. The two
extremal simplices are found with Hadamard's inequality for determinants with `n + 1` rows, and not by moving a
vertex or a facet; Exercise 13.2.3 is then a consequence.

**13.2.2 (reading and proof).** As in the text, the circumradius is the radius of the smallest ball that
contains the simplex, which need not pass through all vertices. The bound is proved for any ball in the simplex
and any ball that contains it, with the gradients of the barycentric coordinates and without the extremal
simplices.

**Formula (13.2) (reading).** The covering uses simplices with at least `k` vertices. The points of `P` that lie
only in simplices with fewer than `k ≤ n` vertices form a set of volume `0`.

**Section 13.2, p. 320, Vaaler's theorem (reading).** The volume of the section is measured in the subspace.

**Section 13.2, p. 320, slabs (correction, constant and proof).** The text states the bound `2 / (√(p/2) R)` for
all `p ≥ 1`. It holds for `p ≥ 2`. For `p < 2` it is larger than `2 / R`, and the cube `[-1, 1]^n`, the
intersection of the slabs of the standard basis, shows that `2 / R` is best possible. For `R = 0` the
intersection is the whole space, and the bounds are read as `0`. The proof compares the volume with Gaussian
integrals. The bound for normals of length at most `1` is the case `p = 2 max(1, ln(N/n))`; the text does not
name its constant.

**Section 13.2, p. 320, the Blaschke–Santaló inequality (reading and proof).** Volumes are elements of `[0, ∞]`,
and a convex body is a compact convex set, with or without interior points. If its volume is `0`, the product is
`0`. The proof follows J. Lehec: a functional form of the inequality is proved by induction on the dimension,
with a hyperplane that halves the integral. Cases of equality are not considered.

**Section 13.2, p. 321 (reading).** The vector `v_i` is orthogonal to the differences of the two contact points
of each earlier step. In dimension at least 3 the affine hull of all earlier contact points can be the whole
space, and then no nonzero vector is orthogonal to it. The factor `(1 + ε)^n` for an inexact oracle is not
considered.

**13.4.1 (reading).** An ellipsoid is given by its centre and an invertible linear map, and the enlarged
ellipsoid is its image under a homothety from the centre. The proof uses the contact points of p. 327 instead of
the calculation in the book. The bound for simplices holds for every simplex, regular or not, and the bound for
the cube holds for ellipsoids with any centre.

**14.1.1 (exponent).** The proof with the Brunn–Minkowski inequality gives the exponent `t² n / 4`, and it holds
for all `n`. The printed exponent `t² n / 2` does not hold for `n = 1`, for example for `t = 19/10`. For `n ≥ 2`
it follows from the isoperimetric inequality on the sphere and from the bound for the hemisphere,
`page_334_hemisphere`; this is `theorem_14_1_1_printed`. For `t ≤ 1` the printed bound also holds for `n = 1`.

**14.2.1 (reading).** The set `A` is nonempty and the neighbourhoods are closed.

**Section 14.2, pp. 333–334, the isoperimetric inequality on the sphere (proof).** The text quotes the
inequality. The proof uses two-point symmetrization by the reflections in hyperplanes and the compactness of the
space of closed sets with the Hausdorff metric. The neighbourhoods are closed, and the set `A` need not be
measurable. It is nonempty, since for `n ≥ 2` a cap can be a point, which has the measure `0`.

**Section 14.2, p. 334, the measure of a cap (correction).** The footnote gives `1/12` as the lower bound for `0
≤ τ ≤ √(2/n)`. This does not hold for large `n`; for `n = 13` see `page_334_cap_constant`. The bound `1/13`
holds for all `n ≥ 3`. For `n = 2` and `τ = 1` the cap is a point, so `n ≥ 3` is needed.

**14.2.2 (exponent).** The proof with the Prékopa–Leindler inequality gives the exponent `t² / 4`, and with
other weights each exponent `θ t² / 2` with `θ < 1`. The printed bound `1 - e^(-t² / 2)` is
`theorem_14_2_2_printed`; it follows from the isoperimetric inequality for the Gaussian measure. For functions
with the Lipschitz constant 1 the deviation from the mean has the exponent `t² / 2`.

**Section 14.2, p. 334, the isoperimetric inequality for the Gaussian measure (proof).** The text quotes the
inequality. The proof uses the heat flow and the maximum principle for the inequality of Bobkov for Lipschitz
functions, and then passes to sets. The neighbourhoods are closed, and the sets need not be measurable. No
half-space has the measure `0` or `1`; the inequality is stated for half-spaces of measure at most `γ(A)`.

**Section 14.2, p. 335, the torus and the rotations (reading and proof).** The text names these spaces without a
bound. On the torus the distance is the Euclidean distance of `ℝ^(2n)`, and the exponent does not depend on `n`,
while the diameter is `2 √n`. The circle is the image of the real line with the Gaussian measure under a map
with the Lipschitz constant `√(2π)`, so the bound follows from the one for the Gaussian measure on `ℝ^n`. On
`SO(n)` the Hilbert–Schmidt distance is the Euclidean distance of the `n²` entries. The operator norm is not
larger, so the same bound holds for it. For `n ≤ 2` the bound says nothing. The proof is for polynomials in the
entries first. For a polynomial `f` with mean `0` it solves the equation `Δ w = f` by a polynomial `w`, bounds
the gradient of `w` by the maximum principle, and integrates by parts; this gives a differential inequality for
`E e^(s f)`. Every Lipschitz function on `SO(n)` is a limit of polynomials with the same Lipschitz constant.

**Section 14.2, p. 335, the isoperimetric inequality for the cube (proof).** The text quotes Harper's theorem.
The proof is by induction on `n` and by compression: the two parts of a set that belong to the values `0` and
`1` of a coordinate are replaced by initial segments of the simplicial order. The exponent `2t²/n` is four times
that of 14.2.3. It is stated for natural numbers `t`; for real `t` it does not hold, for example for `n = 1`, a
set `A` of one point and `t = 99/100`.

**Section 14.2, p. 335 (difference).** For permutations the printed bound `e^(-(t - 3 √n)² / (8n))` does not
hold for `t = 0`. The bound `e^(-t² / (8n))` is proved for all `t ≥ 0`, and it is stronger than the printed one
for `t ≥ 3 √n / 2`.

**Section 14.2, p. 337, the reverse isoperimetric inequality (reading and proof).** The text quotes the
inequality of K. Ball. The surface area is the `(n - 1)`-dimensional Euclidean Hausdorff measure of the
boundary, and a symmetric convex body has its centre at the origin. That the simplex and the cube are extremal
means here that the bounds hold and are attained; the bodies with equality are not determined. The affine image
is the one in which the inscribed ellipsoid of largest volume is a ball. If this is the unit ball, then the
surface area is at most `n` times the volume. This follows from the coarea formula for the gauge function. The
volume is estimated by John's theorem and the inequality of Brascamp and Lieb for projections of rank one, which
is proved by F. Barthe's transport of measure. In the general case the inequality is used in `ℝ^(n+1)`.

**14.3.1 (reading).** The median is the largest one. The Laplace functional may be infinite, and only integrable
functions are considered in it.

**14.3.2 (exponent).** The exponent of `theorem_14_3_2` is that of `theorem_14_1_1`. With it the number `3.5` in
the example on p. 338 becomes `5`. The printed exponent and the number `3.5` are in `theorem_14_3_2_printed` and
`page_338_percent_printed`.

**Section 14.3, p. 340 (correction by the author).** For spaces of diameter at most 1 the text first gives the
bound of `E(λ)` with a negative exponent; the bound with the exponent `λ²/2` is meant, and the sharper `λ²/8` is
proved.

**14.3.4 (constants).** The constants `16` and `20` in `proposition_14_3_4` follow from the exponent `t² n / 4`
and from the bound `(1 + 4/δ)^k` for a net on the sphere. The printed constants `8` and `8` belong to the
exponent `t² n / 2` and are proved in `proposition_14_3_4_printed`, with a net of distance `δ/4` in place of
`δ/2`; so the factor `4` in the estimate of the text is covered for all `k ≥ 1`. The logarithm is the natural
one. The errata of the author replace the summand `-1` by `-2`; with `-1` the proposition holds as well.

**14.4.1 (reading).** The dimension of the ellipsoid is at least `2k - 1`.

**14.4.2 (reading).** The dimension `k` is at least 1, because a point has no facets. The bound `e^(k/8)` holds
without the factor `1/2`. The proof uses the bound for the number of vertices of a polytope between two balls
instead of measure concentration.

**Section 14.4, p. 343 (correction by the author).** The number of facets of a section of the cube `[-1, 1]^n`
is at most `2n`. The printed number `2k` does not hold for a hexagonal section of `[-1, 1]^3`.

**14.4.4 and 14.4.5 (reading).** A convex body that defines a norm is a compact convex set with interior points
that is symmetric about the origin. The constants are explicit.

**Section 14.4, p. 346 (difference).** The Banach–Mazur distance of a symmetric convex body from the ball is at
most `√n`, and the distance of two such bodies is at most `n`. The bound `√n` printed for all pairs does not
hold in general: by a theorem of E. D. Gluskin (1981), which is quoted here, the largest distance is at least a
constant times `n`.

**Section 14.4, p. 346, the crosspolytope (reading and proof).** The text names the results without proofs. For
random signs the text refers to a proof with martingales. Here the sum of the absolute values of the coordinates
is estimated from below by its moment generating function, and a net on the sphere gives the bound for all
vectors. Kashin's theorem is proved with the volume of the crosspolytope in polar coordinates, and this gives
the printed constant `32`. The section of dimension `⌊n/2⌋` is not taken from the intersection `B ∩ ρ(B)` itself
but from the subspace of the vectors `(x, ρ x)`.

**14.5.1 (reading).** The polytope is contained in `ℝ^n` and has interior points. The constant is `1/16`. The
proof uses John's lemma and the bounds for the numbers of vertices and facets of a polytope between two balls,
and no almost spherical sections.

**Exercise 14.5.1, p. 348 (difference).** Both logarithms are of the order `√n`. A lower bound alone, as
printed, would not show that 14.5.1 is optimal.

**Exercise 14.5.2(b), p. 348 (difference).** The functions are nonnegative. For negative functions the
inequality does not hold in general, as an example on `S^0` shows.

**14.6.1 (proof).** The proof is given for every `ε`. It uses 14.6.2, the mean of the norm for the Gaussian
measure on `Z` and a random linear map with Gaussian entries, and then 14.4.1. The number `k` may be `0`.

**14.6.2 (reading).** The dimension `n` is at least `2`, because `log₂ 1 = 0`.

**14.6.2, p. 352, dimension `n/2` (proof).** The basis comes, by orthogonalization, from points in which the
inscribed ellipsoid of largest volume touches the body; they are chosen one after the other. The bound for the
norm at the vector `u_j` is `√(1 - (j - 1)/n)`.

**14.6.1, p. 353, the dependence on `ε` and bodies without symmetry (proof).** The text refers to Y. Gordon,
whose proof uses a comparison inequality for Gaussian processes. The proof here is different. For a random
linear map `G` with Gaussian entries and unit vectors `x` and `y` the difference of the norms of `G x` and `G y`
has a Gaussian tail with a parameter proportional to `‖x - y‖`, by a remark of G. Schechtman. A sequence of
finer and finer nets then gives the bound for the whole sphere without the factor `ln(1/ε)`. Symmetry is not
used in this step. For a body `K` without symmetry the lower bound for the mean comes from 14.6.2 for `K ∩
(-K)`. The constant is `C = 4 · 10⁷`.

**14.6.4 (reading).** The constant is `c = 1/64`, for all `n ≥ 1`.

**15.1.1 (reading).** The formula for the distortion with the Lipschitz constants of `f` and `f⁻¹` needs at
least two points: for one point the distortion is `1` and the product is `0`.

**15.2.1 (proof).** The embedding is given by a random matrix with independent rows, and the estimate uses the
moment generating function of the squared length of the image. The proof of the text, by projections on random
subspaces and 15.2.2, is given as well, for `k > 432 ε⁻² ln n`.

**15.2.2 (exponent).** The exponent `t² n / 4` in `lemma_15_2_2` is that of `theorem_14_1_1` and
`theorem_14_3_2`. With it the estimate for `m` in the text needs `k ≥ 20 ln n`. The printed exponent `t² n / 2`
is in `lemma_15_2_2_printed`; with it the estimate of the text gives the bound for `k ≥ 10 ln n` and all `n`.
The remarks that follow refer to `lemma_15_2_2`. For `k ≥ 10 ln n` and large `n` the bound follows from the
order of the median, which differs from `√(k / n)` by at most `10 / √n`; this is proved with the variance of
`f`.

**15.3.3 (reading).** The condition `ℓ ≤ 5 D` of the text is not needed, because the estimate for the size of a
net holds for all radii. The condition `D ≥ 1` is a part of the definition of a `D`-embedding.

**15.3.5 (proof).** In the proof of the text the distortion is `2 D` and `ℓ = 4 D`, so the logarithm in 15.3.3
is `log₂ (64 D)` and not a constant. The proof here uses that `m(ℓ, n)` is much larger than `n (ln n)²` for this
`ℓ`. The constant is `1/64`, and the bound holds for all `n ≥ 3`.

**Section 15.5, p. 373, existence of expanders (proof).** The graphs come from the affine action of `ℤ² ⋊
SL₂(ℤ)` on `(ℤ/m)²` and the relative property (T) of this group, and not from random graphs. The numbers `r` and
`β` are not explicit.

**Section 15.5, p. 374, the second eigenvalue (reading).** The eigenvalues are counted with multiplicities, so
`μ₂(G) = 0` for a graph that is not connected.

**Section 15.5, the second eigenvalue (correction by the author).** In formula (15.3), p. 374, the norm on the
right-hand side is squared.

**15.5.1 (reading).** The degrees are at most `r`, and the graph need not be regular. The constant is explicit,
and the bound holds for all `n ≥ 2`. The metric space in the consequence for all `n` is the space of an expander
with further points.

**Section 15.5, p. 376, the largest ratio (correction by the author).** The largest value is `√(n / μ₂(G))`; the
text has the reciprocal value.

**15.5.2 (reading).** There are at least two points, because for one point `D = 1` and both sums are `0`. Let
the separating functional be nonnegative on the functions between `ρ²` and `D² ρ²` and at most `0` on the cone
of squared Euclidean metrics. Then `φ` is its positive part and `η` its negative part; the text exchanges them,
as the errata of the author also say.

**Section 15.5, p. 377, the metric cone (reading).** The inequalities `x ≥ 0` also admit pseudometrics. The
metrics are the points of the cone with positive coordinates.

**15.6.2 and the dimension on p. 391 (proof).** The random sets are chosen one after the other, each with an
estimate of an expected value, and not as independent samples. Probabilities for a random subset are finite
sums.

**15.7.2 (reading).** In the proof the radius `r_j` is the smaller one of `ρ(u, v) / 4` and the least radius for
which both balls have at least `2^j` points. Without this bound a difference `r_j - r_(j-1)` can be negative,
for example for two points. The errata of the author have the same change.

## Checking

```
scripts/verify.sh
```

builds the package, checks the axioms of all statements and replays the package's modules through Lean's
kernel.

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI coding agents
under the direction of Florian Frick. Its correctness is checked by machine (build, axiom audit, kernel
replay); the correspondence of the Lean statements with the book is described above.
