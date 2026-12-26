module

public import TopComb.VanKampen.Examples

@[expose] public section

/-!
# The van Kampen obstruction to embeddings in `ℝ^{2n}`

This file collects the results on the van Kampen obstruction and has a small worked example.

Let `K` be a finite simplicial complex of dimension at most `n`. Its simplicial deleted product
`Π_2^{(n,n)}(K)` is the union of the products `σ × τ` of disjoint faces, with the free involution
that exchanges the factors. A map `f : |K| → ℝ^{2n}` in general position (`IsGP`) has finitely many
intersections `f(x) = f(y)`, `x ∈ σ`, `y ∈ τ`, for disjoint `n`-faces `σ`, `τ`, and an intersection
number `f(σ) · f(τ) ∈ ℤ`.

## The class

* `EquivariantCohomology K dd d m A` (`VanKampen/Cohomology.lean`): the equivariant cohomology of a
  deleted product with coefficients in `A`, twisted by `sign^d`; it is natural in `A`
  (`EquivariantCohomology.map`) and for subcomplexes (`EquivariantCohomology.restrict`);
* `obstructionClass K dd d m` (`VanKampen/Class.lean`): the obstruction for `r` factors and maps to
  `ℝ^d`, `∑ dᵢ = (r - 1) d`;
* `vanKampenClass K n` (`VanKampen/Embedding.lean`): the van Kampen obstruction, the case `r = 2`,
  `d = 2n`; `vanKampenClassModTwo K n` (`VanKampen/ModTwo.lean`): its reduction mod 2;
* `vanKampenClass_eq_mk`, `vanKampenClassModTwo_eq_mk`: the class is represented by the cocycle
  `σ × τ ↦ f(σ) · f(τ)`, and mod 2 by the parity of the number of intersections, for every `f` in
  general position;
* `restrict_vanKampenClass`: naturality for subcomplexes.

## What it decides

* `vanKampenClass_eq_zero_iff_exists_srMap`: for `n ≥ 2` it vanishes if and only if there is an
  equivariant map of the deleted product to `S^{2n-1}`;
* `vanKampenClass_eq_zero_of_injective`: it vanishes if `|K|` embeds in `ℝ^{2n}`, `n ≥ 1`;
* `vanKampen_shapiro_wu`: for `n ≥ 3` it vanishes if and only if `|K|` embeds in `ℝ^{2n}`,
  topologically or piecewise linearly;
* `intersectionNumber_mod_two_eq`, `not_injective_of_odd_intersectionNumber`: the parity of the
  number of intersections over a mod 2 cycle of pairs of faces does not depend on the map, and
  if it is odd for one map, `|K|` does not embed in `ℝ^{2n}`;
* `vanKampenClassModTwo_skel_ne_zero`, `vanKampenClassModTwo_threeJoin_ne_zero`: the obstruction
  does not vanish for the `n`-skeleton of the `(2n+2)`-simplex and for the join of `n + 1` copies of
  three points.

For `n = 2` the vanishing of the obstruction does not imply that `|K|` embeds in `ℝ⁴` (M. H.
Freedman, V. S. Krushkal and P. Teichner, 1994); this is not formalized here.

## Two consequences

* `exists_disjoint_faces_images_meet`: a complex with nonzero obstruction has no almost embedding;
* `vanKampenClass_eq_zero_of_few_vertices`: the obstruction of a complex with at most `2n + 1`
  vertices vanishes.
-/

noncomputable section

open Finset

namespace TopComb.VanKampen

variable {N n : ℕ}

/-- If the van Kampen obstruction of `K` does not vanish, every continuous map `|K| → ℝ^{2n}` sends
some two disjoint faces of `K` to sets with a common point. -/
theorem exists_disjoint_faces_images_meet {K : Cx N} (hn : 1 ≤ n) (h : vanKampenClass K n ≠ 0)
    {f : (Fin (N + 1) → ℝ) → Fin (2 * n) → ℝ} (hf : ContinuousOn f K.space) :
    ∃ σ ∈ K.faces, ∃ τ ∈ K.faces, Disjoint σ τ ∧ (f '' face σ ∩ f '' face τ).Nonempty := by
  by_contra! hno
  exact h (vanKampenClass_eq_zero_of_disjoint_images hn hf fun σ hσ τ hτ hd =>
    Set.disjoint_iff_inter_eq_empty.2 (hno σ hσ τ hτ hd))

/-- The van Kampen obstruction of a complex with at most `2n + 1` vertices vanishes: the moment
curve map sends disjoint faces to disjoint sets. The vertices of `K : Cx (2 * n)` are among
`0, …, 2n`. -/
theorem vanKampenClass_eq_zero_of_few_vertices (hn : 1 ≤ n) (K : Cx (2 * n)) :
    vanKampenClass K n = 0 := by
  refine vanKampenClass_eq_zero_of_disjoint_images hn (isGP_momentMap K ![n, n] (2 * n)).2.1
    fun σ _ τ _ hd => Set.disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have h1 := card_le_of_momentMap_eq hx.1 hy.1
    (disjoint_of_subset_left hx.2 (disjoint_of_subset_right hy.2 hd)) hxy.symm
  have h2 := card_le_card (subset_univ (supp x ∪ supp y))
  rw [card_union_of_disjoint (disjoint_of_subset_left hx.2 (disjoint_of_subset_right hy.2 hd)),
    card_univ, Fintype.card_fin] at h2
  omega

/-! ### Worked example: graphs and the plane, and 3-dimensional complexes in `ℝ⁶` -/

/-- Every drawing of `K₅` in the plane in general position has an odd number of crossings of
disjoint edges. -/
example {f : (Fin 5 → ℝ) → Fin 2 → ℝ} (hf : IsGP ((Cx.full 4).skel 1) ![1, 1] f) :
    Odd (intersectionNumber (facePairs ((Cx.full 4).skel 1) 1) f) :=
  odd_intersectionNumber_skel (n := 1) le_rfl hf

/-- The drawing with straight edges and the vertices on a parabola has five crossings. -/
example : intersectionNumber (facePairs ((Cx.full 4).skel 1) 1) (momentMap 4 2) = 5 :=
  intersectionNumber_skel 1

/-- `K_{3,3}` is not planar. -/
example (e : C((Embedding.threeJoin 1).space, EuclideanSpace ℝ (Fin 2))) :
    ¬ Function.Injective e :=
  not_injective_threeJoin (n := 1) le_rfl e

/-- The 3-skeleton of the 8-simplex has no PL embedding in `ℝ⁶`. -/
example : ¬ HW.PLEmbeds ((Cx.full 8).skel 3) 6 := fun h =>
  vanKampenClass_skel_ne_zero (n := 3) (by omega)
    ((vanKampenClass_eq_zero_iff_plEmbeds le_rfl
      fun τ (hτ : τ ∈ ((Cx.full 8).skel 3).faces) => hτ.2).2 h)

end TopComb.VanKampen

end
