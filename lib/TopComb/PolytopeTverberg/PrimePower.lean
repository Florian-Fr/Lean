module

public import TopComb.PolytopeTverberg.SimplexMap
public import TopComb.Tverberg.Number
import TopComb.Polytope.Simplex
import PaperLib.Geometry.Convex.Tverberg

/-!
# The topological Tverberg theorem for polytopes

Let `P` be a polytope and let `f : P → ℝ^d` be continuous.

* `exists_disjoint_faces_of_isPrimePow`: if `r` is a prime power and `dim P ≥ (r - 1) (d + 1)`, then
  there are `r` pairwise disjoint faces of `P` whose images under `f` have a common point (Theorem
  1.2 of P. Soberón, S. Zerbib, *Improved Tverberg theorems for certain families of polytopes*,
  arXiv:2404.11533, for continuous maps). In the form with points,
  `exists_points_of_isPrimePow`, there are points `x₁, …, x_r` in pairwise disjoint faces with
  `f x₁ = ⋯ = f x_r`. The result was observed by S. Hasui, D. Kishimoto, M. Takeda and M. Tsutaya.
* `exists_disjoint_faces_of_le_isPrimePow`: for every `r ≥ 1` and a prime power `q ≥ r` it suffices
  that `dim P ≥ (q - 1) d + r - 1`.
* `exists_disjoint_faces_real`: for `d = 1` and every `r` it suffices that `dim P ≥ 2 (r - 1)`.

All three follow from the general statement `TverbergAt.exists_disjoint_faces`: if every continuous
map `Δ_N → ℝ^d` has an `r`-fold Tverberg point, then every continuous map `P → ℝ^d` on a nonempty
polytope of dimension at least `N` maps some `r` pairwise disjoint faces to sets with a common
point. For the proof, compose `f` with the map `g : Δ_N → P` of `exists_simplexMap` and take the
minimal faces of the images of the points of the simplex. As `f ∘ g` is only continuous, also for
an affine map `f`, the topological Tverberg theorem is needed, and with it the condition that `r` is
a prime power. The case of affine maps and other numbers `r` is not treated here.

For `d = 1` the Tverberg property of the simplex holds for every `r` (`tverbergAt_one`): apply
Tverberg's theorem to the values of the map at the vertices. The images of the faces are connected,
so they contain the convex hulls of the values at their vertices.
-/

@[expose] public section

open Set

namespace TopComb.PolytopeTverberg

/-! ### Maps to the line -/

/-- **The topological Tverberg theorem on the line** holds for every number `r` of faces: every
continuous map `Δ_N → ℝ` with `N ≥ 2 (r - 1)` maps some `r` pairwise disjoint faces to sets with a
common point. -/
theorem tverbergAt_one {r N : ℕ} (hN : 2 * (r - 1) ≤ N) : TverbergAt r 1 N := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact tverbergAt_zero 1 N
  intro f hf
  obtain ⟨Q, hd, hne, -, t, ht⟩ := Convex.tverberg_partition (E := ℝ) (I := Fin (N + 1)) hr
    (by rw [Module.finrank_self, Fintype.card_fin]; omega) fun i => f (Pi.single i 1) 0
  refine ⟨fun k => (Q k).toFinset, fun k => ?_, fun i j hij => ?_, fun _ => t, fun k => ?_⟩
  · simpa using hne k
  · simpa [Set.disjoint_toFinset] using hd hij
  · have hconv : Convex ℝ (face (Q k).toFinset) := by
      have h : face (Q k).toFinset = {y | y ∈ Simplex N ∧ ∀ j ∉ (Q k).toFinset, y j = 0} := by
        ext x
        simp only [face, mem_ofPred_eq, supp, Finset.subset_iff, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact and_congr_right fun _ => forall_congr' fun j => not_imp_comm
      rw [h]
      exact (Polytope.isFace_simplex_supp_subset _).convex (Polytope.convex_simplex N)
    have hcont : ContinuousOn (fun x => f x 0) (face (Q k).toFinset) :=
      ((continuous_apply 0).comp_continuousOn hf).mono fun x hx => hx.1
    have himg : Convex ℝ ((fun x => f x 0) '' face (Q k).toFinset) :=
      Real.convex_iff_isPreconnected.2 (hconv.isPreconnected.image _ hcont)
    obtain ⟨x, hx, hxt⟩ := convexHull_min (by
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨Pi.single i 1, ⟨Polytope.single_mem_simplex i, fun j hj => ?_⟩, rfl⟩
      have hji : j = i := by
        by_contra hji
        simp [supp, hji] at hj
      simpa [hji] using hi) himg (mem_iInter.1 ht k)
    exact ⟨x, hx, funext fun j => by rw [Subsingleton.elim j 0]; exact hxt⟩

/-! ### Polytopes -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **From simplices to polytopes.** If every continuous map `Δ_N → ℝ^d` maps some `r` pairwise
disjoint faces to sets with a common point, then so does every continuous map `P → ℝ^d` on a
nonempty polytope `P` of dimension at least `N`. -/
theorem _root_.TopComb.TverbergAt.exists_disjoint_faces {r d N : ℕ} (h : TverbergAt r d N)
    (hP : Convex.IsPolytope P) (hne : P.Nonempty) (hN : N ≤ Convex.affineDim P)
    {f : E → Fin d → ℝ} (hf : ContinuousOn f P) :
    ∃ F : Fin r → Set E, (∀ i, Convex.IsFace P (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ f '' F i := by
  obtain ⟨g, hg, hmap, hd⟩ := exists_simplexMap hP hne hN
  obtain ⟨σ, -, hσ, y, hy⟩ := h (f ∘ g) (hf.comp hg hmap)
  choose x hx hxy using hy
  have hxS : ∀ i, x i ∈ Simplex N := fun i => (hx i).1
  have hsupp : ∀ i, supp (x i) ⊆ σ i := fun i => (hx i).2
  exact ⟨fun i => Convex.minimalFace P (g (x i)), fun i => Convex.isFace_minimalFace hP
    (hmap (hxS i)), fun i j hij => hd _ (hxS i) _ (hxS j)
      ((hσ i j hij).mono (hsupp i) (hsupp j)), y, fun i =>
      ⟨_, Convex.mem_minimalFace P _, hxy i⟩⟩

/-- **The topological Tverberg theorem for polytopes** (Theorem 1.2 of arXiv:2404.11533, for
continuous maps). Let `r` be a prime power and let `P` be a polytope of dimension at least
`(r - 1) (d + 1)`. Every continuous map `f : P → ℝ^d` maps some `r` pairwise disjoint faces of `P`
to sets with a common point. -/
theorem exists_disjoint_faces_of_isPrimePow {r d : ℕ} (hr : IsPrimePow r)
    (hP : Convex.IsPolytope P) (hm : (r - 1) * (d + 1) ≤ Convex.affineDim P)
    {f : E → Fin d → ℝ} (hf : ContinuousOn f P) :
    ∃ F : Fin r → Set E, (∀ i, Convex.IsFace P (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ f '' F i := by
  refine (tverbergAt_of_isPrimePow hr le_rfl).exists_disjoint_faces hP ?_ hm hf
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  have h1 := hr.two_le
  have h2 : 1 * (d + 1) ≤ (r - 1) * (d + 1) := Nat.mul_le_mul_right _ (by omega)
  rw [Convex.affineDim_empty] at hm
  omega

/-- Theorem 1.2 of arXiv:2404.11533 for continuous maps, in the form with points: there are points
`x₁, …, x_r` in pairwise disjoint faces of `P` with `f x₁ = ⋯ = f x_r`. -/
theorem exists_points_of_isPrimePow {r d : ℕ} (hr : IsPrimePow r)
    (hP : Convex.IsPolytope P) (hm : (r - 1) * (d + 1) ≤ Convex.affineDim P)
    {f : E → Fin d → ℝ} (hf : ContinuousOn f P) :
    ∃ (x : Fin r → E) (F : Fin r → Set E), (∀ i, Convex.IsFace P (F i) ∧ x i ∈ F i) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∀ i j, f (x i) = f (x j) := by
  obtain ⟨F, hF, hd, y, hy⟩ := exists_disjoint_faces_of_isPrimePow hr hP hm hf
  choose x hx hxy using hy
  exact ⟨x, F, fun i => ⟨hF i, hx i⟩, hd, fun i j => (hxy i).trans (hxy j).symm⟩

/-- **Every number of faces, with a bound from a prime power.** Let `1 ≤ r ≤ q` with a prime power
`q`, and let `P` be a nonempty polytope of dimension at least `(q - 1) d + r - 1`. Every continuous
map `f : P → ℝ^d` maps some `r` pairwise disjoint faces of `P` to sets with a common point. -/
theorem exists_disjoint_faces_of_le_isPrimePow {r q d : ℕ} (hr : 1 ≤ r) (hq : IsPrimePow q)
    (hrq : r ≤ q) (hP : Convex.IsPolytope P) (hne : P.Nonempty)
    (hm : (q - 1) * d + r - 1 ≤ Convex.affineDim P)
    {f : E → Fin d → ℝ} (hf : ContinuousOn f P) :
    ∃ F : Fin r → Set E, (∀ i, Convex.IsFace P (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ f '' F i :=
  (tverbergAt_of_le_isPrimePow hr hq hrq).exists_disjoint_faces hP hne hm hf

/-- **Real-valued maps on polytopes, for every number of faces** (the case `d = 1` of Theorem 1.2 of
arXiv:2404.11533, for continuous maps). Let `P` be a nonempty polytope of dimension at least
`2 (r - 1)`. Every continuous map `f : P → ℝ` maps some `r` pairwise disjoint faces of `P` to sets
with a common point. -/
theorem exists_disjoint_faces_real {r : ℕ} (hP : Convex.IsPolytope P) (hne : P.Nonempty)
    (hm : 2 * (r - 1) ≤ Convex.affineDim P) {f : E → ℝ} (hf : ContinuousOn f P) :
    ∃ F : Fin r → Set E, (∀ i, Convex.IsFace P (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ f '' F i := by
  obtain ⟨F, hF, hd, y, hy⟩ := (tverbergAt_one le_rfl).exists_disjoint_faces hP hne hm
    (f := fun x _ => f x) (continuousOn_pi.2 fun _ => hf)
  refine ⟨F, hF, hd, y 0, fun i => ?_⟩
  obtain ⟨x, hx, hxy⟩ := hy i
  exact ⟨x, hx, congrFun hxy 0⟩

end TopComb.PolytopeTverberg
