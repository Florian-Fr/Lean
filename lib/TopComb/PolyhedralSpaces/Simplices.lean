module

public import Mathlib.Geometry.Euclidean.Basic
public import TopComb.PolyhedralSpaces.PolyhedralAtlas

/-!
# Euclidean simplices as polyhedra

* `exists_halfSpace_eq`: the half-space `{q | 0 ≤ f q}` of a nonconstant affine function on a
  Euclidean space in the form `dist q a ≤ dist q b`.
* `AffineBasis.exists_halfSpaces`: a simplex is a polyhedron, and its faces are the convex hulls of
  the sets of vertices.
* `CellAtlas.IsSimplicial`: an atlas of Euclidean simplices in which the intersection of two
  simplices is empty or a common face. It describes a polyhedral space of curvature `0`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Definition 3.2.4.
-/

@[expose] public section

open Set Filter Real TauCeti
open scoped RealInnerProductSpace

namespace TopComb.PolyhedralSpaces

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A closed half-space of a Euclidean space, given by an affine function `f` that is not constant,
is the set of the points that are not farther from `a` than from `b`, for two points `a` and `b`. -/
theorem exists_halfSpace_eq (f : E →ᵃ[ℝ] ℝ) (hf : f.linear ≠ 0) :
    ∃ a b : E, ∀ q, (dist q a ≤ dist q b ↔ 0 ≤ f q) ∧ (dist q a = dist q b ↔ f q = 0) := by
  let g : E := (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap f.linear)
  have hg (v : E) : ⟪g, v⟫ = f.linear v := by
    simp [g]
  have hg0 : g ≠ 0 := fun h => hf (LinearMap.ext fun v => by rw [← hg, h, inner_zero_left]; rfl)
  have hgg : ⟪g, g⟫ ≠ 0 := inner_self_ne_zero.2 hg0
  let o : E := -(f 0 / ⟪g, g⟫) • g
  have ho (q : E) : f q = ⟪g, q - o⟫ := by
    have h1 : f q = f.linear q + f 0 := by simpa using f.map_vadd 0 q
    rw [h1, inner_sub_right, inner_smul_right, hg q]
    field_simp
    ring
  have key (q : E) : dist q (o - g) ^ 2 - dist q (o + g) ^ 2 = 4 * f q := by
    have h1 := norm_add_sq_real (q - o) g
    have h2 := norm_sub_sq_real (q - o) g
    rw [dist_eq_norm, dist_eq_norm, show q - (o - g) = (q - o) + g by abel,
      show q - (o + g) = (q - o) - g by abel, h1, h2, ho, real_inner_comm g]
    ring
  refine ⟨o + g, o - g, fun q => ⟨?_, ?_⟩⟩
  · rw [← abs_of_nonneg (dist_nonneg (x := q) (y := o + g)),
      ← abs_of_nonneg (dist_nonneg (x := q) (y := o - g)), ← sq_le_sq, ← sub_nonneg, key]
    constructor <;> intro h <;> linarith
  · rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, eq_comm, ← sub_eq_zero, key]
    constructor <;> intro h <;> linarith

omit [FiniteDimensional ℝ E] in
/-- The points of a face of a simplex are the points of the simplex for which the barycentric
coordinates of the other vertices vanish. -/
theorem _root_.AffineBasis.mem_convexHull_image_iff {ι : Type*} [Finite ι] (b : AffineBasis ι ℝ E)
    {s : Set ι} {q : E} : q ∈ convexHull ℝ (b '' s) ↔
      (∀ i, 0 ≤ b.coord i q) ∧ ∀ i ∉ s, b.coord i q = 0 := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · intro hq
    constructor
    · have := convexHull_mono (image_subset_range b s) hq
      rwa [b.convexHull_eq_nonneg_coord] at this
    · intro i hi
      have h1 : b '' s ⊆ b.coord i ⁻¹' {0} := by
        rintro _ ⟨j, hj, rfl⟩
        exact b.coord_apply_ne fun h => hi (h ▸ hj)
      exact convexHull_min h1 ((convex_singleton (𝕜 := ℝ) (0 : ℝ)).affine_preimage _) hq
  · rintro ⟨h0, h1⟩
    have h2 := b.sum_coord_apply_eq_one q
    have h3 : ∑ i ∈ Finset.univ.filter (· ∈ s), b.coord i q = 1 := by
      rw [← h2]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => h1 i fun h => hi (by simpa)
    have h4 := (convex_convexHull ℝ (b '' s)).sum_mem (t := Finset.univ.filter (· ∈ s))
      (w := fun i => b.coord i q) (z := b) (fun i _ => h0 i) h3
      fun i hi => subset_convexHull ℝ _ (mem_image_of_mem b (Finset.mem_filter.1 hi).2)
    convert h4
    refine (b.linear_combination_coord_eq_self q).symm.trans ?_
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ s)))
      (f := fun i => b.coord i q • b i) fun i _ hi => by
        rw [h1 i fun h => hi (by simpa), zero_smul]]

/-- **Simplices are polyhedra**: the simplex with the vertices `b i` is given by finitely many
half-spaces, and its faces are the convex hulls of the sets of vertices. -/
theorem _root_.AffineBasis.exists_halfSpaces {ι : Type*} [Finite ι] (b : AffineBasis ι ℝ E) :
    ∃ H : Set (E × E), H.Finite ∧ convexHull ℝ (range b) = polyhedron H ∧
      ∀ F, IsFace H F ↔ ∃ s : Set ι, F = convexHull ℝ (b '' s) := by
  classical
  have := Fintype.ofFinite ι
  rcases subsingleton_or_nontrivial ι with hι | hι
  · have huniv : convexHull ℝ (range b) = univ := by
      rw [b.convexHull_eq_nonneg_coord]
      refine eq_univ_of_forall fun q i => ?_
      have := b.sum_coord_apply_eq_one q
      rw [Fintype.sum_subsingleton _ i] at this
      rw [this]
      exact zero_le_one
    have hpoly : polyhedron (∅ : Set (E × E)) = univ := by simp [polyhedron]
    refine ⟨∅, finite_empty, huniv.trans hpoly.symm, fun F => ⟨?_, ?_⟩⟩
    · rintro (rfl | ⟨J, hJ, rfl⟩)
      · exact ⟨∅, by simp⟩
      · obtain rfl := subset_empty_iff.1 hJ
        exact ⟨univ, by rw [image_univ, huniv]; simp [face, hpoly]⟩
    · rintro ⟨s, rfl⟩
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact .inl (by simp)
      · rw [hs.eq_univ, image_univ, huniv, ← hpoly]
        exact isFace_polyhedron _
  have hlin (i : ι) : (b.coord i).linear ≠ 0 := by
    obtain ⟨j, hj⟩ := exists_ne i
    intro h
    have h1 := (b.coord i).linear_apply_vsub (b i) (b j)
    rw [h, b.coord_apply_eq, b.coord_apply_ne hj.symm] at h1
    simp at h1
  choose x y hxy using fun i => exists_halfSpace_eq (b.coord i) (hlin i)
  have hmem {q : E} : q ∈ polyhedron (range fun i => (x i, y i)) ↔ ∀ i, 0 ≤ b.coord i q := by
    rw [mem_polyhedron, forall_mem_range]
    exact forall_congr' fun i => (hxy i q).1
  refine ⟨range fun i => (x i, y i), finite_range _, ?_, fun F => ⟨?_, ?_⟩⟩
  · ext q
    rw [hmem, b.convexHull_eq_nonneg_coord]
    rfl
  · rintro (rfl | ⟨J, hJ, rfl⟩)
    · exact ⟨∅, by simp⟩
    · refine ⟨{i | (x i, y i) ∉ J}, ?_⟩
      ext q
      rw [b.mem_convexHull_image_iff, face, mem_ofPred_eq, hmem]
      refine and_congr_right fun _ => ⟨fun h i hi => (hxy i q).2.1 (h _ (not_not.1 hi)), ?_⟩
      intro h p hp
      obtain ⟨i, rfl⟩ := hJ hp
      exact (hxy i q).2.2 (h i (not_not.2 hp))
  · rintro ⟨s, rfl⟩
    refine .inr ⟨(fun i => (x i, y i)) '' sᶜ, image_subset_range _ _, ?_⟩
    ext q
    rw [b.mem_convexHull_image_iff, face, mem_ofPred_eq, hmem, forall_mem_image]
    exact and_congr_right fun _ => forall₂_congr fun i _ => (hxy i q).2.symm

omit [FiniteDimensional ℝ E] in
/-- The square of the distance of two points of a simplex, by their barycentric coordinates and the
lengths of the edges. -/
theorem _root_.AffineBasis.dist_sq_eq {ι : Type*} [Fintype ι] (b : AffineBasis ι ℝ E) (p q : E) :
    dist p q ^ 2 = -(∑ i, ∑ j, (b.coord i p - b.coord i q) * (b.coord j p - b.coord j q) *
      dist (b i) (b j) ^ 2) / 2 := by
  have h := EuclideanGeometry.dist_affineCombination (s := Finset.univ) b
    (w₁ := fun i => b.coord i p) (w₂ := fun i => b.coord i q) (b.sum_coord_apply_eq_one p)
    (b.sum_coord_apply_eq_one q)
  simp only [b.affineCombination_coord_eq_self, Pi.sub_apply] at h
  rw [pow_two, h]
  simp only [pow_two]

namespace CellAtlas

variable {P T : Type*} {X : T → Type u} [∀ t, NormedAddCommGroup (X t)]
  [∀ t, InnerProductSpace ℝ (X t)] [∀ t, FiniteDimensional ℝ (X t)] {ι : T → Type*}
  [∀ t, Finite (ι t)] {b : ∀ t, AffineBasis (ι t) ℝ (X t)} {A : T → Type*}

/-- An atlas of Euclidean simplices with the vertices `b t i` such that the intersection of two
simplices is empty or a face of both. -/
def IsSimplicial (C : CellAtlas P (fun t => convexHull ℝ (range (b t))) A) : Prop :=
  ∀ {s t} (x : A s) (y : A t), ∃ S : Set (ι s), C.overlap x y = convexHull ℝ (b s '' S)

/-- **A space glued from Euclidean simplices along faces is a polyhedral space.** -/
theorem IsSimplicial.exists_isPolyhedral
    {C : CellAtlas P (fun t => convexHull ℝ (range (b t))) A} (hC : C.IsSimplicial) :
    ∃ H, C.IsPolyhedral 0 H := by
  choose H h1 h2 h3 using fun t => (b t).exists_halfSpaces
  exact ⟨H, h2, h1, fun t => (finite_range (b t)).isCompact_convexHull ℝ,
    fun t p _ q _ => by simpa using pi_pos, fun x y => (h3 _ _).2 (hC x y)⟩

end CellAtlas

end TopComb.PolyhedralSpaces
