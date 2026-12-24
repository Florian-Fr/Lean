module

public import PaperLib.AlgebraicTopology.SimplicialComplex.PolytopeFaceGeometry
public import PaperLib.Geometry.Convex.Zonotope
public import TopComb.Hom.CWStructure
public import TopComb.Hom.Coproduct
public import TopComb.Hom.Neighborhood
public import TopComb.Polytope.Skeleton
import Mathlib.Tactic.Linarith

/-!
# The polytope `Δ + (-Δ)` and the complete bipartite subgraphs of a complete graph

Let `ι` be a finite type and let `Δ` be the standard simplex in `ι → ℝ`, with the vertices `e_i`.
The polytope `simplexDifference ι` is the Minkowski sum `Δ + (-Δ)`.

* `simplexDifferenceFace A B`: the sum of the face of `Δ` with the vertices `e_a`, `a ∈ A`, and of
  the face of `-Δ` with the vertices `-e_b`, `b ∈ B`. A linear functional with the coefficients `u`
  is maximal on `Δ + (-Δ)` exactly on the points of `simplexDifferenceFace A B`, where `A` is the
  set of the maxima and `B` the set of the minima of `u` (`setOf_isMax_eq`).
* `bipCompleteIso ι`: the poset of the pairs `(A, B)` of disjoint nonempty subsets of `ι`, that is,
  the poset of the cells of `Bip(K_ι)`, is isomorphic to the poset of the nonempty proper faces of
  `Δ + (-Δ)`. The exchange of `A` and `B` corresponds to `F ↦ -F` (`bipCompleteIso_flip`).
* `card_isMin_bipCells`, `card_isMax_bipCells`: the poset has `m (m - 1)` minimal and `2 ^ m - 2`
  maximal elements for `m = |ι|`; for `m = 4` it is not isomorphic to its dual
  (`isEmpty_bipCells_orderIso_dual`).
* `homEdgeHomeomorph ι`: the space `Hom(K₂, K_ι)` is homeomorphic to the relative boundary of
  `Δ + (-Δ)` by `(x, y) ↦ x - y`. The homeomorphism maps the closed cell of `(A, B)` onto the face
  of `(A, B)` (`image_homEdgeHomeomorph_closedCell`), and the exchange of the two vertices of `K₂`
  corresponds to the central symmetry `z ↦ -z` (`homEdgeHomeomorph_flip`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Proposition 19.8, p. 329, and
  Example 9.19(4), p. 139.
-/

@[expose] public section

open Finset PaperLib
open scoped Pointwise

namespace TopComb.Polytope

section Faces

variable {ι : Type*} [Fintype ι]

variable (ι) in
/-- The standard simplex `Δ` in `ι → ℝ`: the points with nonnegative coordinates of sum `1`. -/
def unitSimplex : Set (ι → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The standard basis vectors `e_i` lie in the standard simplex. -/
theorem single_mem_unitSimplex [DecidableEq ι] (i : ι) : Pi.single i (1 : ℝ) ∈ unitSimplex ι :=
  ⟨fun j => by by_cases h : j = i <;> simp [h], by simp⟩

/-- The standard simplex is convex. -/
theorem convex_unitSimplex : Convex ℝ (unitSimplex ι) := by
  rintro x ⟨hx₀, hx₁⟩ y ⟨hy₀, hy₁⟩ a b ha hb hab
  refine ⟨fun v => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx₀ v)) (mul_nonneg hb (hy₀ v))
  · simp [sum_add_distrib, ← mul_sum, hx₁, hy₁, hab]

/-- The face of the standard simplex with the vertices `e_a` for `a ∈ A`. -/
def simplexFace (A : Finset ι) : Set (ι → ℝ) := {x ∈ unitSimplex ι | ∀ i, x i ≠ 0 → i ∈ A}

/-- The face with all vertices is the simplex. -/
@[simp] theorem simplexFace_univ : simplexFace (univ : Finset ι) = unitSimplex ι :=
  Set.ext fun _ => and_iff_left fun _ _ => mem_univ _

/-- The vertices `e_a`, `a ∈ A`, lie in the face with these vertices. -/
theorem single_mem_simplexFace [DecidableEq ι] {A : Finset ι} {a : ι} (ha : a ∈ A) :
    Pi.single a (1 : ℝ) ∈ simplexFace A :=
  ⟨single_mem_unitSimplex a, fun i hi => by
    by_contra h
    exact hi (Pi.single_eq_of_ne (fun h' : i = a => h (h' ▸ ha)) _)⟩

/-- The face of the standard simplex is the convex hull of its vertices. -/
theorem simplexFace_eq_convexHull [DecidableEq ι] (A : Finset ι) :
    simplexFace A = convexHull ℝ ((fun a => Pi.single a (1 : ℝ)) '' (A : Set ι)) := by
  refine Set.Subset.antisymm (fun x hx => ?_) (convexHull_min ?_ ?_)
  · have h₁ : ∑ i ∈ A, x i = 1 := (sum_subset (subset_univ A) fun i _ hi => by
      by_contra h
      exact hi (hx.2 i h)).trans hx.1.2
    have h₂ : A.centerMass x (fun a => Pi.single a (1 : ℝ)) = x := by
      rw [centerMass_eq_of_sum_1 _ _ h₁]
      funext i
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        sum_ite_eq]
      split_ifs with hi
      · rfl
      · by_contra h
        exact hi (hx.2 i (Ne.symm h))
    rw [← h₂]
    exact centerMass_mem_convexHull _ (fun i _ => hx.1.1 i) (h₁ ▸ one_pos) fun i hi =>
      Set.mem_image_of_mem _ hi
  · rintro - ⟨a, ha, rfl⟩
    exact single_mem_simplexFace ha
  · intro x hx y hy s t hs ht hst
    refine ⟨convex_unitSimplex hx.1 hy.1 hs ht hst, fun i hi => ?_⟩
    by_contra h
    have hx' : x i = 0 := by by_contra h'; exact h (hx.2 i h')
    have hy' : y i = 0 := by by_contra h'; exact h (hy.2 i h')
    exact hi (by simp [hx', hy'])

variable (ι) in
/-- The polytope `Δ + (-Δ)` for the standard simplex `Δ` in `ι → ℝ`. -/
def simplexDifference : Set (ι → ℝ) := unitSimplex ι + -unitSimplex ι

/-- The points of `Δ + (-Δ)` are the differences `x - y` of points of `Δ`. -/
theorem mem_simplexDifference {z : ι → ℝ} :
    z ∈ simplexDifference ι ↔ ∃ x ∈ unitSimplex ι, ∃ y ∈ unitSimplex ι, x - y = z := by
  rw [simplexDifference, ← sub_eq_add_neg, Set.mem_sub]

/-- The sum `Δ + (-Δ)` is a polytope. -/
theorem isPolytope_simplexDifference : Convex.IsPolytope (simplexDifference ι) := by
  classical
  have h : unitSimplex ι = convexHull ℝ ((univ.image fun a => Pi.single a (1 : ℝ) :
      Finset (ι → ℝ)) : Set (ι → ℝ)) := by
    rw [← simplexFace_univ, simplexFace_eq_convexHull, coe_image]
  have h' : -unitSimplex ι = convexHull ℝ ((univ.image fun a => -Pi.single a (1 : ℝ) :
      Finset (ι → ℝ)) : Set (ι → ℝ)) := by
    rw [h, ← convexHull_neg, coe_image, coe_image, ← Set.image_neg_eq_neg, Set.image_image]
  rw [simplexDifference, h', h]
  exact (Convex.isPolytope_convexHull_finset _).add (Convex.isPolytope_convexHull_finset _)

/-- The polytope `Δ + (-Δ)` is centrally symmetric. -/
theorem neg_simplexDifference : -simplexDifference ι = simplexDifference ι := by
  rw [simplexDifference, neg_add, neg_neg, add_comm]

/-- The sum of the face of `Δ` with the vertices `e_a`, `a ∈ A`, and of the face of `-Δ` with the
vertices `-e_b`, `b ∈ B`. -/
def simplexDifferenceFace (A B : Finset ι) : Set (ι → ℝ) := simplexFace A + -simplexFace B

/-- The points of `simplexDifferenceFace A B` are the differences of points of the two faces of
`Δ`. -/
theorem mem_simplexDifferenceFace {A B : Finset ι} {z : ι → ℝ} :
    z ∈ simplexDifferenceFace A B ↔ ∃ x ∈ simplexFace A, ∃ y ∈ simplexFace B, x - y = z := by
  rw [simplexDifferenceFace, ← sub_eq_add_neg, Set.mem_sub]

/-- The face of `(A, B)` is `conv {e_a | a ∈ A} + conv {-e_b | b ∈ B}`. -/
theorem simplexDifferenceFace_eq_convexHull [DecidableEq ι] (A B : Finset ι) :
    simplexDifferenceFace A B = convexHull ℝ ((fun a => Pi.single a (1 : ℝ)) '' (A : Set ι)) +
      convexHull ℝ ((fun b => -Pi.single b (1 : ℝ)) '' (B : Set ι)) := by
  rw [simplexDifferenceFace, simplexFace_eq_convexHull, simplexFace_eq_convexHull,
    ← convexHull_neg, ← Set.image_neg_eq_neg, Set.image_image]

/-- The sets `simplexDifferenceFace A B` lie in `Δ + (-Δ)`. -/
theorem simplexDifferenceFace_subset (A B : Finset ι) :
    simplexDifferenceFace A B ⊆ simplexDifference ι :=
  Set.add_subset_add (fun _ h => h.1) (Set.neg_subset_neg.2 fun _ h => h.1)

/-- For nonempty `A` and `B` the set `simplexDifferenceFace A B` is nonempty. -/
theorem simplexDifferenceFace_nonempty {A B : Finset ι} (hA : A.Nonempty) (hB : B.Nonempty) :
    (simplexDifferenceFace A B).Nonempty := by
  classical
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  exact ⟨_, mem_simplexDifferenceFace.2
    ⟨_, single_mem_simplexFace ha, _, single_mem_simplexFace hb, rfl⟩⟩

/-- The central symmetry exchanges the faces of `(A, B)` and `(B, A)`. -/
theorem neg_simplexDifferenceFace (A B : Finset ι) :
    -simplexDifferenceFace A B = simplexDifferenceFace B A := by
  rw [simplexDifferenceFace, simplexDifferenceFace, neg_add, neg_neg, add_comm]

/-- The set `simplexDifferenceFace A B` is monotone in `A` and `B`. -/
theorem simplexDifferenceFace_mono {A A' B B' : Finset ι} (hA : A ⊆ A') (hB : B ⊆ B') :
    simplexDifferenceFace A B ⊆ simplexDifferenceFace A' B' :=
  Set.add_subset_add (fun _ h => ⟨h.1, fun i hi => hA (h.2 i hi)⟩)
    (Set.neg_subset_neg.2 fun _ h => ⟨h.1, fun i hi => hB (h.2 i hi)⟩)

/-! ### The points on which a linear functional is maximal -/

/-- The value of a linear functional at a point of the simplex is at most its value at a vertex
where it is maximal, and equality holds exactly on the face of the vertices where it is maximal. -/
theorem sum_mul_le_of_isMax {u x : ι → ℝ} {M : ℝ} (hM : ∀ i, u i ≤ M) (hx : x ∈ unitSimplex ι) :
    ∑ i, u i * x i ≤ M ∧ (∑ i, u i * x i = M ↔ ∀ i, x i ≠ 0 → u i = M) := by
  have h₁ : ∑ i, u i * x i ≤ ∑ i, M * x i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hM i) (hx.1 i)
  have h₂ : ∑ i, M * x i = M := by rw [← mul_sum, hx.2, mul_one]
  refine ⟨h₂ ▸ h₁, ?_⟩
  have h₃ : ∑ i, u i * x i = M ↔ ∑ i, u i * x i = ∑ i, M * x i := by rw [h₂]
  rw [h₃, sum_eq_sum_iff_of_le fun i _ => mul_le_mul_of_nonneg_right (hM i) (hx.1 i)]
  refine forall_congr' fun i => ?_
  rw [mul_eq_mul_right_iff]
  simp only [mem_univ, true_implies]
  tauto

/-- **The points of `Δ + (-Δ)` on which a linear functional is maximal**: if `A` is the set of the
maxima and `B` the set of the minima of the coefficients `u`, they form the face of `(A, B)`. -/
theorem setOf_isMax_eq [Nonempty ι] (u : ι → ℝ) {A B : Finset ι}
    (hA : ∀ i, i ∈ A ↔ ∀ j, u j ≤ u i) (hB : ∀ i, i ∈ B ↔ ∀ j, u i ≤ u j) :
    {z ∈ simplexDifference ι | ∀ y ∈ simplexDifference ι, ∑ i, u i * y i ≤ ∑ i, u i * z i} =
      simplexDifferenceFace A B := by
  classical
  obtain ⟨a, ha⟩ := Finite.exists_max u
  obtain ⟨b, hb⟩ := Finite.exists_min u
  have hA' (i) : i ∈ A ↔ u i = u a :=
    (hA i).trans ⟨fun h => le_antisymm (ha i) (h a), fun h j => h ▸ ha j⟩
  have hB' (i) : i ∈ B ↔ u i = u b :=
    (hB i).trans ⟨fun h => le_antisymm (h b) (hb i), fun h j => h ▸ hb j⟩
  have hsub (x y : ι → ℝ) : ∑ i, u i * (x - y) i = ∑ i, u i * x i + ∑ i, -u i * y i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
  have hx (x) (hx : x ∈ unitSimplex ι) := sum_mul_le_of_isMax ha hx
  have hy (y) (hy : y ∈ unitSimplex ι) :=
    sum_mul_le_of_isMax (u := fun i => -u i) (M := -u b) (fun i => neg_le_neg (hb i)) hy
  have hmem (x) (h : x ∈ unitSimplex ι) : x ∈ simplexFace A ↔ ∑ i, u i * x i = u a := by
    rw [(hx x h).2]
    exact ⟨fun h' i hi => (hA' i).1 (h'.2 i hi), fun h' => ⟨h, fun i hi => (hA' i).2 (h' i hi)⟩⟩
  have hmem' (y) (h : y ∈ unitSimplex ι) : y ∈ simplexFace B ↔ ∑ i, -u i * y i = -u b := by
    rw [(hy y h).2]
    exact ⟨fun h' i hi => neg_inj.2 ((hB' i).1 (h'.2 i hi)),
      fun h' => ⟨h, fun i hi => (hB' i).2 (neg_inj.1 (h' i hi))⟩⟩
  ext z
  rw [mem_simplexDifferenceFace]
  constructor
  · rintro ⟨hz, hmax⟩
    obtain ⟨x, hx₁, y, hy₁, rfl⟩ := mem_simplexDifference.1 hz
    have h₁ := hmax _ (mem_simplexDifference.2
      ⟨_, single_mem_unitSimplex a, _, single_mem_unitSimplex b, rfl⟩)
    rw [hsub, hsub, (hmem _ (single_mem_unitSimplex a)).1
      (single_mem_simplexFace ((hA' a).2 rfl)), (hmem' _ (single_mem_unitSimplex b)).1
      (single_mem_simplexFace ((hB' b).2 rfl))] at h₁
    have h₂ := (hx x hx₁).1
    have h₃ := (hy y hy₁).1
    exact ⟨x, (hmem x hx₁).2 (by linarith), y, (hmem' y hy₁).2 (by linarith), rfl⟩
  · rintro ⟨x, hx₁, y, hy₁, rfl⟩
    refine ⟨mem_simplexDifference.2 ⟨x, hx₁.1, y, hy₁.1, rfl⟩, fun z hz => ?_⟩
    obtain ⟨x', hx', y', hy', rfl⟩ := mem_simplexDifference.1 hz
    rw [hsub, hsub, (hmem x hx₁.1).1 hx₁, (hmem' y hy₁.1).1 hy₁]
    exact add_le_add (hx x' hx').1 (hy y' hy').1

/-! ### The faces of disjoint pairs -/

/-- For disjoint nonempty sets `A` and `B` the set `simplexDifferenceFace A B` is a nonempty proper
face of `Δ + (-Δ)`. -/
theorem simplexDifferenceFace_mem_properFaces {A B : Finset ι} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : Disjoint A B) :
    simplexDifferenceFace A B ∈ polytopeProperFaces (simplexDifference ι) := by
  classical
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hba : b ∉ A := fun h => disjoint_left.1 hAB h hb
  have : Nonempty ι := ⟨a⟩
  let u : ι → ℝ := fun i => if i ∈ A then 1 else if i ∈ B then -1 else 0
  have hu₁ (i) (hi : i ∈ A) : u i = 1 := ite_eq_left hi
  have hu₂ (i) (hi : i ∈ B) : u i = -1 :=
    (ite_eq_right fun h => disjoint_left.1 hAB h hi).trans (ite_eq_left hi)
  have hu₃ (i) (h : i ∉ A) (h' : i ∉ B) : u i = 0 := (ite_eq_right h).trans (ite_eq_right h')
  have hle (i) : u i ≤ 1 ∧ -1 ≤ u i := by
    by_cases h : i ∈ A
    · rw [hu₁ i h]; norm_num
    · by_cases h' : i ∈ B
      · rw [hu₂ i h']; norm_num
      · rw [hu₃ i h h']; norm_num
  have h := setOf_isMax_eq u (A := A) (B := B)
    (fun i => ⟨fun h j => hu₁ i h ▸ (hle j).1, fun h => by
      by_contra hi
      have h₁ := h a
      rw [hu₁ a ha] at h₁
      by_cases h' : i ∈ B
      · rw [hu₂ i h'] at h₁; linarith
      · rw [hu₃ i hi h'] at h₁; linarith⟩)
    (fun i => ⟨fun h j => hu₂ i h ▸ (hle j).2, fun h => by
      by_contra hi
      have h₁ := h b
      rw [hu₂ b hb] at h₁
      by_cases h' : i ∈ A
      · rw [hu₁ i h'] at h₁; linarith
      · rw [hu₃ i h' hi] at h₁; linarith⟩)
  refine ⟨fun _ => ⟨∑ i, u i • ContinuousLinearMap.proj i, ?_⟩,
    simplexDifferenceFace_nonempty ⟨a, ha⟩ ⟨b, hb⟩, fun h' => ?_⟩
  · rw [← h]
    ext z
    simp
  · have h₁ : Pi.single b (1 : ℝ) - Pi.single a 1 ∈ simplexDifferenceFace A B := h' ▸
      mem_simplexDifference.2 ⟨_, single_mem_unitSimplex b, _, single_mem_unitSimplex a, rfl⟩
    obtain ⟨x, hx, y, hy, h₂⟩ := mem_simplexDifferenceFace.1 h₁
    have hxb : x b = 0 := by by_contra h₃; exact hba (hx.2 b h₃)
    have h₃ := congrFun h₂ b
    rw [Pi.sub_apply, Pi.sub_apply, hxb, Pi.single_eq_same,
      Pi.single_eq_of_ne (fun h₄ : b = a => hba (h₄ ▸ ha))] at h₃
    have := hy.1.1 b
    linarith

/-- Every nonempty proper face of `Δ + (-Δ)` is the face of a pair of disjoint nonempty sets. -/
theorem exists_eq_simplexDifferenceFace {F : Set (ι → ℝ)}
    (hF : F ∈ polytopeProperFaces (simplexDifference ι)) :
    ∃ A B : Finset ι, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ simplexDifferenceFace A B = F := by
  classical
  obtain ⟨hF₁, hF₂, hF₃⟩ := hF
  obtain ⟨l, hl⟩ := hF₁ hF₂
  obtain ⟨z, hz⟩ := hF₂
  have hι : Nonempty ι := by
    obtain ⟨x, hx, -⟩ := mem_simplexDifference.1 (hl.subset hz).1
    by_contra h
    rw [not_nonempty_iff] at h
    exact zero_ne_one ((sum_of_isEmpty _).symm.trans hx.2)
  let u : ι → ℝ := fun i => l (Pi.single i 1)
  have hu (x : ι → ℝ) : l x = ∑ i, u i * x i := by
    conv_lhs => rw [← univ_sum_single x, map_sum]
    refine sum_congr rfl fun i _ => ?_
    have : Pi.single i (x i) = x i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  let A : Finset ι := {i | ∀ j, u j ≤ u i}
  let B : Finset ι := {i | ∀ j, u i ≤ u j}
  have hA (i) : i ∈ A ↔ ∀ j, u j ≤ u i := mem_filter_univ i
  have hB (i) : i ∈ B ↔ ∀ j, u i ≤ u j := mem_filter_univ i
  have h := setOf_isMax_eq u hA hB
  have hF' : F = simplexDifferenceFace A B := by
    rw [hl, ← h]
    simp only [hu]
  obtain ⟨a, ha⟩ := Finite.exists_max u
  obtain ⟨b, hb⟩ := Finite.exists_min u
  refine ⟨A, B, ⟨a, (hA a).2 ha⟩, ⟨b, (hB b).2 hb⟩, disjoint_left.2 fun i hi hi' => hF₃ ?_,
    hF'.symm⟩
  have hAu : A = univ := eq_univ_iff_forall.2 fun j => (hA j).2 fun k =>
    ((hA i).1 hi k).trans ((hB i).1 hi' j)
  have hBu : B = univ := eq_univ_iff_forall.2 fun j => (hB j).2 fun k =>
    ((hA i).1 hi j).trans ((hB i).1 hi' k)
  rw [hF', hAu, hBu]
  refine (simplexDifferenceFace_subset _ _).antisymm ?_
  exact Set.add_subset_add (fun x hx => ⟨hx, fun _ _ => mem_univ _⟩)
    (Set.neg_subset_neg.2 fun x hx => ⟨hx, fun _ _ => mem_univ _⟩)

/-- For disjoint nonempty sets `A` and `B`, inclusion of the faces is inclusion of the pairs. -/
theorem simplexDifferenceFace_subset_iff {A B A' B' : Finset ι} (hA : A.Nonempty)
    (hB : B.Nonempty) (hAB : Disjoint A B) :
    simplexDifferenceFace A B ⊆ simplexDifferenceFace A' B' ↔ A ⊆ A' ∧ B ⊆ B' := by
  classical
  refine ⟨fun h => ?_, fun h => simplexDifferenceFace_mono h.1 h.2⟩
  have key {a b : ι} (ha : a ∈ A) (hb : b ∈ B) : a ∈ A' ∧ b ∈ B' := by
    have hne : a ≠ b := fun h' => disjoint_left.1 hAB ha (h' ▸ hb)
    obtain ⟨x, hx, y, hy, hxy⟩ := mem_simplexDifferenceFace.1 (h (mem_simplexDifferenceFace.2
      ⟨_, single_mem_simplexFace ha, _, single_mem_simplexFace hb, rfl⟩))
    have h₁ := congrFun hxy a
    have h₂ := congrFun hxy b
    simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
      Pi.single_eq_of_ne hne.symm] at h₁ h₂
    have := hx.1.1 b
    have := hy.1.1 a
    exact ⟨hx.2 a fun h₃ => by linarith, hy.2 b fun h₃ => by linarith⟩
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  exact ⟨fun a' ha' => (key ha' hb).1, fun b' hb' => (key ha hb').2⟩

/-! ### The isomorphism of posets -/

omit [Fintype ι] in
/-- Two sets are completely joined in the complete graph if and only if they are disjoint. -/
theorem disjoint_of_mem_bipCells (p : bipCells ((· ≠ ·) : ι → ι → Prop)) :
    Disjoint p.1.1.1 p.1.2.1 :=
  disjoint_left.2 fun a ha hb => p.2 a ha a hb rfl

variable (ι) in
/-- **The poset of the cells of `Bip(K_ι)` is isomorphic to the poset of the nonempty proper faces
of `Δ + (-Δ)`**: the pair `(A, B)` corresponds to the face
`conv {e_a | a ∈ A} + conv {-e_b | b ∈ B}`. -/
noncomputable def bipCompleteIso :
    bipCells ((· ≠ ·) : ι → ι → Prop) ≃o polytopeProperFaces (simplexDifference ι) :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun p => ⟨simplexDifferenceFace p.1.1.1 p.1.2.1, simplexDifferenceFace_mem_properFaces
        p.1.1.2 p.1.2.2 (disjoint_of_mem_bipCells p)⟩)
      fun p _ => simplexDifferenceFace_subset_iff p.1.1.2 p.1.2.2 (disjoint_of_mem_bipCells p))
    fun F => by
      obtain ⟨A, B, hA, hB, hAB, h⟩ := exists_eq_simplexDifferenceFace F.2
      exact ⟨⟨(⟨A, hA⟩, ⟨B, hB⟩), fun a ha b hb => fun h' => disjoint_left.1 hAB ha (h' ▸ hb)⟩,
        Subtype.ext h⟩

/-- The face of the pair `(A, B)` is `simplexDifferenceFace A B`. -/
@[simp] theorem coe_bipCompleteIso (p : bipCells ((· ≠ ·) : ι → ι → Prop)) :
    (bipCompleteIso ι p).1 = simplexDifferenceFace p.1.1.1 p.1.2.1 := rfl

/-- **The exchange of the two sets corresponds to the central symmetry** `F ↦ -F`. -/
theorem bipCompleteIso_flip (p : bipCells ((· ≠ ·) : ι → ι → Prop)) :
    (bipCompleteIso ι (bipFlip _ p)).1 = -(bipCompleteIso ι p).1 :=
  (neg_simplexDifferenceFace _ _).symm

/-! ### Vertices and facets -/

omit [Fintype ι] in
/-- The minimal cells of `Bip(K_ι)` are the pairs of two sets with one element. -/
theorem isMin_bipCells_iff (p : bipCells ((· ≠ ·) : ι → ι → Prop)) :
    IsMin p ↔ ∃ i j, i ≠ j ∧ p.1.1.1 = {i} ∧ p.1.2.1 = {j} := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := p.1.1.2
    obtain ⟨j, hj⟩ := p.1.2.2
    have hij : i ≠ j := p.2 i hi j hj
    have h₁ := h (b := ⟨(⟨{i}, singleton_nonempty i⟩, ⟨{j}, singleton_nonempty j⟩), fun a ha b hb =>
      by rw [mem_singleton.1 ha, mem_singleton.1 hb]; exact hij⟩)
      ⟨singleton_subset_iff.2 hi, singleton_subset_iff.2 hj⟩
    exact ⟨i, j, hij, (Subset.antisymm h₁.1 (singleton_subset_iff.2 hi) :),
      (Subset.antisymm h₁.2 (singleton_subset_iff.2 hj) :)⟩
  · rintro ⟨i, j, -, hi, hj⟩ q hq
    have h₁ : q.1.1.1 ⊆ {i} := hi ▸ hq.1
    have h₂ : q.1.2.1 ⊆ {j} := hj ▸ hq.2
    exact ⟨show p.1.1.1 ⊆ q.1.1.1 from
        (hi.trans (q.1.1.2.subset_singleton_iff.1 h₁).symm).subset,
      show p.1.2.1 ⊆ q.1.2.1 from (hj.trans (q.1.2.2.subset_singleton_iff.1 h₂).symm).subset⟩

/-- The maximal cells of `Bip(K_ι)` are the pairs of complementary sets. -/
theorem isMax_bipCells_iff [DecidableEq ι] (p : bipCells ((· ≠ ·) : ι → ι → Prop)) :
    IsMax p ↔ p.1.2.1 = p.1.1.1ᶜ := by
  have hd := disjoint_of_mem_bipCells p
  constructor
  · intro h
    have h₀ : p.1.2.1 ⊆ p.1.1.1ᶜ := fun i hi => mem_compl.2 fun h' => disjoint_left.1 hd h' hi
    have h₁ := h (b := ⟨(p.1.1, ⟨p.1.1.1ᶜ, p.1.2.2.mono h₀⟩), fun a ha b hb h' =>
      mem_compl.1 hb (h' ▸ ha)⟩) ⟨le_rfl, h₀⟩
    exact h₀.antisymm h₁.2
  · intro h q hq
    have hq' := disjoint_of_mem_bipCells q
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_contra h'
      exact disjoint_left.1 hq' hi (hq.2 (show i ∈ p.1.2.1 from h ▸ mem_compl.2 h'))
    · rw [h, mem_compl]
      exact fun h' => disjoint_left.1 hq' (hq.1 h') hi

/-- The polytope `Δ + (-Δ)` for `m = |ι|` has `m (m - 1)` vertices: this is the number of the
minimal cells of `Bip(K_ι)`. -/
theorem card_isMin_bipCells :
    Nat.card {p : bipCells ((· ≠ ·) : ι → ι → Prop) // IsMin p} =
      Fintype.card ι * (Fintype.card ι - 1) := by
  classical
  have h : Nat.card {q : ι × ι // q ∈ (univ : Finset ι).offDiag} =
      Fintype.card ι * (Fintype.card ι - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, offDiag_card, card_univ, Nat.mul_sub_one]
  rw [← h]
  let f (q : {q : ι × ι // q ∈ (univ : Finset ι).offDiag}) :
      {p : bipCells ((· ≠ ·) : ι → ι → Prop) // IsMin p} :=
    ⟨⟨(⟨{q.1.1}, singleton_nonempty _⟩, ⟨{q.1.2}, singleton_nonempty _⟩), fun a ha b hb => by
      rw [mem_singleton.1 ha, mem_singleton.1 hb]
      exact (mem_offDiag.1 q.2).2.2⟩,
      (isMin_bipCells_iff _).2 ⟨_, _, (mem_offDiag.1 q.2).2.2, rfl, rfl⟩⟩
  refine (Nat.card_eq_of_bijective f ⟨?_, ?_⟩).symm
  · intro q q' h
    have h₁ := congrArg (fun p => p.1.1.1.1) h
    have h₂ := congrArg (fun p => p.1.1.2.1) h
    exact Subtype.ext (Prod.ext (singleton_injective h₁) (singleton_injective h₂))
  · rintro ⟨p, hp⟩
    obtain ⟨i, j, hij, hi, hj⟩ := (isMin_bipCells_iff _).1 hp
    exact ⟨⟨(i, j), mem_offDiag.2 ⟨mem_univ _, mem_univ _, hij⟩⟩,
      Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext hi.symm) (Subtype.ext hj.symm)))⟩

/-- The polytope `Δ + (-Δ)` for `m = |ι| ≥ 1` has `2 ^ m - 2` facets: this is the number of the
maximal cells of `Bip(K_ι)`. -/
theorem card_isMax_bipCells [Nonempty ι] :
    Nat.card {p : bipCells ((· ≠ ·) : ι → ι → Prop) // IsMax p} = 2 ^ Fintype.card ι - 2 := by
  classical
  have h : Nat.card {A : Finset ι // A ∈ ((univ : Finset (Finset ι)).erase ∅).erase univ} =
      2 ^ Fintype.card ι - 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_erase_of_mem
      (mem_erase.2 ⟨univ_nonempty.ne_empty, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_finset]
    rfl
  rw [← h]
  let f (A : {A : Finset ι // A ∈ ((univ : Finset (Finset ι)).erase ∅).erase univ}) :
      {p : bipCells ((· ≠ ·) : ι → ι → Prop) // IsMax p} :=
    ⟨⟨(⟨A.1, nonempty_iff_ne_empty.2 (ne_of_mem_erase (mem_of_mem_erase A.2))⟩,
      ⟨A.1ᶜ, nonempty_iff_ne_empty.2 fun h' => ne_of_mem_erase A.2 ((compl_eq_empty_iff _).1 h')⟩),
      fun a ha b hb h' => mem_compl.1 hb (h' ▸ ha)⟩, (isMax_bipCells_iff _).2 rfl⟩
  refine (Nat.card_eq_of_bijective f ⟨?_, ?_⟩).symm
  · intro A A' h
    exact Subtype.ext (congrArg (fun p => p.1.1.1.1) h)
  · rintro ⟨p, hp⟩
    have h₁ := (isMax_bipCells_iff _).1 hp
    refine ⟨⟨p.1.1.1, mem_erase.2 ⟨fun h' => ?_, mem_erase.2 ⟨p.1.1.2.ne_empty, mem_univ _⟩⟩⟩,
      Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext h₁.symm)))⟩
    rw [h', compl_univ] at h₁
    exact p.1.2.2.ne_empty h₁

/-- For `|ι| = 4` the poset of the cells of `Bip(K_ι)`, which has `12` minimal and `14` maximal
elements, is not isomorphic to its dual. -/
theorem isEmpty_bipCells_orderIso_dual (h : Fintype.card ι = 4) :
    IsEmpty (bipCells ((· ≠ ·) : ι → ι → Prop) ≃o (bipCells ((· ≠ ·) : ι → ι → Prop))ᵒᵈ) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine ⟨fun e => ?_⟩
  have h₁ : Nat.card {p : bipCells ((· ≠ ·) : ι → ι → Prop) // IsMin p} =
      Nat.card {p : bipCells ((· ≠ ·) : ι → ι → Prop) // IsMax p} :=
    Nat.card_congr <| (e.toEquiv.trans OrderDual.ofDual).subtypeEquiv fun p =>
      (e.isMin_apply (x := p)).symm.trans isMax_ofDual_iff.symm
  rw [card_isMin_bipCells, card_isMax_bipCells, h] at h₁
  omega

end Faces

/-! ### The homeomorphism of spaces -/

section Space

open HomComplex

variable {ι : Type} [Fintype ι]

/-- The two vectors of a point of `Hom(K₂, K_ι)` have disjoint supports. -/
theorem mul_eq_zero_of_homEdge
    (x : HomSp (⊤ : SimpleGraph (Fin 2)).Adj (⊤ : SimpleGraph ι).Adj) (i : ι) :
    x.pt 0 i = 0 ∨ x.pt 1 i = 0 := by
  by_contra! h
  exact x.rel (a := 0) (b := 1) (by simp) h.1 h.2 rfl

/-- The map `(x, y) ↦ x - y` sends the closed cell of `(A, B)` onto the face of `(A, B)`. -/
theorem image_sub_closedCell (η : HomCell (⊤ : SimpleGraph (Fin 2)).Adj (⊤ : SimpleGraph ι).Adj) :
    (fun x : HomSp (⊤ : SimpleGraph (Fin 2)).Adj (⊤ : SimpleGraph ι).Adj => x.pt 0 - x.pt 1) ''
      HomSp.closedCell η.1 = simplexDifferenceFace (η.1 0).1 (η.1 1).1 := by
  ext z
  rw [mem_simplexDifferenceFace]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨⟨x.pt_nonneg 0, x.sum_pt 0⟩, hx 0⟩, _, ⟨⟨x.pt_nonneg 1, x.sum_pt 1⟩, hx 1⟩, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    have h (a : Fin 2) (u : ι) : ![x, y] a u ≠ 0 → u ∈ (η.1 a).1 := by
      fin_cases a
      exacts [hx.2 u, hy.2 u]
    exact ⟨HomSp.mk ![x, y] ⟨Fin.forall_fin_two.2 ⟨hx.1.1, hy.1.1⟩,
      Fin.forall_fin_two.2 ⟨hx.1.2, hy.1.2⟩, fun a b hab u w hu hw =>
        η.2 a b hab u (h a u hu) w (h b w hw)⟩, fun a u => h a u, rfl⟩

variable (ι) in
/-- The relative boundary of `Δ + (-Δ)` is the union of the nonempty proper faces. -/
theorem intrinsicFrontier_simplexDifference :
    intrinsicFrontier ℝ (simplexDifference ι) =
      ⋃₀ polytopeProperFaces (simplexDifference ι) := by
  have h : Convex.IsPolytope (simplexDifference ι) := isPolytope_simplexDifference
  exact intrinsicFrontier_eq_sUnion h

/-- The point `x - y` for a point `(x, y)` of `Hom(K₂, K_ι)` lies on the relative boundary of
`Δ + (-Δ)`. -/
theorem sub_mem_intrinsicFrontier
    (x : HomSp (⊤ : SimpleGraph (Fin 2)).Adj (⊤ : SimpleGraph ι).Adj) :
    x.pt 0 - x.pt 1 ∈ intrinsicFrontier ℝ (simplexDifference ι) := by
  rw [intrinsicFrontier_simplexDifference]
  have h : Disjoint (x.cell.1 0).1 (x.cell.1 1).1 := HomCell.disjoint_of_rel x.cell (by simp)
  refine ⟨_, simplexDifferenceFace_mem_properFaces (x.cell.1 0).2 (x.cell.1 1).2 h, ?_⟩
  rw [← image_sub_closedCell x.cell]
  exact Set.mem_image_of_mem _ x.mem_closedCell_cell

/-- The map `(x, y) ↦ x - y` from `Hom(K₂, K_ι)` to the relative boundary of `Δ + (-Δ)` is
bijective. -/
theorem bijective_homEdge : Function.Bijective
    fun x : HomSp (⊤ : SimpleGraph (Fin 2)).Adj (⊤ : SimpleGraph ι).Adj =>
      (⟨x.pt 0 - x.pt 1, sub_mem_intrinsicFrontier x⟩ :
        intrinsicFrontier ℝ (simplexDifference ι)) := by
  constructor
  · intro x y h
    have h₁ (i : ι) : x.pt 0 i = y.pt 0 i ∧ x.pt 1 i = y.pt 1 i := by
      have h₂ := congrFun (congrArg Subtype.val h) i
      simp only [Pi.sub_apply] at h₂
      have := x.pt_nonneg 0 i
      have := x.pt_nonneg 1 i
      have := y.pt_nonneg 0 i
      have := y.pt_nonneg 1 i
      rcases mul_eq_zero_of_homEdge x i with h₃ | h₃ <;>
        rcases mul_eq_zero_of_homEdge y i with h₄ | h₄ <;> constructor <;> linarith
    exact HomSp.ext (funext <| Fin.forall_fin_two.2
      ⟨funext fun i => (h₁ i).1, funext fun i => (h₁ i).2⟩)
  · rintro ⟨z, hz⟩
    rw [intrinsicFrontier_simplexDifference] at hz
    obtain ⟨F, hF, hzF⟩ := hz
    obtain ⟨A, B, hA, hB, hAB, rfl⟩ := exists_eq_simplexDifferenceFace hF
    let η : HomCell (⊤ : SimpleGraph (Fin 2)).Adj (⊤ : SimpleGraph ι).Adj :=
      (HomCell.edgeIso _).symm ⟨(⟨A, hA⟩, ⟨B, hB⟩), fun a ha b hb =>
        (fun h => disjoint_left.1 hAB ha (h ▸ hb) : a ≠ b)⟩
    obtain ⟨x, -, hx⟩ := (image_sub_closedCell η).superset hzF
    exact ⟨x, Subtype.ext hx⟩

variable (ι) in
/-- **The space `Hom(K₂, K_ι)` is homeomorphic to the relative boundary of `Δ + (-Δ)`** by the map
`(x, y) ↦ x - y`. -/
noncomputable def homEdgeHomeomorph :
    HomSp (⊤ : SimpleGraph (Fin 2)).Adj (⊤ : SimpleGraph ι).Adj ≃ₜ
      intrinsicFrontier ℝ (simplexDifference ι) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_homEdge)
    (((HomSp.continuous_pt_apply 0).sub (HomSp.continuous_pt_apply 1)).subtype_mk _)

/-- The homeomorphism is the map `(x, y) ↦ x - y`. -/
@[simp] theorem coe_homEdgeHomeomorph
    (x : HomSp (⊤ : SimpleGraph (Fin 2)).Adj (⊤ : SimpleGraph ι).Adj) :
    (homEdgeHomeomorph ι x : ι → ℝ) = x.pt 0 - x.pt 1 := rfl

/-- The homeomorphism maps the closed cell of `(A, B)` onto the face of `(A, B)`. -/
theorem image_homEdgeHomeomorph_closedCell
    (η : HomCell (⊤ : SimpleGraph (Fin 2)).Adj (⊤ : SimpleGraph ι).Adj) :
    (fun x => (homEdgeHomeomorph ι x : ι → ℝ)) '' HomSp.closedCell η.1 =
      (bipCompleteIso ι (HomCell.edgeIso _ η)).1 := image_sub_closedCell η

/-- The exchange of the two vertices of `K₂` corresponds to the central symmetry `z ↦ -z`. -/
theorem homEdgeHomeomorph_flip
    (x : HomSp (⊤ : SimpleGraph (Fin 2)).Adj (⊤ : SimpleGraph ι).Adj) :
    (homEdgeHomeomorph ι (HomSp.comap HomCell.edgeFlip x) : ι → ℝ) = -homEdgeHomeomorph ι x :=
  (neg_sub _ _).symm

end Space

end TopComb.Polytope
