module

public import TopComb.GromovHyperbolic.Overview

/-!
# Chapter 8, Section 4: Gromov hyperbolic spaces

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 8.4.1, pp. 284–288.

The Gromov product `(x, y)_p` is `gromovProduct p x y`. A space is `δ`-hyperbolic in the sense of
Definition 8.4.1 if `HasThinTriangles δ X`, and in the sense of Definition 8.4.6 with the constant
`δ` if `IsGromovHyperbolicWith δ X`. A shortest path between `a` and `b`, as a set, is `S` with
`IsSegment S a b`; strictly intrinsic metrics are `IsGeodesicSpace X`.

A tree with edge lengths is given by a graph `G` on a finite set `V`, lengths `w` of the edges, and
the distance `L` of the vertices: `IsTreeDist G w L`. Edges of length zero are allowed. The leaves
are the vertices with exactly one neighbour.
-/

@[expose] public section

open Filter Metric Set Topology TauCeti TauCeti.UpperHalfPlane TopComb.GromovHyperbolic
  TopComb.LengthSpaces TopComb.MetricConvergence TopComb.PointedConvergence
open scoped UpperHalfPlane

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] {δ : ℝ} {a b c p : X} {A B C : Set X}

/-- **Definition 8.4.1** (p. 285): a space with a strictly intrinsic metric is `δ`-hyperbolic,
`δ ≥ 0`, if each side of a triangle belongs to the `δ`-neighbourhood of the union of the two other
sides. -/
theorem definition_8_4_1 : HasThinTriangles δ X ↔ 0 ≤ δ ∧
    ∀ ⦃a b c : X⦄ ⦃A B C : Set X⦄, IsSegment A b c → IsSegment B a c → IsSegment C a b →
      ∀ p ∈ A, ∃ q ∈ B ∪ C, dist p q ≤ δ :=
  Iff.rfl

/-- **After Definition 8.4.1** (p. 285): a `δ`-hyperbolic space is `δ'`-hyperbolic for `δ' ≥ δ`. -/
theorem section_8_4_1_mono {δ' : ℝ} (h : HasThinTriangles δ X) (hδ : δ ≤ δ') :
    HasThinTriangles δ' X :=
  h.mono hδ

/-- **After Definition 8.4.1** (p. 285): two shortest paths between the same points are within
distance `δ` from each other. -/
theorem section_8_4_1_bigon (h : HasThinTriangles δ X) (hA : IsSegment A a b)
    (hB : IsSegment B a b) : ∀ p ∈ A, ∃ q ∈ B, dist p q ≤ δ :=
  fun _ hp ↦ h.exists_dist_le_of_same_endpoints hA hB hp

/-- **Lemma 8.4.2** (p. 285): a shortest path `[ab]` belongs to the `(δ + d(b, c))`-neighbourhood of
a shortest path `[ac]`. -/
theorem lemma_8_4_2 [IsGeodesicSpace X] (h : HasThinTriangles δ X) (hC : IsSegment C a b)
    (hB : IsSegment B a c) : ∀ p ∈ C, ∃ q ∈ B, dist p q ≤ δ + dist b c :=
  fun _ hp ↦ h.exists_dist_le_add_dist hC hB hp

/-- **Inequality (8.3)** (p. 286): for a point `p` of the side `[bc]` of a triangle `abc`, one of
the triangles `apb` and `apc` is `δ`-almost degenerate. -/
theorem equation_8_3 [IsGeodesicSpace X] (h : HasThinTriangles δ X) (a : X) (hA : IsSegment A b c)
    (hp : p ∈ A) : min (gromovProduct p a b) (gromovProduct p a c) - δ ≤ 0 :=
  sub_nonpos.2 (h.min_gromovProduct_le a hA hp)

/-- **Inequality (8.4)** (p. 286): `(b, c)_a ≤ d(a, [bc]) ≤ (b, c)_a + 2δ`. -/
theorem equation_8_4 [IsGeodesicSpace X] (h : HasThinTriangles δ X) (a : X)
    (hA : IsSegment A b c) :
    gromovProduct a b c ≤ infDist a A ∧ infDist a A ≤ gromovProduct a b c + 2 * δ :=
  ⟨hA.gromovProduct_le_infDist a, h.infDist_le a hA⟩

/-- **Lemma 8.4.3** (p. 286), with Exercise 8.4.4: let `[ab]` and `[ac]` be shortest paths, and `b'`
and `c'` points on them with `d(a, b') = d(a, c') ≤ (b, c)_a`. Then `d(b', c') ≤ 6δ`. Moreover,
there is a point `p` in `[bc]` such that `[bp]` lies in the `2δ`-neighbourhood of `[ba]` and `[cp]`
in the `2δ`-neighbourhood of `[ca]`. -/
theorem lemma_8_4_3 [IsGeodesicSpace X] (h : HasThinTriangles δ X) (hA : IsSegment A b c)
    (hB : IsSegment B a c) (hC : IsSegment C a b) :
    (∀ b' ∈ C, ∀ c' ∈ B, dist a b' = dist a c' → dist a b' ≤ gromovProduct a b c →
      dist b' c' ≤ 6 * δ) ∧
    ∃ p ∈ A, ∃ A₁ A₂ : Set X, IsSegment A₁ b p ∧ IsSegment A₂ p c ∧ A₁ ∪ A₂ = A ∧
      (∀ x ∈ A₁, ∃ y ∈ C, dist x y ≤ 2 * δ) ∧ ∀ x ∈ A₂, ∃ y ∈ B, dist x y ≤ 2 * δ :=
  ⟨fun _ hb _ hc h1 h2 ↦ h.dist_le_of_dist_eq hC hB hb hc h1 h2,
    h.exists_mem_forall_dist_le hA hB hC⟩

/-- **Exercise 8.4.5** (p. 287): if (8.3) holds for all triangles and all points of a side, then the
space is `3δ`-hyperbolic. -/
theorem exercise_8_4_5 (hδ : 0 ≤ δ) (h : ∀ ⦃a b c : X⦄ ⦃A : Set X⦄, IsSegment A b c → ∀ p ∈ A,
    min (gromovProduct p a b) (gromovProduct p a c) - δ ≤ 0) : HasThinTriangles (3 * δ) X :=
  hasThinTriangles_of_min_gromovProduct_le hδ fun _ _ _ _ hA p hp ↦ sub_nonpos.1 (h hA p hp)

/-- **Inequality (8.5)** (p. 287): in a `δ`-hyperbolic space
`(b, c)_p ≥ min((a, b)_p, (a, c)_p) - 3δ`. -/
theorem equation_8_5 [IsGeodesicSpace X] (h : HasThinTriangles δ X) (a b c p : X) :
    min (gromovProduct p a b) (gromovProduct p a c) - 3 * δ ≤ gromovProduct p b c := by
  rw [gromovProduct_comm p a b]
  exact h.isGromovHyperbolicWith.le_gromovProduct p b a c

/-- **Definition 8.4.6** (p. 287): a metric space is Gromov hyperbolic if there is `δ ≥ 0` such that
`(b, c)_p ≥ min((a, b)_p, (a, c)_p) - δ` for all `a`, `b`, `c`, `p`. -/
theorem definition_8_4_6 : IsGromovHyperbolic X ↔ ∃ δ ≥ 0, ∀ a b c p : X,
    min (gromovProduct p a b) (gromovProduct p a c) - δ ≤ gromovProduct p b c := by
  rw [isGromovHyperbolic_iff]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h a b c p ↦ ?_, fun h p b a c ↦ ?_⟩
  · rw [gromovProduct_comm p a b]
    exact h p b a c
  · rw [gromovProduct_comm p b a]
    exact h a b c p

/-- **Definitions 8.4.1 and 8.4.6** (p. 287): for strictly intrinsic metrics the two definitions of
Gromov hyperbolic spaces are equivalent. -/
theorem definition_8_4_6_iff [IsGeodesicSpace X] :
    IsGromovHyperbolic X ↔ ∃ δ, HasThinTriangles δ X :=
  isGromovHyperbolic_iff_exists_hasThinTriangles X

/-- **Exercise 8.4.7** (p. 287): the hyperbolic plane of curvature `k < 0` is `δ`-hyperbolic for
`δ = (3 / 2) log 2 / √(-k)` in the sense of Definition 8.4.1, and for `δ = log 2 / √(-k)` in the
sense of Definition 8.4.6. -/
theorem exercise_8_4_7 {k : ℝ} (hk : k < 0) :
    HasThinTriangles (3 / 2 * Real.log 2 / √(-k)) (ScaledSpace (√(-k))⁻¹ ℍ) ∧
      IsGromovHyperbolicWith (Real.log 2 / √(-k)) (ScaledSpace (√(-k))⁻¹ ℍ) :=
  ⟨hasThinTriangles_scaledSpace_upperHalfPlane hk,
    isGromovHyperbolicWith_scaledSpace_upperHalfPlane k⟩

/-- **Exercise 8.4.9** (p. 287): the Euclidean plane is not Gromov hyperbolic. More generally, a
normed space is Gromov hyperbolic if and only if its dimension is at most one. -/
theorem exercise_8_4_9 : ¬ IsGromovHyperbolic (EuclideanSpace ℝ (Fin 2)) ∧
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E],
      IsGromovHyperbolic E ↔ Module.rank ℝ E ≤ 1 :=
  ⟨not_isGromovHyperbolic_euclideanSpace_fin_two, fun E ↦ isGromovHyperbolic_normedSpace_iff E⟩

/-- **Lemma 8.4.10** (p. 287): a `0`-hyperbolic space with four points is isometric to the set of
leaves of a tree with six vertices. -/
theorem lemma_8_4_10 [Fintype X] (hX : Fintype.card X = 4) (h : IsGromovHyperbolicWith 0 X) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (w : Sym2 V → ℝ) (L : V → V → ℝ) (φ : X → V),
      IsTreeDist G w L ∧ Fintype.card V = 6 ∧ Function.Injective φ ∧
      range φ = {v | ∃! u, G.Adj v u} ∧ ∀ x y, L (φ x) (φ y) = dist x y := by
  obtain ⟨V, hV, G, w, L, φ, h1, h2, h3, h4, h5⟩ := h.exists_isTreeDist_zero Finset.univ
    (by rw [Finset.card_univ, hX]; norm_num)
  rw [Finset.card_univ, hX] at h2
  rw [Finset.coe_univ] at h3 h4
  rw [image_univ] at h4
  exact ⟨V, hV, G, w, L, φ, h1, h2, injOn_univ.1 h3, h4,
    fun x y ↦ h5 x (Finset.mem_univ x) y (Finset.mem_univ y)⟩

/-- **Lemma 8.4.11** (p. 288): a `δ`-hyperbolic space with four points can be mapped to the set of
leaves of a tree with six vertices such that the distances are changed by at most `2δ`. -/
theorem lemma_8_4_11 [Fintype X] (hX : Fintype.card X = 4) (h : IsGromovHyperbolicWith δ X) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (w : Sym2 V → ℝ) (L : V → V → ℝ) (φ : X → V),
      IsTreeDist G w L ∧ Fintype.card V = 6 ∧ Function.Injective φ ∧
      range φ = {v | ∃! u, G.Adj v u} ∧ ∀ x y, |dist x y - L (φ x) (φ y)| ≤ 2 * δ := by
  obtain ⟨V, hV, G, w, L, φ, h1, h2, h3, h4, h5⟩ := h.exists_isTreeDist Finset.univ
    (by rw [Finset.card_univ, hX]; norm_num) (k := 1) (by rw [Finset.card_univ, hX]; norm_num)
  rw [Finset.card_univ, hX] at h2
  rw [Finset.coe_univ] at h3 h4
  rw [image_univ] at h4
  refine ⟨V, hV, G, w, L, φ, h1, h2, injOn_univ.1 h3, h4, fun x y ↦ ?_⟩
  obtain ⟨h6, h7⟩ := h5 x (Finset.mem_univ x) y (Finset.mem_univ y)
  rw [Nat.cast_one, mul_one] at h7
  rw [abs_of_nonneg (sub_nonneg.2 h6)]
  linarith

/-- **Exercise 8.4.12** (p. 288): a `0`-hyperbolic length space is a topological tree: every two
points are the ends of exactly one subset homeomorphic to a segment. -/
theorem exercise_8_4_12 [IsLengthSpace X] (h : IsGromovHyperbolicWith 0 X) (x y : X) (hxy : x ≠ y) :
    ∃! A : Set X, ∃ γ : unitInterval → X, IsEmbedding γ ∧ γ 0 = x ∧ γ 1 = y ∧ range γ = A :=
  (isRealTree_of_isLengthSpace h).isTopologicalTree hxy

/-- **After Exercise 8.4.12** (p. 288): if `(X, d)` is `δ`-hyperbolic, then `(X, c d)`, `c > 0`, is
`(c δ)`-hyperbolic. -/
theorem section_8_4_1_scaled (h : IsGromovHyperbolicWith δ X) {c : ℝ} (hc : 0 < c) :
    IsGromovHyperbolicWith (c * δ) (ScaledSpace c X) := by
  simpa only [abs_of_pos hc] using h.scaledSpace c

/-- **Definition 8.4.13** (p. 288): the space `Y` is a subcone at infinity for `X` if for every
finite subset `S` of `Y` there are `N i → ∞` and points `q i y` of `X`, `y ∈ S`, such that
`N i d(y, z) / d(q i y, q i z) → 1` for all `y ≠ z` in `S`. -/
theorem definition_8_4_13 {Y : Type*} [MetricSpace Y] : IsSubconeAtInfinity Y X ↔
    ∀ S : Finset Y, ∃ N : ℕ → ℝ, Tendsto N atTop atTop ∧ ∃ q : ℕ → Y → X, ∀ y ∈ S, ∀ z ∈ S, y ≠ z →
      Tendsto (fun i ↦ N i * (dist y z / dist (q i y) (q i z))) atTop (𝓝 1) := by
  refine forall_congr' fun S ↦ exists_congr fun N ↦ and_congr_right fun _ ↦ exists_congr fun q ↦ ?_
  refine ⟨fun h y hy z hz hyz ↦ ?_, fun h y hy z hz ↦ ?_⟩
  · have hd : dist y z ≠ 0 := dist_ne_zero.2 hyz
    have h1 := (tendsto_const_nhds (x := dist y z)).div (h y hy z hz) hd
    rw [div_self hd] at h1
    refine h1.congr fun i ↦ ?_
    rw [Pi.div_apply, div_div_eq_mul_div, mul_div_assoc', mul_comm]
  · rcases eq_or_ne y z with rfl | hyz
    · simp
    · have hd : dist y z ≠ 0 := dist_ne_zero.2 hyz
      have h1 := (tendsto_const_nhds (x := dist y z)).div (h y hy z hz hyz) one_ne_zero
      rw [div_one] at h1
      refine h1.congr fun i ↦ ?_
      rw [Pi.div_apply, div_eq_mul_inv, mul_inv, inv_div, ← mul_assoc, mul_comm (dist y z),
        mul_assoc, mul_div_cancel₀ _ hd, inv_mul_eq_div]

/-- **Lemma 8.4.14, first part** (p. 288): a finite subcone at infinity for a Gromov hyperbolic
space is isometric to a set of vertices, namely the set of leaves, of a finite tree. -/
theorem lemma_8_4_14_finite [IsGromovHyperbolic X] {K : Type*} [MetricSpace K] [Fintype K]
    (hK : 2 ≤ Fintype.card K) (h : IsSubconeAtInfinity K X) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (w : Sym2 V → ℝ) (L : V → V → ℝ) (φ : K → V),
      IsTreeDist G w L ∧ range φ = {v | ∃! u, G.Adj v u} ∧ ∀ x y, L (φ x) (φ y) = dist x y := by
  obtain ⟨V, hV, G, w, L, φ, h1, -, -, h4, h5⟩ :=
    h.isGromovHyperbolicWith_zero.exists_isTreeDist_zero Finset.univ (by rwa [Finset.card_univ])
  rw [Finset.coe_univ, image_univ] at h4
  exact ⟨V, hV, G, w, L, φ, h1, h4, fun x y ↦ h5 x (Finset.mem_univ x) y (Finset.mem_univ y)⟩

/-- **Lemma 8.4.14, second part** (p. 288): a connected subcone at infinity for a Gromov hyperbolic
space is a topological tree, and its metric is strictly intrinsic. -/
theorem lemma_8_4_14 [IsGromovHyperbolic X] {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]
    (h : IsSubconeAtInfinity Y X) : IsTopologicalTree Y ∧ IsGeodesicSpace Y :=
  ⟨h.isRealTree.isTopologicalTree, h.isRealTree.isGeodesicSpace⟩

/-- **Lemma 8.4.14, second part** (p. 288): without an assumption on `Y` the statement does not
hold. The space with two points is a subcone at infinity for the real line. -/
theorem lemma_8_4_14_disconnected : IsGromovHyperbolic ℝ ∧
    IsSubconeAtInfinity ({0, 1} : Set ℝ) ℝ ∧ ¬ IsTopologicalTree ({0, 1} : Set ℝ) := by
  refine ⟨isGromovHyperbolicWith_zero_real.isGromovHyperbolic, ?_, fun h ↦ ?_⟩
  · have h : IsSubconeAtInfinity ℝ ℝ := fun S ↦ by
      refine ⟨fun i ↦ i, tendsto_natCast_atTop_atTop, fun i y ↦ i * y, fun y _ z _ ↦ ?_⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with i hi
      have hi' : (0 : ℝ) < i := Nat.cast_pos.2 hi
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hi',
        mul_div_cancel_left₀ _ hi'.ne']
    exact h.of_isometry isometry_subtype_coe
  · obtain ⟨A, ⟨γ, hγ, h0, h1, -⟩, -⟩ := h (x := ⟨0, by simp⟩) (y := ⟨1, by simp⟩)
      (by simp [Subtype.ext_iff])
    have h2 := hγ.continuous.isConst_of_preconnectedSpace 0 1
    rw [h0, h1] at h2
    simp [Subtype.ext_iff] at h2

/-- **Lemma 8.4.14 and Definition 8.2.7** (p. 288): the asymptotic cone of a Gromov hyperbolic
length space is a topological tree. -/
theorem lemma_8_4_14_asymptoticCone [IsLengthSpace X] [IsGromovHyperbolic X] {Y : Type*}
    [MetricSpace Y] [CompleteSpace Y] {o : Y} (h : IsAsymptoticCone p o) : IsTopologicalTree Y :=
  (isRealTree_of_isAsymptoticCone h).isTopologicalTree

/-- **Lemma 8.4.15** (p. 288): for `δ` and `n` there is `C ≥ 0` such that every subset with `n`
elements of a `δ`-hyperbolic space can be mapped to the set of leaves of a finite tree such that the
distances are changed by at most `C`. -/
theorem lemma_8_4_15 (δ : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Type*) [MetricSpace X], IsGromovHyperbolicWith δ X →
      ∀ S : Finset X, S.card = n →
        ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (w : Sym2 V → ℝ) (L : V → V → ℝ)
          (φ : X → V), IsTreeDist G w L ∧ φ '' S = {v | ∃! u, G.Adj v u} ∧
            ∀ x ∈ S, ∀ y ∈ S, |dist x y - L (φ x) (φ y)| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_forall_isTreeDist δ n hn
  refine ⟨C, hC, fun X _ hX S hS ↦ ?_⟩
  obtain ⟨V, hV, G, w, L, φ, h1, -, -, h4, h5⟩ := h X hX S hS
  exact ⟨V, hV, G, w, L, φ, h1, h4, h5⟩

end MetricGeometry
