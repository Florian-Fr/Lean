module

public import TopComb.OddMaps.SimplexHulls
public import TopComb.OddMaps.BlockSimplex

@[expose] public section

/-!
# Zeros in convex hulls under odd maps: diagonal rotations, fixed points, and a sharp example

Three further results of M. C. Crabb, *On Borsuk–Ulam theorems and convex sets*, Mathematika 69
(2023), 366–370, arXiv:2108.10705.

* `TopComb.OddMaps.exists_diagonal_rotation_zero_mem_convexHull` (Lemma 3.4): for `N = 2^{r+1}`, an
  odd map `f : S(ℝ^{N n}) → ℝ^{N k + N - 1}` and arbitrary points `w₀, …, w_{N k}` of the sphere
  there are a rotation `g ∈ SO(N)`, acting diagonally on `ℝ^{N n} = (ℝᴺ)ⁿ`, and signs such that `0`
  lies in the convex hull of the points `f(±g wᵢ)`. For `N = 1` no topology is needed
  (`TopComb.OddMaps.exists_signs_of_finrank_lt`);
* `TopComb.OddMaps.exists_points_zero_mem_convexHull` (Corollary 3.6): for `m ≤ n` there are `m + n`
  points of the unit sphere of `ℝⁿ` such that for every odd map to `ℝ^{m+n-1}` the origin lies in
  the convex hull of the images of `±wᵢ`, for a choice of signs, and any such set has diameter at
  most `π - arccos(1/⌊n/m⌋)`;
* `TopComb.OddMaps.exists_odd_map_avoiding_zero_of_diam_le` (Proposition 3.3): for even `n` there is
  an odd map from the unit sphere of `ℝⁿ` to `ℝ^{2n}` such that `0` is not in the convex hull of the
  image of a set of diameter at most `π - arccos(1/n)`. So for `n = 2^r` the dimension `m + n - 1`
  with `m ≤ n` in Theorem 1.2 of the source is optimal.

For the last statement let `zᵢ` be unit vectors of `ℝⁿ` with inner products at least `-1/n` and
`∑ wᵢ zᵢ = 0` for positive weights `wᵢ`. A comparison of the Hilbert–Schmidt norm of `∑ wᵢ zᵢ zᵢᵀ`
with its trace shows that every inner product is `1` or `-1/n`, and that `∑ wᵢ zᵢ zᵢᵀ` is a multiple
of the identity (`TopComb.OddMaps.inner_eq_of_neg_inv_le_inner`). In the source this step uses
affinely independent subsets.
-/

noncomputable section

open Topology Module Set Metric
open scoped RealInnerProductSpace
open TopComb.Examples TopComb.Rips

namespace TopComb.OddMaps

/-! ### Fixed points -/

/-- **Lemma 3.4 of arXiv:2108.10705 for `r = 0`.** Let `f` be an odd function on `S` with values in
a space of dimension less than the number of the points `wᵢ`. Then `0` lies in the convex hull of
the points `f(±wᵢ)` for a choice of signs. -/
theorem exists_signs_of_finrank_lt {ι S F : Type*} [Fintype ι] [InvolutiveNeg S] [AddCommGroup F]
    [Module ℝ F] [FiniteDimensional ℝ F] (h : finrank ℝ F < Fintype.card ι) {f : S → F}
    (hf : ∀ v, f (-v) = -f v) (w : ι → S) :
    ∃ y : ι → S, (∀ i, y i = w i ∨ y i = -w i) ∧ (0 : F) ∈ convexHull ℝ (f '' range y) := by
  have h1 : ¬ LinearIndependent ℝ fun i => f (w i) := fun hli =>
    absurd hli.fintype_card_le_finrank (not_le.2 h)
  obtain ⟨μ, h0, i, hi⟩ := Fintype.not_linearIndependent_iff.1 h1
  exact exists_signs_zero_mem_convexHull hf w (fun hμ => hi (congrFun hμ i)) h0

/-- **Corollary 3.6 of arXiv:2108.10705**, for `n = d + 1`. For `1 ≤ m ≤ n` there are `m + n` points
`wᵢ` of the unit sphere of `ℝⁿ` such that for every odd map `f` from the sphere to `ℝ^{m+n-1}` the
origin lies in the convex hull of `f(X)` for a set `X = {±wᵢ}` with one point from each pair; every
such set has diameter at most `π - arccos(1/⌊n/m⌋)`. The points do not depend on `f`. -/
theorem exists_points_zero_mem_convexHull {m d : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d + 1) :
    ∃ w : Fin (d + 1 + m) → GeoSphere d,
      (∀ y : Fin (d + 1 + m) → GeoSphere d, (∀ i, y i = w i ∨ y i = -w i) →
        Metric.diam (range y) ≤ Real.pi - Real.arccos (1 / ((d + 1) / m : ℕ))) ∧
      ∀ f : GeoSphere d → EuclideanSpace ℝ (Fin (m + (d + 1) - 1)), (∀ x, f (-x) = -f x) →
        ∃ y : Fin (d + 1 + m) → GeoSphere d, (∀ i, y i = w i ∨ y i = -w i) ∧
          (0 : EuclideanSpace ℝ (Fin (m + (d + 1) - 1))) ∈ convexHull ℝ (f '' range y) := by
  obtain ⟨x, hx1, hx⟩ := exists_blockSimplex_code (k := m) (b := (d + 1) / m) (D := d + 1) hm
    (Nat.div_pos hmd hm) (Nat.mul_div_le _ _)
  refine ⟨fun i => GeoSphere.ofSphere ⟨x i, mem_sphere_zero_iff_norm.2 (hx1 i)⟩, fun y hy => ?_,
    fun f hf => exists_signs_of_finrank_lt (by simp; omega) hf _⟩
  have hπ : 0 ≤ Real.pi - Real.arccos (1 / ((d + 1) / m : ℕ)) := sub_nonneg.2 (Real.arccos_le_pi _)
  refine Metric.diam_le_of_forall_dist_le hπ ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  by_cases hij : i = j
  · rw [hij, dist_self]
    exact hπ
  have h1 := abs_le.1 (hx i j hij)
  have h2 : θ ⟨x i, mem_sphere_zero_iff_norm.2 (hx1 i)⟩ ⟨x j, mem_sphere_zero_iff_norm.2 (hx1 j)⟩ ≤
      Real.pi - Real.arccos (1 / ((d + 1) / m : ℕ)) := by
    rw [angle_formula, ← Real.arccos_neg]
    exact Real.arccos_le_arccos h1.1
  have h3 : Real.arccos (1 / ((d + 1) / m : ℕ)) ≤
      θ ⟨x i, mem_sphere_zero_iff_norm.2 (hx1 i)⟩ ⟨x j, mem_sphere_zero_iff_norm.2 (hx1 j)⟩ := by
    rw [angle_formula]
    exact Real.arccos_le_arccos h1.2
  rw [GeoSphere.dist_eq_theta]
  rcases hy i with h | h <;> rcases hy j with h' | h' <;> rw [h, h']
  · exact h2
  · exact (Rips.neg_right _ _).trans_le (sub_le_sub_left h3 _)
  · exact (Rips.neg_left _ _).trans_le (sub_le_sub_left h3 _)
  · exact (Rips.neg_both _ _).trans_le h2

/-! ### Diagonal rotations -/

/-- The diagonal action of an orthogonal matrix `g` on `ℝ^{n × N} = (ℝᴺ)ⁿ`. -/
def diagonalMap {n N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ) (w : EuclideanSpace ℝ (Fin n × Fin N)) :
    EuclideanSpace ℝ (Fin n × Fin N) :=
  WithLp.toLp 2 fun i => g.mulVec (fun a => w (i.1, a)) i.2

theorem norm_diagonalMap {n N : ℕ} (g : AntipodalO N) (w : EuclideanSpace ℝ (Fin n × Fin N)) :
    ‖diagonalMap g.mat w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ x : Fin N → ℝ, ∑ a, (g.mat.mulVec x a) ^ 2 = ∑ a, x a ^ 2 := fun x => by
    have h1 : dotProduct (g.mat.mulVec x) (g.mat.mulVec x) = dotProduct x x := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, g.transpose_mul_mat, Matrix.vecMul_one]
    simpa only [dotProduct, sq] using h1
  exact h fun a => w (i, a)

/-- The diagonal action on the unit sphere. -/
def diagonalSphereMap {n N : ℕ} (g : AntipodalO N)
    (w : sphere (0 : EuclideanSpace ℝ (Fin n × Fin N)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin n × Fin N)) 1 :=
  ⟨diagonalMap g.mat w.1, mem_sphere_zero_iff_norm.2
    ((norm_diagonalMap g w.1).trans (mem_sphere_zero_iff_norm.1 w.2))⟩

/-- **Lemma 3.4 of arXiv:2108.10705.** Let `N = 2^{r+1}`, and let `f` be an odd continuous map from
the unit sphere of `ℝ^{N n} = (ℝᴺ)ⁿ` to a space of dimension at most `N k + N - 1`. For any points
`w₀, …, w_{N k}` of the sphere there are `g ∈ SO(N)`, which acts diagonally, and signs such that
`0` lies in the convex hull of the points `f(±g wᵢ)`. See `exists_signs_of_finrank_lt` for `N = 1`.
-/
theorem exists_diagonal_rotation_zero_mem_convexHull {r N n k : ℕ} (hN : 2 * 2 ^ r = N)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F ≤ N * k + N - 1)
    (w : Fin (N * k + 1) → sphere (0 : EuclideanSpace ℝ (Fin n × Fin N)) 1)
    {f : sphere (0 : EuclideanSpace ℝ (Fin n × Fin N)) 1 → F} (hf : Continuous f)
    (hodd : ∀ x, f (-x) = -f x) :
    ∃ (g : AntipodalO N) (y : Fin (N * k + 1) → sphere (0 : EuclideanSpace ℝ (Fin n × Fin N)) 1),
      g.mat.det = 1 ∧ (∀ i, y i = diagonalSphereMap g (w i) ∨ y i = -diagonalSphereMap g (w i)) ∧
      (0 : F) ∈ convexHull ℝ (f '' range y) := by
  subst hN
  have h := Z2.heightGE_antipodalSO r 1
  rw [mul_one, pow_succ'] at h
  let e : (ℝ × (Fin k → Fin (2 * 2 ^ r) → ℝ) × (Fin 0 → ℝ)) ≃ₗ[ℝ] (Fin (2 * 2 ^ r * k + 1) → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by
      simp only [finrank_prod, finrank_self, Module.finrank_pi_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring)
  have hpos : 0 < 2 * 2 ^ r := by positivity
  have hp : ∀ i, Continuous fun x : AntipodalSO (2 ^ r) => diagonalSphereMap x.toO (w i) := fun i =>
    Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi
      fun a : Fin n × Fin (2 * 2 ^ r) => (continuous_apply a.2).comp
        ((AntipodalO.continuous_mat.comp AntipodalSO.continuous_toO).matrix_mulVec
          (continuous_const (y := fun b => (w i).1 (a.1, b)))))) _
  obtain ⟨x, y, hy, h0⟩ := exists_zero_mem_convexHull_of_involution (F := F) h
    (AntipodalSO.inclusion _) (by rw [mul_comm k]; omega) id (fun _ => rfl)
    e.toLinearMap e.injective (fun a v u i => by rw [Subsingleton.elim (-u) u]; rfl)
    (p := fun x i => diagonalSphereMap x.toO (w i)) hp
    (fun x i => Subtype.ext (PiLp.ext fun a => by
      change ((-1 : ℤˣ) • x).toO.mat.mulVec _ a.2 = -(x.toO.mat.mulVec _ a.2)
      rw [AntipodalSO.toO_neg_one_smul, AntipodalO.mat_neg_one_smul, Matrix.neg_mulVec]
      rfl)) hf hodd
  exact ⟨x.toO, y, x.2, hy, h0⟩

/-! ### The equality case for sets with the diameter of a regular simplex -/

/-- Let `zᵢ` be unit vectors of `ℝⁿ` with `⟪zᵢ, zⱼ⟫ ≥ -1/n`, and let `∑ wᵢ zᵢ = 0` for positive
weights with sum `1`. Then every inner product is `1` or `-1/n`, and `∑ wᵢ ⟪u, zᵢ⟫² = ‖u‖²/n` for
all `u`. -/
theorem inner_eq_of_neg_inv_le_inner {ι : Type*} [Fintype ι] {n : ℕ} (hn : 0 < n)
    {z : ι → EuclideanSpace ℝ (Fin n)} (hz : ∀ i, ‖z i‖ = 1) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (h1 : ∑ i, w i = 1) (h0 : ∑ i, w i • z i = 0) (h : ∀ i j, -1 / (n : ℝ) ≤ ⟪z i, z j⟫) :
    (∀ i j, ⟪z i, z j⟫ = 1 ∨ ⟪z i, z j⟫ = -1 / (n : ℝ)) ∧
      ∀ u : EuclideanSpace ℝ (Fin n), ∑ i, w i * ⟪u, z i⟫ ^ 2 = ‖u‖ ^ 2 / n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let T (k l : Fin n) : ℝ := ∑ i, w i * (z i k * z i l)
  let S : ℝ := ∑ i, ∑ j, w i * w j * ⟪z i, z j⟫ ^ 2
  have hG : ∀ i j, ⟪z i, z j⟫ = ∑ k, z i k * z j k := fun i j => by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  have hS : ∑ k, ∑ l, T k l ^ 2 = S := by
    have h2 : ∀ k l, T k l ^ 2 =
        ∑ i, ∑ j, w i * w j * ((z i k * z j k) * (z i l * z j l)) := fun k l => by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [h2]
    calc _ = ∑ i, ∑ j, ∑ k, ∑ l, w i * w j * ((z i k * z j k) * (z i l * z j l)) := by
          rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
      _ = S := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [hG, sq, Finset.sum_mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  have htr : ∑ k, T k k = 1 := by
    rw [Finset.sum_comm, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, ← hG, real_inner_self_eq_norm_sq, hz, one_pow, mul_one]
  have hT : ∑ k, ∑ l, (T k l - if k = l then 1 / (n : ℝ) else 0) ^ 2 = S - 1 / n := by
    have h2 : ∀ k, ∑ l, (T k l - if k = l then 1 / (n : ℝ) else 0) ^ 2 =
        ∑ l, T k l ^ 2 - 2 / n * T k k + 1 / (n : ℝ) ^ 2 := fun k => by
      have h3 : ∀ l, (T k l - if k = l then 1 / (n : ℝ) else 0) ^ 2 =
          T k l ^ 2 + if k = l then -2 / n * T k l + 1 / (n : ℝ) ^ 2 else 0 := fun l => by
        split_ifs <;> ring
      simp only [h3, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htr, hS,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hsum : ∑ i, ∑ j, w i * w j * ⟪z i, z j⟫ = 0 := by
    have h2 : ⟪∑ i, w i • z i, ∑ j, w j • z j⟫ = 0 := by rw [h0, inner_zero_left]
    rw [← h2, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have hle : ∀ i j, ⟪z i, z j⟫ ≤ 1 := fun i j =>
    (real_inner_le_norm _ _).trans_eq (by rw [hz, hz, one_mul])
  have hQ : ∑ i, ∑ j, w i * w j * ((⟪z i, z j⟫ + 1 / n) * (1 - ⟪z i, z j⟫)) = 1 / n - S := by
    have h2 : ∀ i j, w i * w j * ((⟪z i, z j⟫ + 1 / n) * (1 - ⟪z i, z j⟫)) =
        (1 - 1 / n) * (w i * w j * ⟪z i, z j⟫) + 1 / n * (w i * w j) -
          w i * w j * ⟪z i, z j⟫ ^ 2 := fun i j => by ring
    simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, h1,
      mul_one]
    simp only [S, mul_zero, zero_add]
  have hQ0 : ∀ i j, 0 ≤ w i * w j * ((⟪z i, z j⟫ + 1 / n) * (1 - ⟪z i, z j⟫)) := fun i j =>
    mul_nonneg (mul_pos (hw i) (hw j)).le (mul_nonneg (by
      have := h i j
      rw [neg_div] at this
      linarith) (sub_nonneg.2 (hle i j)))
  have hS1 : S = 1 / n := by
    refine le_antisymm ?_ ?_
    · rw [← sub_nonneg, ← hQ]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hQ0 i j
    · rw [← sub_nonneg, ← hT]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [hS1, sub_self] at hQ hT
  constructor
  · intro i j
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => hQ0 i j).1 hQ i (Finset.mem_univ i)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hQ0 i j).1 h2 j (Finset.mem_univ j)
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (mul_pos (hw i) (hw j)).ne') with h4 | h4
    · right
      rw [neg_div]
      linarith
    · left
      linarith
  · intro u
    have hT' : ∀ k l, T k l = if k = l then 1 / (n : ℝ) else 0 := fun k l => by
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        Finset.sum_nonneg fun l _ => sq_nonneg _).1 hT k (Finset.mem_univ k)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg _).1 h2 l (Finset.mem_univ l)))
    have h2 : ∀ i, w i * ⟪u, z i⟫ ^ 2 = ∑ k, ∑ l, u k * u l * (w i * (z i k * z i l)) := fun i => by
      have h3 : ⟪u, z i⟫ = ∑ k, u k * z i k := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
      rw [h3, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    calc ∑ i, w i * ⟪u, z i⟫ ^ 2 = ∑ k, ∑ l, u k * u l * T k l := by
          simp only [h2]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
      _ = ‖u‖ ^ 2 / n := by
          simp only [hT', mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rw [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq, div_eq_mul_one_div (∑ k, u k ^ 2)]
          simp only [sq]

/-- The data of `0 ∈ conv {(v, ⟪u, v⟫² v) : v ∈ A}`: distinct points `zᵢ` of `A` with positive
weights `wᵢ` of sum `1` such that `∑ wᵢ zᵢ = 0` and `∑ wᵢ ⟪u, zᵢ⟫² zᵢ = 0`. -/
theorem exists_weights_of_zero_mem_convexHull {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} {A : Set E}
    (h : (0 : E × E) ∈ convexHull ℝ ((fun v => (v, ⟪u, v⟫ ^ 2 • v)) '' A)) :
    ∃ (t : Finset (E × E)) (w : E × E → ℝ), (∀ p ∈ t, p.1 ∈ A) ∧ (∀ p ∈ t, 0 < w p) ∧
      InjOn Prod.fst (t : Set (E × E)) ∧ ∑ p ∈ t, w p = 1 ∧ ∑ p ∈ t, w p • p.1 = 0 ∧
      ∑ p ∈ t, (w p * ⟪u, p.1⟫ ^ 2) • p.1 = 0 := by
  classical
  rw [convexHull_eq_union_convexHull_finite_subsets] at h
  obtain ⟨T, hT, h⟩ := mem_iUnion₂.1 h
  obtain ⟨w, hw0, hw1, hw⟩ := Finset.mem_convexHull'.1 h
  have hp : ∀ p ∈ T, p.1 ∈ A ∧ p.2 = ⟪u, p.1⟫ ^ 2 • p.1 := fun p hp => by
    obtain ⟨v, hv, rfl⟩ := hT hp
    exact ⟨hv, rfl⟩
  have hfilter : ∀ g : E × E → E, ∑ p ∈ T with 0 < w p, w p • g p = ∑ p ∈ T, w p • g p :=
    fun g => Finset.sum_filter_of_ne fun p hpT hne => (hw0 p hpT).lt_of_ne fun h0 => hne (by
      rw [← h0, zero_smul])
  refine ⟨T.filter fun p => 0 < w p, w, fun p h' => (hp p (Finset.mem_filter.1 h').1).1,
    fun p h' => (Finset.mem_filter.1 h').2, fun p h' q h'' hpq => ?_, ?_, ?_, ?_⟩
  · refine Prod.ext hpq ?_
    rw [(hp p (Finset.mem_filter.1 h').1).2, (hp q (Finset.mem_filter.1 h'').1).2, hpq]
  · rw [← hw1]
    exact Finset.sum_filter_of_ne fun p hpT hne => (hw0 p hpT).lt_of_ne hne.symm
  · rw [hfilter]
    have h1 := congrArg Prod.fst hw
    rwa [Prod.fst_sum] at h1
  · have h1 := congrArg Prod.snd hw
    rw [Prod.snd_sum] at h1
    simp only [mul_smul]
    rw [hfilter fun p => ⟪u, p.1⟫ ^ 2 • p.1]
    exact (Finset.sum_congr rfl fun p hpT => by rw [Prod.smul_snd, (hp p hpT).2]).trans h1

/-- **The configuration in the proof of Proposition 3.3 of arXiv:2108.10705.** For even `n` and a
unit vector `u` of `ℝⁿ` there is no set `A` of unit vectors with pairwise inner products at least
`-1/n` such that `0` lies in the convex hull of the vectors `(v, ⟪u, v⟫² v)`, `v ∈ A`. -/
theorem zero_notMem_convexHull_square {n : ℕ} (hn : 0 < n) (he : Even n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {A : Set (EuclideanSpace ℝ (Fin n))}
    (h1 : ∀ v ∈ A, ‖v‖ = 1) (h : ∀ v ∈ A, ∀ v' ∈ A, -1 / (n : ℝ) ≤ ⟪v, v'⟫) :
    (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∉
      convexHull ℝ ((fun v => (v, ⟪u, v⟫ ^ 2 • v)) '' A) := by
  intro h0
  obtain ⟨t, w, hA, hw, hinj, hw1, hz, hz2⟩ := exists_weights_of_zero_mem_convexHull h0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let z (p : t) : EuclideanSpace ℝ (Fin n) := p.1.1
  let W (p : t) : ℝ := w p.1
  have hW : ∑ p, W p = 1 := (Finset.sum_coe_sort t w).trans hw1
  have hWz : ∑ p, W p • z p = 0 := (Finset.sum_coe_sort t fun p => w p • p.1).trans hz
  have hWz2 : ∑ p, (W p * ⟪u, z p⟫ ^ 2) • z p = 0 :=
    (Finset.sum_coe_sort t fun p => (w p * ⟪u, p.1⟫ ^ 2) • p.1).trans hz2
  have hz1 : ∀ p, ‖z p‖ = 1 := fun p => h1 _ (hA _ p.2)
  obtain ⟨hG, hu2⟩ := inner_eq_of_neg_inv_le_inner hn hz1 (fun p => hw _ p.2) hW hWz
    fun p q => h _ (hA _ p.2) _ (hA _ q.2)
  have hG' : ∀ p q, ⟪z p, z q⟫ = if p = q then 1 else -1 / (n : ℝ) := fun p q => by
    split_ifs with hpq
    · rw [hpq, real_inner_self_eq_norm_sq, hz1, one_pow]
    · exact (hG p q).resolve_left fun h2 => hpq (Subtype.ext (hinj p.2 q.2
        ((inner_eq_one_iff_of_norm_eq_one (hz1 p) (hz1 q)).1 h2)))
  -- a linear relation determines its coefficients up to a constant
  have hrel : ∀ c : t → ℝ, ∑ p, c p • z p = 0 → ∀ q, c q * (n + 1) = ∑ p, c p := fun c hc q => by
    have h2 : ⟪∑ p, c p • z p, z q⟫ = 0 := by rw [hc, inner_zero_left]
    have h3 : ∀ p, c p * ⟪z p, z q⟫ = -1 / n * c p + if p = q then c p * (1 + 1 / n) else 0 :=
      fun p => by
        rw [hG']
        split_ifs <;> ring
    simp only [sum_inner, real_inner_smul_left, h3, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, ← Finset.mul_sum] at h2
    field_simp at h2
    linarith
  have hWc : ∀ q, W q * (n + 1) = 1 := fun q => (hrel W hWz q).trans hW
  have hsq : ∀ q, ⟪u, z q⟫ ^ 2 = 1 / n := fun q => by
    have h2 := hrel _ hWz2 q
    rw [hu2, hu, one_pow, mul_right_comm, hWc, one_mul] at h2
    exact h2
  have hcard : Fintype.card t = n + 1 := by
    have h2 : ∑ q : t, W q * ((n : ℝ) + 1) = Fintype.card t := by
      rw [Finset.sum_congr rfl fun q _ => hWc q]
      simp
    rw [← Finset.sum_mul, hW, one_mul] at h2
    exact_mod_cast h2.symm
  -- the sum of the numbers `⟪u, z q⟫ = ±1/√n` is zero
  have hs : (0 : ℝ) < √n := Real.sqrt_pos.2 hn'
  have hε : ∀ q, ∃ k : ℤ, ⟪u, z q⟫ * √n = (2 * k + 1 : ℤ) := fun q => by
    have h2 : (⟪u, z q⟫ * √n) ^ 2 = 1 := by
      rw [mul_pow, hsq, Real.sq_sqrt hn'.le, one_div_mul_cancel hn'.ne']
    rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h2) with h3 | h3
    · exact ⟨0, by rw [h3]; norm_num⟩
    · exact ⟨-1, by rw [h3]; norm_num⟩
  choose k hk using hε
  have h2 : ∑ q, (2 * k q + 1) = 0 := by
    have h3 : ∑ q, W q * ⟪u, z q⟫ = 0 := by
      have h4 : ⟪u, ∑ q, W q • z q⟫ = 0 := by rw [hWz, inner_zero_right]
      rw [inner_sum] at h4
      rw [← h4]
      exact Finset.sum_congr rfl fun q _ => (real_inner_smul_right _ _ _).symm
    have h4 : ((∑ q, (2 * k q + 1) : ℤ) : ℝ) = (n + 1) * √n * ∑ q, W q * ⟪u, z q⟫ := by
      rw [Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← hk]
      linear_combination -(⟪u, z q⟫ * √n) * hWc q
    rw [h3, mul_zero] at h4
    exact_mod_cast h4
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hcard,
    nsmul_eq_mul, mul_one] at h2
  obtain ⟨l, hl⟩ := he
  omega

/-- **Proposition 3.3 of arXiv:2108.10705**, for `n = d + 1`. For even `n` there is an odd
continuous map from the unit sphere of `ℝⁿ` to `ℝⁿ × ℝⁿ`, namely `v ↦ (v, ⟪u, v⟫² v)` for a unit
vector `u`, such that `0` is not in the convex hull of the image of a set of diameter at most `r_d
= π - arccos(1/n)`. -/
theorem exists_odd_map_avoiding_zero_of_diam_le {d : ℕ} (hd : Even (d + 1)) :
    ∃ f : C(GeoSphere d, EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1))),
      (∀ x, f (-x) = -f x) ∧ ∀ X : Set (GeoSphere d), Metric.diam X ≤ simplexAngle d →
        (0 : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1))) ∉
          convexHull ℝ (f '' X) := by
  obtain ⟨u⟩ := (inferInstance : Nonempty (GeoSphere d))
  have hc : Continuous fun x : GeoSphere d => x.toSphere.val :=
    continuous_subtype_val.comp (GeoSphere.homeomorph d).continuous
  refine ⟨⟨fun x => (x.toSphere.val, ⟪u.toSphere.val, x.toSphere.val⟫ ^ 2 • x.toSphere.val),
    hc.prodMk (((continuous_const.inner (𝕜 := ℝ) hc).pow 2).smul hc)⟩, fun x => ?_, fun X hX => ?_⟩
  · change (-x.toSphere.val, ⟪u.toSphere.val, -x.toSphere.val⟫ ^ 2 • -x.toSphere.val) = -(_, _)
    rw [inner_neg_right, neg_sq, smul_neg]
    rfl
  · have h := zero_notMem_convexHull_square (Nat.succ_pos d) hd
      (mem_sphere_zero_iff_norm.1 u.toSphere.2) (A := (fun x : GeoSphere d => x.toSphere.val) '' X)
      (by rintro _ ⟨x, -, rfl⟩; exact mem_sphere_zero_iff_norm.1 x.toSphere.2) (by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        have h1 := (CircleThickening.dist_le_diam_geoSphere hx hy).trans hX
        rw [GeoSphere.dist_eq_theta, angle_formula, simplexAngle] at h1
        have h2 : -1 ≤ ⟪x.toSphere.val, y.toSphere.val⟫ ∧ ⟪x.toSphere.val, y.toSphere.val⟫ ≤ 1 := by
          have h3 := abs_real_inner_le_norm x.toSphere.val y.toSphere.val
          rw [mem_sphere_zero_iff_norm.1 x.toSphere.2, mem_sphere_zero_iff_norm.1 y.toSphere.2,
            one_mul] at h3
          exact abs_le.1 h3
        have h4 : (0 : ℝ) < d + 1 := by positivity
        rw [show ((d.succ : ℕ) : ℝ) = d + 1 from Nat.cast_succ d]
        refine (Real.strictAntiOn_arccos.le_iff_ge h2 ⟨?_, ?_⟩).1 h1
        · rw [neg_div, neg_le_neg_iff, div_le_one h4]
          linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
        · exact (div_nonpos_of_nonpos_of_nonneg (by norm_num) h4.le).trans zero_le_one)
    rwa [image_image] at h

end TopComb.OddMaps
