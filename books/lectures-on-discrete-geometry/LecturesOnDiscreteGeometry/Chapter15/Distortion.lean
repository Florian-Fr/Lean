module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TopComb.MetricEmbeddings.EuclideanPointSets
public import TopComb.MetricEmbeddings.FiniteSubsetsOfLp

/-!
# Chapter 15: Embeddings and distortion

J. Matoušek, *Lectures on Discrete Geometry*, Sections 15.1–15.3, pp. 355–358 and p. 368.
-/

public section

open TopComb.MetricConvergence TopComb.MetricEmbeddings Module
open scoped ENNReal

namespace LecturesOnDiscreteGeometry

/-- **Definition 15.1.1** (p. 356). A map `f : X → Y` between metric spaces is a `D`-embedding,
`D ≥ 1`, if for some `r > 0` all distances satisfy `r ρ(x, y) ≤ σ(f(x), f(y)) ≤ D r ρ(x, y)`. The
distortion of `f` is the infimum of the numbers `D` with this property, `∞` if there are none; and
if it is finite, then `f` is a `D`-embedding for the infimum `D` itself. -/
theorem definition_15_1_1 {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) :
    (∀ D : ℝ, IsDEmbedding D f ↔ 1 ≤ D ∧ ∃ r : ℝ, 0 < r ∧
      ∀ x y, r * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * r * dist x y) ∧
    distortion f = ⨅ (D : ℝ) (_ : IsDEmbedding D f), ENNReal.ofReal D ∧
    (distortion f ≠ ∞ → IsDEmbedding (distortion f).toReal f) :=
  ⟨fun _ => isDEmbedding_iff, rfl, isDEmbedding_toReal_distortion⟩

/-- **The distortion and Lipschitz constants** (p. 356). For an injective map `f` on a metric space
with at least two points the distortion is `‖f‖_Lip ‖f⁻¹‖_Lip`, where `f⁻¹` is defined on the image
of `f` and `‖·‖_Lip` is the least Lipschitz constant, possibly `∞`. -/
theorem page_356_lipschitz_constants {X Y : Type*} [MetricSpace X] [MetricSpace Y] [Nontrivial X]
    {f : X → Y} (hf : f.Injective) :
    distortion f = (⨆ (x) (x'), edist (f x) (f x') / edist x x') *
      ⨆ (y : Set.range f) (y' : Set.range f), edist ((Equiv.ofInjective f hf).symm y)
        ((Equiv.ofInjective f hf).symm y') / edist y y' :=
  distortion_eq_mul hf

/-! ### Metric spaces with four points -/

/-- **The cycle of length 4** (p. 356). The vertices of a cycle of length `4` with the distances in
the graph have no isometric embedding into a Euclidean space of any dimension. Every
`D`-embedding has `D ≥ √2`. -/
theorem page_356_quadrilateral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Fin 4 → E) :
    (¬∀ u v, dist (f u) (f v) = (SimpleGraph.cycleGraph 4).dist u v) ∧
      ∀ D : ℝ, IsDEmbeddingOf D (fun u v => ((SimpleGraph.cycleGraph 4).dist u v : ℝ)) f →
        √2 ≤ D := by
  have side : ∀ u v, (SimpleGraph.cycleGraph 4).Adj u v →
      ((SimpleGraph.cycleGraph 4).dist u v : ℝ) ≤ 1 := fun u v h => by
    rw [SimpleGraph.dist_eq_one_iff_adj.2 h, Nat.cast_one]
  have diag : ∀ u v, u ≠ v → ¬(SimpleGraph.cycleGraph 4).Adj u v →
      (2 : ℝ) ≤ (SimpleGraph.cycleGraph 4).dist u v := fun u v h h' => by
    exact_mod_cast SimpleGraph.connected_cycleGraph_add_one.one_lt_dist_of_ne_of_not_adj h h'
  have key : ∀ D : ℝ, IsDEmbeddingOf D (fun u v => ((SimpleGraph.cycleGraph 4).dist u v : ℝ)) f →
      √2 ≤ D := fun D h =>
    sqrt_two_le_of_isDEmbeddingOf_quadrilateral h (a := 0) (b := 1) (c := 2) (d := 3)
      (side _ _ (by decide)) (side _ _ (by decide)) (side _ _ (by decide)) (side _ _ (by decide))
      (diag _ _ (by decide) (by decide)) (diag _ _ (by decide) (by decide))
  refine ⟨fun h => ?_, key⟩
  have h1 := key 1 ⟨le_rfl, 1, one_pos, fun u v => by simp [h]⟩
  rw [Real.sqrt_le_left one_pos.le] at h1
  norm_num at h1

/-- **The star with three leaves** (p. 356). The vertices of a star with three leaves with the
distances in the graph have no isometric embedding into a Euclidean space of any dimension. Every
`D`-embedding has `D ≥ 2 / √3`. -/
theorem page_356_star {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : Fin 4 → E) :
    (¬∀ u v, dist (f u) (f v) = (SimpleGraph.starGraph (0 : Fin 4)).dist u v) ∧
      ∀ D : ℝ, IsDEmbeddingOf D
        (fun u v => ((SimpleGraph.starGraph (0 : Fin 4)).dist u v : ℝ)) f → 2 / √3 ≤ D := by
  have key : ∀ D : ℝ, IsDEmbeddingOf D
      (fun u v => ((SimpleGraph.starGraph (0 : Fin 4)).dist u v : ℝ)) f → 2 / √3 ≤ D :=
    fun D h => by
      have h1 := le_sq_of_isDEmbeddingOf_star h (c := 0) (a := fun i : Fin 3 => i.succ)
        (fun i => by
          rw [SimpleGraph.dist_eq_one_iff_adj.2 (by simp), Nat.cast_one])
        (fun i j hij => by
          exact_mod_cast (SimpleGraph.connected_starGraph 0).one_lt_dist_of_ne_of_not_adj
            (by simpa using hij) (by simp))
      rw [Fintype.card_fin] at h1
      norm_num at h1
      have hD := h.pos
      rw [div_le_iff₀ (by positivity)]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
  refine ⟨fun h => ?_, key⟩
  have h1 := key 1 ⟨le_rfl, 1, one_pos, fun u v => by simp [h]⟩
  rw [div_le_iff₀ (by positivity), one_mul, Real.le_sqrt (by norm_num) (by norm_num)] at h1
  norm_num at h1

/-- **Four points with equal distances** (p. 356) do not lie in the plane. -/
theorem page_356_equal_distances (p : Fin 4 → EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : 0 < c) :
    ¬∀ i j, i ≠ j → dist (p i) (p j) = c := fun h => by
  have := card_le_finrank_succ_of_dist_eq hc h
  simp at this

/-! ### Finite subsets of the spaces `ℓ_p` -/

/-- **Finite subsets of `ℓ_p`** (p. 357). For `1 ≤ p < ∞` every `n` points of the space `ℓ_p` have a
copy with the same distances in `ℓ_p^N`, where `N = C(n, 2)`. For `p = 2`, and for points of any
real inner product space, `N = n - 1` is enough. -/
theorem page_357_finite_subsets {n : ℕ} :
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → ∀ x : Fin n → lp (fun _ : ℕ => ℝ) p,
      ∃ y : Fin n → PiLp p fun _ : Fin (n.choose 2) => ℝ,
        ∀ i j, dist (y i) (y j) = dist (x i) (x j)) ∧
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : Fin n → E),
      ∃ y : Fin n → EuclideanSpace ℝ (Fin (n - 1)),
        ∀ i j, dist (y i) (y j) = dist (x i) (x j) := by
  constructor
  · intro p _ hp x
    have h := exists_dist_eq_piLp hp x
    rwa [Fintype.card_fin] at h
  · intro E _ _ x
    have h := exists_dist_eq_euclideanSpace x
    rwa [Fintype.card_fin] at h

/-! ### Points with equal distances -/

/-- **The regular simplex** (p. 358). In a Euclidean space of dimension `k < n` there are no `n + 1`
points with equal positive distances. In dimension `n` there are such points. -/
theorem page_358_simplex (n : ℕ) :
    (∀ k < n, ∀ (p : Fin (n + 1) → EuclideanSpace ℝ (Fin k)) (c : ℝ), 0 < c →
      ¬∀ i j, i ≠ j → dist (p i) (p j) = c) ∧
    ∃ p : Fin (n + 1) → EuclideanSpace ℝ (Fin n), ∀ i j, i ≠ j → dist (p i) (p j) = √2 := by
  constructor
  · intro k hk p c hc h
    have := card_le_finrank_succ_of_dist_eq hc h
    simp at this
    omega
  · have h := exists_dist_eq_euclideanSpace
      fun i : Fin (n + 1) => EuclideanSpace.single i (1 : ℝ)
    rw [Fintype.card_fin, Nat.add_sub_cancel] at h
    obtain ⟨p, hp⟩ := h
    refine ⟨p, fun i j hij => ?_⟩
    rw [hp, EuclideanSpace.dist_eq]
    congr 1
    have h1 : ∀ k, dist ((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1))) k)
        ((EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1))) k) ^ 2 =
          (if k = i then 1 else 0) + if k = j then 1 else 0 := fun k => by
      by_cases h1 : k = i
      · subst h1
        simp [hij]
      · by_cases h2 : k = j
        · subst h2
          simp [h1]
        · simp [h1, h2]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num

/-- **Points with equal distances in dimension `d`** (p. 368). Let `V` be a metric space of `n`
points with all distances equal to `1`. A `D`-embedding of `V` into a normed space of dimension `d`,
for example into `ℓ_2^d`, has `n ≤ (1 + 2 D)^d`. So for `d ≥ 1` one has `D ≥ n^(1/d) / 3`. -/
theorem page_368_equal_distances {V : Type*} [Fintype V] [MetricSpace V]
    (hV : ∀ u v : V, u ≠ v → dist u v = 1) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {D : ℝ} {f : V → F} (hf : IsDEmbedding D f) :
    (Fintype.card V : ℝ) ≤ (1 + 2 * D) ^ finrank ℝ F ∧
      (1 ≤ finrank ℝ F → (Fintype.card V : ℝ) ^ (1 / finrank ℝ F : ℝ) / 3 ≤ D) := by
  have h1 := card_le_pow_finrank_of_isDEmbeddingOf hV hf
  refine ⟨h1, fun hd => ?_⟩
  have hD := hf.1
  have h2 : (Fintype.card V : ℝ) ^ (1 / finrank ℝ F : ℝ) ≤ 1 + 2 * D := by
    calc (Fintype.card V : ℝ) ^ (1 / finrank ℝ F : ℝ) ≤
          ((1 + 2 * D) ^ finrank ℝ F) ^ (1 / finrank ℝ F : ℝ) := by gcongr
      _ = 1 + 2 * D := by
          rw [one_div, Real.pow_rpow_inv_natCast (by linarith) (by omega)]
  linarith

end LecturesOnDiscreteGeometry
