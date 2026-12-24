module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TopComb.Nerve.ConvexNerve

/-!
# Dual complexes of families of balls, alpha complexes and Delaunay complexes

Let `c i` be finitely many points of a metric space `M` and `w i` real numbers. The pair
`(c i, w i)` describes the closed ball `B i` with centre `c i` and squared radius `w i`, which is
empty for `w i < 0`. The *squared distance* of a point `x` from this ball is
`dist x (c i) ^ 2 - w i`.

* `TopComb.ballRegion c w i`: the points of `B i` whose squared distance from `B i` is at most the
  one from every other ball. These sets are closed and cover the union of the balls
  (`TopComb.iUnion_ballRegion`).
* `TopComb.ballDualComplex c w`: **the dual complex** of the family, the nerve of this cover. In a
  finite-dimensional Euclidean space the sets are convex, and **the dual complex is homotopy
  equivalent to the union of the balls** (`TopComb.nonempty_homotopyEquiv_ballDualComplex`).
* `TopComb.alphaComplex c w α`: **the alpha complex**, the dual complex of the balls with the
  squared radii `w i + α`. It increases with `α` (`TopComb.alphaComplex_mono`), it is empty for
  small `α`, the dual complex for `α = 0`, and for all large `α` it is the weighted Delaunay
  complex, the nerve of the regions `TopComb.powerCell c w i`.
* `TopComb.delaunayComplex c`: **the Delaunay complex**, the nerve of the Voronoi regions. If all
  radii are equal, it is the alpha complex for large `α`
  (`TopComb.eventually_alphaComplex_const_eq`), and it is the dual complex of balls with one large
  radius. For different radii the alpha complex for large `α` can be a different complex
  (`TopComb.exists_powerComplex_ne_delaunayComplex`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Subsection 9.1.6,
  Definition 9.13, pp. 135–136.
* H. Edelsbrunner, *The union of balls and its dual shape*, Discrete Comput. Geom. 13 (1995),
  415–440.
-/

@[expose] public section

open Set Filter Topology PreAbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb

section Metric

variable {ι M : Type*} [PseudoMetricSpace M] (c : ι → M) (w : ι → ℝ)

/-- The closed ball with centre `a` and squared radius `s`. It is empty for `s < 0`. -/
def squaredBall (a : M) (s : ℝ) : Set M := {x | dist x a ^ 2 ≤ s}

/-- **The squared distance** `d(x, a) ^ 2 - s` of a point `x` from the ball with centre `a` and
squared radius `s`. -/
def squaredDist (x a : M) (s : ℝ) : ℝ := dist x a ^ 2 - s

/-- The points whose squared distance from the `i`-th ball is at most the one from every other ball:
the `i`-th region of the weighted Voronoi diagram. -/
def powerCell (i : ι) : Set M := {x | ∀ j, squaredDist x (c i) (w i) ≤ squaredDist x (c j) (w j)}

/-- **The region of the `i`-th ball**: the points of the ball whose squared distance from it is at
most the one from every other ball. -/
def ballRegion (i : ι) : Set M := squaredBall (c i) (w i) ∩ powerCell c w i

/-- The Voronoi region of the `i`-th point: the points whose distance from `c i` is at most the one
from every other point of the family. -/
def voronoiRegion (i : ι) : Set M := {x | ∀ j, dist x (c i) ≤ dist x (c j)}

/-- **The dual complex** of a family of balls: the nerve of the regions of the balls. The vertices
are the indices of the balls with a nonempty region. -/
def ballDualComplex : PreAbstractSimplicialComplex ι := nerve univ (ballRegion c w)

/-- **The alpha complex**: the dual complex of the balls with the squared radii `w i + α`. -/
def alphaComplex (α : ℝ) : PreAbstractSimplicialComplex ι := ballDualComplex c fun i => w i + α

/-- The weighted Delaunay complex: the nerve of the regions of the weighted Voronoi diagram. -/
def powerComplex : PreAbstractSimplicialComplex ι := nerve univ (powerCell c w)

/-- **The Delaunay complex** of a family of points: the nerve of the Voronoi regions. -/
def delaunayComplex : PreAbstractSimplicialComplex ι := nerve univ (voronoiRegion c)

variable {c w}

theorem mem_squaredBall {x a : M} {s : ℝ} : x ∈ squaredBall a s ↔ dist x a ^ 2 ≤ s := Iff.rfl

/-- For `0 ≤ r`, the ball with squared radius `r ^ 2` is the closed ball with radius `r`. -/
theorem squaredBall_sq (a : M) {r : ℝ} (hr : 0 ≤ r) :
    squaredBall a (r ^ 2) = Metric.closedBall a r := by
  ext x
  exact pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero

theorem squaredBall_eq_empty (a : M) {s : ℝ} (hs : s < 0) : squaredBall a s = ∅ :=
  eq_empty_of_forall_notMem fun _ hx => (hs.trans_le (sq_nonneg _)).not_ge hx

theorem mem_squaredBall_iff_squaredDist {x a : M} {s : ℝ} :
    x ∈ squaredBall a s ↔ squaredDist x a s ≤ 0 := sub_nonpos.symm

theorem mem_ballRegion {x : M} {i : ι} :
    x ∈ ballRegion c w i ↔ squaredDist x (c i) (w i) ≤ 0 ∧
      ∀ j, squaredDist x (c i) (w i) ≤ squaredDist x (c j) (w j) :=
  and_congr_left' mem_squaredBall_iff_squaredDist

theorem ballRegion_subset (i : ι) : ballRegion c w i ⊆ squaredBall (c i) (w i) :=
  inter_subset_left

/-- **The regions cover the union of the balls.** -/
theorem iUnion_ballRegion [Finite ι] : ⋃ i, ballRegion c w i = ⋃ i, squaredBall (c i) (w i) := by
  refine subset_antisymm (iUnion_mono ballRegion_subset) (iUnion_subset fun i x hx => ?_)
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_min fun j => squaredDist x (c j) (w j)
  exact mem_iUnion.2 ⟨j, mem_ballRegion.2
    ⟨(hj i).trans (mem_squaredBall_iff_squaredDist.1 hx), hj⟩⟩

theorem isClosed_squaredBall (a : M) (s : ℝ) : IsClosed (squaredBall a s) :=
  isClosed_le (by fun_prop) continuous_const

theorem isClosed_powerCell (i : ι) : IsClosed (powerCell c w i) := by
  have : powerCell c w i =
      ⋂ j, {x | squaredDist x (c i) (w i) ≤ squaredDist x (c j) (w j)} := by
    ext x
    simp [powerCell]
  rw [this]
  exact isClosed_iInter fun j => isClosed_le (by unfold squaredDist; fun_prop)
    (by unfold squaredDist; fun_prop)

/-- The regions of the balls are closed. -/
theorem isClosed_ballRegion (i : ι) : IsClosed (ballRegion c w i) :=
  (isClosed_squaredBall _ _).inter (isClosed_powerCell i)

/-- A set of indices is a simplex of the dual complex if and only if some point belongs to all balls
with these indices, and has the same squared distance from them, which is minimal among all
balls. -/
theorem mem_ballDualComplex {σ : Finset ι} : σ ∈ ballDualComplex c w ↔
    σ.Nonempty ∧ ∃ x, ∀ i ∈ σ, x ∈ ballRegion c w i := by
  rw [ballDualComplex, mem_nerve_iff, and_iff_right (subset_univ _)]
  exact and_congr_right fun _ => exists_congr fun x => mem_iInter₂

/-! ### Alpha complexes -/

theorem powerCell_add_const (α : ℝ) (i : ι) :
    powerCell c (fun i => w i + α) i = powerCell c w i := by
  ext x
  refine forall_congr' fun j => ?_
  simp only [squaredDist]
  constructor <;> intro h <;> linarith

theorem mem_alphaComplex {α : ℝ} {σ : Finset ι} : σ ∈ alphaComplex c w α ↔
    σ.Nonempty ∧ ∃ x, ∀ i ∈ σ, dist x (c i) ^ 2 ≤ w i + α ∧ x ∈ powerCell c w i := by
  rw [alphaComplex, mem_ballDualComplex]
  refine and_congr_right fun _ => exists_congr fun x => forall₂_congr fun i _ => ?_
  rw [ballRegion, powerCell_add_const]
  rfl

theorem mem_powerComplex {σ : Finset ι} : σ ∈ powerComplex c w ↔
    σ.Nonempty ∧ ∃ x, ∀ i ∈ σ, x ∈ powerCell c w i := by
  rw [powerComplex, mem_nerve_iff, and_iff_right (subset_univ _)]
  exact and_congr_right fun _ => exists_congr fun x => mem_iInter₂

theorem mem_delaunayComplex {σ : Finset ι} : σ ∈ delaunayComplex c ↔
    σ.Nonempty ∧ ∃ x, ∀ i ∈ σ, ∀ j, dist x (c i) ≤ dist x (c j) := by
  rw [delaunayComplex, mem_nerve_iff, and_iff_right (subset_univ _)]
  exact and_congr_right fun _ => exists_congr fun x => mem_iInter₂

variable (c w)

/-- **The alpha complexes form a filtration**: they increase with `α`. -/
theorem alphaComplex_mono : Monotone (alphaComplex c w) := by
  intro α β h σ hσ
  obtain ⟨hne, x, hx⟩ := mem_alphaComplex.1 hσ
  exact mem_alphaComplex.2 ⟨hne, x, fun i hi =>
    ⟨(hx i hi).1.trans (add_le_add_right h _), (hx i hi).2⟩⟩

/-- For `α = 0` the alpha complex is the dual complex of the given balls. -/
theorem alphaComplex_zero : alphaComplex c w 0 = ballDualComplex c w := by
  simp [alphaComplex]

theorem alphaComplex_le_powerComplex (α : ℝ) : alphaComplex c w α ≤ powerComplex c w := by
  intro σ hσ
  obtain ⟨hne, x, hx⟩ := mem_alphaComplex.1 hσ
  exact mem_powerComplex.2 ⟨hne, x, fun i hi => (hx i hi).2⟩

/-- For all small `α` the alpha complex of finitely many balls is empty. -/
theorem eventually_alphaComplex_eq_bot [Finite ι] :
    ∀ᶠ α in atBot, alphaComplex c w α = ⊥ := by
  have h : ∀ᶠ α in atBot, ∀ i, w i + α < 0 := eventually_all.2 fun i => by
    filter_upwards [eventually_lt_atBot (-w i)] with α hα
    linarith
  filter_upwards [h] with α hα
  refine SetLike.ext fun σ => ⟨fun hσ => ?_, fun hσ => False.elim hσ⟩
  obtain ⟨⟨i, hi⟩, x, hx⟩ := mem_alphaComplex.1 hσ
  exact ((hα i).trans_le (sq_nonneg _)).not_ge (hx i hi).1

/-- **For all large `α` the alpha complex** of finitely many balls is the weighted Delaunay
complex. -/
theorem eventually_alphaComplex_eq_powerComplex [Finite ι] :
    ∀ᶠ α in atTop, alphaComplex c w α = powerComplex c w := by
  have h : ∀ᶠ α in atTop, ∀ σ : Finset ι, σ ∈ powerComplex c w → σ ∈ alphaComplex c w α := by
    refine eventually_all.2 fun σ => ?_
    by_cases hσ : σ ∈ powerComplex c w
    · obtain ⟨hne, x, hx⟩ := mem_powerComplex.1 hσ
      have h1 : ∀ᶠ α in atTop, ∀ i, dist x (c i) ^ 2 ≤ w i + α := eventually_all.2 fun i => by
        filter_upwards [eventually_ge_atTop (dist x (c i) ^ 2 - w i)] with α hα
        linarith
      filter_upwards [h1] with α hα _
      exact mem_alphaComplex.2 ⟨hne, x, fun i hi => ⟨hα i, hx i hi⟩⟩
    · exact .of_forall fun _ h => (hσ h).elim
  filter_upwards [h] with α hα
  exact le_antisymm (alphaComplex_le_powerComplex c w α) fun σ hσ => hα σ hσ

variable {c w}

/-- If all radii are equal, the regions of the weighted Voronoi diagram are the Voronoi regions. -/
theorem powerCell_const (s : ℝ) (i : ι) : powerCell c (fun _ => s) i = voronoiRegion c i := by
  ext x
  refine forall_congr' fun j => ?_
  rw [squaredDist, squaredDist, sub_le_sub_iff_right]
  exact pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero

variable (c) in
theorem powerComplex_const (s : ℝ) : powerComplex c (fun _ => s) = delaunayComplex c :=
  congrArg (nerve univ) (funext (powerCell_const s))

variable (c) in
/-- **For balls with equal radii, the alpha complex for all large `α` is the Delaunay complex** of
the centres. -/
theorem eventually_alphaComplex_const_eq [Finite ι] (s : ℝ) :
    ∀ᶠ α in atTop, alphaComplex c (fun _ => s) α = delaunayComplex c := by
  filter_upwards [eventually_alphaComplex_eq_powerComplex c fun _ => s] with α hα
  rw [hα, powerComplex_const]

variable (c) in
/-- **The dual complex of balls with one large radius is the Delaunay complex** of the centres. -/
theorem eventually_ballDualComplex_const_eq [Finite ι] :
    ∀ᶠ r : ℝ in atTop, ballDualComplex c (fun _ => r ^ 2) = delaunayComplex c := by
  have h := (tendsto_pow_atTop (α := ℝ) two_ne_zero).eventually
    (eventually_alphaComplex_const_eq c 0)
  filter_upwards [h] with r hr
  rw [← hr, alphaComplex]
  simp

/-- **Different radii.** For the points `0, 1, 2` of the real line and balls with the radii
`4, 1, 4` the alpha complex for large `α` is not the Delaunay complex of the centres: the middle
ball has an empty region, so it is not a vertex of the alpha complexes. -/
theorem exists_powerComplex_ne_delaunayComplex :
    ∃ (c : Fin 3 → ℝ) (r : Fin 3 → ℝ), (∀ i, 0 < r i) ∧ Function.Injective c ∧
      (∀ᶠ α in atTop, alphaComplex c (fun i => r i ^ 2) α ≠ delaunayComplex c) := by
  refine ⟨![0, 1, 2], ![4, 1, 4], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · filter_upwards with α h
    have h1 : ({1} : Finset (Fin 3)) ∈ delaunayComplex (![0, 1, 2] : Fin 3 → ℝ) := by
      refine mem_delaunayComplex.2 ⟨Finset.singleton_nonempty _, 1, fun i hi j => ?_⟩
      rw [Finset.mem_singleton.1 hi]
      simp
    rw [← h] at h1
    obtain ⟨-, x, hx⟩ := mem_alphaComplex.1 h1
    have hx := (hx 1 (Finset.mem_singleton_self _)).2
    have h0 := hx 0
    have h2 := hx 2
    simp only [squaredDist, Real.dist_eq, sq_abs] at h0 h2
    norm_num at h0 h2
    linarith

end Metric

/-! ### Euclidean spaces -/

section Euclidean

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : ι → E} {w : ι → ℝ}

theorem convex_squaredBall (a : E) (s : ℝ) : Convex ℝ (squaredBall a s) := by
  rcases lt_or_ge s 0 with hs | hs
  · rw [squaredBall_eq_empty a hs]
    exact convex_empty
  · rw [← Real.sq_sqrt hs, squaredBall_sq a (Real.sqrt_nonneg s)]
    exact convex_closedBall a _

/-- In a Euclidean space the regions of the weighted Voronoi diagram are convex, as intersections of
half-spaces. -/
theorem convex_powerCell (i : ι) : Convex ℝ (powerCell c w i) := by
  have : powerCell c w i = ⋂ j, {x | (2 : ℝ) * inner ℝ (c j - c i) x ≤
      ‖c j‖ ^ 2 - w j - (‖c i‖ ^ 2 - w i)} := by
    ext x
    rw [mem_iInter]
    refine forall_congr' fun j => ?_
    rw [mem_ofPred_eq, squaredDist, squaredDist, dist_eq_norm, dist_eq_norm, norm_sub_sq_real,
      norm_sub_sq_real, inner_sub_left, real_inner_comm (c j) x, real_inner_comm (c i) x]
    constructor <;> intro h <;> linarith
  rw [this]
  refine convex_iInter fun j => ?_
  exact (convex_halfSpace_le (((2 : ℝ) • innerₛₗ ℝ (c j - c i)).isLinear) _)

/-- The regions of the balls are convex. -/
theorem convex_ballRegion (i : ι) : Convex ℝ (ballRegion c w i) :=
  (convex_squaredBall _ _).inter (convex_powerCell i)

/-- The nonempty intersections of the regions of the balls are contractible. -/
theorem contractibleSpace_iInter_ballRegion {σ : Set ι}
    (h : (⋂ i ∈ σ, ballRegion c w i).Nonempty) :
    ContractibleSpace ↥(⋂ i ∈ σ, ballRegion c w i) :=
  (convex_iInter₂ fun i _ => convex_ballRegion i).contractibleSpace h

variable [FiniteDimensional ℝ E] [Finite ι] (c w)

/-- **The dual complex of finitely many balls in a Euclidean space is homotopy equivalent to the
union of the balls.** -/
theorem nonempty_homotopyEquiv_ballDualComplex :
    Nonempty (↥(⋃ i, squaredBall (c i) (w i)) ≃ₕ Nerve.Poly (ballDualComplex c w)) := by
  rw [← iUnion_ballRegion]
  exact Nerve.nonempty_homotopyEquiv_iUnion_of_convex isClosed_ballRegion convex_ballRegion

/-- The alpha complex is homotopy equivalent to the union of the balls with the squared radii
`w i + α`. -/
theorem nonempty_homotopyEquiv_alphaComplex (α : ℝ) :
    Nonempty (↥(⋃ i, squaredBall (c i) (w i + α)) ≃ₕ Nerve.Poly (alphaComplex c w α)) :=
  nonempty_homotopyEquiv_ballDualComplex c fun i => w i + α

end Euclidean

end TopComb
