module

public import PaperLib.Topology.MetricSpace.Correspondence
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Topology of the Gromov–Hausdorff space

`GromovHausdorff.GHSpace` is the space of isometry classes of nonempty compact metric spaces with
the Gromov–Hausdorff distance. Mathlib proves that it is a complete separable metric space. This
module adds the following properties.

* `TopComb.GHSpace.dense_finite`: the finite metric spaces are dense.
* `TopComb.GHSpace.contractibleSpace`: the space is contractible, by scaling the metrics.
* `TopComb.GHSpace.exists_isometry_ray`: a ray `[0, ∞)` embeds isometrically.
* `TopComb.GHSpace.not_totallyBounded_of_mem_nhds`, `not_locallyCompactSpace`: no neighborhood of a
  point is totally bounded.
* `TopComb.GHSpace.closure_graphs`: the closure of the set of connected finite unions of segments is
  the set of connected spaces.
* `TopComb.GHSpace.exists_isEmbedding_cube`: the Hilbert cube embeds.

These are results of D. A. Edwards, *The structure of superspace*, Studies in Topology, Academic
Press (1975), 121–133, as described by A. A. Tuzhilin, *Who invented the Gromov–Hausdorff
distance?*, arXiv:1612.00728, Section 5.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology GromovHausdorff
open scoped ENNReal

namespace TopComb.GHSpace

/-- The space of bounded real sequences with the supremum norm. -/
local notation "ℓ_infty_ℝ" => lp (fun _ : ℕ ↦ ℝ) ∞

universe u v w

section Correspondences

variable {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y]
  [CompactSpace Y] [Nonempty Y]

/-- If two compact spaces are parametrized by the same set such that corresponding distances differ
by at most `ε`, then their Gromov–Hausdorff distance is at most `ε / 2`. -/
theorem dist_toGHSpace_le {I : Type w} {a : I → X} {b : I → Y} (ha : Function.Surjective a)
    (hb : Function.Surjective b) {ε : ℝ}
    (h : ∀ i j, |dist (a i) (a j) - dist (b i) (b j)| ≤ ε) :
    dist (toGHSpace X) (toGHSpace Y) ≤ ε / 2 := by
  obtain ⟨i₀, -⟩ := ha (Classical.arbitrary X)
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h i₀ i₀)
  let R : Set (X × Y) := range fun i ↦ (a i, b i)
  have hR : IsCorrespondence R := isCorrespondence_iff.2
    ⟨fun x ↦ by obtain ⟨i, rfl⟩ := ha x; exact ⟨b i, i, rfl⟩,
      fun y ↦ by obtain ⟨i, rfl⟩ := hb y; exact ⟨a i, i, rfl⟩⟩
  have h1 : distortion R ≤ ε := by
    rw [distortion_def]
    refine ENNReal.toReal_le_of_le_ofReal hε (edistortion_le_iff.2 ?_)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h i j)
  have h2 : dist (toGHSpace X) (toGHSpace Y) ≤ distortion R / 2 := ghDist_le_half_distortion hR
  linarith

variable (X Y) in
/-- Two compact spaces have a common parametrization such that corresponding distances differ by at
most twice the Gromov–Hausdorff distance. -/
theorem exists_correspondence : ∃ R : Set (X × Y), (∀ x, ∃ y, (x, y) ∈ R) ∧
    (∀ y, ∃ x, (x, y) ∈ R) ∧ ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤
      2 * dist (toGHSpace X) (toGHSpace Y) := by
  refine ⟨optimalCorrespondence X Y, (isCorrespondence_optimalCorrespondence X Y).exists_right,
    (isCorrespondence_optimalCorrespondence X Y).exists_left, fun p hp q hq ↦ ?_⟩
  have h := abs_dist_sub_le_distortion (edistortion_ne_top_of_compactSpace _) hp hq
  rwa [distortion_optimalCorrespondence] at h

/-- A property of compact metric spaces that is invariant under isometries can be checked on the
representative of the class. -/
theorem nonempty_isometryEquiv_rep : Nonempty ((toGHSpace X).Rep ≃ᵢ X) :=
  toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 (GHSpace.toGHSpace_rep _)

end Correspondences

section Finite

/-- The finite metric spaces are dense in the Gromov–Hausdorff space. -/
theorem dense_finite : Dense {p : GHSpace | Finite p.Rep} := by
  refine Metric.dense_iff.2 fun p ε hε ↦ ?_
  obtain ⟨t, -, ht, hcover⟩ := finite_cover_balls_of_compact (isCompact_univ (X := p.Rep))
    (half_pos hε)
  have h (x : p.Rep) : ∃ y ∈ t, dist x y < ε / 2 := by simpa using hcover (mem_univ x)
  choose c hct hc using h
  have : Finite (range c) := (ht.subset (range_subset_iff.2 hct)).to_subtype
  have hd := dist_toGHSpace_le (a := id) (b := rangeFactorization c) Function.surjective_id
    rangeFactorization_surjective (ε := ε) fun x y ↦ by
      change |dist x y - dist (c x) (c y)| ≤ ε
      have h1 := hc x
      have h2 := hc y
      have h3 := dist_triangle4 x (c x) (c y) y
      have h4 := dist_triangle4 (c x) x y (c y)
      rw [dist_comm (c y) y] at h3
      rw [dist_comm (c x) x] at h4
      rw [abs_le]
      constructor <;> linarith
  rw [GHSpace.toGHSpace_rep, dist_comm] at hd
  refine ⟨toGHSpace (range c), mem_ball.2 (by linarith), ?_⟩
  obtain ⟨e⟩ := nonempty_isometryEquiv_rep (X := range c)
  exact Finite.of_equiv _ e.symm.toEquiv

end Finite

section Scale

variable (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X]

/-- A compact metric space with its metric multiplied by `t`, as a subset of the space of bounded
sequences. For `t = 0` this is a point. -/
def scaleSet (t : ℝ) : TopologicalSpace.NonemptyCompacts ℓ_infty_ℝ :=
  ⟨⟨range fun x : X ↦ t • kuratowskiEmbedding X x,
    isCompact_range ((kuratowskiEmbedding.isometry X).continuous.const_smul t)⟩,
    range_nonempty _⟩

variable {X}

/-- The point of the scaled space that corresponds to `x`. -/
def scalePoint (t : ℝ) (x : X) : scaleSet X t := ⟨t • kuratowskiEmbedding X x, x, rfl⟩

theorem scalePoint_surjective (t : ℝ) : Function.Surjective (scalePoint (X := X) t) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

theorem dist_scalePoint (t : ℝ) (x y : X) :
    dist (scalePoint t x) (scalePoint t y) = |t| * dist x y := by
  change dist (t • kuratowskiEmbedding X x) (t • kuratowskiEmbedding X y) = _
  rw [dist_smul₀, Real.norm_eq_abs, (kuratowskiEmbedding.isometry X).dist_eq]

/-- Multiplication of the metric by `t`, on the Gromov–Hausdorff space. -/
def scale (t : ℝ) (p : GHSpace) : GHSpace := toGHSpace (scaleSet p.Rep t)

/-- Scaling all distances by the factor one changes nothing. -/
theorem scale_one (p : GHSpace) : scale 1 p = p := by
  refine dist_le_zero.1 ?_
  have h := dist_toGHSpace_le (a := scalePoint (X := p.Rep) 1) (b := id) (scalePoint_surjective 1)
    Function.surjective_id (ε := 0) fun x y ↦ by simp [dist_scalePoint]
  rw [GHSpace.toGHSpace_rep] at h
  simpa [scale] using h

/-- Scaling by the factor zero gives the one-point space. -/
theorem scale_zero (p : GHSpace) : scale 0 p = toGHSpace PUnit.{1} := by
  refine dist_le_zero.1 ?_
  have h := dist_toGHSpace_le (a := scalePoint (X := p.Rep) 0) (b := fun _ ↦ PUnit.unit)
    (scalePoint_surjective 0) (fun _ ↦ ⟨Classical.arbitrary _, rfl⟩) (ε := 0)
    fun x y ↦ by simp [dist_scalePoint]
  simpa [scale] using h

theorem dist_scale_scale_le (t : ℝ) (p q : GHSpace) :
    dist (scale t p) (scale t q) ≤ |t| * dist p q := by
  obtain ⟨R, h1, h2, h3⟩ := exists_correspondence p.Rep q.Rep
  rw [GHSpace.toGHSpace_rep, GHSpace.toGHSpace_rep] at h3
  have h := dist_toGHSpace_le (I := R) (a := fun r ↦ scalePoint (X := p.Rep) t r.1.1)
    (b := fun r ↦ scalePoint (X := q.Rep) t r.1.2)
    ((scalePoint_surjective t).comp fun x ↦ by
      obtain ⟨y, hy⟩ := h1 x; exact ⟨⟨(x, y), hy⟩, rfl⟩)
    ((scalePoint_surjective t).comp fun y ↦ by
      obtain ⟨x, hx⟩ := h2 y; exact ⟨⟨(x, y), hx⟩, rfl⟩) (ε := |t| * (2 * dist p q))
    fun r s ↦ by
      rw [dist_scalePoint, dist_scalePoint, ← mul_sub, abs_mul, abs_abs]
      exact mul_le_mul_of_nonneg_left (h3 _ r.2 _ s.2) (abs_nonneg t)
  calc _ ≤ |t| * (2 * dist p q) / 2 := h
    _ = _ := by ring

theorem dist_scale_left_le (s t : ℝ) (p : GHSpace) :
    dist (scale s p) (scale t p) ≤ |s - t| * (diam (univ : Set p.Rep) / 2) := by
  have h := dist_toGHSpace_le (a := scalePoint (X := p.Rep) s) (b := scalePoint (X := p.Rep) t)
    (scalePoint_surjective s) (scalePoint_surjective t)
    (ε := |s - t| * diam (univ : Set p.Rep)) fun x y ↦ by
      rw [dist_scalePoint, dist_scalePoint, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
      exact mul_le_mul (abs_abs_sub_abs_le_abs_sub s t)
        (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)) dist_nonneg
        (abs_nonneg _)
  calc _ ≤ |s - t| * diam (univ : Set p.Rep) / 2 := h
    _ = _ := by ring

/-- A metric space is contractible if it has a scaling to a point that does not increase distances
and that is Lipschitz in the scaling factor for every point. -/
theorem contractibleSpace_of_scaling {Z : Type*} [MetricSpace Z] (S : ℝ → Z → Z) (z₀ : Z)
    (h0 : ∀ p, S 0 p = z₀) (h1 : ∀ p, S 1 p = p)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p q, dist (S t p) (S t q) ≤ dist p q) (C : Z → ℝ)
    (hC : ∀ s t p, dist (S s p) (S t p) ≤ |s - t| * C p) : ContractibleSpace Z := by
  have hcont : Continuous fun x : unitInterval × Z ↦ S x.1 x.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨t, p⟩ ↦ tendsto_iff_dist_tendsto_zero.2 ?_
    refine squeeze_zero (g := fun x : unitInterval × Z ↦ dist x.2 p + |(x.1 : ℝ) - t| * C p)
      (fun _ ↦ dist_nonneg) (fun x ↦ (dist_triangle _ (S x.1 p) _).trans
        (add_le_add (hS _ x.1.2 _ _) (hC _ _ _))) ?_
    have : Continuous fun x : unitInterval × Z ↦ dist x.2 p + |(x.1 : ℝ) - t| * C p := by fun_prop
    simpa using this.tendsto (t, p)
  refine (contractible_iff_id_nullhomotopic Z).2 ⟨z₀, ⟨ContinuousMap.Homotopy.symm ?_⟩⟩
  exact { toFun := fun x ↦ S x.1 x.2
          continuous_toFun := hcont
          map_zero_left := fun p ↦ by simpa using h0 p
          map_one_left := fun p ↦ by simpa using h1 p }

/-- The Gromov–Hausdorff space is contractible. -/
theorem contractibleSpace : ContractibleSpace GHSpace :=
  contractibleSpace_of_scaling scale _ scale_zero scale_one
    (fun t ht p q ↦ (dist_scale_scale_le t p q).trans (by
      rw [abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left dist_nonneg ht.2)) _ dist_scale_left_le

/-- The set `{0, t}` of real numbers. -/
def twoPoint (t : ℝ) : Set ℝ := {0, t}

instance (t : ℝ) : Finite (twoPoint t) :=
  ((finite_singleton t).insert 0).to_subtype

instance (t : ℝ) : Nonempty (twoPoint t) := ⟨⟨0, .inl rfl⟩⟩

/-- The class of the space `{0, 2t}`, `t ≥ 0`, depends isometrically on `t`: the ray `[0, ∞)` embeds
isometrically in the Gromov–Hausdorff space. In particular, this space is unbounded. -/
theorem exists_isometry_ray : ∃ r : NNReal → GHSpace, Isometry r := by
  refine ⟨fun t ↦ toGHSpace (twoPoint (2 * t)), Isometry.of_dist_eq fun s t ↦ ?_⟩
  let a (t : ℝ) (i : Bool) : twoPoint t := if i then ⟨t, .inr rfl⟩ else ⟨0, .inl rfl⟩
  have ha (t : ℝ) : Function.Surjective (a t) := by
    rintro ⟨x, rfl | rfl⟩
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  have hd (t : ℝ) (i j : Bool) : dist (a t i) (a t j) = if i = j then 0 else |t| := by
    cases i <;> cases j <;> simp [a, Subtype.dist_eq, Real.dist_eq]
  have key (s t : NNReal) (h : s ≤ t) :
      dist (toGHSpace (twoPoint (2 * s))) (toGHSpace (twoPoint (2 * t))) = (t : ℝ) - s := by
    have hst : (s : ℝ) ≤ t := h
    have hs0 : (0 : ℝ) ≤ 2 * s := mul_nonneg zero_le_two s.2
    have ht0 : (0 : ℝ) ≤ 2 * t := mul_nonneg zero_le_two t.2
    refine le_antisymm ?_ ?_
    · have h1 := dist_toGHSpace_le (ha (2 * s)) (ha (2 * t)) (ε := 2 * t - 2 * s) fun i j ↦ by
        rw [hd, hd]
        split_ifs
        · simpa using hst
        · rw [abs_of_nonneg hs0, abs_of_nonneg ht0, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · obtain ⟨R, -, h2, h3⟩ := exists_correspondence (twoPoint (2 * s)) (twoPoint (2 * t))
      obtain ⟨x, hx⟩ := h2 (a (2 * t) true)
      obtain ⟨y, hy⟩ := h2 (a (2 * t) false)
      have h4 := (abs_le.1 (h3 _ hx _ hy)).1
      obtain ⟨i, rfl⟩ := ha _ x
      obtain ⟨j, rfl⟩ := ha _ y
      dsimp only at h4
      rw [hd, hd, ite_eq_right (c := true = false) Bool.noConfusion, abs_of_nonneg ht0] at h4
      have h5 : (if i = j then 0 else |2 * (s : ℝ)|) ≤ 2 * s := by
        split_ifs
        · exact hs0
        · rw [abs_of_nonneg hs0]
      linarith
  rw [NNReal.dist_eq]
  rcases le_total s t with h | h
  · rw [key s t h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))]
  · rw [dist_comm, key t s h, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))]

end Scale

section TotallyBounded

/-- In a compact space the number of points with pairwise distances at least `δ` is bounded. -/
theorem exists_card_le_of_forall_le_dist (Y : Type u) [MetricSpace Y] [CompactSpace Y] {δ : ℝ}
    (hδ : 0 < δ) : ∃ M : ℕ, ∀ (n : ℕ) (f : Fin n → Y),
      (∀ i j, i ≠ j → δ ≤ dist (f i) (f j)) → n ≤ M := by
  obtain ⟨t, -, ht, hcover⟩ := finite_cover_balls_of_compact (isCompact_univ (X := Y))
    (half_pos hδ)
  have h (x : Y) : ∃ y ∈ t, dist x y < δ / 2 := by simpa using hcover (mem_univ x)
  choose c hct hc using h
  have : Finite t := ht.to_subtype
  refine ⟨Nat.card t, fun n f hf ↦ ?_⟩
  have hinj : Function.Injective fun i ↦ (⟨c (f i), hct _⟩ : t) := fun i j hij ↦ by
    by_contra hne
    have h1 := hf i j hne
    have h2 : c (f i) = c (f j) := congrArg Subtype.val hij
    have h3 := dist_triangle_right (f i) (f j) (c (f i))
    have h4 := hc (f i)
    have h5 := hc (f j)
    rw [← h2] at h5
    linarith
  simpa using Nat.card_le_card_of_injective _ hinj

/-- The vertices of a regular simplex with `n + 1` vertices and edges of length `r ≥ 0` in the space
`ℝ^(n+1)` with the maximum norm. -/
def simplexVertices (r : ℝ) (n : ℕ) : Set (Fin (n + 1) → ℝ) := range fun i ↦ Pi.single i r

instance (r : ℝ) (n : ℕ) : Finite (simplexVertices r n) := (finite_range _).to_subtype

instance (r : ℝ) (n : ℕ) : Nonempty (simplexVertices r n) := ⟨⟨_, 0, rfl⟩⟩

theorem dist_single_single {r : ℝ} (hr : 0 ≤ r) {n : ℕ} {i j : Fin (n + 1)} (h : i ≠ j) :
    dist (Pi.single i r : Fin (n + 1) → ℝ) (Pi.single j r) = r := by
  refine le_antisymm ((dist_pi_le_iff hr).2 fun l ↦ ?_) ?_
  · rcases eq_or_ne l i with rfl | hi
    · simp [Pi.single_eq_of_ne h, abs_of_nonneg hr]
    · rcases eq_or_ne l j with rfl | hj
      · simp [Pi.single_eq_of_ne hi, abs_of_nonneg hr]
      · simpa [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj] using hr
  · calc r = dist ((Pi.single i r : Fin (n + 1) → ℝ) i) ((Pi.single j r : Fin (n + 1) → ℝ) i) := by
          simp [Pi.single_eq_of_ne h, abs_of_nonneg hr]
      _ ≤ _ := dist_le_pi_dist _ _ i

/-- The product of a compact space with the vertices of a simplex of edge length `r` has
Gromov–Hausdorff distance at most `r / 2` from the space. -/
theorem dist_prod_simplexVertices_le (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X]
    {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    dist (toGHSpace (X × simplexVertices r n)) (toGHSpace X) ≤ r / 2 := by
  refine dist_toGHSpace_le (I := X × simplexVertices r n) (a := id) (b := Prod.fst)
    Function.surjective_id Prod.fst_surjective ?_
  rintro ⟨x, _, i, rfl⟩ ⟨y, _, j, rfl⟩
  have h : dist (Pi.single i r : Fin (n + 1) → ℝ) (Pi.single j r) ≤ r := by
    rcases eq_or_ne i j with rfl | h
    · simpa using hr
    · exact (dist_single_single hr h).le
  rw [id, id, Prod.dist_eq, Subtype.dist_eq, abs_of_nonneg (by simp)]
  rw [sub_le_iff_le_add]
  exact max_le (by linarith) (by linarith [dist_nonneg (x := x) (y := y)])

/-- For finitely many compact spaces and `r > 0` there is a number `n` such that the vertices of the
simplex with `n + 1` vertices and edge length `r` have no maps to one of these spaces that decrease
the distances of different vertices by at most `r / 2`. -/
theorem exists_forall_exists_dist_lt {T : Set GHSpace} (hT : T.Finite) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, ∀ q ∈ T, ∀ f : Fin (n + 1) → q.Rep, ∃ i j, i ≠ j ∧ dist (f i) (f j) < r / 2 := by
  choose M hM using fun q : GHSpace ↦ exists_card_le_of_forall_le_dist q.Rep (half_pos hr)
  refine ⟨hT.toFinset.sup M, fun q hq f ↦ ?_⟩
  by_contra! h
  have h1 := hM q _ f h
  have h2 : M q ≤ hT.toFinset.sup M := Finset.le_sup (hT.mem_toFinset.2 hq)
  omega

/-- No neighborhood of a point of the Gromov–Hausdorff space is totally bounded. -/
theorem not_totallyBounded_of_mem_nhds {p : GHSpace} {U : Set GHSpace} (hU : U ∈ 𝓝 p) :
    ¬ TotallyBounded U := by
  intro hb
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨T, hT, hcover⟩ := Metric.totallyBounded_iff.1 hb (r / 4) (by positivity)
  obtain ⟨n, hn⟩ := exists_forall_exists_dist_lt hT hr
  let P := p.Rep × simplexVertices r n
  have hP : toGHSpace P ∈ U := hrU (mem_ball.2 (by
    have h := dist_prod_simplexVertices_le p.Rep hr.le n
    rw [GHSpace.toGHSpace_rep] at h
    linarith))
  obtain ⟨q, hq, hPq⟩ : ∃ q ∈ T, dist (toGHSpace P) q < r / 4 := by simpa using hcover hP
  obtain ⟨R, h1, -, h3⟩ := exists_correspondence P q.Rep
  rw [GHSpace.toGHSpace_rep] at h3
  choose f hf using h1
  let x₀ : p.Rep := Classical.arbitrary _
  obtain ⟨i, j, hij, h⟩ := hn q hq fun i ↦ f (x₀, ⟨_, i, rfl⟩)
  have h4 := (abs_le.1 (h3 _ (hf (x₀, ⟨_, i, rfl⟩)) _ (hf (x₀, ⟨_, j, rfl⟩)))).2
  dsimp only at h4
  rw [Prod.dist_eq, Subtype.dist_eq, dist_self, dist_single_single hr.le hij,
    max_eq_right hr.le] at h4
  linarith

/-- The Gromov–Hausdorff space is not locally compact. -/
theorem not_locallyCompactSpace : ¬ LocallyCompactSpace GHSpace := fun _ ↦ by
  obtain ⟨K, hK, hK'⟩ := exists_compact_mem_nhds (default : GHSpace)
  exact not_totallyBounded_of_mem_nhds hK' hK.totallyBounded

end TotallyBounded

section Connected

/-- The compact metric spaces that are isometric to a connected finite union of segments in the
space of bounded sequences. These are compact connected polyhedra of dimension at most one. -/
def IsSegmentGraph (X : Type u) [MetricSpace X] : Prop :=
  ConnectedSpace X ∧ ∃ (e : X → ℓ_infty_ℝ) (s : Finset (ℓ_infty_ℝ × ℓ_infty_ℝ)), Isometry e ∧
    range e = ⋃ x ∈ s, segment ℝ x.1 x.2

/-- A limit of connected compact metric spaces is connected. -/
theorem isClosed_connected : IsClosed {p : GHSpace | ConnectedSpace p.Rep} := by
  refine isClosed_of_closure_subset fun p hp ↦ ?_
  have : PreconnectedSpace p.Rep := by
    refine preconnectedSpace_iff_clopen.2 fun A hA ↦ ?_
    by_contra! h
    have hB : Aᶜ.Nonempty := nonempty_compl.2 h.2
    obtain ⟨δ, hδ, hsep⟩ := Metric.exists_pos_forall_lt_edist hA.1.isCompact
      hA.compl.1 disjoint_compl_right
    have hsep' (x) (hx : x ∈ A) (y) (hy : y ∈ Aᶜ) : (δ : ℝ) < dist x y := by
      have := hsep x hx y hy
      rw [edist_nndist, ENNReal.coe_lt_coe] at this
      exact_mod_cast this
    have hδ' : (0 : ℝ) < δ := hδ
    obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.1 hp (δ / 4) (by positivity)
    have hq : ConnectedSpace q.Rep := hq
    obtain ⟨R, h1, h2, h3⟩ := exists_correspondence p.Rep q.Rep
    rw [GHSpace.toGHSpace_rep, GHSpace.toGHSpace_rep] at h3
    let I (S : Set p.Rep) : Set q.Rep := {y | ∃ x ∈ S, (x, y) ∈ R}
    have hdist {y y' : q.Rep} (hy : y ∈ I A) (hy' : y' ∈ I Aᶜ) : (δ : ℝ) / 2 < dist y y' := by
      obtain ⟨x, hx, hxy⟩ := hy
      obtain ⟨x', hx', hxy'⟩ := hy'
      have h4 := (abs_le.1 (h3 _ hxy _ hxy')).2
      have h5 := hsep' x hx x' hx'
      dsimp only at h4
      linarith
    have hor (y : q.Rep) : y ∈ I A ∨ y ∈ I Aᶜ := by
      obtain ⟨x, hx⟩ := h2 y
      by_cases h : x ∈ A
      exacts [.inl ⟨x, h, hx⟩, .inr ⟨x, h, hx⟩]
    have hopen : IsClopen (I A) := by
      have hcompl : (I A)ᶜ = I Aᶜ := by
        ext y
        refine ⟨(hor y).resolve_left, fun h h' ↦ ?_⟩
        have := hdist h' h
        rw [dist_self] at this
        linarith
      refine ⟨⟨?_⟩, ?_⟩
      · rw [hcompl]
        refine Metric.isOpen_iff.2 fun y hy ↦ ⟨δ / 2, by positivity, fun z hz ↦ ?_⟩
        refine (hor z).resolve_left fun h ↦ ?_
        exact (hdist h hy).not_gt (mem_ball.1 hz)
      · refine Metric.isOpen_iff.2 fun y hy ↦ ⟨δ / 2, by positivity, fun z hz ↦ ?_⟩
        refine (hor z).resolve_right fun h ↦ ?_
        exact (hdist hy h).not_gt (mem_ball'.1 hz)
    obtain ⟨x, hx⟩ := h.1
    obtain ⟨y, hy⟩ := h1 x
    obtain ⟨x', hx'⟩ := hB
    obtain ⟨y', hy'⟩ := h1 x'
    have huniv := hopen.eq_univ ⟨y, x, hx, hy⟩
    have := hdist (huniv.symm ▸ mem_univ y' : y' ∈ I A) ⟨x', hx', hy'⟩
    rw [dist_self] at this
    linarith
  exact ConnectedSpace.mk inferInstance

/-- Every connected compact subset of the space of bounded sequences has Hausdorff distance at most
`2ε` from a connected finite union of segments. -/
theorem exists_segments {K : Set ℓ_infty_ℝ} (hK : IsCompact K) (hconn : IsConnected K) {ε : ℝ}
    (hε : 0 < ε) : ∃ s : Finset (ℓ_infty_ℝ × ℓ_infty_ℝ),
      IsConnected (⋃ x ∈ s, segment ℝ x.1 x.2) ∧
      hausdorffDist K (⋃ x ∈ s, segment ℝ x.1 x.2) ≤ 2 * ε := by
  classical
  obtain ⟨t, htK, ht, hcover⟩ := finite_cover_balls_of_compact hK hε
  have hnet (x) (hx : x ∈ K) : ∃ y ∈ t, dist x y < ε := by simpa using hcover hx
  let s : Finset (ℓ_infty_ℝ × ℓ_infty_ℝ) :=
    (ht.toFinset ×ˢ ht.toFinset).filter fun x ↦ dist x.1 x.2 < 2 * ε
  let L : Set ℓ_infty_ℝ := ⋃ x ∈ s, segment ℝ x.1 x.2
  have hs {x y} (hx : x ∈ t) (hy : y ∈ t) (h : dist x y < 2 * ε) : segment ℝ x y ⊆ L :=
    subset_biUnion_of_mem (u := fun z : ℓ_infty_ℝ × ℓ_infty_ℝ ↦ segment ℝ z.1 z.2)
      (show (x, y) ∈ s by simp [s, hx, hy, h])
  have hL {z} (hz : z ∈ L) : ∃ x ∈ t, ∃ y ∈ t, dist x y < 2 * ε ∧ z ∈ segment ℝ x y := by
    simp only [L, mem_iUnion] at hz
    obtain ⟨⟨x, y⟩, hxy, hz⟩ := hz
    simp only [s, Finset.mem_filter, Finset.mem_product, Finite.mem_toFinset] at hxy
    exact ⟨x, hxy.1.1, y, hxy.1.2, hxy.2, hz⟩
  have htL : t ⊆ L := fun x hx ↦ hs hx hx (by simpa using hε) (left_mem_segment ℝ x x)
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  obtain ⟨y₀, hy₀, -⟩ := hnet x₀ hx₀
  let C := connectedComponentIn L y₀
  have hC : IsPreconnected C := isPreconnected_connectedComponentIn
  have hstep {x y} (hx : x ∈ t) (hy : y ∈ t) (h : dist x y < 2 * ε) (hxC : x ∈ C) :
      segment ℝ x y ⊆ C := by
    have h1 : C = connectedComponentIn L x := connectedComponentIn_eq hxC
    rw [h1]
    exact (convex_segment x y).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ x y) (hs hx hy h)
  -- The points of `K` close to the vertices in the component `C`, and the other ones.
  have hall : ∀ y ∈ t, y ∈ C := by
    by_contra! h
    obtain ⟨y₁, hy₁, hy₁C⟩ := h
    let U (P : ℓ_infty_ℝ → Prop) : Set ℓ_infty_ℝ := ⋃ y ∈ {y | y ∈ t ∧ P y}, ball y ε
    have hU (P) : IsOpen (U P) := isOpen_biUnion fun _ _ ↦ isOpen_ball
    obtain ⟨z, -, hz1, hz2⟩ := hconn.isPreconnected (U (· ∈ C)) (U (· ∉ C)) (hU _) (hU _)
      (fun x hx ↦ by
        obtain ⟨y, hy, hxy⟩ := hnet x hx
        by_cases h : y ∈ C
        · exact .inl (mem_biUnion (show y ∈ {y | y ∈ t ∧ y ∈ C} from ⟨hy, h⟩) hxy)
        · exact .inr (mem_biUnion (show y ∈ {y | y ∈ t ∧ y ∉ C} from ⟨hy, h⟩) hxy))
      ⟨y₀, htK hy₀, mem_biUnion (show y₀ ∈ {y | y ∈ t ∧ y ∈ C} from
        ⟨hy₀, mem_connectedComponentIn (htL hy₀)⟩) (mem_ball_self hε)⟩
      ⟨y₁, htK hy₁, mem_biUnion (show y₁ ∈ {y | y ∈ t ∧ y ∉ C} from ⟨hy₁, hy₁C⟩)
        (mem_ball_self hε)⟩
    simp only [U, mem_iUnion, mem_ofPred_eq] at hz1 hz2
    obtain ⟨a, ⟨ha, haC⟩, hza⟩ := hz1
    obtain ⟨b, ⟨hb, hbC⟩, hzb⟩ := hz2
    rw [mem_ball] at hza hzb
    have hab : dist a b < 2 * ε := by linarith [dist_triangle_left a b z]
    exact hbC (hstep ha hb hab haC (right_mem_segment ℝ a b))
  have hLC : L = C := by
    refine Subset.antisymm (fun z hz ↦ ?_) (connectedComponentIn_subset L y₀)
    obtain ⟨x, hx, y, hy, hxy, hz⟩ := hL hz
    exact hstep hx hy hxy (hall x hx) hz
  refine ⟨s, ⟨⟨y₀, htL hy₀⟩, ?_⟩, ?_⟩
  · change IsPreconnected L
    rw [hLC]
    exact hC
  · refine hausdorffDist_le_of_mem_dist (by positivity) (fun x hx ↦ ?_) fun z hz ↦ ?_
    · obtain ⟨y, hy, hxy⟩ := hnet x hx
      exact ⟨y, htL hy, by linarith⟩
    · obtain ⟨x, hx, y, hy, hxy, hz⟩ := hL hz
      refine ⟨x, htK hx, ?_⟩
      have h1 := dist_add_dist_of_mem_segment hz
      rw [dist_comm z x]
      linarith [dist_nonneg (x := z) (y := y)]

/-- The closure of the set of connected finite graphs with straight edges is the set of connected
compact metric spaces. In particular, compact connected polyhedra are dense in this set. -/
theorem closure_graphs :
    closure {p : GHSpace | IsSegmentGraph p.Rep} = {p : GHSpace | ConnectedSpace p.Rep} := by
  refine Subset.antisymm (closure_minimal (fun p hp ↦ hp.1) isClosed_connected) fun p hp ↦ ?_
  have hp : ConnectedSpace p.Rep := hp
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  let k := kuratowskiEmbedding p.Rep
  have hk : Isometry k := kuratowskiEmbedding.isometry _
  obtain ⟨s, hs, hdist⟩ := exists_segments (isCompact_range hk.continuous)
    (isConnected_range hk.continuous) (ε := ε / 4) (by positivity)
  let L : Set ℓ_infty_ℝ := ⋃ x ∈ s, segment ℝ x.1 x.2
  have hLc : IsCompact L := s.isCompact_biUnion fun x _ ↦ by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (AffineMap.lineMap_continuous)
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
  have : ConnectedSpace L := isConnected_iff_connectedSpace.1 hs
  refine ⟨toGHSpace L, ?_, ?_⟩
  · obtain ⟨e⟩ := nonempty_isometryEquiv_rep (X := L)
    refine ⟨e.symm.surjective.connectedSpace e.symm.continuous, Subtype.val ∘ e, s,
      isometry_subtype_coe.comp e.isometry, ?_⟩
    rw [e.surjective.range_comp, Subtype.range_coe]
  · have h : dist (toGHSpace p.Rep) (toGHSpace L) ≤ hausdorffDist (range k) (range Subtype.val) :=
      ghDist_le_hausdorffDist hk isometry_subtype_coe
    rw [Subtype.range_coe, GHSpace.toGHSpace_rep] at h
    linarith

end Connected

section Cube

/-- The number `4⁻ⁿ (1 + a / 8)`. -/
def cubePoint (n : ℕ) (a : ℝ) : ℝ := (1 / 4) ^ n * (1 + a / 8)

/-- The set `{0} ∪ {4⁻ⁿ (1 + aₙ / 8) | n ∈ ℕ}` of real numbers. -/
def cubeSet (a : ℕ → unitInterval) : Set ℝ := insert 0 (range fun n ↦ cubePoint n (a n))

theorem cubePoint_mem (n : ℕ) (a : unitInterval) :
    (1 / 4 : ℝ) ^ n ≤ cubePoint n a ∧ cubePoint n a ≤ (1 / 4) ^ n * (9 / 8) := by
  have h : (0 : ℝ) < (1 / 4) ^ n := by positivity
  have h1 := a.2.1
  have h2 := a.2.2
  constructor <;> unfold cubePoint <;> nlinarith

theorem cubePoint_pos (n : ℕ) (a : unitInterval) : 0 < cubePoint n a :=
  (by positivity : (0 : ℝ) < (1 / 4) ^ n).trans_le (cubePoint_mem n a).1

/-- Points with different indices are far from each other. -/
theorem half_lt_abs_sub_cubePoint {n m : ℕ} (h : n ≠ m) (a b : unitInterval) :
    (1 / 4 : ℝ) ^ n / 2 < |cubePoint n a - cubePoint m b| := by
  have h1 := cubePoint_mem n a
  have h2 := cubePoint_mem m b
  have hn : (0 : ℝ) < (1 / 4) ^ n := by positivity
  rcases lt_or_gt_of_ne h with h | h
  · have h3 : (1 / 4 : ℝ) ^ m ≤ (1 / 4) ^ n / 4 := by
      calc (1 / 4 : ℝ) ^ m ≤ (1 / 4) ^ (n + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) h
        _ = _ := by ring
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · have h3 : (1 / 4 : ℝ) ^ n ≤ (1 / 4) ^ m / 4 := by
      calc (1 / 4 : ℝ) ^ n ≤ (1 / 4) ^ (m + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) h
        _ = _ := by ring
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

theorem tendsto_cubePoint (a : ℕ → unitInterval) :
    Tendsto (fun n ↦ cubePoint n (a n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero (fun n ↦ (cubePoint_pos n _).le) (fun n ↦ (cubePoint_mem n _).2) ?_
  simpa using h.mul_const (9 / 8)

instance (a : ℕ → unitInterval) : CompactSpace (cubeSet a) :=
  isCompact_iff_compactSpace.1 (tendsto_cubePoint a).isCompact_insert_range

instance (a : ℕ → unitInterval) : Nonempty (cubeSet a) := ⟨⟨0, .inl rfl⟩⟩

/-- An isometry between two of the sets fixes the point zero. -/
theorem cubeSet_isometry_zero {a b : ℕ → unitInterval} (e : cubeSet a ≃ᵢ cubeSet b) :
    (e ⟨0, .inl rfl⟩ : ℝ) = 0 := by
  by_contra hne
  obtain ⟨n, hn⟩ : ∃ n, cubePoint n (b n) = e ⟨0, .inl rfl⟩ := (e ⟨0, .inl rfl⟩).2.resolve_left hne
  have hev := (tendsto_cubePoint a).eventually_lt_const
    (show (0 : ℝ) < (1 / 4) ^ n / 2 by positivity)
  obtain ⟨m, hm⟩ := hev.exists
  let x : cubeSet a := ⟨cubePoint m (a m), .inr ⟨m, rfl⟩⟩
  have hd : |cubePoint n (b n) - e x| = cubePoint m (a m) := by
    rw [hn, ← Real.dist_eq, ← Subtype.dist_eq, e.dist_eq, Subtype.dist_eq, Real.dist_eq, zero_sub,
      abs_neg, abs_of_pos (cubePoint_pos m _)]
  have hpos := cubePoint_pos m (a m)
  rcases (e x).2 with h | ⟨l, hl⟩
  · rw [h, sub_zero, abs_of_pos (cubePoint_pos n _)] at hd
    have := (cubePoint_mem n (b n)).1
    have h4 : (0 : ℝ) < (1 / 4) ^ n := by positivity
    linarith
  · dsimp only at hl
    rcases eq_or_ne n l with rfl | hnl
    · rw [← hl, sub_self, abs_zero] at hd
      linarith
    · rw [← hl] at hd
      linarith [half_lt_abs_sub_cubePoint hnl (b n) (b l)]

/-- The Hilbert cube embeds topologically in the Gromov–Hausdorff space. In particular, this space
is infinite-dimensional. -/
theorem exists_isEmbedding_cube :
    ∃ f : (ℕ → unitInterval) → GHSpace, IsEmbedding f := by
  refine ⟨fun a ↦ toGHSpace (cubeSet a), (Continuous.isClosedEmbedding ?_ ?_).isEmbedding⟩
  · refine Metric.continuous_iff'.2 fun a ε hε ↦ ?_
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 4 : ℝ) ^ N < ε / 2 :=
      exists_pow_lt_of_lt_one (by positivity) (by norm_num)
    have hev : ∀ᶠ b : ℕ → unitInterval in 𝓝 a, ∀ n ∈ Finset.range N, |(b n : ℝ) - a n| < ε / 2 := by
      refine (Finset.eventually_all _).2 fun n _ ↦ ?_
      have hc : Continuous fun b : ℕ → unitInterval ↦ |(b n : ℝ) - a n| := by fun_prop
      exact (hc.tendsto a).eventually_lt_const (by simpa using half_pos hε)
    refine hev.mono fun b hb ↦ ?_
    have hpt (n : ℕ) : |cubePoint n (b n) - cubePoint n (a n)| ≤ ε / 2 := by
      have h0 : (0 : ℝ) < (1 / 4) ^ n := by positivity
      have h1 : cubePoint n (b n) - cubePoint n (a n) = (1 / 4) ^ n * ((b n : ℝ) - a n) / 8 := by
        unfold cubePoint; ring
      rw [h1, abs_div, abs_mul, abs_of_pos h0, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have h3 : |(b n : ℝ) - a n| ≤ 1 := abs_le.2
        ⟨by linarith [(b n).2.1, (a n).2.2], by linarith [(b n).2.2, (a n).2.1]⟩
      have h4 := abs_nonneg ((b n : ℝ) - a n)
      rcases lt_or_ge n N with h | h
      · have h2 := (hb n (Finset.mem_range.2 h)).le
        have h5 : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      · have h2 : (1 / 4 : ℝ) ^ n ≤ (1 / 4) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h
        nlinarith
    let c (a : ℕ → unitInterval) (i : Option ℕ) : cubeSet a :=
      i.elim ⟨0, .inl rfl⟩ fun n ↦ ⟨cubePoint n (a n), .inr ⟨n, rfl⟩⟩
    have hc (a) : Function.Surjective (c a) := by
      rintro ⟨_, rfl | ⟨n, rfl⟩⟩
      exacts [⟨none, rfl⟩, ⟨some n, rfl⟩]
    have hcd (i) : |(c b i : ℝ) - c a i| ≤ ε / 2 := by
      rcases i with - | n
      · simpa [c] using (half_pos hε).le
      · exact hpt n
    have h := dist_toGHSpace_le (hc b) (hc a) (ε := ε) fun i j ↦ by
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      calc _ ≤ |((c b i : ℝ) - c b j) - ((c a i : ℝ) - c a j)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |((c b i : ℝ) - c a i) - ((c b j : ℝ) - c a j)| := by congr 1; ring
        _ ≤ |(c b i : ℝ) - c a i| + |(c b j : ℝ) - c a j| := abs_sub _ _
        _ ≤ ε := by linarith [hcd i, hcd j]
    linarith
  · intro a b hab
    obtain ⟨e⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 hab
    have h0 := cubeSet_isometry_zero e
    funext n
    let x : cubeSet a := ⟨cubePoint n (a n), .inr ⟨n, rfl⟩⟩
    have hd : |(e x : ℝ)| = cubePoint n (a n) := by
      have h := e.dist_eq x ⟨0, .inl rfl⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, h0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_pos (cubePoint_pos n _)] at h
      exact h
    rcases (e x).2 with h | ⟨m, hm⟩
    · rw [h, abs_zero] at hd
      exact absurd hd (cubePoint_pos n _).ne
    · dsimp only at hm
      rw [← hm, abs_of_pos (cubePoint_pos m _)] at hd
      rcases eq_or_ne n m with rfl | hnm
      · have h4 : (0 : ℝ) < (1 / 4) ^ n := by positivity
        unfold cubePoint at hd
        have := mul_left_cancel₀ h4.ne' hd
        exact Subtype.ext (by linarith)
      · have h5 := half_lt_abs_sub_cubePoint hnm (a n) (b m)
        rw [hd, sub_self, abs_zero] at h5
        have h4 : (0 : ℝ) < (1 / 4) ^ n := by positivity
        linarith

end Cube

end TopComb.GHSpace
