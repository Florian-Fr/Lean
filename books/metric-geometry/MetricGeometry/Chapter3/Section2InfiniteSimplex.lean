module

public import TopComb.PolyhedralSpaces.InfiniteCube
public import TopComb.PolyhedralSpaces.SimplicialMetrics

/-!
# Chapter 3, Section 2: the infinite-dimensional simplex

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Exercise 3.2.8, p. 70.

The infinite-dimensional simplex with the set of vertices `V` consists of the finitely supported
families `x : V → [0, 1]` with the sum `1`. This is the realization of the simplicial complex `⊤` of
all nonempty finite sets of vertices. Each finite set of vertices spans a regular Euclidean simplex
with edges of length `√2`, so that the cells are the Euclidean simplices `Δⁿ`, one isometry type for
each dimension, and they are glued along common faces. The metric that comes from the gluing is the
Euclidean metric.
-/

@[expose] public section

open Set Real TauCeti AbstractSimplicialComplex TopComb.PolyhedralSpaces
open scoped ENNReal

namespace MetricGeometry

/-- There is a regular simplex in `ℝⁿ` with edges of length `√2`. -/
theorem exists_affineBasis_dist_eq_sqrt_two (n : ℕ) :
    ∃ b : AffineBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n)),
      ∀ i j, i ≠ j → dist (b i) (b j) = √2 := by
  let e : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun i => EuclideanSpace.single i 1
  have he : AffineIndependent ℝ e := by
    have := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.linearIndependent.affineIndependent
    convert this using 1
    ext i : 1
    simp [e]
  let W := vectorSpan ℝ (range e)
  have hW : Module.finrank ℝ W = n := he.finrank_vectorSpan (by simp)
  let c : Fin (n + 1) → W := fun i =>
    ⟨e i -ᵥ e 0, vsub_mem_vectorSpan ℝ (mem_range_self i) (mem_range_self 0)⟩
  have hc : AffineIndependent ℝ c := by
    let f : W →ᵃ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      W.subtype.toAffineMap + AffineMap.const ℝ W (e 0)
    refine AffineIndependent.of_comp f ?_
    convert he using 1
    ext i : 1
    simp [f, c]
  let g : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr
  have hg : AffineIndependent ℝ (g ∘ c) :=
    hc.map' g.toLinearEquiv.toLinearMap.toAffineMap g.injective
  refine ⟨⟨g ∘ c, hg, ?_⟩, fun i j hij => ?_⟩
  · rw [hg.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  · change dist (g (c i)) (g (c j)) = √2
    rw [g.dist_map, Subtype.dist_eq]
    change dist (e i - e 0) (e j - e 0) = _
    have h1 : inner ℝ (e i) (e j) = 0 := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
      exact Pi.single_eq_of_ne hij 1
    have h2 := norm_sub_sq_real (e i) (e j)
    rw [h1] at h2
    rw [dist_sub_right, dist_eq_norm, eq_comm, sqrt_eq_iff_mul_self_eq two_pos.le (norm_nonneg _),
      ← pow_two, h2]
    norm_num [e]

namespace InfiniteSimplex

/-- A regular simplex in `ℝⁿ` with edges of length `√2`. -/
noncomputable def simplexBasis (n : ℕ) : AffineBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (exists_affineBasis_dist_eq_sqrt_two n).choose

theorem dist_simplexBasis (n : ℕ) {i j : Fin (n + 1)} (h : i ≠ j) :
    dist (simplexBasis n i) (simplexBasis n j) = √2 :=
  (exists_affineBasis_dist_eq_sqrt_two n).choose_spec i j h

open scoped Classical in
/-- The lengths of the edges. -/
noncomputable def edgeLength {V : Type*} (v w : V) : ℝ := if v = w then 0 else √2

variable (V : Type*)

/-- Each nonempty finite set of vertices spans a cell. -/
theorem exists_edgeCell (σ : Finset V) (hσ : σ ∈ (⊤ : AbstractSimplicialComplex V)) :
    ∃ (n : ℕ) (a : EdgeCell (⊤ : AbstractSimplicialComplex V) edgeLength simplexBasis n),
      (σ : Set V) = range a.toFun := by
  classical
  have h0 : σ.Nonempty := hσ
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0.card_pos.ne'
  let f := (σ.equivFinOfCardEq hn).symm
  have hf : Function.Injective fun i => (f i : V) :=
    Subtype.val_injective.comp f.injective
  refine ⟨n, ⟨fun i => f i, hf, ?_, fun i j => ?_⟩, ?_⟩
  · exact (Finset.univ_nonempty.image _ : (Finset.univ.image fun i => (f i : V)).Nonempty)
  · by_cases h : i = j
    · rw [h, dist_self, edgeLength, ite_eq_left rfl]
    · rw [dist_simplexBasis n h, edgeLength, ite_eq_right fun h' => h (hf h')]
  · ext v
    exact ⟨fun hv => ⟨f.symm ⟨v, hv⟩, by simp⟩, by rintro ⟨i, rfl⟩; exact (f i).2⟩

/-- The **infinite-dimensional simplex** with the vertices `V`, as a space glued from the regular
Euclidean simplices with edges of length `√2`. -/
noncomputable def atlas : CellAtlas (Realization (⊤ : AbstractSimplicialComplex V))
    (fun n => convexHull ℝ (range (simplexBasis n)))
    (EdgeCell (⊤ : AbstractSimplicialComplex V) edgeLength simplexBasis) :=
  edgeAtlas _ _ _ (exists_edgeCell V)

variable {V}

/-- The points are the finitely supported families of nonnegative numbers with the sum `1`. -/
theorem mem_iff {x : V →₀ ℝ} :
    x ∈ (standardGeometricComplex (⊤ : AbstractSimplicialComplex V)).space ↔
      (∀ v, 0 ≤ x v) ∧ (x.sum fun _ r => r) = 1 := by
  rw [mem_standardGeometricComplex_space_iff]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Finsupp.support_nonempty_iff.2 fun h0 => ?_⟩⟩
  have := h.2
  rw [h0, Finsupp.sum_zero_index] at this
  exact zero_ne_one this

variable (V) in
/-- The metric that comes from the gluing. -/
@[reducible]
noncomputable def pseudoEMetricSpace :
    PseudoEMetricSpace (Realization (⊤ : AbstractSimplicialComplex V)) :=
  inferInstanceAs (PseudoEMetricSpace (atlas V).Space)

/-- The distance of the points `x` and `y` is their Euclidean distance. -/
theorem edist_eq (x y : (atlas V).Space) {S : Finset V} (hx : x.1.support ⊆ S)
    (hy : y.1.support ⊆ S) :
    edist x y = ENNReal.ofReal √(∑ v ∈ S, (x.1 v - y.1 v) ^ 2) := by
  classical
  let := pseudoEMetricSpace V
  have hG : (atlas V).IsGlued := fun _ _ => rfl
  -- a cell on a given finite set of vertices
  have hcell (S : Finset V) (hS : S.Nonempty) := exists_edgeCell V S hS
  have hrange {n m : ℕ} (a : EdgeCell (⊤ : AbstractSimplicialComplex V) edgeLength simplexBasis n)
      (c : EdgeCell (⊤ : AbstractSimplicialComplex V) edgeLength simplexBasis m)
      (h : range a.toFun ⊆ range c.toFun) :
      range ((atlas V).chart a) ⊆ range ((atlas V).chart c) := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq, hqp⟩ := c.exists_coords_eq (a.coords_mem p.2)
      ((a.support_coords_subset p.1).trans h)
    exact ⟨⟨q, hq⟩, Subtype.ext hqp⟩
  have hdir ⦃s t : ℕ⦄
      (a : EdgeCell (⊤ : AbstractSimplicialComplex V) edgeLength simplexBasis s)
      (b : EdgeCell (⊤ : AbstractSimplicialComplex V) edgeLength simplexBasis t) :
      ∃ (r : ℕ) (c : EdgeCell (⊤ : AbstractSimplicialComplex V) edgeLength simplexBasis r),
        range ((atlas V).chart a) ⊆ range ((atlas V).chart c) ∧
          range ((atlas V).chart b) ⊆ range ((atlas V).chart c) := by
    obtain ⟨r, c, hc⟩ := hcell (Finset.univ.image a.toFun ∪ Finset.univ.image b.toFun)
      ((Finset.univ_nonempty.image _).mono Finset.subset_union_left)
    have hc : range a.toFun ∪ range b.toFun = range c.toFun := by simpa using hc
    exact ⟨r, c, hrange a c (hc ▸ subset_union_left), hrange b c (hc ▸ subset_union_right)⟩
  have sum_eq (z : (atlas V).Space) {S : Finset V} (h : z.1.support ⊆ S) :
      ∑ v ∈ S, z.1 v = 1 := by
    rw [← (mem_iff.1 z.2).2, Finsupp.sum]
    exact (Finset.sum_subset h fun v _ hv => Finsupp.notMem_support_iff.1 hv).symm
  have hS0 : S.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.2 fun h => ?_
    have := sum_eq x hx
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨n, c, hc⟩ := hcell S hS0
  obtain ⟨p, hp, hpx⟩ := c.exists_coords_eq x.2 (hc ▸ Finset.coe_subset.2 hx)
  obtain ⟨q, hq, hqy⟩ := c.exists_coords_eq y.2 (hc ▸ Finset.coe_subset.2 hy)
  refine (hG.edist_eq_of_directed hdir (a := c) ⟨hp, Subtype.ext hpx⟩
    ⟨hq, Subtype.ext hqy⟩).trans (congrArg _ ?_)
  rw [eq_comm, sqrt_eq_iff_mul_self_eq (Finset.sum_nonneg fun _ _ => sq_nonneg _) dist_nonneg,
    ← pow_two, c.dist_sq p q hc.ge, hpx, hqy]
  set d : V → ℝ := fun v => x.1 v - y.1 v
  have hd : ∑ v ∈ S, d v = 0 := by
    rw [Finset.sum_sub_distrib, sum_eq x hx, sum_eq y hy, sub_self]
  have key (v : V) (hv : v ∈ S) :
      ∑ w ∈ S, d v * d w * edgeLength v w ^ 2 = -2 * d v ^ 2 := by
    have h1 (w : V) : d v * d w * edgeLength v w ^ 2 =
        2 * d v * d w - if v = w then 2 * d v * d w else 0 := by
      rw [edgeLength]
      split_ifs
      · ring
      · rw [sq_sqrt two_pos.le]; ring
    simp only [h1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hd, Finset.sum_ite_eq, ite_eq_left hv]
    ring
  change ∑ v ∈ S, d v ^ 2 = -(∑ v ∈ S, ∑ w ∈ S, d v * d w * edgeLength v w ^ 2) / 2
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum]
  ring

end InfiniteSimplex

open InfiniteSimplex

/-- **Exercise 3.2.8** (p. 70): the infinite-dimensional simplex. The finitely supported families of
nonnegative numbers `x v`, `v ∈ V`, with the sum `1` form a polyhedral space that is glued from
regular Euclidean simplices, namely one simplex for each numbering of a nonempty finite set of
vertices. The intersection of two of the simplices is empty or a common face. If `V` is infinite,
then there are simplices of all dimensions. The metric is the Euclidean one. -/
theorem exercise_3_2_8 (V : Type*) [Infinite V] :
    (∀ x : V →₀ ℝ, x ∈ (standardGeometricComplex (⊤ : AbstractSimplicialComplex V)).space ↔
      (∀ v, 0 ≤ x v) ∧ (x.sum fun _ r => r) = 1) ∧
    (atlas V).IsSimplicial ∧ (∃ H, (atlas V).IsPolyhedral 0 H) ∧
    (∀ n, Nonempty (EdgeCell (⊤ : AbstractSimplicialComplex V) edgeLength simplexBasis n)) ∧
    ∀ (x y : (atlas V).Space) (S : Finset V), x.1.support ⊆ S → y.1.support ⊆ S →
      edist x y = ENNReal.ofReal √(∑ v ∈ S, (x.1 v - y.1 v) ^ 2) := by
  classical
  have h : (atlas V).IsSimplicial := isSimplicial_edgeAtlas _
  refine ⟨fun x => mem_iff, h, h.exists_isPolyhedral, fun n => ?_, fun x y S => edist_eq x y⟩
  let f := (Fin.valEmbedding (n := n + 1)).trans (Infinite.natEmbedding V)
  refine ⟨f, f.injective, ?_, fun i j => ?_⟩
  · exact (Finset.univ_nonempty.image _ : (Finset.univ.image f).Nonempty)
  · by_cases h : i = j
    · rw [h, dist_self, edgeLength, ite_eq_left rfl]
    · rw [dist_simplexBasis n h, edgeLength, ite_eq_right fun h' => h (f.injective h')]

end MetricGeometry
