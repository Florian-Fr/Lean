module

public import TopComb.Combinatorics.UniqueDisjointness
public import TopComb.Polytopes.ExtensionComplexity

/-!
# The extension complexity of the correlation polytope

The correlation polytope `COR(n) ⊆ ℝ^{n × n}` is the convex hull of the matrices `x xᵀ` for
`x ∈ {0, 1}^n`. Every polyhedron, bounded or not, that is mapped onto `COR(n)` by an affine map has
at least `(3/2)^n` facets.

For a set `a` the quadratic polynomial `(∑_{i ∈ a} x_i - 1)²` gives a linear inequality that is
valid for `COR(n)` and tight at the vertex of `b` if and only if `|a ∩ b| = 1`. A facet `G` of a
polyhedron `Q` over `COR(n)` gives the rectangle of all `(a, b)` such that `G` contains the part of
`Q` over the face of `a`, and does not contain the part of `Q` over the vertex of `b`. These
rectangles cover the pairs of disjoint sets and contain no pair with `|a ∩ b| = 1`.

* `TopComb.Polytopes.correlationPolytope`: the polytope `COR(n)`.
* `TopComb.Polytopes.exists_isFace_correlationPolytope`: the face of a set `a`.
* `TopComb.Polytopes.isRectangleCovering_facets`: the covering given by the facets.
* `TopComb.Polytopes.le_ncard_facets_of_image_eq_correlationPolytope`: the bound for polyhedra.
* `TopComb.Polytopes.le_extensionComplexity_correlationPolytope`: the extension complexity of
  `COR(n)` is at least `(3/2)^n`.

For `n = 0` the polytope is a point; a point has no facet in the sense of `Convex.IsFacet`, so that
the bound is stated for `n ≥ 1`.

## References

* V. Kaibel, S. Weltge, *A Short Proof that the Extension Complexity of the Correlation Polytope
  Grows Exponentially*, arXiv:1307.3543.
-/

@[expose] public section

open Set Convex Filter Topology TopComb.UniqueDisjointness

namespace TopComb.Polytopes

variable {n : ℕ}

/-- The vertex of the correlation polytope given by a set `b`: the matrix with entry `1` at `(i, j)`
if `i` and `j` are in `b`, and `0` otherwise. -/
def correlationVertex (b : Finset (Fin n)) : Fin n × Fin n → ℝ :=
  fun ij => if ij.1 ∈ b ∧ ij.2 ∈ b then 1 else 0

/-- **The correlation polytope** `COR(n)`: the convex hull of the matrices `x xᵀ`, `x ∈ {0, 1}^n`.
-/
def correlationPolytope (n : ℕ) : Set (Fin n × Fin n → ℝ) :=
  convexHull ℝ {y | ∃ x : Fin n → ℝ, (∀ i, x i = 0 ∨ x i = 1) ∧ ∀ i j, y (i, j) = x i * x j}

theorem setOf_eq_range_correlationVertex :
    {y : Fin n × Fin n → ℝ | ∃ x : Fin n → ℝ, (∀ i, x i = 0 ∨ x i = 1) ∧
      ∀ i j, y (i, j) = x i * x j} = range correlationVertex := by
  classical
  ext y
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨Finset.univ.filter fun i => x i = 1, ?_⟩
    ext ⟨i, j⟩
    rw [hy]
    rcases hx i with hi | hi <;> rcases hx j with hj | hj <;> simp [correlationVertex, hi, hj]
  · rintro ⟨b, rfl⟩
    refine ⟨fun i => if i ∈ b then 1 else 0, fun i => (ite_eq_or_eq _ _ _).symm, fun i j => ?_⟩
    by_cases hi : i ∈ b <;> by_cases hj : j ∈ b <;> simp [correlationVertex, hi, hj]

theorem correlationPolytope_eq :
    correlationPolytope n = convexHull ℝ (range correlationVertex) := by
  rw [correlationPolytope, setOf_eq_range_correlationVertex]

theorem correlationVertex_mem (b : Finset (Fin n)) :
    correlationVertex b ∈ correlationPolytope n := by
  rw [correlationPolytope_eq]
  exact subset_convexHull ℝ _ (mem_range_self b)

theorem isPolytope_correlationPolytope (n : ℕ) : IsPolytope (correlationPolytope n) :=
  ⟨(finite_range correlationVertex).toFinset, by
    rw [Finite.coe_toFinset, correlationPolytope_eq]⟩

/-- An affine functional that is nonnegative at the vertices is nonnegative on the polytope. -/
theorem nonneg_of_mem_correlationPolytope (g : (Fin n × Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hg : ∀ b, 0 ≤ g (correlationVertex b)) {y : Fin n × Fin n → ℝ}
    (hy : y ∈ correlationPolytope n) : 0 ≤ g y := by
  rw [correlationPolytope_eq] at hy
  exact convexHull_min (t := g ⁻¹' Ici 0) (range_subset_iff.2 hg)
    ((convex_Ici (0 : ℝ)).affine_preimage g) hy

/-- The affine functional `∑_{i, j ∈ a} y_{ij} - 2 ∑_{i ∈ a} y_{ii} + 1` that arises from the
polynomial `(∑_{i ∈ a} x_i - 1)²`. -/
noncomputable def correlationFunctional (a : Finset (Fin n)) : (Fin n × Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  (∑ i ∈ a, ∑ j ∈ a, LinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin n => ℝ) (i, j) -
    (2 : ℝ) • ∑ i ∈ a, LinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin n => ℝ) (i, i)).toAffineMap
    + AffineMap.const ℝ _ 1

theorem correlationFunctional_apply (a : Finset (Fin n)) (y : Fin n × Fin n → ℝ) :
    correlationFunctional a y = ∑ i ∈ a, ∑ j ∈ a, y (i, j) - 2 * ∑ i ∈ a, y (i, i) + 1 := by
  simp [correlationFunctional]

theorem correlationFunctional_correlationVertex (a b : Finset (Fin n)) :
    correlationFunctional a (correlationVertex b) = (((a ∩ b).card : ℝ) - 1) ^ 2 := by
  have h1 : ∑ i ∈ a, (if i ∈ b then (1 : ℝ) else 0) = (a ∩ b).card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
    simp
  have h2 : ∑ i ∈ a, ∑ j ∈ a, correlationVertex b (i, j) = ((a ∩ b).card : ℝ) ^ 2 := by
    rw [sq, ← h1, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : i ∈ b <;> by_cases hj : j ∈ b <;> simp [correlationVertex, hi, hj]
  have h3 : ∑ i ∈ a, correlationVertex b (i, i) = (a ∩ b).card := by
    rw [← h1]
    simp [correlationVertex]
  rw [correlationFunctional_apply, h2, h3]
  ring

theorem correlationFunctional_nonneg (a : Finset (Fin n)) {y : Fin n × Fin n → ℝ}
    (hy : y ∈ correlationPolytope n) : 0 ≤ correlationFunctional a y :=
  nonneg_of_mem_correlationPolytope _
    (fun b => by rw [correlationFunctional_correlationVertex]; positivity) hy

theorem correlationFunctional_correlationVertex_eq_zero {a b : Finset (Fin n)} :
    correlationFunctional a (correlationVertex b) = 0 ↔ (a ∩ b).card = 1 := by
  rw [correlationFunctional_correlationVertex, sq_eq_zero_iff, sub_eq_zero]
  exact_mod_cast Iff.rfl

/-- The face of `COR(n)` that is given by a set `a`. -/
def correlationFace (a : Finset (Fin n)) : Set (Fin n × Fin n → ℝ) :=
  {y ∈ correlationPolytope n | correlationFunctional a y = 0}

theorem correlationVertex_mem_correlationFace {a b : Finset (Fin n)} :
    correlationVertex b ∈ correlationFace a ↔ (a ∩ b).card = 1 :=
  ⟨fun h => correlationFunctional_correlationVertex_eq_zero.1 h.2,
    fun h => ⟨correlationVertex_mem b, correlationFunctional_correlationVertex_eq_zero.2 h⟩⟩

theorem isFace_correlationFace (a : Finset (Fin n)) :
    IsFace (correlationPolytope n) (correlationFace a) := by
  rintro ⟨y₀, hy₀⟩
  have h : ∀ y, -(correlationFunctional a).linear.toContinuousLinearMap y =
      -correlationFunctional a y + correlationFunctional a 0 := by
    intro y
    have := (correlationFunctional a).decomp'
    have h1 : (correlationFunctional a).linear y =
        correlationFunctional a y - correlationFunctional a 0 := by
      rw [this]
      simp
    rw [LinearMap.coe_toContinuousLinearMap', h1]
    ring
  refine ⟨-(correlationFunctional a).linear.toContinuousLinearMap, ?_⟩
  ext y
  refine and_congr_right fun hy => ⟨fun h0 z hz => ?_, fun h1 => ?_⟩
  · rw [neg_apply, neg_apply, h, h, h0]
    linarith [correlationFunctional_nonneg a hz]
  · have h2 := h1 y₀ hy₀.1
    rw [neg_apply, neg_apply, h, h, hy₀.2] at h2
    linarith [correlationFunctional_nonneg a hy]

/-- **The face of a set** (V. Kaibel and S. Weltge, arXiv:1307.3543, Lemma 1): for every `a` there
is a face of `COR(n)` that contains the vertex of `b` if and only if `|a ∩ b| = 1`. -/
theorem exists_isFace_correlationPolytope (a : Finset (Fin n)) :
    ∃ F, IsFace (correlationPolytope n) F ∧
      ∀ b : Finset (Fin n), correlationVertex b ∈ F ↔ (a ∩ b).card = 1 :=
  ⟨_, isFace_correlationFace a, fun _ => correlationVertex_mem_correlationFace⟩

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Set E}
  {p : E →ᵃ[ℝ] (Fin n × Fin n → ℝ)}

/-- For disjoint sets `a`, `b` some facet of `Q` contains the part of `Q` over the face of `a` and
not the part of `Q` over the vertex of `b`. -/
theorem exists_isFacet_of_disjoint (hn : 1 ≤ n) (hQ : TauCeti.IsConvexPolyhedron Q)
    (hp : p '' Q = correlationPolytope n) {a b : Finset (Fin n)} (hab : Disjoint a b) :
    ∃ G : {G // IsFacet Q G}, p ⁻¹' correlationFace a ∩ Q ⊆ G.1 ∧
      ¬ p ⁻¹' {correlationVertex b} ∩ Q ⊆ G.1 := by
  by_contra! hcon
  obtain ⟨z, hzQ, hz⟩ : correlationVertex b ∈ p '' Q := hp ▸ correlationVertex_mem b
  obtain ⟨g, hg, hQg, -⟩ := exists_facet_rows hQ
  have hfin : Finite {G // IsFacet Q G} := (finite_facets_of_isConvexPolyhedron hQ).to_subtype
  have hle : ∀ G, ∀ x ∈ Q, g G x ≤ 0 := fun G x hx => (hQg ▸ hx).2 G
  have hspan : ∀ x ∈ Q, ∀ y ∈ Q, ∀ t : ℝ, AffineMap.lineMap x y t ∈ affineSpan ℝ Q :=
    fun x hx y hy t => AffineMap.lineMap_mem t (subset_affineSpan ℝ Q hx) (subset_affineSpan ℝ Q hy)
  have hzG : ∀ G, p ⁻¹' correlationFace a ∩ Q ⊆ G.1 → g G z = 0 := fun G hG => by
    have h1 := hcon G hG ⟨hz, hzQ⟩
    rw [hg G] at h1
    exact h1.2
  have hdisj : (a ∩ b).card = 0 := by
    rw [Finset.disjoint_iff_inter_eq_empty.1 hab, Finset.card_empty]
  rcases a.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · -- the point `z` lies in all facets, so that `Q` contains every ray from `z` through `Q`
    have hempty : p ⁻¹' correlationFace (∅ : Finset (Fin n)) ∩ Q = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have := hx.1.2
      rw [correlationFunctional_apply] at this
      simp at this
    have hray : ∀ x ∈ Q, AffineMap.lineMap (p z) (p x) (2 : ℝ) ∈ correlationPolytope n := by
      intro x hx
      rw [← AffineMap.apply_lineMap, ← hp]
      refine mem_image_of_mem p ?_
      rw [hQg]
      refine ⟨hspan z hzQ x hx 2, fun G => ?_⟩
      rw [AffineMap.apply_lineMap, hzG G (hempty ▸ empty_subset _), AffineMap.lineMap_apply_module]
      have := hle G x hx
      simp only [smul_eq_mul]
      linarith
    let i : Fin n := ⟨0, hn⟩
    let e : (Fin n × Fin n → ℝ) →ᵃ[ℝ] ℝ :=
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin n => ℝ) (i, i)).toAffineMap
    have he : ∀ y, e y = y (i, i) := fun _ => rfl
    have hev : ∀ c, e (correlationVertex c) = if i ∈ c then 1 else 0 := fun c => by
      simp [he, correlationVertex]
    by_cases hib : i ∈ b
    · obtain ⟨x, hxQ, hx⟩ : correlationVertex (∅ : Finset (Fin n)) ∈ p '' Q :=
        hp ▸ correlationVertex_mem _
      have h1 := nonneg_of_mem_correlationPolytope e
        (fun c => by rw [hev]; split_ifs <;> norm_num) (hray x hxQ)
      rw [AffineMap.apply_lineMap, hz, hx, hev, hev, AffineMap.lineMap_apply_module] at h1
      norm_num [hib] at h1
    · obtain ⟨x, hxQ, hx⟩ : correlationVertex ({i} : Finset (Fin n)) ∈ p '' Q :=
        hp ▸ correlationVertex_mem _
      have h1 := nonneg_of_mem_correlationPolytope (AffineMap.const ℝ _ 1 - e)
        (fun c => by
          change 0 ≤ 1 - e (correlationVertex c)
          rw [hev]; split_ifs <;> norm_num) (hray x hxQ)
      change 0 ≤ 1 - e _ at h1
      rw [AffineMap.apply_lineMap, hz, hx, hev, hev, AffineMap.lineMap_apply_module] at h1
      norm_num [hib] at h1
  · -- a point `w` in the relative interior of the part over the face of `a`
    set K : Set E := p ⁻¹' correlationFace a ∩ Q with hK
    obtain ⟨x, hxQ, hx⟩ : correlationVertex ({i} : Finset (Fin n)) ∈ p '' Q :=
      hp ▸ correlationVertex_mem _
    have hKne : K.Nonempty := by
      refine ⟨x, ?_, hxQ⟩
      rw [mem_preimage, hx, correlationVertex_mem_correlationFace, Finset.inter_singleton_of_mem hi,
        Finset.card_singleton]
    have hKconv : Convex ℝ K :=
      (((isFace_correlationFace a).convex (isPolytope_correlationPolytope n).convex).affine_preimage
        p).inter hQ.convex
    obtain ⟨w, hw⟩ := hKne.intrinsicInterior hKconv
    have hwK : w ∈ K := intrinsicInterior_subset hw
    have hwG : ∀ G, g G w = 0 → K ⊆ G.1 := by
      intro G h0 y hy
      rw [hg G]
      refine ⟨hy.2, ?_⟩
      have := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior (g := -(g G))
        (fun z hz => by simpa using hle G z hz.2) hw (by simpa using h0) hy
      simpa using this
    have hev : ∀ᶠ t : ℝ in 𝓝[<] 0, ∀ G, g G (AffineMap.lineMap w z t) ≤ 0 := by
      refine eventually_all.2 fun G => ?_
      by_cases h0 : g G w = 0
      · refine Eventually.of_forall fun t => ?_
        rw [AffineMap.apply_lineMap, h0, hzG G (hwG G h0)]
        simp
      · have h1 : g G w < 0 := lt_of_le_of_ne (hle G w hwK.2) h0
        have hc : ContinuousAt (fun t : ℝ => g G (AffineMap.lineMap w z t)) 0 := by
          have h2 : (fun t : ℝ => g G (AffineMap.lineMap w z t)) =
              fun t => (1 - t) * g G w + t * g G z := by
            ext t
            rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
          rw [h2]
          fun_prop
        have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), g G (AffineMap.lineMap w z t) < 0 :=
          hc.eventually_lt continuousAt_const (by simpa using h1)
        exact (h2.filter_mono nhdsWithin_le_nhds).mono fun t ht => ht.le
    obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hmem : p (AffineMap.lineMap w z t) ∈ correlationPolytope n := by
      rw [← hp]
      refine mem_image_of_mem p ?_
      rw [hQg]
      exact ⟨hspan w hwK.2 z hzQ t, ht⟩
    have h1 := correlationFunctional_nonneg a hmem
    rw [AffineMap.apply_lineMap, AffineMap.apply_lineMap, hwK.1.2, hz,
      correlationFunctional_correlationVertex, hdisj, AffineMap.lineMap_apply_module] at h1
    have ht0' : t < 0 := ht0
    norm_num at h1
    linarith

open Classical in
/-- **The covering given by the facets** (V. Kaibel and S. Weltge, arXiv:1307.3543, Lemma 2): if a
polyhedron `Q` is mapped onto `COR(n)` by an affine map `p`, then every facet `G` of `Q` gives the
rectangle of the `(a, b)` such that `p⁻¹(F_a) ∩ Q ⊆ G` and `p⁻¹(y^b) ∩ Q ⊈ G`. These rectangles
contain no pair with `|a ∩ b| = 1`, and they cover all pairs of disjoint sets. -/
theorem isRectangleCovering_facets (hn : 1 ≤ n) (hQ : TauCeti.IsConvexPolyhedron Q)
    (hp : p '' Q = correlationPolytope n) :
    IsRectangleCovering
      (fun G : {G // IsFacet Q G} => Finset.univ.filter fun a : Finset (Fin n) =>
        p ⁻¹' correlationFace a ∩ Q ⊆ G.1)
      (fun G : {G // IsFacet Q G} => Finset.univ.filter fun b : Finset (Fin n) =>
        ¬ p ⁻¹' {correlationVertex b} ∩ Q ⊆ G.1) where
  card_ne_one G a ha b hb h := by
    refine (Finset.mem_filter.1 hb).2 (Subset.trans ?_ (Finset.mem_filter.1 ha).2)
    refine inter_subset_inter_left Q (preimage_mono (singleton_subset_iff.2 ?_))
    exact correlationVertex_mem_correlationFace.2 h
  covers a b hab := by
    obtain ⟨G, h1, h2⟩ := exists_isFacet_of_disjoint hn hQ hp hab
    exact ⟨G, Finset.mem_filter.2 ⟨Finset.mem_univ a, h1⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ b, h2⟩⟩

/-- **Polyhedra over the correlation polytope**: a polyhedron `Q`, bounded or not, in a space of
finite dimension that is mapped onto `COR(n)` by an affine map has at least `(3/2)^n` facets
(V. Kaibel and S. Weltge, arXiv:1307.3543, Theorem 1). -/
theorem le_ncard_facets_of_image_eq_correlationPolytope (hn : 1 ≤ n)
    (hQ : TauCeti.IsConvexPolyhedron Q) (hp : p '' Q = correlationPolytope n) :
    (3 / 2 : ℝ) ^ n ≤ {G | IsFacet Q G}.ncard := by
  have : Fintype {G // IsFacet Q G} := (finite_facets_of_isConvexPolyhedron hQ).fintype
  have h := (isRectangleCovering_facets hn hQ hp).le_card
  rwa [← Nat.card_eq_fintype_card] at h

end Extension

/-- **The extension complexity of the correlation polytope** `COR(n)` **is at least `1.5^n`**
(V. Kaibel and S. Weltge, *A Short Proof that the Extension Complexity of the Correlation Polytope
Grows Exponentially*, arXiv:1307.3543, Theorem 1). -/
theorem le_extensionComplexity_correlationPolytope (hn : 1 ≤ n) :
    (3 / 2 : ℝ) ^ n ≤ extensionComplexity (correlationPolytope n) :=
  le_extensionComplexity (isPolytope_correlationPolytope n) fun _ _ _ hQ hp =>
    le_ncard_facets_of_image_eq_correlationPolytope hn hQ hp

/-- For `n = 0` the polytope is a point, which has no facet in the sense of `Convex.IsFacet`. -/
theorem extensionComplexity_correlationPolytope_zero :
    extensionComplexity (correlationPolytope 0) = 0 := by
  refine Nat.le_zero.1 ((extensionComplexity_le_ncard_facets
    (isPolytope_correlationPolytope 0)).trans_eq ?_)
  rw [ncard_eq_zero (finite_facets_of_isConvexPolyhedron
    (isPolytope_iff_isConvexPolyhedron_and_isBounded.1 (isPolytope_correlationPolytope 0)).1)]
  refine eq_empty_of_forall_notMem fun G hG => hG.2.2.1 ?_
  obtain ⟨y, hy⟩ := hG.2.1
  exact Subset.antisymm hG.1.subset fun x _ => Subsingleton.elim y x ▸ hy

end TopComb.Polytopes
