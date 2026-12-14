module

public import TopComb.FairDivision.Sperner
public import PaperLib.AlgebraicTopology.SimplicialComplex.SimplexTriangulation.General

@[expose] public section

/-!
# Geometric triangulations of the simplex are pseudomanifolds

A finite geometric simplicial complex `T` in `Fin (n + 1) → ℝ` whose space is the standard
simplex is pure of dimension `n`, every ridge lies in at most two facets, a ridge lying in only
one facet lies in a coordinate hyperplane, and the boundary ridges in a coordinate hyperplane
triangulate the corresponding facet of the simplex. These are the fields of PaperLib's
`Geometry.SimplexTriangulation`, so its parity form of Sperner's lemma applies to every such `T`
(`TopComb.FairDivision.odd_ncard_fullyLabeled`).

The geometric arguments are elementary.
* Purity (`exists_face_card_eq_of_support`): near the centroid of a maximal face `s`, the
  simplex is covered by faces containing `s`, hence by `s` itself; so `s` contains a homothetic
  copy of the standard simplex and has `n + 1` vertices. The same argument inside a coordinate
  face of the simplex gives purity of the triangulation induced on that face.
* At most two facets on a ridge (`encard_incidentFacets_le_two`): the vertices of a facet are a
  basis of `Fin (n + 1) → ℝ`. If two facets on a ridge `ρ` have their apexes on the same side of
  the hyperplane spanned by `ρ`, a point just off the centroid of `ρ` towards one apex lies in
  both facets (`not_same_side`), which contradicts the intersection property of `T`.
* Boundary ridges (`exists_coord_eq_zero_of_isBoundaryRidge`): a ridge meeting the relative
  interior of the simplex has points of the simplex on both sides, so it lies in a second facet.
-/

noncomputable section

-- The fair-division library uses Mathlib's set-valued standard simplex.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

open Set Filter Topology
open scoped BigOperators

namespace TopComb.FairDivision

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Barycentric weights on an affinely independent finset are unique. -/
theorem weights_eq_of_affineIndependent {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) {w u : E → ℝ}
    (hw : ∑ v ∈ s, w v = 1) (hu : ∑ v ∈ s, u v = 1)
    (h : ∑ v ∈ s, w v • v = ∑ v ∈ s, u v • v) : ∀ v ∈ s, w v = u v := by
  classical
  have key := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ _).1 hs
    (fun i => w i) (fun i => u i) (by rwa [Finset.sum_coe_sort s w])
    (by rwa [Finset.sum_coe_sort s u])
    (by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (by rwa [Finset.sum_coe_sort s w]),
        Finset.affineCombination_eq_linear_combination _ _ _ (by rwa [Finset.sum_coe_sort s u])]
      rw [Finset.sum_coe_sort s (fun v => w v • v), Finset.sum_coe_sort s (fun v => u v • v)]
      exact h)
  intro v hv
  exact congrFun key ⟨v, hv⟩

/-- A point with positive barycentric weights on a face `s` lies in the convex hull of a face
`t` only if `s ⊆ t`: the point lies in the hull of `s ∩ t`, and barycentric weights on `s` are
unique. -/
theorem subset_of_pos_weights {K : Geometry.SimplicialComplex ℝ E} {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) {w : E → ℝ} (hw0 : ∀ v ∈ s, 0 < w v)
    (hw1 : ∑ v ∈ s, w v = 1) (hx : ∑ v ∈ s, w v • v ∈ convexHull ℝ (t : Set E)) : s ⊆ t := by
  classical
  have hxs : ∑ v ∈ s, w v • v ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _).sum_mem (fun v hv => (hw0 v hv).le) hw1
      (fun v hv => subset_convexHull ℝ _ hv)
  have hint := K.inter_subset_convexHull hs ht ⟨hxs, hx⟩
  rw [← Finset.coe_inter] at hint
  obtain ⟨u, hu0, hu1, hux⟩ := Finset.mem_convexHull'.mp hint
  let u' : E → ℝ := fun v => if v ∈ t then u v else 0
  have hsum1 : ∑ v ∈ s, u' v = 1 := by
    rw [← hu1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter]
  have hsum2 : ∑ v ∈ s, u' v • v = ∑ v ∈ s, w v • v := by
    rw [← hux]
    simp only [u', ite_smul, zero_smul]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter]
  have heq := weights_eq_of_affineIndependent (K.indep hs) hw1 hsum1 hsum2.symm
  intro v hv
  by_contra hvt
  have := heq v hv
  simp only [u', hvt, if_false] at this
  exact (hw0 v hv).ne' this

/-- Points of a finite complex close to `x` lie in faces whose hull contains `x`. -/
theorem exists_ball_faces {K : Geometry.SimplicialComplex ℝ E} (hfin : K.faces.Finite) (x : E) :
    ∃ ε > 0, ∀ y ∈ K.space, dist y x < ε →
      ∃ t ∈ K.faces, x ∈ convexHull ℝ (t : Set E) ∧ y ∈ convexHull ℝ (t : Set E) := by
  let U := ⋃ t ∈ {t ∈ K.faces | x ∉ convexHull ℝ (t : Set E)}, convexHull ℝ (t : Set E)
  have hU : IsClosed U :=
    (hfin.subset (Set.sep_subset _ _)).isClosed_biUnion
      (fun t _ => (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed)
  have hxU : x ∉ U := by
    simp only [U, mem_iUnion, not_exists]
    exact fun t ht hxt => ht.2 hxt
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU.isOpen_compl x hxU
  refine ⟨ε, hε, fun y hy hyx => ?_⟩
  obtain ⟨t, ht, hyt⟩ := K.mem_space_iff.mp hy
  refine ⟨t, ht, ?_, hyt⟩
  by_contra hxt
  exact hball (Metric.mem_ball.mpr hyx) (mem_iUnion₂.mpr ⟨t, ⟨ht, hxt⟩, hyt⟩)

end General

section Simplex

variable {n : ℕ}

/-- A vertex set is supported in `I` if all of its vertices vanish outside `I`. -/
def SupportedIn (I : Finset (Fin (n + 1))) (s : Finset (Fin (n + 1) → ℝ)) : Prop :=
  ∀ v ∈ s, ∀ i ∉ I, v i = 0

/-- A point of the hull of nonnegative vectors that vanishes outside `I` lies in the hull of
those vectors that vanish outside `I`. -/
theorem mem_convexHull_filter_supportedIn {t : Finset (Fin (n + 1) → ℝ)}
    (ht : ∀ v ∈ t, ∀ i, 0 ≤ v i) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ convexHull ℝ (t : Set (Fin (n + 1) → ℝ))) (I : Finset (Fin (n + 1)))
    (hxI : ∀ i ∉ I, x i = 0) :
    x ∈ convexHull ℝ ((t.filter fun v => ∀ i ∉ I, v i = 0 : Finset _) :
      Set (Fin (n + 1) → ℝ)) := by
  classical
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx
  have hzero : ∀ v ∈ t, w v ≠ 0 → ∀ i ∉ I, v i = 0 := by
    intro v hv hwv i hi
    by_contra hvi
    have hpos : 0 < v i := lt_of_le_of_ne (ht v hv i) (Ne.symm hvi)
    have hsum : ∑ u ∈ t, w u * u i = 0 := by
      have := congrArg (fun z => z i) hwx
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hxI i hi] using this
    have hle : w v * v i ≤ 0 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun u hu => mul_nonneg (hw0 u hu) (ht u hu i)) hv
    have : w v * v i = 0 := le_antisymm hle (mul_nonneg (hw0 v hv) hpos.le)
    rcases mul_eq_zero.mp this with h | h
    · exact hwv h
    · exact hvi h
  refine Finset.mem_convexHull'.mpr ⟨w, fun v hv => hw0 v (Finset.mem_filter.mp hv).1, ?_, ?_⟩
  · rw [Finset.sum_filter_of_ne (fun v hv hwv => hzero v hv hwv)]
    exact hw1
  · rw [Finset.sum_filter_of_ne (fun v hv hwv => hzero v hv (fun h => hwv (by simp [h])))]
    exact hwx

/-- A vector vanishing outside `I` is the combination of the unit vectors of `I` with its
coordinates. -/
theorem sum_single_of_supportedIn {I : Finset (Fin (n + 1))} {v : Fin (n + 1) → ℝ}
    (hv : ∀ i ∉ I, v i = 0) : ∑ i ∈ I, v i • (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) = v := by
  classical
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hj
  · rfl
  · exact (hv j hj).symm

theorem sum_coord_of_supportedIn {I : Finset (Fin (n + 1))} {v : Fin (n + 1) → ℝ}
    (hv : ∀ i ∉ I, v i = 0) : ∑ i ∈ I, v i = ∑ i, v i :=
  Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => hv i hi)

theorem coord_le_one {p : Fin (n + 1) → ℝ} (hp : p ∈ stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    p i ≤ 1 :=
  hp.2 ▸ Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)

variable {T : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ)}

theorem mem_stdSimplex_of_mem_face (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    {s : Finset (Fin (n + 1) → ℝ)} (hs : s ∈ T.faces) {v : Fin (n + 1) → ℝ} (hv : v ∈ s) :
    v ∈ stdSimplex ℝ (Fin (n + 1)) :=
  hspace ▸ T.subset_space hs hv

/-- A face supported in `I` has at most `#I` vertices. -/
theorem card_le_of_supportedIn (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    {s : Finset (Fin (n + 1) → ℝ)} (hs : s ∈ T.faces) {I : Finset (Fin (n + 1))}
    (hsI : SupportedIn I s) : s.card ≤ I.card := by
  classical
  let b : Finset (Fin (n + 1) → ℝ) := I.image (fun i => Pi.single i (1 : ℝ))
  have hsub : (s : Set (Fin (n + 1) → ℝ)) ⊆ ↑(affineSpan ℝ (b : Set (Fin (n + 1) → ℝ))) := by
    intro v hv
    have hvΔ := mem_stdSimplex_of_mem_face hspace hs hv
    have hsum : ∑ i ∈ I, v i = 1 := (sum_coord_of_supportedIn (hsI v hv)).trans hvΔ.2
    have hmem : I.centerMass v (fun i => (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)) ∈
        convexHull ℝ (b : Set (Fin (n + 1) → ℝ)) :=
      I.centerMass_mem_convexHull (fun i _ => hvΔ.1 i) (by rw [hsum]; exact one_pos)
        (fun i hi => by simp only [b, Finset.coe_image]; exact Set.mem_image_of_mem _ hi)
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum, sum_single_of_supportedIn (hsI v hv)] at hmem
    exact convexHull_subset_affineSpan _ hmem
  exact ((T.indep hs).card_le_card_of_subset_affineSpan hsub).trans Finset.card_image_le

/-- **Purity.** In a triangulation of the simplex, every face supported in a coordinate set `I`
lies in a face supported in `I` with `#I` vertices. For `I = univ` this is purity of dimension
`n`. -/
theorem exists_face_card_eq_of_supportedIn (hfin : T.faces.Finite)
    (hspace : T.space = stdSimplex ℝ (Fin (n + 1))) (I : Finset (Fin (n + 1)))
    {t : Finset (Fin (n + 1) → ℝ)} (ht : t ∈ T.faces) (htI : SupportedIn I t) :
    ∃ s ∈ T.faces, t ⊆ s ∧ SupportedIn I s ∧ s.card = I.card := by
  classical
  let C := {s ∈ T.faces | t ⊆ s ∧ SupportedIn I s}
  have hCfin : C.Finite := hfin.subset (Set.sep_subset _ _)
  obtain ⟨s, hsC, hmax⟩ := Finset.exists_max_image hCfin.toFinset Finset.card
    ⟨t, hCfin.mem_toFinset.mpr ⟨ht, subset_rfl, htI⟩⟩
  obtain ⟨hs, hts, hsI⟩ := hCfin.mem_toFinset.mp hsC
  refine ⟨s, hs, hts, hsI, le_antisymm (card_le_of_supportedIn hspace hs hsI) ?_⟩
  by_contra hlt
  push Not at hlt
  have hk : 0 < s.card := Finset.card_pos.mpr (T.nonempty_of_mem_faces hs)
  have hkR : (0 : ℝ) < s.card := by exact_mod_cast hk
  let w : (Fin (n + 1) → ℝ) → ℝ := fun _ => (s.card : ℝ)⁻¹
  have hw0 : ∀ v ∈ s, 0 < w v := fun _ _ => inv_pos.mpr hkR
  have hw1 : ∑ v ∈ s, w v = 1 := by simp [w, hkR.ne']
  let x := ∑ v ∈ s, w v • v
  have hxs : x ∈ convexHull ℝ (s : Set (Fin (n + 1) → ℝ)) :=
    (convex_convexHull ℝ _).sum_mem (fun v hv => (hw0 v hv).le) hw1
      (fun v hv => subset_convexHull ℝ _ hv)
  have hxΔ : x ∈ stdSimplex ℝ (Fin (n + 1)) := hspace ▸ T.convexHull_subset_space hs hxs
  have hxI : ∀ i ∉ I, x i = 0 := by
    intro i hi
    simp only [x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero (fun v hv => by rw [hsI v hv i hi, mul_zero])
  obtain ⟨ε, hε, hball⟩ := exists_ball_faces hfin x
  let r : ℝ := min (1 / 2) (ε / 2)
  have hr0 : 0 < r := lt_min (by norm_num) (by linarith)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hrε : r < ε := (min_le_right _ _).trans_lt (by linarith)
  let y : I → (Fin (n + 1) → ℝ) := fun i =>
    AffineMap.homothety x r (Pi.single (i : Fin (n + 1)) (1 : ℝ))
  have hy_eq : ∀ i : I, y i = (1 - r) • x + r • Pi.single (i : Fin (n + 1)) (1 : ℝ) := by
    intro i
    simp only [y, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul,
      one_smul]
    abel
  have hyΔ : ∀ i : I, y i ∈ stdSimplex ℝ (Fin (n + 1)) := by
    intro i
    rw [hy_eq]
    exact convex_stdSimplex ℝ _ hxΔ (single_mem_stdSimplex ℝ _) (by linarith) hr0.le (by ring)
  have hy_dist : ∀ i : I, dist (y i) x < ε := by
    intro i
    have hnorm : ‖(Pi.single (i : Fin (n + 1)) (1 : ℝ) : Fin (n + 1) → ℝ) - x‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => ?_)
      rw [Real.norm_eq_abs, Pi.sub_apply]
      have h1 := hxΔ.1 j
      have h2 := coord_le_one hxΔ j
      have he := single_mem_stdSimplex ℝ (i : Fin (n + 1))
      have h3 := he.1 j
      have h4 := coord_le_one he j
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [dist_eq_norm]
    simp only [y, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    nlinarith
  have hy_hull : ∀ i : I, y i ∈ convexHull ℝ (s : Set (Fin (n + 1) → ℝ)) := by
    intro i
    obtain ⟨t', ht', hxt', hyt'⟩ :=
      hball (y i) (hspace ▸ hyΔ i) (hy_dist i)
    have hnn : ∀ v ∈ t', ∀ j, 0 ≤ v j := fun v hv j =>
      (mem_stdSimplex_of_mem_face hspace ht' hv).1 j
    have hyI : ∀ j ∉ I, y i j = 0 := by
      intro j hj
      rw [hy_eq]
      have hji : j ≠ (i : Fin (n + 1)) := fun h => hj (h ▸ i.2)
      simp [hxI j hj, hji]
    let t'' := t'.filter fun v => ∀ j ∉ I, v j = 0
    have hxt'' := mem_convexHull_filter_supportedIn hnn hxt' I hxI
    have hyt'' := mem_convexHull_filter_supportedIn hnn hyt' I hyI
    have ht''ne : t''.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      change x ∈ convexHull ℝ ((t'' : Finset _) : Set (Fin (n + 1) → ℝ)) at hxt''
      rw [hne, Finset.coe_empty, convexHull_empty] at hxt''
      exact hxt''
    have ht'' : t'' ∈ T.faces := T.down_closed ht' (Finset.filter_subset _ _) ht''ne
    have hst'' : s ⊆ t'' := subset_of_pos_weights hs ht'' hw0 hw1 hxt''
    have ht''C : t'' ∈ C :=
      ⟨ht'', hts.trans hst'', fun v hv j hj => (Finset.mem_filter.mp hv).2 j hj⟩
    have heq : t'' = s :=
      (Finset.eq_of_subset_of_card_le hst'' (hmax t'' (hCfin.mem_toFinset.mpr ht''C))).symm
    rw [← heq]
    exact hyt''
  have hindep : AffineIndependent ℝ y := by
    have h1 := (Geometry.SimplexTriangulation.affineIndependent_simplexVertex n).comp_embedding
      (Function.Embedding.subtype (· ∈ I))
    exact h1.map' (AffineMap.homothety x r) (AffineMap.homothety_injective x hr0.ne')
  have hIcard : Fintype.card I = (I.card - 1) + 1 := by
    rw [Fintype.card_coe]
    omega
  have hrank := hindep.finrank_vectorSpan hIcard
  have hsub : Set.range y ⊆ (affineSpan ℝ (s : Set (Fin (n + 1) → ℝ)) : Set _) := by
    rintro _ ⟨i, rfl⟩
    exact convexHull_subset_affineSpan _ (hy_hull i)
  have hle : vectorSpan ℝ (Set.range y) ≤ vectorSpan ℝ (s : Set (Fin (n + 1) → ℝ)) := by
    have := vectorSpan_mono ℝ hsub
    rwa [← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan] at this
  have hs_rank : Module.finrank ℝ (vectorSpan ℝ (s : Set (Fin (n + 1) → ℝ))) ≤ s.card - 1 := by
    have := finrank_vectorSpan_image_finset_le ℝ id s (n := s.card - 1) (by omega)
    rwa [Finset.image_id] at this
  have := Submodule.finrank_mono hle
  omega

/-- The vertices of a face of a triangulation of the simplex are linearly independent: they are
affinely independent and lie in the hyperplane of coordinate sum one. -/
theorem linearIndependent_face (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    {s : Finset (Fin (n + 1) → ℝ)} (hs : s ∈ T.faces) :
    LinearIndependent ℝ ((↑) : s → (Fin (n + 1) → ℝ)) := by
  rw [linearIndependent_iff']
  intro u g hg i hi
  have hsum : ∑ j ∈ u, g j = 0 := by
    have h := congrArg (fun z : Fin (n + 1) → ℝ => ∑ k, z k) hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Finset.sum_const_zero] at h
    rw [Finset.sum_comm] at h
    simpa only [← Finset.mul_sum, (mem_stdSimplex_of_mem_face hspace hs (Subtype.prop _)).2,
      mul_one] using h
  refine T.indep hs u g hsum ?_ i hi
  rw [Finset.weightedVSub_eq_linear_combination u hsum]
  exact hg

/-- Every vector is a combination of the vertices of a facet, with coefficients summing to the
coordinate sum of the vector. -/
theorem exists_expansion (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    {s : Finset (Fin (n + 1) → ℝ)} (hs : s ∈ T.faces) (hcard : s.card = n + 1)
    (u : Fin (n + 1) → ℝ) :
    ∃ C : (Fin (n + 1) → ℝ) → ℝ, ∑ v ∈ s, C v • v = u ∧ ∑ v ∈ s, C v = ∑ i, u i := by
  classical
  have : Nonempty s := (T.nonempty_of_mem_faces hs).coe_sort
  let b := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_face hspace hs)
    (by simp [hcard])
  let C : (Fin (n + 1) → ℝ) → ℝ := fun v => if h : v ∈ s then b.repr u ⟨v, h⟩ else 0
  have hC : ∑ v ∈ s, C v • v = u := by
    rw [← Finset.sum_coe_sort s (fun v => C v • v)]
    have := b.sum_repr u
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank] at this
    conv_rhs => rw [← this]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    simp [C, b]
  refine ⟨C, hC, ?_⟩
  have h := congrArg (fun z : Fin (n + 1) → ℝ => ∑ k, z k) hC
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [← h, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [← Finset.mul_sum, (mem_stdSimplex_of_mem_face hspace hs hv).2, mul_one]

/-- A linear functional vanishing on a facet vanishes. -/
theorem linearMap_eq_zero_of_facet (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    {s : Finset (Fin (n + 1) → ℝ)} (hs : s ∈ T.faces) (hcard : s.card = n + 1)
    (χ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (hχ : ∀ v ∈ s, χ v = 0) (u : Fin (n + 1) → ℝ) :
    χ u = 0 := by
  obtain ⟨C, hC, -⟩ := exists_expansion hspace hs hcard u
  rw [← hC, map_sum]
  exact Finset.sum_eq_zero (fun v hv => by rw [map_smul, hχ v hv, smul_zero])

/-- **Two facets on a ridge are on opposite sides.** Let `σ = insert a ρ` and
`σ' = insert a' ρ` be distinct facets through the ridge `ρ`. No linear functional vanishing on
`ρ` is positive at both apexes `a` and `a'`: otherwise a point just off the centroid of `ρ`
towards `a'` would lie in both facets. -/
theorem not_same_side (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    {ρ σ σ' : Finset (Fin (n + 1) → ℝ)} {a a' : Fin (n + 1) → ℝ} (hρ : ρ ∈ T.faces)
    (hσ : σ ∈ T.faces) (hσ' : σ' ∈ T.faces) (hσeq : σ = insert a ρ) (hσ'eq : σ' = insert a' ρ)
    (ha : a ∉ ρ) (ha' : a' ∉ ρ) (hne : a ≠ a') (hcard : σ.card = n + 1)
    (χ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (hχρ : ∀ v ∈ ρ, χ v = 0) (hχa : 0 < χ a)
    (hχa' : 0 < χ a') : False := by
  classical
  obtain ⟨C, hC, hCsum⟩ := exists_expansion hspace hσ hcard a'
  have ha'Δ : a' ∈ stdSimplex ℝ (Fin (n + 1)) :=
    mem_stdSimplex_of_mem_face hspace hσ' (hσ'eq ▸ Finset.mem_insert_self a' ρ)
  rw [ha'Δ.2] at hCsum
  -- the coefficient of the apex `a` is positive
  have hCa : 0 < C a := by
    have h := congrArg χ hC
    rw [map_sum, hσeq, Finset.sum_insert ha] at h
    have hz : ∑ v ∈ ρ, χ (C v • v) = 0 :=
      Finset.sum_eq_zero (fun v hv => by rw [map_smul, hχρ v hv, smul_zero])
    rw [hz, add_zero, map_smul, smul_eq_mul] at h
    by_contra hle
    push Not at hle
    nlinarith
  have hk : 0 < ρ.card := Finset.card_pos.mpr (T.nonempty_of_mem_faces hρ)
  have hkR : (0 : ℝ) < ρ.card := by exact_mod_cast hk
  set k : ℝ := (ρ.card : ℝ) with hkdef
  have hρσ : ρ ⊆ σ := hσeq ▸ Finset.subset_insert a ρ
  -- choose a small positive parameter
  have hev : ∀ v ∈ ρ, ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (1 - t) * k⁻¹ + t * C v := by
    intro v _
    have hc : Continuous (fun t : ℝ => (1 - t) * k⁻¹ + t * C v) := by fun_prop
    have : Tendsto (fun t : ℝ => (1 - t) * k⁻¹ + t * C v) (𝓝 0) (𝓝 k⁻¹) := by
      simpa using hc.tendsto 0
    exact this.eventually (lt_mem_nhds (inv_pos.mpr hkR))
  have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v ∈ ρ, 0 < (1 - t) * k⁻¹ + t * C v :=
    nhdsWithin_le_nhds ((Filter.eventually_all_finset ρ).2 hev)
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨t, ht, ht01⟩ := (hev'.and hI).exists
  obtain ⟨ht0, ht1⟩ := ht01
  -- weights of the point `(1 - t) • centroid ρ + t • a'` in `σ` and in `σ'`
  let W : (Fin (n + 1) → ℝ) → ℝ := fun v => (1 - t) * (if v ∈ ρ then k⁻¹ else 0) + t * C v
  let W' : (Fin (n + 1) → ℝ) → ℝ := fun v => if v = a' then t else (1 - t) * k⁻¹
  have hW'0 : ∀ v ∈ σ', 0 < W' v := by
    intro v _
    by_cases hv : v = a'
    · simp [W', hv, ht0]
    · simp only [W', hv, if_false]
      exact mul_pos (by linarith) (inv_pos.mpr hkR)
  have hW'1 : ∑ v ∈ σ', W' v = 1 := by
    rw [hσ'eq, Finset.sum_insert ha']
    have hρsum : ∑ v ∈ ρ, W' v = ∑ v ∈ ρ, (1 - t) * k⁻¹ :=
      Finset.sum_congr rfl (fun v hv => by
        simp only [W', show v ≠ a' from fun h => ha' (h ▸ hv), if_false])
    rw [hρsum, Finset.sum_const, nsmul_eq_mul, ← hkdef]
    simp only [W', if_true]
    field_simp
    ring
  let b₀ : Fin (n + 1) → ℝ := ∑ v ∈ ρ, k⁻¹ • v
  have hE1 : ∑ v ∈ σ', W' v • v = t • a' + (1 - t) • b₀ := by
    rw [hσ'eq, Finset.sum_insert ha']
    simp only [W', if_true, b₀, Finset.smul_sum, smul_smul]
    congr 1
    exact Finset.sum_congr rfl (fun v hv => by
      simp only [show v ≠ a' from fun h => ha' (h ▸ hv), if_false])
  have hE2 : ∑ v ∈ σ, W v • v = (1 - t) • b₀ + t • a' := by
    simp only [W, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hC]
    congr 2
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hρσ]
  have hWσ : ∑ v ∈ σ, W v • v ∈ convexHull ℝ (σ : Set (Fin (n + 1) → ℝ)) := by
    refine Finset.mem_convexHull'.mpr ⟨W, fun v hv => ?_, ?_, rfl⟩
    · rw [hσeq, Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · simp only [W, ha, if_false, mul_zero, zero_add]
        exact mul_nonneg ht0.le hCa.le
      · simp only [W, hv, if_true]
        exact (ht v hv).le
    · simp only [W, Finset.sum_add_distrib, ← Finset.mul_sum, hCsum]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hρσ, Finset.sum_const, nsmul_eq_mul,
        ← hkdef]
      field_simp
      ring
  have hsub : σ' ⊆ σ := by
    refine subset_of_pos_weights hσ' hσ hW'0 hW'1 ?_
    rw [hE1, show t • a' + (1 - t) • b₀ = (1 - t) • b₀ + t • a' from add_comm _ _, ← hE2]
    exact hWσ
  have ha'σ : a' ∈ σ := hsub (hσ'eq ▸ Finset.mem_insert_self a' ρ)
  rw [hσeq, Finset.mem_insert] at ha'σ
  rcases ha'σ with h | h
  · exact hne h.symm
  · exact ha' h

/-- A face with one more vertex than a subface `ρ` is `insert a ρ` for an apex `a ∉ ρ`. -/
theorem exists_apex {E : Type*} [DecidableEq E] {ρ σ : Finset E} (h : ρ ⊆ σ)
    (hcard : σ.card = ρ.card + 1) :
    ∃ a ∉ ρ, σ = insert a ρ := by
  classical
  obtain ⟨a, ha, he⟩ := Finset.exists_eq_insert_iff.mpr ⟨h, hcard.symm⟩
  exact ⟨a, ha, he.symm⟩

/-- The apex coordinate of a facet `insert a ρ`: a linear functional vanishing on `ρ` and equal to
one at `a`. -/
theorem exists_apex_functional (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    {ρ : Finset (Fin (n + 1) → ℝ)} {a : Fin (n + 1) → ℝ} (hσ : insert a ρ ∈ T.faces)
    (ha : a ∉ ρ) (hcard : (insert a ρ).card = n + 1) :
    ∃ φ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ, (∀ v ∈ ρ, φ v = 0) ∧ φ a = 1 := by
  classical
  have : Nonempty (insert a ρ : Finset _) := ⟨⟨a, Finset.mem_insert_self a ρ⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_face hspace hσ)
    (by simp [hcard])
  have hb : ∀ v : (insert a ρ : Finset _), b v = v := fun v => by simp [b]
  refine ⟨b.coord ⟨a, Finset.mem_insert_self a ρ⟩, fun v hv => ?_, ?_⟩
  · have hv' : v ∈ insert a ρ := Finset.mem_insert_of_mem hv
    have hva : v ≠ a := fun h => ha (h ▸ hv)
    have e : b.coord ⟨a, Finset.mem_insert_self a ρ⟩ (b ⟨v, hv'⟩) = 0 := by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, if_neg]
      intro h
      exact hva (congrArg Subtype.val h)
    rwa [hb] at e
  · have e : b.coord ⟨a, Finset.mem_insert_self a ρ⟩ (b ⟨a, Finset.mem_insert_self a ρ⟩) = 1 := by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    rwa [hb] at e

/-- Two facets through a ridge whose apexes are on the positive side of one linear functional
vanishing on the ridge coincide. -/
theorem eq_of_same_side (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    {ρ σ σ' : Finset (Fin (n + 1) → ℝ)} (hρ : ρ ∈ T.faces) (hρcard : ρ.card = n)
    (hσ : σ ∈ T.faces ∧ ρ ⊆ σ ∧ σ.card = n + 1) (hσ' : σ' ∈ T.faces ∧ ρ ⊆ σ' ∧ σ'.card = n + 1)
    (χ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (hχρ : ∀ v ∈ ρ, χ v = 0)
    (h : ∃ a ∈ σ, a ∉ ρ ∧ 0 < χ a) (h' : ∃ a ∈ σ', a ∉ ρ ∧ 0 < χ a) : σ = σ' := by
  classical
  obtain ⟨b, hb, rfl⟩ := exists_apex hσ.2.1 (by omega)
  obtain ⟨b', hb', rfl⟩ := exists_apex hσ'.2.1 (by omega)
  obtain ⟨a, haσ, haρ, hχa⟩ := h
  obtain ⟨a', haσ', haρ', hχa'⟩ := h'
  have hab : a = b := by
    rcases Finset.mem_insert.mp haσ with h | h
    · exact h
    · exact absurd h haρ
  have hab' : a' = b' := by
    rcases Finset.mem_insert.mp haσ' with h | h
    · exact h
    · exact absurd h haρ'
  subst hab hab'
  by_cases hne : a = a'
  · rw [hne]
  · exact (not_same_side hspace hρ hσ.1 hσ'.1 rfl rfl hb hb' hne hσ.2.2 χ hχρ hχa hχa').elim

/-- **At most two facets on a ridge.** -/
theorem encard_incidentFacets_le_two (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    {ρ : Finset (Fin (n + 1) → ℝ)} (hρ : T.toPreAbstractSimplicialComplex.IsRidge n ρ) :
    (T.toPreAbstractSimplicialComplex.incidentFacets n ρ).encard ≤ 2 := by
  classical
  set F := T.toPreAbstractSimplicialComplex.incidentFacets n ρ with hFdef
  obtain ⟨hρT, hρcard⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρ
  change ρ ∈ T.faces at hρT
  rcases F.eq_empty_or_nonempty with hF | ⟨τ, hτ⟩
  · simp [hF]
  obtain ⟨hτT, hρτ, hτcard⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hτ
  change τ ∈ T.faces at hτT
  obtain ⟨a₁, ha₁, rfl⟩ := exists_apex hρτ (by omega)
  obtain ⟨φ, hφρ, hφa⟩ := exists_apex_functional hspace hτT ha₁ hτcard
  let P := {σ | σ ∈ F ∧ ∃ a ∈ σ, a ∉ ρ ∧ 0 < φ a}
  let N := {σ | σ ∈ F ∧ ∃ a ∈ σ, a ∉ ρ ∧ 0 < (-φ) a}
  have hsub : F ⊆ P ∪ N := by
    intro σ hσ
    obtain ⟨hσT, hρσ, hσcard⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ
    change σ ∈ T.faces at hσT
    obtain ⟨a, ha, rfl⟩ := exists_apex hρσ (by omega)
    have hφa0 : φ a ≠ 0 := by
      intro h0
      have := linearMap_eq_zero_of_facet hspace hσT hσcard φ (fun v hv => by
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact h0
        · exact hφρ v hv) a₁
      rw [hφa] at this
      exact one_ne_zero this
    rcases lt_or_gt_of_ne hφa0 with hlt | hgt
    · exact Or.inr ⟨hσ, a, Finset.mem_insert_self a ρ, ha, by simpa using hlt⟩
    · exact Or.inl ⟨hσ, a, Finset.mem_insert_self a ρ, ha, hgt⟩
  have hP : P.encard ≤ 1 := Set.encard_le_one_iff.mpr (fun σ σ' hσ hσ' =>
    eq_of_same_side hspace hρT hρcard (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ.1)
      (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ'.1) φ hφρ hσ.2 hσ'.2)
  have hN : N.encard ≤ 1 := Set.encard_le_one_iff.mpr (fun σ σ' hσ hσ' =>
    eq_of_same_side hspace hρT hρcard (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ.1)
      (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ'.1) (-φ)
      (fun v hv => by simp [hφρ v hv])
      hσ.2 hσ'.2)
  calc F.encard ≤ (P ∪ N).encard := Set.encard_le_encard hsub
    _ ≤ P.encard + N.encard := Set.encard_union_le P N
    _ ≤ 1 + 1 := add_le_add hP hN
    _ = 2 := by norm_num

/-- **A ridge in a coordinate hyperplane lies in at most one facet**: all facets lie on the
nonnegative side of the hyperplane. -/
theorem encard_incidentFacets_le_one_of_coord (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    {ρ : Finset (Fin (n + 1) → ℝ)} (hρ : ρ ∈ T.faces) (hρcard : ρ.card = n) {c : Fin (n + 1)}
    (hc : ∀ v ∈ ρ, v c = 0) :
    (T.toPreAbstractSimplicialComplex.incidentFacets n ρ).encard ≤ 1 := by
  classical
  let χ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj c
  have hpos : ∀ σ, σ ∈ T.faces ∧ ρ ⊆ σ ∧ σ.card = n + 1 → ∃ a ∈ σ, a ∉ ρ ∧ 0 < χ a := by
    rintro σ ⟨hσT, hρσ, hσcard⟩
    obtain ⟨a, ha, rfl⟩ := exists_apex hρσ (by omega)
    refine ⟨a, Finset.mem_insert_self a ρ, ha, ?_⟩
    have hnn : 0 ≤ a c :=
      (mem_stdSimplex_of_mem_face hspace hσT (Finset.mem_insert_self a ρ)).1 c
    refine lt_of_le_of_ne hnn (fun h0 => ?_)
    have := linearMap_eq_zero_of_facet hspace hσT hσcard χ (fun v hv => by
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact h0.symm
      · exact hc v hv) (Pi.single c 1)
    simp [χ] at this
  refine Set.encard_le_one_iff.mpr (fun σ σ' hσ hσ' => ?_)
  replace hσ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ
  replace hσ' := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ'
  exact eq_of_same_side hspace hρ hρcard hσ hσ' χ (fun v hv => hc v hv) (hpos σ hσ)
    (hpos σ' hσ')

/-- **Boundary ridges lie in coordinate hyperplanes.** A ridge `ρ` not contained in any
coordinate hyperplane has its centroid in the relative interior of the simplex; points of the
simplex just beyond the centroid, away from the apex of one facet on `ρ`, lie in a second facet
on `ρ`. -/
theorem exists_coord_eq_zero_of_isBoundaryRidge (hfin : T.faces.Finite)
    (hspace : T.space = stdSimplex ℝ (Fin (n + 1))) {ρ : Finset (Fin (n + 1) → ℝ)}
    (h : T.toPreAbstractSimplicialComplex.IsBoundaryRidge n ρ) :
    ∃ c, ∀ v ∈ ρ, v c = 0 := by
  classical
  obtain ⟨hρ, hF⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp h
  obtain ⟨hρT, hρcard⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρ
  change ρ ∈ T.faces at hρT
  obtain ⟨τ, hFτ⟩ := Set.encard_eq_one.mp hF
  have hτF : τ ∈ T.toPreAbstractSimplicialComplex.incidentFacets n ρ :=
    hFτ ▸ Set.mem_singleton τ
  obtain ⟨hτT, hρτ, hτcard⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hτF
  change τ ∈ T.faces at hτT
  obtain ⟨a₁, ha₁, rfl⟩ := exists_apex hρτ (by omega)
  obtain ⟨φ, hφρ, hφa⟩ := exists_apex_functional hspace hτT ha₁ hτcard
  by_contra hall
  push Not at hall
  have hk : 0 < ρ.card := Finset.card_pos.mpr (T.nonempty_of_mem_faces hρT)
  have hkR : (0 : ℝ) < ρ.card := by exact_mod_cast hk
  let w : (Fin (n + 1) → ℝ) → ℝ := fun _ => (ρ.card : ℝ)⁻¹
  have hw0 : ∀ v ∈ ρ, 0 < w v := fun _ _ => inv_pos.mpr hkR
  have hw1 : ∑ v ∈ ρ, w v = 1 := by simp [w, hkR.ne']
  let b₀ := ∑ v ∈ ρ, w v • v
  have hb₀ρ : b₀ ∈ convexHull ℝ (ρ : Set (Fin (n + 1) → ℝ)) :=
    (convex_convexHull ℝ _).sum_mem (fun v hv => (hw0 v hv).le) hw1
      (fun v hv => subset_convexHull ℝ _ hv)
  have hb₀Δ : b₀ ∈ stdSimplex ℝ (Fin (n + 1)) := hspace ▸ T.convexHull_subset_space hρT hb₀ρ
  have hb₀pos : ∀ c, 0 < b₀ c := by
    intro c
    obtain ⟨v, hv, hvc⟩ := hall c
    have hvnn := (mem_stdSimplex_of_mem_face hspace hρT hv).1
    simp only [b₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_pos' (fun u hu => mul_nonneg (hw0 u hu).le
      ((mem_stdSimplex_of_mem_face hspace hρT hu).1 c))
      ⟨v, hv, mul_pos (hw0 v hv) (lt_of_le_of_ne (hvnn c) (Ne.symm hvc))⟩
  have ha₁Δ : a₁ ∈ stdSimplex ℝ (Fin (n + 1)) :=
    mem_stdSimplex_of_mem_face hspace hτT (Finset.mem_insert_self a₁ ρ)
  obtain ⟨ε, hε, hball⟩ := exists_ball_faces hfin b₀
  let q : ℝ → Fin (n + 1) → ℝ := fun t => b₀ - t • (a₁ - b₀)
  have hqc : Continuous q := by fun_prop
  have hq0 : q 0 = b₀ := by simp [q]
  have hev1 : ∀ c, ∀ᶠ t in 𝓝 (0 : ℝ), 0 < q t c := by
    intro c
    have : Tendsto (fun t => q t c) (𝓝 0) (𝓝 (b₀ c)) := by
      have := ((continuous_apply c).comp hqc).tendsto 0
      simpa [Function.comp_def, hq0] using this
    exact this.eventually (lt_mem_nhds (hb₀pos c))
  have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ), dist (q t) b₀ < ε := by
    have : Tendsto q (𝓝 0) (𝓝 b₀) := hq0 ▸ hqc.tendsto 0
    exact this.eventually (Metric.ball_mem_nhds b₀ hε)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ c, 0 < q t c) ∧ dist (q t) b₀ < ε :=
    nhdsWithin_le_nhds ((Filter.eventually_all.2 hev1).and hev2)
  obtain ⟨t, ⟨hqpos, hqdist⟩, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht0
  have hqΔ : q t ∈ stdSimplex ℝ (Fin (n + 1)) := by
    refine ⟨fun c => (hqpos c).le, ?_⟩
    simp only [q, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hb₀Δ.2, ha₁Δ.2]
    ring
  obtain ⟨t', ht', hb₀t', hqt'⟩ := hball (q t) (hspace ▸ hqΔ) hqdist
  have hρt' : ρ ⊆ t' := subset_of_pos_weights hρT ht' hw0 hw1 hb₀t'
  -- `q t` is not in the facet `insert a₁ ρ`
  have hφb₀ : φ b₀ = 0 := by
    simp only [b₀, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_eq_zero (fun v hv => by rw [hφρ v hv, mul_zero])
  have hφq : φ (q t) = -t := by
    simp only [q, map_sub, map_smul, hφb₀, hφa, smul_eq_mul]
    ring
  have hnotτ : ¬ t' ⊆ insert a₁ ρ := by
    intro hsub
    have hqτ := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.mpr hsub) hqt'
    obtain ⟨u, hu0, hu1, hux⟩ := Finset.mem_convexHull'.mp hqτ
    have hφu : φ (q t) = u a₁ := by
      rw [← hux, map_sum, Finset.sum_insert ha₁]
      have hz : ∑ v ∈ ρ, φ (u v • v) = 0 :=
        Finset.sum_eq_zero (fun v hv => by rw [map_smul, hφρ v hv, smul_zero])
      rw [hz, add_zero, map_smul, hφa, smul_eq_mul, mul_one]
    have := hu0 a₁ (Finset.mem_insert_self a₁ ρ)
    linarith
  have hcard' : t'.card ≤ n + 1 := card_face_le hspace ht'
  have hcardρ : ρ.card ≤ t'.card := Finset.card_le_card hρt'
  rcases Nat.lt_or_ge t'.card (n + 1) with hlt | hge
  · have : t' = ρ := (Finset.eq_of_subset_of_card_le hρt' (by omega)).symm
    exact hnotτ (this ▸ Finset.subset_insert a₁ ρ)
  · have hmem : t' ∈ T.toPreAbstractSimplicialComplex.incidentFacets n ρ :=
      PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨ht', hρt', le_antisymm hcard' hge⟩
    rw [hFτ] at hmem
    exact hnotτ (Set.mem_singleton_iff.mp hmem ▸ subset_rfl)

end Simplex

section Boundary

/-- PaperLib's standard simplex is Mathlib's. -/
theorem geometry_stdSimplex_eq (n : ℕ) :
    Geometry.stdSimplex n = stdSimplex ℝ (Fin (n + 1)) := by
  ext x
  rw [Geometry.mem_stdSimplex_iff]
  rfl

variable {n : ℕ} {T : Geometry.SimplicialComplex ℝ (Fin (n + 2) → ℝ)}

/-- The boundary ridges in a coordinate hyperplane triangulate the corresponding facet of the
simplex. -/
theorem space_facetBoundaryComplex (hfin : T.faces.Finite)
    (hspace : T.space = stdSimplex ℝ (Fin (n + 2))) (c : Fin (n + 2)) :
    (Geometry.facetBoundaryComplex T c).space = Geometry.stdSimplex n := by
  classical
  let f := Geometry.coordDropLinearMap n c
  have himage : ∀ τ : Finset (Fin (n + 2) → ℝ),
      convexHull ℝ ((τ.image (Geometry.coordDrop n c) : Finset _) : Set (Fin (n + 1) → ℝ)) =
        f '' convexHull ℝ (τ : Set (Fin (n + 2) → ℝ)) := by
    intro τ
    rw [f.image_convexHull, Finset.coe_image, Geometry.coe_coordDropLinearMap]
  ext y
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨ω, hω, hyω⟩
    obtain ⟨τ, hτ, -, ⟨ρ, -, hρc, hτρ⟩, rfl⟩ := Geometry.mem_facetBoundaryComplex_iff.mp hω
    rw [himage] at hyω
    obtain ⟨z, hz, rfl⟩ := hyω
    have hzΔ : z ∈ stdSimplex ℝ (Fin (n + 2)) := hspace ▸ T.convexHull_subset_space hτ hz
    have hzc : z c = 0 := by
      obtain ⟨w, -, -, hwz⟩ := Finset.mem_convexHull'.mp hz
      rw [← hwz]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero (fun v hv => by rw [hρc v (hτρ hv), mul_zero])
    rw [Geometry.coe_coordDropLinearMap]
    exact Geometry.coordDrop_mem_stdSimplex (by rw [geometry_stdSimplex_eq]; exact hzΔ) hzc
  · intro hy
    let x := Geometry.coordLift n c y
    have hxΔ : x ∈ stdSimplex ℝ (Fin (n + 2)) := by
      rw [← geometry_stdSimplex_eq]
      exact Geometry.coordLift_mem_stdSimplex_iff.mpr hy
    have hxc : x c = 0 := Geometry.coordLift_self n c y
    obtain ⟨t, ht, hxt⟩ := T.mem_space_iff.mp (hspace ▸ hxΔ)
    let I : Finset (Fin (n + 2)) := Finset.univ.erase c
    have hnI : ∀ i ∉ I, i = c := fun i hi => by
      by_contra h
      exact hi (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩)
    have hnn : ∀ v ∈ t, ∀ i, 0 ≤ v i := fun v hv i => (mem_stdSimplex_of_mem_face hspace ht hv).1 i
    have hxt' := mem_convexHull_filter_supportedIn hnn hxt I (fun i hi => hnI i hi ▸ hxc)
    set tc := t.filter fun v => ∀ i ∉ I, v i = 0 with htc
    have htcne : tc.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.coe_empty, convexHull_empty] at hxt'
      exact hxt'
    have htcT : tc ∈ T.faces := T.down_closed ht (Finset.filter_subset _ _) htcne
    obtain ⟨ρ, hρT, htcρ, hρI, hρcard⟩ := exists_face_card_eq_of_supportedIn hfin hspace I htcT
      (fun v hv i hi => (Finset.mem_filter.mp hv).2 i hi)
    have hIcard : I.card = n + 1 := by simp [I]
    have hρc : ∀ v ∈ ρ, v c = 0 := fun v hv => hρI v hv c (by simp [I])
    have hbr : T.toPreAbstractSimplicialComplex.IsBoundaryRidge (n + 1) ρ := by
      refine PreAbstractSimplicialComplex.isBoundaryRidge_iff.mpr
        ⟨PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hρT, by omega⟩, le_antisymm ?_ ?_⟩
      · exact encard_incidentFacets_le_one_of_coord hspace hρT (by omega) hρc
      · obtain ⟨σ, hσT, hρσ, -, hσcard⟩ := exists_face_card_eq_of_supportedIn hfin hspace
          Finset.univ hρT (fun v _ i hi => absurd (Finset.mem_univ i) hi)
        exact Set.one_le_encard_iff_nonempty.mpr ⟨σ,
          PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨hσT, hρσ, by simpa using hσcard⟩⟩
    refine ⟨tc.image (Geometry.coordDrop n c), Geometry.mem_facetBoundaryComplex_iff.mpr
      ⟨tc, htcT, htcne, ⟨ρ, hbr, hρc, htcρ⟩, rfl⟩, ?_⟩
    rw [himage]
    refine ⟨x, hxt', ?_⟩
    rw [Geometry.coe_coordDropLinearMap]
    exact Geometry.coordDrop_coordLift n c y

theorem finite_facetBoundaryComplex (hfin : T.faces.Finite) (c : Fin (n + 2)) :
    (Geometry.facetBoundaryComplex T c).faces.Finite := by
  refine (hfin.image fun τ => τ.image (Geometry.coordDrop n c)).subset ?_
  intro ω hω
  obtain ⟨τ, hτ, -, -, rfl⟩ := Geometry.mem_facetBoundaryComplex_iff.mp hω
  exact ⟨τ, hτ, rfl⟩

end Boundary

/-- A finite geometric triangulation of the simplex is a weak pseudomanifold, recursively
triangulated on its boundary. -/
theorem isWeakPseudomanifold_and_isBoundaryTriangulated : ∀ (n : ℕ)
    (K : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ)), K.faces.Finite →
    K.space = Geometry.stdSimplex n →
    K.toPreAbstractSimplicialComplex.IsWeakPseudomanifold n ∧ Geometry.IsBoundaryTriangulated n K
  | n, K, hfin, hspace => by
    rw [geometry_stdSimplex_eq] at hspace
    have hwp : K.toPreAbstractSimplicialComplex.IsWeakPseudomanifold n := by
      refine PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mpr
        ⟨PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ => ?_,
          fun ρ hρ => encard_incidentFacets_le_two hspace hρ⟩
      obtain ⟨τ, hτ, hστ, -, hτcard⟩ := exists_face_card_eq_of_supportedIn hfin hspace
        Finset.univ hσ (fun v _ i hi => absurd (Finset.mem_univ i) hi)
      exact ⟨τ, hτ, hστ, by simpa using hτcard⟩
    refine ⟨hwp, ?_⟩
    match n, K, hfin, hspace with
    | 0, _, _, _ => trivial
    | m + 1, K, hfin, hspace =>
      refine Geometry.isBoundaryTriangulated_succ_iff.mpr
        ⟨fun ρ hρ => exists_coord_eq_zero_of_isBoundaryRidge hfin hspace hρ, fun c => ?_⟩
      have hfin' := finite_facetBoundaryComplex hfin c
      have hspace' := space_facetBoundaryComplex hfin hspace c
      have ih := isWeakPseudomanifold_and_isBoundaryTriangulated m _ hfin' hspace'
      exact ⟨hfin', ih.1, hspace', ih.2⟩

/-- A finite geometric triangulation of the standard simplex, as a PaperLib
`Geometry.SimplexTriangulation`. -/
def toSimplexTriangulation {n : ℕ} {T : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hfin : T.faces.Finite) (hspace : T.space = stdSimplex ℝ (Fin (n + 1))) :
    Geometry.SimplexTriangulation n where
  toSimplicialComplex := T
  finite_faces := hfin
  isWeakPseudomanifold := (isWeakPseudomanifold_and_isBoundaryTriangulated n T hfin
    (hspace.trans (geometry_stdSimplex_eq n).symm)).1
  space_eq := hspace.trans (geometry_stdSimplex_eq n).symm
  boundary_triangulated := (isWeakPseudomanifold_and_isBoundaryTriangulated n T hfin
    (hspace.trans (geometry_stdSimplex_eq n).symm)).2

/-- **Sperner's lemma, parity form**, for every finite geometric triangulation of the standard
simplex: a Sperner labeling has an odd number of fully labeled facets. This is the parity
statement of §2 of arXiv:1702.07325 and Lemma 3.1 of arXiv:1701.04955; the proof is PaperLib's
door-counting argument, applied through `toSimplexTriangulation`. -/
theorem odd_ncard_fullyLabeled {n : ℕ} {T : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hfin : T.faces.Finite) (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    (ℓ : (Fin (n + 1) → ℝ) → Fin (n + 1)) (hℓ : IsSpernerLabeling T ℓ) :
    Odd {σ ∈ T.faces | σ.card = n + 1 ∧ σ.image ℓ = Finset.univ}.ncard := by
  classical
  let S := toSimplexTriangulation hfin hspace
  have hcorner : ∀ c : Fin (n + 1), ℓ (Geometry.SimplexTriangulation.simplexVertex n c) = c := by
    intro c
    have hv := S.simplexVertex_mem_vertices c
    have hpos := hℓ _ hv
    by_contra hne
    simp only [Geometry.SimplexTriangulation.simplexVertex] at hne hpos
    simp [hne] at hpos
  have hL : S.IsSpernerLabelling 1 ℓ := by
    refine Geometry.SimplexTriangulation.isSpernerLabelling_iff.mpr ⟨fun c => ?_, ?_⟩
    · simpa using hcorner c
    · intro v hv c hvc heq
      have := hℓ v hv
      simp only [Equiv.Perm.coe_one, id_eq] at heq
      rw [heq, hvc] at this
      exact lt_irrefl 0 this
  have hodd := Geometry.SimplexTriangulation.odd_ncard_isPanchromatic_of_isSpernerLabelling hL
  convert hodd using 3
  ext σ
  simp only [Geometry.SimplexTriangulation.mem_elementarySimplices_iff,
    isPanchromatic_iff]
  constructor
  · rintro ⟨hσ, hcard, himg⟩
    refine ⟨⟨hσ, hcard⟩, hcard, ?_⟩
    rw [← Finset.coe_image, himg, Finset.coe_univ]
  · rintro ⟨⟨hσ, hcard⟩, -, himg⟩
    refine ⟨hσ, hcard, ?_⟩
    rw [← Finset.coe_inj, Finset.coe_image, himg, Finset.coe_univ]

end TopComb.FairDivision
