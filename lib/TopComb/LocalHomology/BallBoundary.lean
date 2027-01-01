module

public import TopComb.EquivariantTriangulation.CWStructure
public import TopComb.LocalHomology.Balls
public import TopComb.Nerve.MappingCylinder

/-!
# The boundary complex of a triangulated ball

Let `T` be a finite geometric simplicial complex and `h` a homeomorphism from its space to the unit
ball of `ℝ^d`. The preimage of the unit sphere is the space of a subcomplex of `T`:

* `TopComb.LocalHomology.isZero_closedBall_iff`: the local homology of the ball in the degree `d` is
  zero at the points of the sphere, and only there;
* `TopComb.LocalHomology.norm_eq_one_iff_of_support_eq`: two points of a triangulated ball with the
  same carrier are both on the boundary or both in the interior;
* `TopComb.LocalHomology.ballBoundary`: the boundary complex, the faces of `T` that `h` maps to the
  sphere;
* `TopComb.LocalHomology.mem_space_ballBoundary_iff`,
  `TopComb.LocalHomology.nonempty_space_ballBoundary_homeomorph`: **the boundary complex
  triangulates the sphere**.

The triangulation need not be a combinatorial ball.

## References

* J. R. Munkres, *Elements of Algebraic Topology*, Addison–Wesley, 1984, Section 35.
-/

public section

open CategoryTheory Limits Metric Topology TauCeti PreAbstractSimplicialComplex
  TauCeti.PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex Set
  AbstractSimplicialComplex

namespace TopComb.LocalHomology

section Local

variable {R : Type} [CommRing R] {d : ℕ}

/-- The local homology of a closed ball at the boundary points vanishes in all degrees. -/
theorem isZero_closedBall_of_norm_eq_one (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hx : ‖x.1‖ = 1) (i : ℕ) : IsZero (localHomology (ModuleCat.of R R) {x} i) := by
  -- The ball without a point of the boundary is convex.
  let P := TopPair.ofSubset
    ({x}ᶜ : Set (TopCat.of (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)))
  have : ContractibleSpace P.fst :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).contractibleSpace ⟨0, by simp⟩
  have hconv : Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 \ {x.1}) := by
    refine convex_iff_openSegment_subset.mpr fun y hy z hz w hw => ?_
    have hw1 := (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).openSegment_subset
      hy.1 hz.1 hw
    refine ⟨hw1, fun hwx => ?_⟩
    by_cases hyz : y = z
    · subst hyz
      rw [openSegment_same] at hw
      exact hy.2 (hw.symm.trans hwx)
    · have := (strictConvex_closedBall ℝ (0 : EuclideanSpace ℝ (Fin d)) 1).openSegment_subset
        hy.1 hz.1 hyz hw
      rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, hwx, hx] at this
      exact lt_irrefl _ this
  have : ContractibleSpace P.snd :=
    ((IsEmbedding.subtypeVal.homeomorphImage ({x}ᶜ : Set _)).trans
      (.setCongr (by rw [Set.image_val_compl, Set.image_singleton]))).contractibleSpace_iff.2
        (hconv.contractibleSpace ⟨0, by simp, fun h => by
          rw [Set.mem_singleton_iff] at h
          rw [← h, norm_zero] at hx
          exact zero_ne_one hx⟩)
  rcases i with _ | i
  · exact TopPair.isZero_singularHomology_zero P (ModuleCat.of R R)
  · exact (isZero_reducedSingularHomologyFunctor_of_contractibleSpace _ P.snd i).of_iso
      (asIso (P.reducedSingularHomologyδ (ModuleCat.of R R) i))

/-- **The boundary of a ball is detected by local homology.** The local homology of the closed ball
of dimension `d` in the degree `d` vanishes at the points of the unit sphere, and only there. -/
theorem isZero_closedBall_iff [Nontrivial R] (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    IsZero (localHomology (ModuleCat.of R R) {x} d) ↔ ‖x.1‖ = 1 := by
  refine ⟨fun h => ?_, fun hx => isZero_closedBall_of_norm_eq_one x hx d⟩
  by_contra hne
  have hx : x.1 ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 x.2).lt_of_ne hne)
  let j : ball (0 : EuclideanSpace ℝ (Fin d)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Set.inclusion ball_subset_closedBall
  have hr : Set.range j = Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Set.range_inclusion _
  have hj : IsOpenEmbedding j :=
    ⟨.inclusion ball_subset_closedBall, hr ▸ isOpen_ball.preimage continuous_subtype_val⟩
  have h1 := (h.of_iso (localHomologyIsoOfIsOpenEmbedding _ hj ⟨x.1, hx⟩ d)).of_iso
    (localHomologyIsoOfIsOpenEmbedding _
      (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := 1)).isOpenEmbedding_subtypeVal
        ⟨x.1, hx⟩ d).symm
  have h2 := singularHomologyComplSingletonFinrankIso (ModuleCat.of R R)
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin d))) (x := x.1) trivial
  rw [finrank_euclideanSpace_fin] at h2
  exact not_subsingleton R (ModuleCat.isZero_iff_subsingleton.1 (h1.of_iso h2.symm))

/-- **Carriers of boundary points.** Two points of a triangulated ball with the same carrier are
both on the boundary or both in the interior. -/
theorem norm_eq_one_iff_of_support_eq {ι : Type} [Finite ι] {K : PreAbstractSimplicialComplex ι}
    (e : Nerve.Poly K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) {x y : Nerve.Poly K}
    (h : x.1.1.support = y.1.1.support) : ‖(e x).1‖ = 1 ↔ ‖(e y).1‖ = 1 := by
  obtain ⟨n, ⟨q⟩⟩ := Finite.exists_equiv_fin ι
  let _ : LinearOrder ι := LinearOrder.lift' q q.injective
  have key : ∀ z : Nerve.Poly K, ‖(e z).1‖ = 1 ↔ IsZero (localHomology (ModuleCat.of ℤ ℤ) {z} d) :=
    fun z => by
      rw [← isZero_closedBall_iff (R := ℤ)]
      exact (isoOfHomeomorph (ModuleCat.of ℤ ℤ) e z d).isZero_iff.symm
  rw [key, key]
  have := Fintype.ofFinite ι
  by_cases hc : x.1.1.support.card ≤ d + 1
  · rw [isZero_iff_acyc_link ℤ x (j := d + 1 - x.1.1.support.card) (by omega),
      isZero_iff_acyc_link ℤ y (j := d + 1 - x.1.1.support.card) (by rw [← h]; omega), h]
  · exact iff_of_true (isZero_of_lt _ x (by omega)) (isZero_of_lt _ y (by rw [← h]; omega))

end Local

section Geometric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : Geometry.SimplicialComplex ℝ E}
  {d : ℕ}

/-- **The boundary complex of a triangulated ball** `T` with a homeomorphism `h` from its space to
the unit ball: the faces that `h` maps to the unit sphere. -/
def ballBoundary (T : Geometry.SimplicialComplex ℝ E)
    (h : T.space ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s | s ∈ T.faces ∧ ∀ x : T.space, x.1 ∈ convexHull ℝ (s : Set E) → ‖(h x).1‖ = 1}
  isRelLowerSet_faces := fun _ hs => ⟨T.nonempty_of_mem_faces hs.1, fun _ ht hne =>
    ⟨T.down_closed hs.1 ht hne, fun x hx => hs.2 x (convexHull_mono (Finset.coe_subset.2 ht) hx)⟩⟩
  indep := fun hs => T.indep hs.1
  inter_subset_convexHull := fun hs ht => T.inter_subset_convexHull hs.1 ht.1

variable {h : T.space ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1}

theorem mem_faces_ballBoundary {s : Finset E} : s ∈ (ballBoundary T h).faces ↔
    s ∈ T.faces ∧ ∀ x : T.space, x.1 ∈ convexHull ℝ (s : Set E) → ‖(h x).1‖ = 1 := Iff.rfl

/-- Every boundary point of a triangulated ball lies in a face that consists of boundary points. -/
theorem exists_mem_faces_ballBoundary (hT : T.faces.Finite) {x : T.space} (hx : ‖(h x).1‖ = 1) :
    ∃ s ∈ (ballBoundary T h).faces, x.1 ∈ convexHull ℝ (s : Set E) := by
  classical
  have : Finite {v : E // {v} ∈ T.faces} :=
    (hT.preimage Finset.singleton_injective.injOn).to_subtype
  obtain ⟨n, ⟨q⟩⟩ := Finite.exists_equiv_fin {v : E // {v} ∈ T.faces}
  let p : Fin n ↪ E := q.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let A := EquivariantTriangulation.vertexScheme T p fun v => (q.symm v).2
  obtain ⟨e, he⟩ : ∃ e : A.Realization ≃ₜ T.space,
      ∀ x, (e x : E) = Finsupp.linearCombination ℝ p x.1 :=
    EquivariantTriangulation.exists_realization_homeomorph T p
      (fun v => (q.symm v).2) fun x hx => ⟨q ⟨x, hx⟩, by simp [p]⟩
  let Λ : (Fin n →₀ ℝ) →ₗ[ℝ] E := Finsupp.linearCombination ℝ p
  have hΛ : ∀ σ : Finset (Fin n),
      Λ '' convexHull ℝ ((Finsupp.single · (1 : ℝ)) '' (σ : Set (Fin n))) =
        convexHull ℝ (σ.map p : Set E) := by
    intro σ
    rw [Λ.image_convexHull, ← image_comp, Finset.coe_map]
    congr 1
    exact image_congr fun v _ => by simp [Λ]
  obtain ⟨u, rfl⟩ := e.surjective x
  have hu : u.1.support ∈ A := support_mem A u
  have hu1 : u.1 ∈ convexHull ℝ ((Finsupp.single · (1 : ℝ)) '' (u.1.support : Set (Fin n))) := by
    have := mem_convexHull_carrier A u
    simpa only [Finset.coe_image, carrier_val] using this
  have hsub : convexHull ℝ (u.1.support.map p : Set E) ⊆ T.space := T.convexHull_subset_space hu
  have hxs : (e u).1 ∈ convexHull ℝ (u.1.support.map p : Set E) := by
    rw [he, ← hΛ]
    exact mem_image_of_mem Λ hu1
  refine ⟨u.1.support.map p, ⟨hu, fun y hy => ?_⟩, hxs⟩
  obtain ⟨w, hw, hwy⟩ := (hΛ _).superset hy
  -- the points of the segment from `y` to `x` other than `y` have the carrier of `x`
  let γ : ℝ → E := fun t => (1 - t) • y.1 + t • (e u).1
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ T.space := fun t ht =>
    hsub (convex_convexHull ℝ _ hy hxs (sub_nonneg.2 ht.2) ht.1 (by ring))
  have hγ1 : ∀ t (ht : t ∈ Ioc (0 : ℝ) 1), ‖(h ⟨γ t, hγ t ⟨ht.1.le, ht.2⟩⟩).1‖ = 1 := by
    intro t ht
    have h1 : (1 - t) • w + t • u.1 ∈
        convexHull ℝ ((Finsupp.single · (1 : ℝ)) '' (u.1.support : Set (Fin n))) :=
      convex_convexHull ℝ _ hw hu1 (sub_nonneg.2 ht.2) ht.1.le (by ring)
    have h2 : (1 - t) • w + t • u.1 ∈ (standardGeometricComplex A).space := by
      refine mem_realization_iff.2 ⟨u.1.support, hu, ?_⟩
      simpa only [Finset.coe_image] using h1
    have h3 : ((1 - t) • w + t • u.1).support = u.1.support := by
      refine ((mem_standardSimplex_iff.1 h1).2.2).antisymm fun v hv => ?_
      rw [Finsupp.mem_support_iff] at hv ⊢
      have h4 : 0 < u.1 v := ((mem_standardSimplex_iff.1 hu1).1 v).lt_of_ne hv.symm
      have h5 : 0 ≤ (1 - t) * w v :=
        mul_nonneg (sub_nonneg.2 ht.2) ((mem_standardSimplex_iff.1 hw).1 v)
      have h6 := mul_pos ht.1 h4
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      linarith
    have h7 : e ⟨_, h2⟩ = ⟨γ t, hγ t ⟨ht.1.le, ht.2⟩⟩ := by
      refine Subtype.ext ((he _).trans ?_)
      change Λ ((1 - t) • w + t • u.1) = (1 - t) • y.1 + t • (e u).1
      rw [map_add, map_smul, map_smul, hwy, he]
    rw [← h7]
    let e' := (Nerve.realizationHomeomorph A).symm.trans (e.trans h)
    have h8 := norm_eq_one_iff_of_support_eq e' (x := Nerve.realizationHomeomorph A ⟨_, h2⟩)
      (y := Nerve.realizationHomeomorph A u) (by
        rw [Nerve.realizationHomeomorph_val, Nerve.realizationHomeomorph_val, h3])
    simp only [e', Homeomorph.trans_apply, Homeomorph.symm_apply_apply] at h8
    exact h8.2 hx
  -- the point `y` is a limit of these points
  let g : Icc (0 : ℝ) 1 → ℝ := fun t => ‖(h ⟨γ t, hγ t t.2⟩).1‖
  have hg : Continuous g := by
    have : Continuous fun t : Icc (0 : ℝ) 1 => (⟨γ t, hγ t t.2⟩ : T.space) :=
      Continuous.subtype_mk (by fun_prop) _
    fun_prop
  have hcl : IsClosed {t | g t = 1} := isClosed_eq hg continuous_const
  have hdense : closure {t : Icc (0 : ℝ) 1 | 0 < t.1} = univ := by
    rw [eq_univ_iff_forall]
    rintro ⟨t, ht⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨⟨min (ε / 2) 1, by positivity, min_le_right _ _⟩,
        lt_min (half_pos hε) one_pos, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      exact (min_le_left _ _).trans_lt (by linarith)
    · exact subset_closure h0
  have h9 : (⟨0, by simp⟩ : Icc (0 : ℝ) 1) ∈ {t | g t = 1} :=
    hcl.closure_subset_iff.2 (fun t ht => hγ1 t.1 ⟨ht, t.2.2⟩) (hdense ▸ mem_univ _)
  have h10 : (⟨γ 0, hγ 0 (by simp)⟩ : T.space) = y := Subtype.ext (by simp [γ])
  rw [← h10]
  exact h9

/-- **The space of the boundary complex** consists of the points that are mapped to the unit sphere.
-/
theorem mem_space_ballBoundary_iff (hT : T.faces.Finite) (x : T.space) :
    x.1 ∈ (ballBoundary T h).space ↔ ‖(h x).1‖ = 1 := by
  rw [Geometry.SimplicialComplex.mem_space_iff]
  exact ⟨fun ⟨_, hs, hx⟩ => hs.2 x hx, exists_mem_faces_ballBoundary hT⟩

theorem space_ballBoundary_subset : (ballBoundary T h).space ⊆ T.space := fun x hx => by
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
  exact T.convexHull_subset_space hs.1 hxs

theorem finite_faces_ballBoundary (hT : T.faces.Finite) : (ballBoundary T h).faces.Finite :=
  hT.subset fun _ hs => hs.1

/-- **The boundary complex of a triangulated ball triangulates the sphere.** -/
theorem nonempty_space_ballBoundary_homeomorph (hT : T.faces.Finite) :
    Nonempty ((ballBoundary T h).space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  refine ⟨{
    toFun := fun x => ⟨(h ⟨x.1, space_ballBoundary_subset x.2⟩).1,
      mem_sphere_zero_iff_norm.2 ((mem_space_ballBoundary_iff hT _).1 x.2)⟩
    invFun := fun y => ⟨(h.symm ⟨y.1, sphere_subset_closedBall y.2⟩).1,
      (mem_space_ballBoundary_iff hT _).2 (by
        rw [h.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 y.2)⟩
    left_inv := fun x => Subtype.ext (by simp)
    right_inv := fun y => Subtype.ext (by simp)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }⟩

end Geometric

end TopComb.LocalHomology
