module

public import TopComb.Polytopes.LowerFaces
public import TopComb.Polytopes.SubdivisionComplexes

/-!
# Regular subdivisions as polyhedral complexes

* `TopComb.GeometricPolyhedralComplex.IsRegular`: **a complex is regular** if it consists of the
  projections of the lower faces of a polytope in `E × ℝ`.
* `TopComb.GeometricPolyhedralComplex.isRegular_iff_exists_function`,
  `TopComb.GeometricPolyhedralComplex.isRegular_iff_exists_heights`: **a finite complex with a
  convex underlying set is regular if and only if there is a function on the underlying set, or on
  the vertices, such that every cell is the set on which the function agrees with an affine function
  below it.** `TopComb.GeometricPolyhedralComplex.lowerComplex_liftedPolytope` gives the polytope.
* `TopComb.Subdivisions.toComplex_regularSubdivision`: the complex of
  `TopComb.Subdivisions.regularSubdivision a h` consists of the projections of the lower faces of
  `conv {(a i, h i)}`.
* `TopComb.Subdivisions.Subdivision.isRegular_iff_toComplex`: **a subdivision of a point
  configuration is regular if and only if its complex is regular.**
* `TopComb.Polytopes.exists_polytope_of_convexOn`: a convex function that is piecewise linear on a
  polytope `Q` is the lower envelope of a polytope with the projection `Q`.
* `TopComb.GeometricPolyhedralComplex.exists_isRegular_of_convexOn`: hence such a function
  determines a regular subdivision of `Q`.
* `TopComb.GeometricPolyhedralComplex.isRegular_pi_iff`: **a product of finite complexes with convex
  nonempty underlying sets is regular if and only if every factor is regular.**

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 5.1.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.Subdivisions

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The convex hull of finitely many points `(v, h v)` in `E × ℝ`. -/
def liftedPolytope (V : Set E) (h : E → ℝ) : Set (E × ℝ) :=
  convexHull ℝ ((fun v => (v, h v)) '' V)

theorem isPolytope_liftedPolytope {V : Set E} (hV : V.Finite) (h : E → ℝ) :
    IsPolytope (liftedPolytope V h) := by
  classical
  rw [liftedPolytope, ← (hV.image _).coe_toFinset]
  exact isPolytope_convexHull_finset _

/-- The projection of the lifted polytope is the convex hull of the points. -/
theorem fst_image_liftedPolytope (V : Set E) (h : E → ℝ) :
    Prod.fst '' liftedPolytope V h = convexHull ℝ V := by
  change LinearMap.fst ℝ E ℝ '' _ = _
  rw [liftedPolytope, LinearMap.image_convexHull, image_image]
  exact congrArg _ (image_id V)

/-- An affine function is below the lifted polytope if it is below the heights. -/
theorem le_of_mem_liftedPolytope {V : Set E} {h : E → ℝ} {ℓ : E →ᵃ[ℝ] ℝ}
    (hℓ : ∀ v ∈ V, ℓ v ≤ h v) {p : E × ℝ} (hp : p ∈ liftedPolytope V h) : ℓ p.1 ≤ p.2 := by
  have h1 : liftedPolytope V h ⊆ {p : E × ℝ | ℓ p.1 ≤ p.2} := by
    refine convexHull_min (by rintro _ ⟨v, hv, rfl⟩; exact hℓ v hv)
      fun p hp q hq s t hs ht hst => ?_
    change ℓ (s • p.1 + t • q.1) ≤ s * p.2 + t * q.2
    rw [Convex.combo_affine_apply hst]
    exact add_le_add (mul_le_mul_of_nonneg_left hp hs) (mul_le_mul_of_nonneg_left hq ht)
  exact h1 hp

/-- The points over which the graph of an affine function meets a convex set form a convex set. -/
theorem convex_setOf_mem_graph {P : Set (E × ℝ)} (hP : Convex ℝ P) (ℓ : E →ᵃ[ℝ] ℝ) :
    Convex ℝ {x | (x, ℓ x) ∈ P} := fun x hx y hy s t hs ht hst => by
  change (s • x + t • y, ℓ (s • x + t • y)) ∈ P
  rw [Convex.combo_affine_apply hst]
  exact hP hx hy hs ht hst

/-- **The cells of the lifted polytope**: if `ℓ` is an affine function below the heights, then the
points `x` such that `(x, ℓ x)` lies in the lifted polytope are the convex combinations of the
points at which `ℓ` agrees with the heights. -/
theorem setOf_mem_liftedPolytope [FiniteDimensional ℝ E] {V : Set E} (hV : V.Finite) {h : E → ℝ}
    {ℓ : E →ᵃ[ℝ] ℝ} (hℓ : ∀ v ∈ V, ℓ v ≤ h v) :
    {x | (x, ℓ x) ∈ liftedPolytope V h} = convexHull ℝ {v ∈ V | ℓ v = h v} := by
  have hP := isPolytope_liftedPolytope hV h
  have hF := isFace_setOf_snd_eq (P := liftedPolytope V h) (ℓ := ℓ)
    fun p hp => le_of_mem_liftedPolytope hℓ hp
  ext x
  constructor
  · intro hx
    have h1 : (x, ℓ x) ∈ {p ∈ liftedPolytope V h | p.2 = ℓ p.1} := ⟨hx, rfl⟩
    rw [hF.eq_convexHull_extremePoints hP] at h1
    have h2 : (LinearMap.fst ℝ E ℝ) (x, ℓ x) ∈ LinearMap.fst ℝ E ℝ '' _ := mem_image_of_mem _ h1
    rw [LinearMap.image_convexHull] at h2
    refine convexHull_mono ?_ h2
    rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩
    obtain ⟨v, hv, rfl⟩ := extremePoints_convexHull_subset hp
    exact ⟨hv, hp'.2.symm⟩
  · intro hx
    have h1 : Convex ℝ {x | (x, ℓ x) ∈ liftedPolytope V h} :=
      convex_setOf_mem_graph (convex_convexHull ℝ _) ℓ
    refine convexHull_min (fun v hv => ?_) h1 hx
    change (v, ℓ v) ∈ liftedPolytope V h
    rw [hv.2]
    exact subset_convexHull ℝ _ ⟨v, hv.1, rfl⟩

/-! ### Piecewise linear convex functions -/

/-- **Piecewise linear convex functions**: if a convex function `f` on `Q` is affine on each of
finitely many polytopes that cover `Q`, then the convex hull of its graph is a polytope with the
projection `Q` and the lower envelope `f`. -/
theorem exists_polytope_of_convexOn {Q : Set E} {f : E → ℝ} (hf : ConvexOn ℝ Q f)
    {𝒜 : Set (Set E)} (hfin : 𝒜.Finite) (h𝒜 : ∀ A ∈ 𝒜, IsPolytope A) (hcov : ⋃₀ 𝒜 = Q)
    (haff : ∀ A ∈ 𝒜, ∃ ℓ : E →ᵃ[ℝ] ℝ, EqOn f ℓ A) :
    IsPolytope (convexHull ℝ ((fun x => (x, f x)) '' Q)) ∧
      Prod.fst '' convexHull ℝ ((fun x => (x, f x)) '' Q) = Q ∧
      ∀ x ∈ Q, IsLeast {y | (x, y) ∈ convexHull ℝ ((fun x => (x, f x)) '' Q)} (f x) := by
  set V : Set E := ⋃ A ∈ 𝒜, A.extremePoints ℝ with hVdef
  have hV : V.Finite := hfin.biUnion fun A hA => (h𝒜 A hA).extremePoints_finite
  have hVQ : V ⊆ Q := iUnion₂_subset fun A hA =>
    extremePoints_subset.trans (hcov ▸ subset_sUnion_of_mem hA)
  have heq : convexHull ℝ ((fun x => (x, f x)) '' Q) = liftedPolytope V f := by
    refine (convexHull_min ?_ (convex_convexHull ℝ _)).antisymm (convexHull_mono (image_mono hVQ))
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨A, hA, hxA⟩ := hcov.symm.subset hx
    obtain ⟨ℓ, hℓ⟩ := haff A hA
    have h1 : Convex ℝ {x | (x, ℓ x) ∈ liftedPolytope V f} :=
      convex_setOf_mem_graph (convex_convexHull ℝ _) ℓ
    change (x, f x) ∈ liftedPolytope V f
    rw [hℓ hxA]
    rw [(h𝒜 A hA).convexHull_extremePoints] at hxA
    refine convexHull_min (fun v hv => ?_) h1 hxA
    change (v, ℓ v) ∈ liftedPolytope V f
    rw [← hℓ (extremePoints_subset hv)]
    exact subset_convexHull ℝ _ ⟨v, mem_iUnion₂.2 ⟨A, hA, hv⟩, rfl⟩
  refine ⟨heq ▸ isPolytope_liftedPolytope hV f, ?_, fun x hx =>
    ⟨subset_convexHull ℝ _ ⟨x, hx, rfl⟩, fun y hy => ?_⟩⟩
  · have := fst_image_liftedPolytope Q f
    rwa [hf.1.convexHull_eq] at this
  · have h1 : convexHull ℝ ((fun x => (x, f x)) '' Q) ⊆ {p : E × ℝ | p.1 ∈ Q ∧ f p.1 ≤ p.2} :=
      convexHull_min (by rintro _ ⟨z, hz, rfl⟩; exact ⟨hz, le_rfl⟩) hf.convex_epigraph
    exact (h1 hy).2

end TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Γ : GeometricPolyhedralComplex E}

/-! ### Regular complexes -/

/-- **A regular complex**: the projections of the lower faces of a polytope in `E × ℝ`. Its
underlying set is the projection of the polytope, so it is a regular subdivision of this projection.
-/
def IsRegular (Γ : GeometricPolyhedralComplex E) : Prop :=
  ∃ (P : Set (E × ℝ)) (hP : IsPolytope P), lowerComplex hP = Γ

theorem isRegular_lowerComplex {P : Set (E × ℝ)} (hP : IsPolytope P) :
    (lowerComplex hP).IsRegular := ⟨P, hP, rfl⟩

theorem IsRegular.finite (h : Γ.IsRegular) : Γ.cells.Finite := by
  obtain ⟨P, hP, rfl⟩ := h
  exact finite_cells_lowerComplex hP

theorem IsRegular.convex (h : Γ.IsRegular) : Convex ℝ (⋃₀ Γ.cells) := by
  obtain ⟨P, hP, rfl⟩ := h
  rw [sUnion_cells_lowerComplex]
  exact hP.convex.linear_image (LinearMap.fst ℝ E ℝ)

/-- **Regular subdivisions from heights of the vertices**: suppose that for every cell there is an
affine function below the heights `h` that agrees with them exactly at the vertices in the cell.
Then the complex consists of the projections of the lower faces of the polytope
`conv {(v, h v)}`. -/
theorem lowerComplex_liftedPolytope (hfin : Γ.cells.Finite) (hconv : Convex ℝ (⋃₀ Γ.cells))
    {h : E → ℝ} (H : ∀ P ∈ Γ.cells, ∃ ℓ : E →ᵃ[ℝ] ℝ, ∀ v ∈ Γ.vertices,
      ℓ v ≤ h v ∧ (ℓ v = h v ↔ v ∈ P)) :
    lowerComplex (isPolytope_liftedPolytope (finite_vertices hfin) h) = Γ := by
  symm
  refine eq_of_subset_of_sUnion (fun P hP => ?_) ?_
  · obtain ⟨ℓ, hℓ⟩ := H P hP
    refine (mem_cells_lowerComplex_iff _).2 ⟨Γ.nonempty hP, ℓ,
      fun p hp => le_of_mem_liftedPolytope (fun v hv => (hℓ v hv).1) hp, ?_⟩
    rw [setOf_mem_liftedPolytope (finite_vertices hfin) fun v hv => (hℓ v hv).1]
    conv_lhs => rw [← convexHull_vertices_inter hP]
    refine congrArg _ (Set.ext fun v => and_congr_right fun hv => (hℓ v hv).2.symm)
  · rw [sUnion_cells_lowerComplex, fst_image_liftedPolytope, convexHull_vertices hconv]

/-- **A finite complex with a convex underlying set is regular if and only if there is a function
such that every cell is the set on which the function agrees with an affine function below it.** -/
theorem isRegular_iff_exists_function (hfin : Γ.cells.Finite) (hconv : Convex ℝ (⋃₀ Γ.cells)) :
    Γ.IsRegular ↔ ∃ f : E → ℝ, ∀ P ∈ Γ.cells, ∃ ℓ : E →ᵃ[ℝ] ℝ, ∀ x ∈ ⋃₀ Γ.cells,
      ℓ x ≤ f x ∧ (ℓ x = f x ↔ x ∈ P) := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    refine ⟨lowerEnvelope P, fun Q hQ => ?_⟩
    obtain ⟨-, ℓ, hℓ, rfl⟩ := (mem_cells_lowerComplex_iff_lowerEnvelope hP).1 hQ
    rw [sUnion_cells_lowerComplex]
    exact ⟨ℓ, fun x hx => ⟨hℓ x hx, fun h => ⟨hx, h⟩, fun h => h.2⟩⟩
  · rintro ⟨f, hf⟩
    refine ⟨_, _, lowerComplex_liftedPolytope hfin hconv (h := f) fun P hP => ?_⟩
    obtain ⟨ℓ, hℓ⟩ := hf P hP
    exact ⟨ℓ, fun v hv => hℓ v (vertices_subset_sUnion hv)⟩

/-- **Regularity in terms of heights of the vertices.** -/
theorem isRegular_iff_exists_heights (hfin : Γ.cells.Finite) (hconv : Convex ℝ (⋃₀ Γ.cells)) :
    Γ.IsRegular ↔ ∃ h : E → ℝ, ∀ P ∈ Γ.cells, ∃ ℓ : E →ᵃ[ℝ] ℝ, ∀ v ∈ Γ.vertices,
      ℓ v ≤ h v ∧ (ℓ v = h v ↔ v ∈ P) := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := (isRegular_iff_exists_function hfin hconv).1 h
    refine ⟨f, fun P hP => ?_⟩
    obtain ⟨ℓ, hℓ⟩ := hf P hP
    exact ⟨ℓ, fun v hv => hℓ v (vertices_subset_sUnion hv)⟩
  · exact fun ⟨h, H⟩ => ⟨_, _, lowerComplex_liftedPolytope hfin hconv H⟩

/-- The complex of the faces of a polytope is regular. -/
theorem isRegular_faceComplex {P : Set E} (hP : IsPolytope P) : (faceComplex hP).IsRegular := by
  have hU := sUnion_cells_faceComplex hP
  refine (isRegular_iff_exists_function (finite_cells_faceComplex hP) (hU.symm ▸ hP.convex)).2
    ⟨0, fun F hF => ?_⟩
  obtain ⟨ℓ, hℓ, rfl⟩ := exists_affineMap_of_isFace ((mem_cells_faceComplex hP).1 hF).1
  rw [hU]
  exact ⟨ℓ, fun x hx => ⟨hℓ x hx, fun h => ⟨hx, h⟩, fun h => h.2⟩⟩

/-- **A piecewise linear convex function on a polytope determines a regular subdivision.** The
polytope `P = conv {(x, f x) | x ∈ Q}` has the projection `Q` and the lower envelope `f`; the cells
of the subdivision are the nonempty sets on which `f` agrees with an affine function below it. -/
theorem exists_isRegular_of_convexOn {Q : Set E} {f : E → ℝ} (hf : ConvexOn ℝ Q f)
    {𝒜 : Set (Set E)} (hfin : 𝒜.Finite) (h𝒜 : ∀ A ∈ 𝒜, IsPolytope A) (hcov : ⋃₀ 𝒜 = Q)
    (haff : ∀ A ∈ 𝒜, ∃ ℓ : E →ᵃ[ℝ] ℝ, EqOn f ℓ A) :
    ∃ hP : IsPolytope (convexHull ℝ ((fun x => (x, f x)) '' Q)),
      ⋃₀ (lowerComplex hP).cells = Q ∧
      ∀ R, R ∈ (lowerComplex hP).cells ↔ R.Nonempty ∧
        ∃ ℓ : E →ᵃ[ℝ] ℝ, (∀ x ∈ Q, ℓ x ≤ f x) ∧ R = {x ∈ Q | ℓ x = f x} := by
  obtain ⟨hP, hQ, hmin⟩ := exists_polytope_of_convexOn hf hfin h𝒜 hcov haff
  have henv : ∀ x ∈ Q, lowerEnvelope (convexHull ℝ ((fun x => (x, f x)) '' Q)) x = f x :=
    fun x hx => (hmin x hx).csInf_eq
  refine ⟨hP, by rw [sUnion_cells_lowerComplex, hQ], fun R => ?_⟩
  rw [mem_cells_lowerComplex_iff_lowerEnvelope hP, hQ]
  refine and_congr_right fun _ => exists_congr fun ℓ => and_congr
    (forall₂_congr fun x hx => by rw [henv x hx]) ?_
  rw [show {x ∈ Q | ℓ x = lowerEnvelope (convexHull ℝ ((fun x => (x, f x)) '' Q)) x} =
    {x ∈ Q | ℓ x = f x} from Set.ext fun x => and_congr_right fun hx => by rw [henv x hx]]

/-! ### Products -/

section Pi

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  {Γ : ∀ i, GeometricPolyhedralComplex (E i)}

omit [∀ i, FiniteDimensional ℝ (E i)] in
theorem convex_sUnion_pi (hconv : ∀ i, Convex ℝ (⋃₀ (Γ i).cells)) :
    Convex ℝ (⋃₀ (pi Γ).cells) := by
  rw [sUnion_cells_pi]
  exact convex_pi fun i _ => hconv i

/-- **Heights of a product**: the sums of the heights of the factors. -/
theorem lowerComplex_liftedPolytope_pi (hfin : ∀ i, (Γ i).cells.Finite)
    (hconv : ∀ i, Convex ℝ (⋃₀ (Γ i).cells)) {h : ∀ i, E i → ℝ}
    (H : ∀ i, ∀ P ∈ (Γ i).cells, ∃ ℓ : E i →ᵃ[ℝ] ℝ, ∀ v ∈ (Γ i).vertices,
      ℓ v ≤ h i v ∧ (ℓ v = h i v ↔ v ∈ P)) :
    lowerComplex (isPolytope_liftedPolytope (finite_vertices (finite_cells_pi hfin))
      fun x => ∑ i, h i (x i)) = pi Γ := by
  refine lowerComplex_liftedPolytope (finite_cells_pi hfin) (convex_sUnion_pi hconv) ?_
  rintro _ ⟨P, hP, rfl⟩
  choose ℓ hℓ using fun i => H i (P i) (hP i)
  refine ⟨∑ i, (ℓ i).comp (LinearMap.proj (R := ℝ) (φ := E) i).toAffineMap, fun v hv => ?_⟩
  rw [vertices_pi] at hv
  have h1 : (∑ i, (ℓ i).comp (LinearMap.proj (R := ℝ) (φ := E) i).toAffineMap : _ →ᵃ[ℝ] ℝ) v =
      ∑ i, ℓ i (v i) := by simp
  rw [h1]
  refine ⟨Finset.sum_le_sum fun i _ => (hℓ i _ (hv i (mem_univ i))).1, ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le fun i _ => (hℓ i _ (hv i (mem_univ i))).1]
  exact ⟨fun h i _ => (hℓ i _ (hv i (mem_univ i))).2.1 (h i (Finset.mem_univ i)),
    fun h i _ => (hℓ i _ (hv i (mem_univ i))).2.2 (h i (mem_univ i))⟩

/-- **A product of finite complexes with nonempty convex underlying sets is regular if and only if
every factor is regular.** -/
theorem isRegular_pi_iff (hne : ∀ i, (Γ i).cells.Nonempty) (hfin : ∀ i, (Γ i).cells.Finite)
    (hconv : ∀ i, Convex ℝ (⋃₀ (Γ i).cells)) :
    (pi Γ).IsRegular ↔ ∀ i, (Γ i).IsRegular := by
  classical
  constructor
  · intro h i
    obtain ⟨f, hf⟩ := (isRegular_iff_exists_function (finite_cells_pi hfin)
      (convex_sUnion_pi hconv)).1 h
    choose P hP using hne
    choose x hx using fun i => (Γ i).nonempty (hP i)
    let u : E i →ᵃ[ℝ] ∀ j, E j :=
      (LinearMap.single ℝ E i).toAffineMap + AffineMap.const ℝ (E i) (Function.update x i 0)
    have hu : ∀ y, u y = Function.update x i y := fun y => by
      ext j
      change Pi.single i y j + Function.update x i 0 j = _
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj]
    refine (isRegular_iff_exists_function (hfin i) (hconv i)).2 ⟨f ∘ u, fun Q hQ => ?_⟩
    obtain ⟨ℓ, hℓ⟩ := hf (univ.pi (Function.update P i Q)) ⟨Function.update P i Q, fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact hP j, rfl⟩
    have hmem : ∀ (R : Set (E i)) y, u y ∈ univ.pi (Function.update P i R) ↔ y ∈ R := by
      intro R y
      rw [hu]
      constructor
      · intro h
        simpa using h i (mem_univ i)
      · intro h j _
        rcases eq_or_ne j i with rfl | hj
        · simpa using h
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
          exact hx j
    refine ⟨ℓ.comp u, fun y hy => ?_⟩
    obtain ⟨R, hR, hy⟩ := hy
    have h1 := hℓ (u y) ⟨_, ⟨Function.update P i R, fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact hP j, rfl⟩, (hmem R y).2 hy⟩
    rw [hmem Q y] at h1
    exact h1
  · intro h
    choose f hf using fun i => (isRegular_iff_exists_heights (hfin i) (hconv i)).1 (h i)
    exact ⟨_, _, lowerComplex_liftedPolytope_pi hfin hconv hf⟩

end Pi

end TopComb.GeometricPolyhedralComplex

namespace TopComb.Subdivisions

/-! ### Regular subdivisions of point configurations -/

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a : ι → E} {h : ι → ℝ}

omit [FiniteDimensional ℝ E] in
/-- The convex hull of the lifted configuration is a polytope. -/
theorem isPolytope_liftedConfiguration (a : ι → E) (h : ι → ℝ) :
    IsPolytope (convexHull ℝ (range fun i => (a i, h i))) := by
  classical
  refine ⟨Finset.univ.image fun i => (a i, h i), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, image_univ]

/-- **The cells of a regular subdivision are the projections of the lower faces of the polytope
`conv {(a i, h i)}`.** -/
theorem toComplex_regularSubdivision (a : ι → E) (h : ι → ℝ) :
    (regularSubdivision a h).toComplex =
      lowerComplex (isPolytope_liftedConfiguration a h) := by
  have hle : ∀ ℓ : E →ᵃ[ℝ] ℝ, (∀ i, ℓ (a i) ≤ h i) →
      ∀ p ∈ convexHull ℝ (range fun i => (a i, h i)), ℓ p.1 ≤ p.2 := by
    intro ℓ hℓ p hp
    obtain ⟨w, hw⟩ := mem_convexHull_range_iff.1 hp
    have h1 : IsRep a w p.1 := ⟨hw.nonneg, hw.sum_eq, by rw [← hw.sum_smul, Prod.fst_sum]; rfl⟩
    have h2 : p.2 = ∑ i, w i * h i := by rw [← hw.sum_smul, Prod.snd_sum]; rfl
    rw [h2]
    exact h1.le_cost fun i _ => hℓ i
  refine GeometricPolyhedralComplex.eq_of_subset_of_sUnion ?_ ?_
  · rintro _ ⟨C, ⟨hC, ℓ, hℓ, hCℓ⟩, rfl⟩
    refine (mem_cells_lowerComplex_iff _).2 ⟨(hC.to_set.image a).convexHull, ℓ, hle ℓ hℓ, ?_⟩
    ext x
    rw [mem_convexHull_image_iff]
    change _ ↔ (x, ℓ x) ∈ convexHull ℝ (range fun i => (a i, h i))
    rw [mem_convexHull_range_iff]
    constructor
    · rintro ⟨w, hw, hwC⟩
      refine ⟨w, hw.nonneg, hw.sum_eq, Prod.ext ?_ ?_⟩
      · rw [Prod.fst_sum]
        exact hw.sum_smul
      · rw [Prod.snd_sum]
        exact (hw.cost_eq_iff fun i _ => hℓ i).2 fun i hi => (hCℓ i).1 (hwC i hi)
    · rintro ⟨w, hw⟩
      have h1 : IsRep a w x := ⟨hw.nonneg, hw.sum_eq, by
        have := congrArg Prod.fst hw.sum_smul
        rwa [Prod.fst_sum] at this⟩
      have h2 : ∑ i, w i * h i = ℓ x := by
        have := congrArg Prod.snd hw.sum_smul
        rwa [Prod.snd_sum] at this
      exact ⟨w, h1, fun i hi => (hCℓ i).2 ((h1.cost_eq_iff fun i _ => hℓ i).1 h2 i hi)⟩
  · rw [sUnion_cells_lowerComplex, Subdivision.sUnion_cells_toComplex]
    change LinearMap.fst ℝ E ℝ '' _ ⊆ _
    rw [LinearMap.image_convexHull, ← range_comp]
    exact Subset.rfl

namespace Subdivision

variable {S T : Subdivision a}

/-- A subdivision whose cells are cells of `T` is equal to `T`. -/
theorem eq_of_cells_subset (h : S.cells ⊆ T.cells) : S = T := by
  refine Subdivision.ext (h.antisymm fun C hC => ?_)
  obtain ⟨x, w, hw, hwC⟩ := exists_isRep_pos a (T.nonempty hC)
  have hx : x ∈ convexHull ℝ (range a) := mem_convexHull_range_iff.2 ⟨w, hw⟩
  obtain ⟨D, hD, w', hw', hwD⟩ := S.exists_isRep hx
  exact S.mem_of_isCellFace hD (isCellFace_of_isRep hC (h hD) hw hwC hw' hwD) (T.nonempty hC)

/-- **A subdivision of a point configuration is regular if and only if its complex is regular.** -/
theorem isRegular_iff_toComplex : S.IsRegular ↔ S.toComplex.IsRegular := by
  classical
  constructor
  · rintro ⟨h, rfl⟩
    rw [toComplex_regularSubdivision]
    exact GeometricPolyhedralComplex.isRegular_lowerComplex _
  · intro hS
    have hU := S.sUnion_cells_toComplex
    obtain ⟨f, hf⟩ := (GeometricPolyhedralComplex.isRegular_iff_exists_function
      S.finite_cells_toComplex hS.convex).1 hS
    -- labels that belong to no cell get a larger height
    let h : ι → ℝ := fun i => if ∃ C ∈ S.cells, i ∈ C then f (a i) else f (a i) + 1
    refine ⟨h, (eq_of_cells_subset fun C hC => ?_).symm⟩
    obtain ⟨ℓ, hℓ⟩ := hf _ (convexHull_mem_toComplex hC)
    have hmem : ∀ i, a i ∈ ⋃₀ S.toComplex.cells := fun i =>
      hU ▸ subset_convexHull ℝ _ (mem_range_self i)
    have hfh : ∀ i, f (a i) ≤ h i := fun i => by
      by_cases hi : ∃ C ∈ S.cells, i ∈ C
      · exact (ite_eq_left hi).ge
      · rw [show h i = f (a i) + 1 from ite_eq_right hi]
        linarith
    refine mem_regularSubdivision_iff.2 ⟨S.nonempty hC, ℓ,
      fun i => (hℓ _ (hmem i)).1.trans (hfh i), fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · rw [show h i = f (a i) from ite_eq_left ⟨C, hC, hi⟩]
      exact (hℓ _ (hmem i)).2.2 (subset_convexHull ℝ _ (mem_image_of_mem a hi))
    · have h1 : f (a i) = h i := (hfh i).antisymm (hi ▸ (hℓ _ (hmem i)).1)
      have h2 : ∃ D ∈ S.cells, i ∈ D := by
        by_contra h3
        rw [show h i = f (a i) + 1 from ite_eq_right h3] at h1
        linarith
      obtain ⟨D, hD, hiD⟩ := h2
      exact mem_of_mem_convexHull hD hC hiD ((hℓ _ (hmem i)).2.1 (hi.trans h1.symm))

end Subdivision

/-- If all subdivisions of the point configuration `a` are regular, then every complex with the
underlying set `conv (a i)` whose vertices are among the points `a i` is regular. -/
theorem isRegular_of_forall_subdivision (H : ∀ S : Subdivision a, S.IsRegular)
    {Γ : GeometricPolyhedralComplex E} (hv : Γ.vertices ⊆ range a)
    (hs : ⋃₀ Γ.cells = convexHull ℝ (range a)) : Γ.IsRegular := by
  have h1 := H (Subdivision.ofComplex Γ a hv hs.symm.subset)
  rwa [Subdivision.isRegular_iff_toComplex, Subdivision.toComplex_ofComplex] at h1

end TopComb.Subdivisions
