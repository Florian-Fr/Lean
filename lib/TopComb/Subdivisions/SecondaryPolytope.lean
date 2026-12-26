module

public import TopComb.Subdivisions.GKZVector
public import TopComb.Polytopes.Graph

/-!
# The secondary polytope

Let `a : ι → E` be a finite point configuration that spans a real vector space of dimension `d`
affinely, and let `μ` be an additive Haar measure.

* `secondaryPolytope μ a`: the convex hull of the vectors `gkzVector μ T` of all triangulations `T`,
  a polytope in `ι → ℝ`.
* `secondaryFaceOrderIso`: **the theorem of Gelfand, Kapranov and Zelevinsky**. The poset of the
  regular subdivisions, ordered by refinement, is isomorphic to the poset of the nonempty faces of
  the secondary polytope. The face of a subdivision `S` is the convex hull of the vectors of the
  triangulations that refine `S`.
* `extremePoints_secondaryPolytope`, `gkzVector_injOn`, `regularTriangulationEquiv`: the vertices
  are the vectors of the regular triangulations, and different regular triangulations have different
  vectors.
* `vectorSpan_secondaryPolytope`, `affineDim_secondaryPolytope`: the secondary polytope is parallel
  to the space of the affine dependences of the configuration, and its dimension is `n - d - 1` for
  `n` points.

All this is a special case of results on linear images. For a family `p : ι → V` in a vector space
let `secondaryImage μ a p` be the image of the secondary polytope under the linear map
`z ↦ ∑ i, z i • p i`. Its nonempty faces correspond to the regular subdivisions for the heights
`f (p i)` with a linear functional `f`: `secondaryImageFaceOrderIso`. In `TopComb.FiberPolytopes`
these images are identified with the fiber polytopes of Billera and Sturmfels.

## References

* I. Gelfand, M. Kapranov, A. Zelevinsky, *Discriminants, resultants and multidimensional
  determinants*.
* L. Billera, P. Filliman, B. Sturmfels, *Constructions and complexity of secondary polytopes*
  (1990).
* J. De Loera, J. Rambau, F. Santos, *Triangulations. Structures for algorithms and applications*.
-/

@[expose] public section

open MeasureTheory Finset Module
open Set (range)

namespace TopComb.Subdivisions

variable {ι E V : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (μ : Measure E) (a : ι → E) (p : ι → V)

/-- The point `∑ i, gkzVector μ T i • p i`. -/
noncomputable def gkzPoint (T : Subdivision a) : V := ∑ i, gkzVector μ T i • p i

/-- The **secondary polytope** of a point configuration: the convex hull of the vectors of its
triangulations. -/
noncomputable def secondaryPolytope : Set (ι → ℝ) :=
  convexHull ℝ (gkzVector μ '' {T : Subdivision a | T.IsTriangulation})

/-- The image of the secondary polytope under the linear map `z ↦ ∑ i, z i • p i`. -/
noncomputable def secondaryImage : Set V :=
  convexHull ℝ (gkzPoint μ a p '' {T : Subdivision a | T.IsTriangulation})

/-- The convex hull of the points of the triangulations that refine a subdivision. -/
noncomputable def secondaryImageFace (S : Subdivision a) : Set V :=
  convexHull ℝ (gkzPoint μ a p '' {T : Subdivision a | T.IsTriangulation ∧ T ≤ S})

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem isPolytope_secondaryImage : Convex.IsPolytope (secondaryImage μ a p) := by
  have hfin : (gkzPoint μ a p '' {T : Subdivision a | T.IsTriangulation}).Finite := Set.toFinite _
  exact ⟨hfin.toFinset, by rw [hfin.coe_toFinset, secondaryImage]⟩

omit [BorelSpace E] in
theorem secondaryImageFace_nonempty (S : Subdivision a) : (secondaryImageFace μ a p S).Nonempty := by
  obtain ⟨T, hT, hTS⟩ := S.exists_isTriangulation_le
  exact ⟨_, subset_convexHull ℝ _ ⟨T, ⟨hT, hTS⟩, rfl⟩⟩

omit [BorelSpace E] in
theorem secondaryImage_nonempty : (secondaryImage μ a p).Nonempty := by
  obtain ⟨T, hT, -⟩ := (⊤ : Subdivision a).exists_isTriangulation_le
  exact ⟨_, subset_convexHull ℝ _ ⟨T, hT, rfl⟩⟩

variable {a p} {S S' T : Subdivision a} (f g : V →ₗ[ℝ] ℝ)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem apply_gkzPoint : f (gkzPoint μ a p T) = ∑ i, gkzVector μ T i * f (p i) := by
  simp [gkzPoint]

variable [μ.IsAddHaarMeasure]

theorem lowerHullIntegral_le_of_mem {x : V} (hx : x ∈ secondaryImage μ a p) :
    lowerHullIntegral μ a (fun i => f (p i)) ≤ f x := by
  refine convexHull_min (t := {x | lowerHullIntegral μ a (fun i => f (p i)) ≤ f x}) ?_
    (convex_halfSpace_ge f.isLinear _) hx
  rintro _ ⟨T, hT, rfl⟩
  rw [Set.mem_ofPred_eq, apply_gkzPoint]
  exact lowerHullIntegral_le μ hT _

/-- The face of `secondaryImage μ a p` at which a linear functional `f` is minimal is given by the
triangulations that refine the regular subdivision for the heights `f (p i)`. -/
theorem secondaryImageFace_regularSubdivision (ha : affineSpan ℝ (range a) = ⊤) :
    secondaryImageFace μ a p (regularSubdivision a fun i => f (p i)) =
      {x ∈ secondaryImage μ a p | ∀ y ∈ secondaryImage μ a p, f x ≤ f y} := by
  classical
  have := Fintype.ofFinite {T : Subdivision a // T.IsTriangulation}
  set M := lowerHullIntegral μ a (fun i => f (p i)) with hM
  -- the points of the triangulations as an indexed family
  let q : {T : Subdivision a // T.IsTriangulation} → V := fun T => gkzPoint μ a p T.1
  have hq : range q = gkzPoint μ a p '' {T : Subdivision a | T.IsTriangulation} := by
    ext x; simp [q]
  have hqM (T) : f (q T) = M ↔ T.1 ≤ regularSubdivision a fun i => f (p i) := by
    rw [apply_gkzPoint]; exact lowerHullIntegral_eq_iff μ ha T.2 _
  refine Set.Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro _ ⟨T, ⟨hT, hTS⟩, rfl⟩
    exact ⟨subset_convexHull ℝ _ ⟨T, hT, rfl⟩, fun y hy =>
      ((hqM ⟨T, hT⟩).2 hTS).trans_le (lowerHullIntegral_le_of_mem μ f hy)⟩
  · have : {x ∈ secondaryImage μ a p | ∀ y ∈ secondaryImage μ a p, f x ≤ f y} =
        secondaryImage μ a p ∩ ⋂ y ∈ secondaryImage μ a p, {x | f x ≤ f y} := by
      ext x; simp
    rw [this]
    exact (convex_convexHull ℝ _).inter
      (convex_iInter₂ fun y _ => convex_halfSpace_le f.isLinear _)
  · rintro x ⟨hx, hmin⟩
    rw [secondaryImage, ← hq] at hx
    obtain ⟨w, hw⟩ := mem_convexHull_range_iff.1 hx
    obtain ⟨T₀, hT₀, hT₀S⟩ :=
      (regularSubdivision a fun i => f (p i)).exists_isTriangulation_le
    have hxM : f x ≤ M := (hmin _ (subset_convexHull ℝ _ ⟨T₀, hT₀, rfl⟩)).trans_eq
      ((hqM ⟨T₀, hT₀⟩).2 hT₀S)
    have hle (T) : M ≤ f (q T) :=
      lowerHullIntegral_le_of_mem μ f (subset_convexHull ℝ _ ⟨T.1, T.2, rfl⟩)
    -- the weights live on the triangulations at which `f` is minimal
    have hsupp : ∀ T, w T ≠ 0 → M = f (q T) := by
      have h1 := hw.affineMap_eq f.toAffineMap
      simp only [LinearMap.coe_toAffineMap] at h1
      refine (hw.cost_eq_iff (h := fun T => f (q T)) (ℓ := AffineMap.const ℝ V M)
        fun T _ => hle T).1 ?_
      rw [← h1]
      refine le_antisymm hxM ?_
      rw [h1]
      exact hw.le_cost (h := fun T => f (q T)) (ℓ := AffineMap.const ℝ V M) fun T _ => hle T
    have hx' : x ∈ convexHull ℝ (q '' (({T | M = f (q T)} : Finset _) : Set _)) :=
      mem_convexHull_image_iff.2 ⟨w, hw, fun T hT => by simpa using hsupp T hT⟩
    refine convexHull_mono ?_ hx'
    rintro _ ⟨T, hT, rfl⟩
    have hT : M = f (q T) := by simpa using hT
    exact ⟨T.1, ⟨T.2, (hqM T).1 hT.symm⟩, rfl⟩

theorem gkzPoint_mem_secondaryImageFace_iff (ha : affineSpan ℝ (range a) = ⊤)
    (hT : T.IsTriangulation) :
    gkzPoint μ a p T ∈ secondaryImageFace μ a p (regularSubdivision a fun i => f (p i)) ↔
      T ≤ regularSubdivision a fun i => f (p i) := by
  refine ⟨fun h => ?_, fun h => subset_convexHull ℝ _ ⟨T, ⟨hT, h⟩, rfl⟩⟩
  rw [secondaryImageFace_regularSubdivision μ f ha] at h
  obtain ⟨T₀, hT₀, hT₀S⟩ := (regularSubdivision a fun i => f (p i)).exists_isTriangulation_le
  rw [← lowerHullIntegral_eq_iff μ ha hT, ← apply_gkzPoint]
  refine le_antisymm ?_ (lowerHullIntegral_le_of_mem μ f h.1)
  rw [← (lowerHullIntegral_eq_iff μ ha hT₀ _).2 hT₀S, ← apply_gkzPoint]
  exact h.2 _ (subset_convexHull ℝ _ ⟨T₀, hT₀, rfl⟩)

theorem secondaryImageFace_subset_iff (ha : affineSpan ℝ (range a) = ⊤) :
    secondaryImageFace μ a p (regularSubdivision a fun i => f (p i)) ⊆
        secondaryImageFace μ a p (regularSubdivision a fun i => g (p i)) ↔
      regularSubdivision a (fun i => f (p i)) ≤ regularSubdivision a fun i => g (p i) := by
  constructor
  · intro H
    rw [regularSubdivision_le_iff_forall]
    intro T _ hT hTS
    rw [← gkzPoint_mem_secondaryImageFace_iff μ _ ha hT] at hTS ⊢
    exact H hTS
  · intro H
    exact convexHull_mono (Set.image_mono fun T hT => ⟨hT.1, hT.2.trans H⟩)

variable (p) in
/-- A subdivision is coherent with respect to a family `p : ι → V` if it is the regular subdivision
for the heights `f (p i)` with a linear functional `f`. -/
def Subdivision.IsCoherent (S : Subdivision a) : Prop :=
  ∃ f : V →ₗ[ℝ] ℝ, regularSubdivision a (fun i => f (p i)) = S

omit [MeasurableSpace E] [BorelSpace E] in
theorem Subdivision.IsCoherent.isRegular (h : S.IsCoherent p) : S.IsRegular := by
  obtain ⟨f, rfl⟩ := h
  exact ⟨_, rfl⟩

variable [FiniteDimensional ℝ V]

/-- **The nonempty faces of a linear image of the secondary polytope are the coherent
subdivisions**, ordered by refinement. -/
noncomputable def secondaryImageFaceOrderIso (p : ι → V) (ha : affineSpan ℝ (range a) = ⊤) :
    {S : Subdivision a // S.IsCoherent p} ≃o
      {F : Set V // F ∈ PaperLib.polytopeFaces (secondaryImage μ a p)} :=
  RelIso.ofSurjective (r := (· ≤ ·)) (s := (· ≤ ·))
    { toFun := fun S => ⟨secondaryImageFace μ a p S.1, by
        obtain ⟨S, f, rfl⟩ := S
        refine ⟨fun _ => ⟨-LinearMap.toContinuousLinearMap f, ?_⟩,
          secondaryImageFace_nonempty μ a p _⟩
        rw [secondaryImageFace_regularSubdivision μ f ha]
        simp⟩
      inj' := by
        rintro ⟨S, f, rfl⟩ ⟨S', g, rfl⟩ h
        have h : secondaryImageFace μ a p _ = secondaryImageFace μ a p _ := congrArg Subtype.val h
        exact Subtype.ext (le_antisymm ((secondaryImageFace_subset_iff μ f g ha).1 h.subset)
          ((secondaryImageFace_subset_iff μ g f ha).1 h.superset))
      map_rel_iff' := by
        rintro ⟨S, f, rfl⟩ ⟨S', g, rfl⟩
        exact secondaryImageFace_subset_iff μ f g ha }
    (by
      rintro ⟨F, hF, hne⟩
      obtain ⟨l, hl⟩ := hF hne
      refine ⟨⟨_, -l.toLinearMap, rfl⟩, Subtype.ext ?_⟩
      change secondaryImageFace μ a p _ = F
      rw [secondaryImageFace_regularSubdivision μ (-l.toLinearMap) ha, hl]
      simp)

@[simp] theorem coe_secondaryImageFaceOrderIso (ha : affineSpan ℝ (range a) = ⊤)
    (S : {S : Subdivision a // S.IsCoherent p}) :
    (secondaryImageFaceOrderIso μ p ha S : Set V) = secondaryImageFace μ a p S.1 := rfl

/-! ### The secondary polytope -/

section Secondary

open scoped Classical in
omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem gkzPoint_single (T : Subdivision a) :
    gkzPoint μ a (fun i => Pi.single i (1 : ℝ)) T = gkzVector μ T := by
  ext j
  simp [gkzPoint, Pi.single_apply]

open scoped Classical in
omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem secondaryImage_single (a : ι → E) :
    secondaryImage μ a (fun i => Pi.single i (1 : ℝ)) = secondaryPolytope μ a := by
  simp_rw [secondaryImage, secondaryPolytope, gkzPoint_single]

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [BorelSpace E] [FiniteDimensional ℝ V] in
/-- The linear images of the secondary polytope as sets. -/
theorem secondaryImage_eq_image (a : ι → E) (p : ι → V) :
    secondaryImage μ a p =
      Fintype.linearCombination ℝ p '' secondaryPolytope μ a := by
  rw [secondaryImage, secondaryPolytope, LinearMap.image_convexHull, Set.image_image]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
open scoped Classical in
theorem isCoherent_single_iff :
    S.IsCoherent (fun i => Pi.single i (1 : ℝ)) ↔ S.IsRegular := by
  refine ⟨fun h => h.isRegular, ?_⟩
  rintro ⟨h, rfl⟩
  refine ⟨∑ i, h i • LinearMap.proj i, ?_⟩
  congr 1
  ext j
  simp [LinearMap.sum_apply, Pi.single_apply]

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem isPolytope_secondaryPolytope (a : ι → E) : Convex.IsPolytope (secondaryPolytope μ a) := by
  classical
  rw [← secondaryImage_single]
  exact isPolytope_secondaryImage μ a _

omit [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem secondaryPolytope_nonempty (a : ι → E) : (secondaryPolytope μ a).Nonempty := by
  classical
  rw [← secondaryImage_single]
  exact secondaryImage_nonempty μ a _

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem gkzVector_mem_secondaryPolytope (hT : T.IsTriangulation) :
    gkzVector μ T ∈ secondaryPolytope μ a :=
  subset_convexHull ℝ _ ⟨T, hT, rfl⟩

/-- **The theorem of Gelfand, Kapranov and Zelevinsky**: the regular subdivisions of a point
configuration, ordered by refinement, are the nonempty faces of the secondary polytope. -/
noncomputable def secondaryFaceOrderIso (ha : affineSpan ℝ (range a) = ⊤) :
    {S : Subdivision a // S.IsRegular} ≃o
      {F : Set (ι → ℝ) // F ∈ PaperLib.polytopeFaces (secondaryPolytope μ a)} := by
  classical
  let e : {S : Subdivision a // S.IsRegular} ≃o
      {S : Subdivision a // S.IsCoherent fun i => Pi.single i (1 : ℝ)} :=
    ⟨Equiv.subtypeEquivRight fun S => isCoherent_single_iff.symm, Iff.rfl⟩
  exact (e.trans (secondaryImageFaceOrderIso μ (fun i => Pi.single i (1 : ℝ)) ha)).trans
    (Set.orderIsoOfEq _ _ (by rw [secondaryImage_single]))

/-- The face of the secondary polytope that belongs to a regular subdivision is the convex hull of
the vectors of the triangulations that refine it. -/
theorem coe_secondaryFaceOrderIso (ha : affineSpan ℝ (range a) = ⊤)
    (S : {S : Subdivision a // S.IsRegular}) : (secondaryFaceOrderIso μ ha S : Set (ι → ℝ)) =
      convexHull ℝ (gkzVector μ '' {T : Subdivision a | T.IsTriangulation ∧ T ≤ S.1}) := by
  classical
  change secondaryImageFace μ a (fun i => Pi.single i (1 : ℝ)) S.1 = _
  simp_rw [secondaryImageFace, gkzPoint_single]

private theorem secondaryFaceOrderIso_triangulation (ha : affineSpan ℝ (range a) = ⊤)
    (hS : S.IsRegular) (hT : S.IsTriangulation) :
    (secondaryFaceOrderIso μ ha ⟨S, hS⟩ : Set (ι → ℝ)) = {gkzVector μ S} := by
  rw [coe_secondaryFaceOrderIso]
  have : {T : Subdivision a | T.IsTriangulation ∧ T ≤ S} = {S} := by
    ext T
    exact ⟨fun h => hT.eq_of_le h.2, by rintro rfl; exact ⟨hT, le_rfl⟩⟩
  rw [this, Set.image_singleton, convexHull_singleton]

/-- **The vertices of the secondary polytope are the vectors of the regular triangulations.** -/
theorem extremePoints_secondaryPolytope (ha : affineSpan ℝ (range a) = ⊤) :
    (secondaryPolytope μ a).extremePoints ℝ =
      gkzVector μ '' {T : Subdivision a | T.IsRegular ∧ T.IsTriangulation} := by
  have hP := isPolytope_secondaryPolytope μ a
  ext v
  constructor
  · intro hv
    obtain ⟨⟨S, hS⟩, hSv⟩ := (secondaryFaceOrderIso μ ha).surjective
      ⟨{v}, (TopComb.Polytopes.isFace_singleton_iff hP).2 hv, Set.singleton_nonempty v⟩
    have hSv := congrArg Subtype.val hSv
    obtain ⟨h, rfl⟩ := hS
    obtain ⟨k, -, hk, hle⟩ := exists_isTriangulation_le_regularSubdivision a h Filter.univ_mem
    refine ⟨_, ⟨⟨k, rfl⟩, hk⟩, ?_⟩
    have : gkzVector μ (regularSubdivision a k) ∈
        (secondaryFaceOrderIso μ ha ⟨regularSubdivision a h, ⟨h, rfl⟩⟩ : Set (ι → ℝ)) := by
      rw [coe_secondaryFaceOrderIso]
      exact subset_convexHull ℝ _ ⟨_, ⟨hk, hle⟩, rfl⟩
    rw [hSv] at this
    exact this
  · rintro ⟨T, ⟨hTr, hT⟩, rfl⟩
    rw [← TopComb.Polytopes.isFace_singleton_iff hP, ← secondaryFaceOrderIso_triangulation μ ha hTr hT]
    exact (secondaryFaceOrderIso μ ha ⟨T, hTr⟩).2.1

/-- Different regular triangulations have different vectors. -/
theorem gkzVector_injOn (ha : affineSpan ℝ (range a) = ⊤) :
    Set.InjOn (gkzVector μ) {T : Subdivision a | T.IsRegular ∧ T.IsTriangulation} := by
  rintro T ⟨hTr, hT⟩ T' ⟨hTr', hT'⟩ h
  have := (secondaryFaceOrderIso μ ha).injective (a₁ := ⟨T, hTr⟩) (a₂ := ⟨T', hTr'⟩) (Subtype.ext (by
    rw [secondaryFaceOrderIso_triangulation μ ha hTr hT,
      secondaryFaceOrderIso_triangulation μ ha hTr' hT', h]))
  exact congrArg Subtype.val this

/-- The regular triangulations are the vertices of the secondary polytope. -/
noncomputable def regularTriangulationEquiv (ha : affineSpan ℝ (range a) = ⊤) :
    {T : Subdivision a // T.IsRegular ∧ T.IsTriangulation} ≃ (secondaryPolytope μ a).extremePoints ℝ :=
  (Equiv.Set.imageOfInjOn _ _ (gkzVector_injOn μ ha)).trans
    (Set.equivOfEq (extremePoints_secondaryPolytope μ ha).symm)

@[simp] theorem coe_regularTriangulationEquiv (ha : affineSpan ℝ (range a) = ⊤)
    (T : {T : Subdivision a // T.IsRegular ∧ T.IsTriangulation}) :
    (regularTriangulationEquiv μ ha T : ι → ℝ) = gkzVector μ T.1 := rfl

end Secondary

/-! ### The dimension -/

section Dimension

/-- The space of the affine dependences of a point configuration. -/
def dependences (a : ι → E) : Submodule ℝ (ι → ℝ) where
  carrier := {z | ∑ i, z i = 0 ∧ ∑ i, z i • a i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro y z ⟨h1, h2⟩ ⟨h3, h4⟩
    simp [add_smul, sum_add_distrib, h1, h2, h3, h4]
  smul_mem' := by
    rintro c z ⟨h1, h2⟩
    simp [mul_smul, ← mul_sum, ← smul_sum, h1, h2]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mem_dependences {z : ι → ℝ} :
    z ∈ dependences a ↔ ∑ i, z i = 0 ∧ ∑ i, z i • a i = 0 := Iff.rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mem_dependences_iff_forall {z : ι → ℝ} :
    z ∈ dependences a ↔ ∀ ℓ : E →ᵃ[ℝ] ℝ, ∑ i, z i * ℓ (a i) = 0 := by
  constructor
  · rintro ⟨h1, h2⟩ ℓ
    exact IsDependence.sum_mul_eq_zero (C := univ) ⟨h1, h2, by simp⟩ (h := fun i => ℓ (a i))
      fun i _ => rfl
  · intro H
    refine ⟨by simpa using H (AffineMap.const ℝ E 1), ?_⟩
    rw [← forall_dual_apply_eq_zero_iff ℝ]
    intro f
    simpa using H f.toAffineMap

/-- The secondary polytope is parallel to the space of the affine dependences. -/
theorem vectorSpan_secondaryPolytope (ha : affineSpan ℝ (range a) = ⊤) :
    vectorSpan ℝ (secondaryPolytope μ a) = dependences a := by
  classical
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Set.range_eq_empty, AffineSubspace.span_empty] at ha
    exact AffineSubspace.bot_ne_top ℝ E E ha
  have hle : vectorSpan ℝ (secondaryPolytope μ a) ≤ dependences a := by
    rw [secondaryPolytope, ← direction_affineSpan, affineSpan_convexHull,
      direction_affineSpan, vectorSpan, Submodule.span_le]
    rintro _ ⟨_, ⟨T, hT, rfl⟩, _, ⟨T', hT', rfl⟩, rfl⟩
    rw [SetLike.mem_coe, mem_dependences_iff_forall]
    intro ℓ
    have key {T : Subdivision a} (hT : T.IsTriangulation) :
        ∑ i, gkzVector μ T i * ℓ (a i) = lowerHullIntegral μ a fun i => ℓ (a i) := by
      refine (lowerHullIntegral_eq_iff μ ha hT _).2 ?_
      rw [regularSubdivision_eq_top_iff.2 ⟨ℓ, fun i => rfl⟩]
      exact le_top
    simp [sub_mul, key hT, key hT']
  refine le_antisymm hle fun z hz => ?_
  by_contra hzn
  obtain ⟨f, hfz, hf⟩ := Submodule.exists_le_ker_of_notMem hzn
  -- the functional is constant on the secondary polytope, so its heights are affine
  let h : ι → ℝ := fun i => f (Pi.single i 1)
  have hfh (y : ι → ℝ) : f y = ∑ i, y i * h i := by
    conv_lhs => rw [← univ_sum_single y, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext j
    simp [Pi.single_apply]
  obtain ⟨T₀, hT₀, hT₀h⟩ := (regularSubdivision a h).exists_isTriangulation_le
  have htop : regularSubdivision a h = ⊤ := by
    refine top_le_iff.1 ?_
    rw [← regularSubdivision_zero, regularSubdivision_le_iff_forall]
    intro T _ hT _
    rw [← lowerHullIntegral_eq_iff μ ha hT, ← (lowerHullIntegral_eq_iff μ ha hT₀ h).2 hT₀h, ← hfh,
      ← hfh]
    have := hf (vsub_mem_vectorSpan ℝ (gkzVector_mem_secondaryPolytope μ hT)
      (gkzVector_mem_secondaryPolytope μ hT₀))
    rwa [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at this
  obtain ⟨ℓ, hℓ⟩ := regularSubdivision_eq_top_iff.1 htop
  refine hfz ?_
  rw [hfh, ← mem_dependences_iff_forall.1 hz ℓ]
  simp_rw [hℓ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The space of the dependences of `n` points that span a space of dimension `d` affinely has
dimension `n - d - 1`. -/
theorem finrank_dependences_add [FiniteDimensional ℝ E] (ha : affineSpan ℝ (range a) = ⊤) :
    finrank ℝ (dependences a) + (finrank ℝ E + 1) = Fintype.card ι := by
  let Φ : (ι → ℝ) →ₗ[ℝ] ℝ × E :=
    (Fintype.linearCombination ℝ fun _ : ι => (1 : ℝ)).prod (Fintype.linearCombination ℝ a)
  have hker : LinearMap.ker Φ = dependences a := by
    ext z
    simp [Φ, mem_dependences, Fintype.linearCombination_apply]
  have hsurj : LinearMap.range Φ = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    classical
    have h1 (i : ι) : f (1, a i) = 0 := by
      have := hf ⟨Pi.single i 1, rfl⟩
      simpa [Φ, Fintype.linearCombination_apply, Pi.single_apply] using this
    let ℓ : E →ᵃ[ℝ] ℝ := (f ∘ₗ LinearMap.inr ℝ ℝ E).toAffineMap + AffineMap.const ℝ E (f (1, 0))
    have hℓ (x : E) : ℓ x = f (1, x) := by
      have : ((1, x) : ℝ × E) = (0, x) + (1, 0) := by simp
      rw [this, map_add]; rfl
    have hℓ0 : ℓ = 0 := by
      refine AffineMap.ext_on (s := range a) ha ?_
      rintro _ ⟨i, rfl⟩
      rw [hℓ, h1]; rfl
    have h2 (x : E) : f (1, x) = 0 := by rw [← hℓ, hℓ0]; rfl
    refine hf0 (LinearMap.ext fun y => ?_)
    have hy : y = y.1 • ((1, 0) : ℝ × E) + (((1, y.2) : ℝ × E) - (1, 0)) := by ext <;> simp
    rw [hy, map_add, map_smul, map_sub, h2, h2]
    simp
  have := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hker, hsurj, finrank_top, finrank_prod, finrank_self, finrank_fintype_fun_eq_card] at this
  omega

/-- **The dimension of the secondary polytope** of `n` points that span a space of dimension `d` is
`n - d - 1`. -/
theorem affineDim_secondaryPolytope (ha : affineSpan ℝ (range a) = ⊤) :
    Convex.affineDim (secondaryPolytope μ a) + finrank ℝ E + 1 = Fintype.card ι := by
  rw [Convex.affineDim, vectorSpan_secondaryPolytope μ ha, add_assoc, finrank_dependences_add ha]

end Dimension

end TopComb.Subdivisions
