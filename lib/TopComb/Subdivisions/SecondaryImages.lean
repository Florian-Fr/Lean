module

public import TopComb.FiberPolytopes.Basic
public import TopComb.Polytopes.AffineIsomorphism
public import TopComb.Polytopes.Facets
public import TopComb.Subdivisions.ConvexPolygon

/-!
# Affine copies of secondary polytopes

Let `a : ι → E` be a point configuration and `p : ι → V` a family of affinely independent points.
The polytope `secondaryImage μ a p` is the convex hull of the points `∑ i, gkzVector μ T i • p i`
for the triangulations `T` of the configuration. It is an affine copy of the secondary polytope, and
up to a factor it is the fiber polytope of the simplex with the vertices `p i`.

* `isCoherent_iff_isRegular`: all regular subdivisions are coherent.
* `affineDim_secondaryImage`: the dimension is `n - d - 1` for `n` points in dimension `d`.
* `bijOn_gkzPoint_extremePoints`: the vertices are the points of the regular triangulations.
* `secondaryImage_eq_smul_fiberPolytope`: the relation to the fiber polytope.
* `secondaryImagePolygonOrderIso`: for a convex polygon the polytope has the face poset of the
  associahedron.
* `isFacet_secondaryImage_polygon_iff`: for a convex polygon the facets are given by the diagonals.
-/

@[expose] public section

open MeasureTheory Finset Module TopComb.Polytopes Convex
open Set (range)
open scoped Pointwise

namespace TopComb.Subdivisions

variable {ι E V : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {a : ι → E} {p : ι → V}
  {S T : Subdivision a}

/-- For affinely independent points all regular subdivisions are coherent. -/
theorem isCoherent_iff_isRegular (hp : AffineIndependent ℝ p) : S.IsCoherent p ↔ S.IsRegular := by
  refine ⟨fun h => h.isRegular, ?_⟩
  rintro ⟨h, rfl⟩
  obtain ⟨f, hf⟩ := exists_affineMap_eq hp h
  refine ⟨f.linear, ?_⟩
  have h1 : h = fun i => 1 * f.linear (p i) + AffineMap.const ℝ E (f 0) (a i) := funext fun i => by
    have := f.map_vadd 0 (p i)
    simp only [vadd_eq_add, add_zero] at this
    rw [one_mul, AffineMap.const_apply, ← hf, this]
  rw [h1]
  exact (regularSubdivision_smul_add one_pos _ _).symm

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The polytope `secondaryImage μ a p` is parallel to the image of the space of the affine
dependences. -/
theorem vectorSpan_secondaryImage (ha : affineSpan ℝ (range a) = ⊤) (p : ι → V) :
    vectorSpan ℝ (secondaryImage μ a p) =
      (dependences a).map (Fintype.linearCombination ℝ p) := by
  rw [secondaryImage_eq_image, ← vectorSpan_secondaryPolytope μ ha]
  exact (AffineMap.map_vectorSpan (Fintype.linearCombination ℝ p).toAffineMap).symm

theorem injOn_linearCombination (ha : affineSpan ℝ (range a) = ⊤) (hp : AffineIndependent ℝ p) :
    Set.InjOn (Fintype.linearCombination ℝ p) (affineSpan ℝ (secondaryPolytope μ a)) := by
  intro x hx y hy hxy
  have h1 : x - y ∈ dependences a := by
    rw [← vectorSpan_secondaryPolytope μ ha, ← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hx hy
  have h2 : ∑ i, (x - y) i • p i = 0 := by
    rw [← Fintype.linearCombination_apply, map_sub, hxy, sub_self]
  have h3 := affineIndependent_iff.1 hp univ (x - y) h1.1 h2
  exact sub_eq_zero.1 (funext fun i => h3 i (mem_univ i))

/-- **The dimension** of an affine copy of the secondary polytope. -/
theorem affineDim_secondaryImage (ha : affineSpan ℝ (range a) = ⊤) (hp : AffineIndependent ℝ p) :
    affineDim (secondaryImage μ a p) + finrank ℝ E + 1 = Fintype.card ι := by
  rw [secondaryImage_eq_image, ← affineDim_secondaryPolytope μ ha]
  congr 2
  exact affineDim_image_of_injOn (f := (Fintype.linearCombination ℝ p).toAffineMap)
    (injOn_linearCombination μ ha hp)

/-- **The vertices** of an affine copy of the secondary polytope are the points of the regular
triangulations. -/
theorem bijOn_gkzPoint_extremePoints [FiniteDimensional ℝ V] (ha : affineSpan ℝ (range a) = ⊤)
    (hp : AffineIndependent ℝ p) : Set.BijOn (gkzPoint μ a p)
      {T : Subdivision a | T.IsRegular ∧ T.IsTriangulation}
      ((secondaryImage μ a p).extremePoints ℝ) := by
  have hP := isPolytope_secondaryImage μ a p
  have hface {T : Subdivision a} (hT : T.IsTriangulation) :
      secondaryImageFace μ a p T = {gkzPoint μ a p T} := by
    rw [secondaryImageFace]
    have : {T' : Subdivision a | T'.IsTriangulation ∧ T' ≤ T} = {T} := by
      ext T'
      exact ⟨fun h => hT.eq_of_le h.2, fun h => by rw [h]; exact ⟨hT, le_rfl⟩⟩
    rw [this, Set.image_singleton, convexHull_singleton]
  have hfaceT {T : Subdivision a} (hT : T.IsRegular) : IsFace (secondaryImage μ a p)
      (secondaryImageFace μ a p T) :=
    (secondaryImageFaceOrderIso μ p ha ⟨T, (isCoherent_iff_isRegular hp).2 hT⟩).2.1
  refine ⟨fun T hT => ?_, fun T hT T' hT' h => ?_, fun x hx => ?_⟩
  · rw [← isFace_singleton_iff hP, ← hface hT.2]
    exact hfaceT hT.1
  · have h1 : secondaryImageFaceOrderIso μ p ha ⟨T, (isCoherent_iff_isRegular hp).2 hT.1⟩ =
        secondaryImageFaceOrderIso μ p ha ⟨T', (isCoherent_iff_isRegular hp).2 hT'.1⟩ :=
      Subtype.ext ((hface hT.2).trans ((congrArg _ h).trans (hface hT'.2).symm))
    exact congrArg Subtype.val ((secondaryImageFaceOrderIso μ p ha).injective h1)
  · have h1 := (isFace_singleton_iff hP).2 hx
    obtain ⟨⟨S, hS⟩, hSx⟩ := (secondaryImageFaceOrderIso μ p ha).surjective
      ⟨{x}, h1, Set.singleton_nonempty x⟩
    have hSx : secondaryImageFace μ a p S = {x} := congrArg Subtype.val hSx
    obtain ⟨k, -, hk, hkS⟩ : ∃ k ∈ (Set.univ : Set (ι → ℝ)),
        (regularSubdivision a k).IsTriangulation ∧ regularSubdivision a k ≤ S := by
      obtain ⟨h, rfl⟩ := hS.isRegular
      exact exists_isTriangulation_le_regularSubdivision a h Filter.univ_mem
    refine ⟨_, ⟨isRegular_regularSubdivision a k, hk⟩, ?_⟩
    have : gkzPoint μ a p (regularSubdivision a k) ∈ secondaryImageFace μ a p S :=
      subset_convexHull ℝ _ ⟨_, ⟨hk, hkS⟩, rfl⟩
    rwa [hSx] at this

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem secondaryImage_smul (c : ℝ) (p : ι → V) :
    secondaryImage μ a (fun i => c • p i) = c • secondaryImage μ a p := by
  have h (T : Subdivision a) : gkzPoint μ a (fun i => c • p i) T = c • gkzPoint μ a p T := by
    rw [gkzPoint, gkzPoint, smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _
  rw [secondaryImage, secondaryImage, ← convexHull_smul, ← Set.image_smul, Set.image_image]
  simp_rw [h]

/-- The image of the secondary polytope is `(d + 1) vol Q` times the fiber polytope of the
projection to `Q` of the convex hull of the points `p i`. -/
theorem secondaryImage_eq_smul_fiberPolytope [FiniteDimensional ℝ V] {π : V →ₗ[ℝ] E}
    (hπ : ∀ i, π (p i) = a i) (ha : affineSpan ℝ (range a) = ⊤) :
    secondaryImage μ a p = ((finrank ℝ E + 1) * μ.real (convexHull ℝ (range a))) •
      FiberPolytopes.fiberPolytope μ (convexHull ℝ (range p)) π := by
  obtain rfl : (fun i => π (p i)) = a := funext hπ
  have h := FiberPolytopes.fiberFactor_pos μ ha
  rw [FiberPolytopes.fiberPolytope_eq_secondaryImage μ ha, secondaryImage_smul, smul_smul]
  have h1 : (finrank ℝ E + 1) * μ.real (convexHull ℝ (range fun i => π (p i))) *
      FiberPolytopes.fiberFactor μ (convexHull ℝ (range fun i => π (p i))) = 1 := by
    rw [FiberPolytopes.fiberFactor] at h ⊢
    exact mul_inv_cancel₀ (inv_pos.1 h).ne'
  rw [h1, one_smul]

/-! ### Convex polygons -/

section Polygon

variable {m : ℕ} {a : Fin (m + 2) → Plane} {p : Fin (m + 2) → V} [FiniteDimensional ℝ V]
  (μ : Measure Plane) [μ.IsAddHaarMeasure]

/-- For a convex polygon the affine copies of the secondary polytope are associahedra. -/
noncomputable def secondaryImagePolygonOrderIso (ha : IsConvexPolygon a) (hm : 1 ≤ m)
    (hp : AffineIndependent ℝ p) :
    {F : Set V // F ∈ PaperLib.polytopeFaces (secondaryImage μ a p)} ≃o
      {F : Set (Fin m → ℝ) // F ∈ PaperLib.polytopeFaces (associahedron m)} :=
  let e : {S : Subdivision a // S.IsCoherent p} ≃o {S : Subdivision a // S.IsRegular} :=
    ⟨Equiv.subtypeEquivRight fun _ => isCoherent_iff_isRegular hp, Iff.rfl⟩
  ((secondaryImageFaceOrderIso μ p (ha.affineSpan_eq_top hm)).symm.trans e).trans
    ((polygonSubdivisionOrderIso ha hm).trans (associahedronFaceOrderIso hm))

/-- **The facets for a convex polygon** belong to the diagonals. Let `f d` be functionals whose
values at the points `p i` are heights with the single diagonal `d`. Then the facets are the sets of
the points at which one of these functionals is minimal. -/
theorem isFacet_secondaryImage_polygon_iff (ha : IsConvexPolygon a) (hm : 1 ≤ m)
    (hd : 1 ≤ affineDim (secondaryImage μ a p)) (f : Diagonal (m + 2) → V →ₗ[ℝ] ℝ)
    (hf : ∀ d, cellDiagonals (regularSubdivision a fun i => f d (p i)) = {d}) {F : Set V} :
    IsFacet (secondaryImage μ a p) F ↔ ∃ d, F =
      {x ∈ secondaryImage μ a p | ∀ y ∈ secondaryImage μ a p, f d x ≤ f d y} := by
  classical
  have hspan := ha.affineSpan_eq_top hm
  have hP := isPolytope_secondaryImage μ a p
  have hface (g : V →ₗ[ℝ] ℝ) := secondaryImageFace_regularSubdivision μ (p := p) g hspan
  have htop : secondaryImageFace μ a p (⊤ : Subdivision a) = secondaryImage μ a p := by
    rw [secondaryImageFace, secondaryImage]
    simp
  -- every nonempty face is given by a functional
  have hex (G : Set V) (hG : IsFace (secondaryImage μ a p) G) (hne : G.Nonempty) :
      ∃ g : V →ₗ[ℝ] ℝ, secondaryImageFace μ a p (regularSubdivision a fun i => g (p i)) = G := by
    obtain ⟨⟨S, g, rfl⟩, h⟩ := (secondaryImageFaceOrderIso μ p hspan).surjective ⟨G, hG, hne⟩
    exact ⟨g, congrArg Subtype.val h⟩
  have hle (g g' : V →ₗ[ℝ] ℝ) := secondaryImageFace_subset_iff μ (p := p) g g' hspan
  have hempty (S : Subdivision a) (h : cellDiagonals S = ∅) : S = ⊤ :=
    top_le_iff.1 ((le_iff_cellDiagonals ha hm).2 (h ▸ empty_subset _))
  have hfacet (d : Diagonal (m + 2)) : IsFacet (secondaryImage μ a p)
      (secondaryImageFace μ a p (regularSubdivision a fun i => f d (p i))) := by
    rw [isFacet_iff_maximal hP hd]
    have hF : IsFace (secondaryImage μ a p)
        (secondaryImageFace μ a p (regularSubdivision a fun i => f d (p i))) :=
      (secondaryImageFaceOrderIso μ p hspan ⟨_, f d, rfl⟩).2.1
    refine ⟨⟨hF, fun h => ?_⟩, fun G hG hFG => ?_⟩
    · rw [← htop, ← regularSubdivision_zero] at h
      have h1 := (hle 0 (f d)).1 (by simpa [Pi.zero_def] using h.ge)
      rw [le_iff_cellDiagonals ha hm, hf] at h1
      have h2 : cellDiagonals (⊤ : Subdivision a) = ∅ :=
        cellDiagonals_regularSubdivision ha (N := ∅) (by simp [IsDissection])
      have h3 := h1 (mem_singleton_self d)
      rw [show (fun i => (0 : V →ₗ[ℝ] ℝ) (p i)) = 0 from rfl, regularSubdivision_zero, h2] at h3
      exact notMem_empty _ h3
    · have hne : G.Nonempty := (secondaryImageFace_nonempty μ a p _).mono hFG
      obtain ⟨g, rfl⟩ := hex G hG.1 hne
      have h1 := (hle (f d) g).1 hFG
      rw [le_iff_cellDiagonals ha hm, hf, subset_singleton_iff] at h1
      rcases h1 with h1 | h1
      · exact (hG.2 (by rw [hempty _ h1, htop])).elim
      · exact (hle g (f d)).2 ((le_iff_cellDiagonals ha hm).2 (by rw [hf, h1]))
  constructor
  · intro hF
    obtain ⟨g, rfl⟩ := hex F hF.1 hF.2.1
    obtain ⟨d, hdg⟩ : (cellDiagonals (regularSubdivision a fun i => g (p i))).Nonempty := by
      by_contra h
      exact hF.2.2.1 (by rw [hempty _ (not_nonempty_iff_eq_empty.1 h), htop])
    refine ⟨d, ?_⟩
    rw [← hface]
    refine hF.eq_of_subset hP (hfacet d).1 (hfacet d).2.2.1 ((hle _ _).2 ?_)
    rw [le_iff_cellDiagonals ha hm, hf]
    exact singleton_subset_iff.2 hdg
  · rintro ⟨d, rfl⟩
    rw [← hface]
    exact hfacet d

end Polygon

end TopComb.Subdivisions
