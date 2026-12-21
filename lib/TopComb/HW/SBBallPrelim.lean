module

public import TopComb.HW.SBProtect
public import TopComb.HW.SBContactStar
public import TopComb.HW.FKTLinkBall
public import TopComb.HW.FKTFace
public import TopComb.Unknot.SignedCutInduct
public import TopComb.Unknot.CollapseImage
public import TopComb.MW.PLB.Support

@[expose] public section

/-!
# Step B by the single ball: tools for Lemma 3 (one ball)

For Lemma 3 of the single-ball proof of Step B. Elementary pieces:

* `isPLBallE_closedBall_of_pos`, `plBoundary_closedBall_of_pos`,
  `isCompactPolyhedron_sphere_of_pos`: a large cube `closedBall 0 r` of `ℝ^d` (sup norm) is a PL
  `d`-ball with boundary `sphere 0 r`, a compact polyhedron;
* `plBoundary_image_face`: for `f` PL and injective on a face `σ`, the boundary of the ball
  `f(σ)` is the union of the images of the facets;
* `exists_leftInvOn`, `dimLE_inter_preimage`: an injective PL map on a compact polyhedron has a
  PL left inverse, so preimages keep dimension bounds;
* `coneSet_diff_subset_openFace`: a cone from a point of the open face on a subset of the face
  lies, off its base, in the open face;
* `isPLCone_coneSet`, `IsPLCone.image`: straight injective cones are embedded cones, and so are
  their injective PL images;
* `triangulates_subcomplexIn`: a subcomplex `Y` of `T` is triangulated by `subcomplexIn T Y`.
-/

noncomputable section

open Set Finset Metric Module

namespace TopComb.HW

/-! ### A large cube -/

section Cube

variable {d : ℕ} {r : ℝ}

theorem closedBall_eq_pi_Icc (hr : 0 ≤ r) :
    closedBall (0 : Fin d → ℝ) r = Set.pi univ fun _ => Icc (-r) r := by
  ext z
  simp only [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr, Real.norm_eq_abs, abs_le,
    Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]

/-- **A cube `closedBall 0 r` of `ℝ^d` is a PL `d`-ball.** -/
theorem isPLBallE_closedBall_of_pos (hr : 0 < r) : IsPLBallE d (closedBall (0 : Fin d → ℝ) r) := by
  have hcell : IsConvexCell (closedBall (0 : Fin d → ℝ) r) :=
    ⟨by rw [closedBall_eq_pi_Icc hr.le]; exact TauCeti.isConvexPolyhedron_pi_Icc _ _,
      isCompact_closedBall 0 r⟩
  obtain ⟨φ, hφ, hinj, him, -⟩ := isPLBall_of_zero_mem_interior hcell
    (by rw [interior_closedBall _ hr.ne']; exact mem_ball_self hr)
  exact isPLBall_iff_isPLBallIn.2 ⟨φ, hφ, hinj, him⟩

/-- The boundary of the cube `closedBall 0 r` is `sphere 0 r`. -/
theorem plBoundary_closedBall_of_pos (hr : 0 < r) :
    plBoundary d (closedBall (0 : Fin d → ℝ) r) = sphere 0 r := by
  rw [plBoundary_eq_frontier (isPLBallE_closedBall_of_pos hr) isClosed_closedBall,
    frontier_closedBall _ hr.ne']

/-- The sphere `sphere 0 r` of `ℝ^d` (sup norm) is a compact polyhedron. -/
theorem isCompactPolyhedron_sphere_of_pos (hr : 0 < r) :
    IsCompactPolyhedron (sphere (0 : Fin d → ℝ) r) := by
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := r • LinearMap.id
  have hpl : TauCeti.IsPLOn L (sphere (0 : Fin d → ℝ) 1) :=
    (isPiecewiseAffineOn_affineMap L.toAffineMap _).isPLOn
  convert (MW.L4.isCompactPolyhedron_sphere d).image hpl using 1
  ext z
  constructor
  · intro hz
    refine ⟨r⁻¹ • z, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.1 hz, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hr), inv_mul_cancel₀ hr.ne']
    · simp [L, smul_smul, inv_mul_cancel₀ hr.ne']
  · rintro ⟨y, hy, rfl⟩
    simp only [L, LinearMap.smul_apply, LinearMap.id_apply, mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.1 hy, mul_one]

theorem isCompactPolyhedron_closedBall_of_pos (hr : 0 < r) :
    IsCompactPolyhedron (closedBall (0 : Fin d → ℝ) r) :=
  (isPLBallE_closedBall_of_pos hr).isCompactPolyhedron'

end Cube

/-! ### Faces and their images -/

section Faces

variable {N d : ℕ}

theorem isCompactPolyhedron_face' (σ : Finset (Fin (N + 1))) : IsCompactPolyhedron (face σ) := by
  rw [← convexHull_vtx]
  exact isCompactPolyhedron_convexHull_finset _

/-- The open face `σ` misses every face not containing `σ`. -/
theorem disjoint_openFace_face {σ ρ : Finset (Fin (N + 1))} (h : ¬ σ ⊆ ρ) :
    Disjoint (openFace σ) (face ρ) :=
  Set.disjoint_left.2 fun _ hx hxρ => h (hx.2 ▸ hxρ.2)

/-- **The boundary of a closed face**: the points with a zero coordinate in `σ`. -/
theorem mem_plBoundary_face_iff {m : ℕ} {σ : Finset (Fin (N + 1))} (hσ : #σ = m + 2)
    {x : Fin (N + 1) → ℝ} (hx : x ∈ face σ) :
    x ∈ plBoundary (m + 1) (face σ) ↔ ∃ i ∈ σ, x i = 0 := by
  classical
  set L := faceEmb σ hσ with hL
  have hcp : IsCompactPolyhedron (stdFace (Finset.univ : Finset (Fin (m + 2)))) :=
    (isCell_stdFace _).isCompactPolyhedron
  have hpl : TauCeti.IsPLOn L (stdFace (Finset.univ : Finset (Fin (m + 2)))) :=
    (isPiecewiseAffineOn_affineMap L.toAffineMap _).isPLOn
  let e := PLEquiv.ofInjOn' hcp hpl (faceEmb_injective hσ).injOn (faceEmb_image hσ)
  obtain ⟨y, hy, rfl⟩ := (faceEmb_image hσ).ge hx
  have hey : (e.toHomeomorph ⟨y, hy⟩ : Fin (N + 1) → ℝ) = L y := PLEquiv.ofInjOn'_apply _ _ _ _ _
  rw [← hey, e.image_plBoundary (isPLBall_stdFace_univ m), mem_plBoundary_stdFace_iff hy, hey]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨_, Finset.orderEmbOfFin_mem σ hσ j, by rw [hL, faceEmb_apply_emb]; exact hj⟩
  · rintro ⟨i, hi, hi0⟩
    have hi' : i ∈ Set.range (σ.orderEmbOfFin hσ) := by
      rw [Finset.range_orderEmbOfFin]; exact hi
    obtain ⟨j, rfl⟩ := hi'
    exact ⟨j, by rw [hL, faceEmb_apply_emb] at hi0; exact hi0⟩

/-- **The boundary of the image of a face**: for `f` PL and injective on `face σ`, `#σ = m + 2`,
the boundary of the PL `(m + 1)`-ball `f(σ)` is the union of the images of the facets. -/
theorem plBoundary_image_face {m : ℕ} {σ : Finset (Fin (N + 1))} (hσ : #σ = m + 2)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : TauCeti.IsPiecewiseAffineOn f (face σ))
    (hinj : InjOn f (face σ)) :
    plBoundary (m + 1) (f '' face σ) = ⋃ i ∈ σ, f '' face (σ.erase i) := by
  have hball : IsPLBallE (m + 1) (face σ) := isPLBallE_face (by rw [hσ])
  let e := PLEquiv.ofInjOn' hball.isCompactPolyhedron' hf.isPLOn hinj rfl
  have he (x : face σ) : (e.toHomeomorph x : Fin d → ℝ) = f x := PLEquiv.ofInjOn'_apply _ _ _ _ _
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := plBoundary_subset _ _ hz
    rw [← he ⟨x, hx⟩, e.image_plBoundary hball, mem_plBoundary_face_iff hσ hx] at hz
    obtain ⟨i, hi, hi0⟩ := hz
    exact mem_iUnion₂.2 ⟨i, hi, x, mem_face_erase_of hx hi0, rfl⟩
  · intro hz
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_iUnion₂.1 hz
    have hxσ : x ∈ face σ := face_subset_face_of_subset (Finset.erase_subset i σ) hx
    rw [← he ⟨x, hxσ⟩, e.image_plBoundary hball, mem_plBoundary_face_iff hσ hxσ]
    exact ⟨i, hi, by_contra fun h0 => Finset.notMem_erase i σ (hx.2 (Finset.mem_filter.2
      ⟨Finset.mem_univ _, h0⟩))⟩

/-- The image of the open face misses the images of the facets (`f` injective on `σ`). -/
theorem disjoint_image_openFace_facets {σ : Finset (Fin (N + 1))}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hinj : InjOn f (face σ)) :
    Disjoint (f '' openFace σ) (⋃ i ∈ σ, f '' face (σ.erase i)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hz
  obtain ⟨i, hi, y, hy, hyx⟩ := mem_iUnion₂.1 hz
  have hyσ : y ∈ face σ := face_subset_face_of_subset (Finset.erase_subset i σ) hy
  have := hinj hyσ (openFace_subset_face σ hx) hyx
  subst this
  exact Set.disjoint_left.1 (disjoint_openFace_face fun h => Finset.notMem_erase i σ (h hi)) hx hy

/-- The image of the open face misses the image of a face not containing `σ` (`f` injective on
`σ`, the face inside `σ`). -/
theorem disjoint_image_openFace_image {σ ρ : Finset (Fin (N + 1))} (hρσ : ρ ⊆ σ)
    (hσρ : ¬ σ ⊆ ρ) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hinj : InjOn f (face σ)) :
    Disjoint (f '' openFace σ) (f '' face ρ) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  have := hinj (face_subset_face_of_subset hρσ hy) (openFace_subset_face σ hx) hyx
  subst this
  exact Set.disjoint_left.1 (disjoint_openFace_face hσρ) hx hy

end Faces

/-! ### Left inverses and preimages -/

section Inverse

variable {a b : ℕ}

/-- **An injective PL map on a compact polyhedron has a PL left inverse** on its image. -/
theorem exists_leftInvOn {X : Set (Fin a → ℝ)} (hX : IsCompactPolyhedron X)
    {f : (Fin a → ℝ) → Fin b → ℝ} (hf : TauCeti.IsPLOn f X) (hinj : InjOn f X) :
    ∃ g : (Fin b → ℝ) → Fin a → ℝ, TauCeti.IsPLOn g (f '' X) ∧ ∀ x ∈ X, g (f x) = x := by
  let e := PLEquiv.ofInjOn' hX hf hinj rfl
  have he (x : X) : (e.toHomeomorph x : Fin b → ℝ) = f x := PLEquiv.ofInjOn'_apply _ _ _ _ _
  obtain ⟨-, g, -, hg, -, hge⟩ := e.exists_maps
  refine ⟨g, hg, fun x hx => ?_⟩
  have h1 : (⟨f x, x, hx, rfl⟩ : f '' X) = e.toHomeomorph ⟨x, hx⟩ := Subtype.ext (he ⟨x, hx⟩).symm
  rw [show f x = ((⟨f x, x, hx, rfl⟩ : f '' X) : Fin b → ℝ) from rfl, hge, h1]
  simp

/-- **Preimages under an injective PL map keep dimension bounds.** -/
theorem dimLE_inter_preimage {X : Set (Fin a → ℝ)} (hX : IsCompactPolyhedron X)
    {f : (Fin a → ℝ) → Fin b → ℝ} (hf : TauCeti.IsPLOn f X) (hinj : InjOn f X)
    {W : Set (Fin b → ℝ)} {m : ℤ} (hW : DimLE W m) : DimLE (X ∩ f ⁻¹' W) m := by
  obtain ⟨g, hg, hgf⟩ := exists_leftInvOn hX hf hinj
  have hc : IsCompact (f '' X) := hX.isCompact.image_of_continuousOn hf.continuousOn
  refine (DimLE.image_of_isPiecewiseAffineOn
    (hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hc)
    (hW.mono inter_subset_left le_rfl) inter_subset_right).mono ?_ le_rfl
  rintro x ⟨hx, hxW⟩
  exact ⟨f x, ⟨hxW, x, hx, rfl⟩, hgf x hx⟩

end Inverse

/-! ### Cones -/

section Cones

variable {N : ℕ}

/-- **A cone from a point of the open face** on a subset of the face lies, off its base, in the
open face. -/
theorem coneSet_diff_subset_openFace {σ : Finset (Fin (N + 1))} {a : Fin (N + 1) → ℝ}
    (ha : a ∈ openFace σ) {X : Set (Fin (N + 1) → ℝ)} (hX : X ⊆ face σ) :
    coneSet a X \ X ⊆ openFace σ := by
  rintro _ ⟨⟨y, hy, t, ht, rfl⟩, hnot⟩
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h1 => hnot (by rw [h1]; simpa using hy)
  have hyσ := hX hy
  have haσ := openFace_subset_face σ ha
  refine ⟨(isConvexPolyhedron_face σ).convex hyσ haσ ht.1 (by linarith) (by ring) |>.1, ?_⟩
  ext i
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  constructor
  · intro hne
    by_contra hiσ
    have hy0 : y i = 0 := zero_of_mem_face hyσ hiσ
    have ha0 : a i = 0 := zero_of_mem_face haσ hiσ
    exact hne (by rw [hy0, ha0]; ring)
  · intro hiσ
    have hai : 0 < a i := lt_of_le_of_ne (ha.1.1 i) fun h => by
      have : i ∈ supp a := ha.2 ▸ hiσ
      exact (Finset.mem_filter.1 this).2 h.symm
    have hyi : 0 ≤ y i := hyσ.1.1 i
    have : 0 < t * y i + (1 - t) * a i := by nlinarith [ht.1]
    exact this.ne'

variable {s t : ℕ}

/-- **A straight injective cone is an embedded cone** with its base. -/
theorem isPLCone_coneSet {a : Fin s → ℝ} {X : Set (Fin s → ℝ)} (hX : IsCompactPolyhedron X)
    (hne : X.Nonempty) (ha : a ∉ X) (hi : IsConeInjective a X) : IsPLCone (coneSet a X) X := by
  have hins : insert a (coneSet a X) = coneSet a X := by
    obtain ⟨y, hy⟩ := hne
    exact insert_eq_of_mem ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  refine ⟨fun x hx => ⟨x, hx, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩, s, a, X, hX, ha, hi, ?_⟩
  rw [hins]
  exact PairPLHomeomorphic.refl _ _

/-- **Injective PL images of embedded cones are embedded cones.** -/
theorem _root_.TopComb.IsPLCone.image {C B : Set (Fin s → ℝ)} (h : IsPLCone C B)
    (hC : IsCompactPolyhedron C) {f : (Fin s → ℝ) → Fin t → ℝ} (hf : TauCeti.IsPLOn f C)
    (hinj : InjOn f C) :
    IsPLCone (f '' C) (f '' B) := by
  refine h.of_pairPLHomeomorphic (image_mono h.subset)
    ⟨PLEquiv.ofInjOn' hC hf hinj rfl, fun x => ?_⟩
  rw [PLEquiv.ofInjOn'_apply]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [← hinj (h.subset hy) x.2 hyx]
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

end Cones

/-! ### Subcomplexes -/

section Subcomplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A subcomplex `Y` of `T` is triangulated by `subcomplexIn T Y`.** -/
theorem triangulates_subcomplexIn {T : Geometry.SimplicialComplex ℝ E} (hT : T.faces.Finite)
    {Y : Set E} (hY : ∃ J ≤ T, Triangulates J Y) : Triangulates (subcomplexIn T Y) Y := by
  obtain ⟨J, hJT, hJ⟩ := hY
  refine ⟨finite_faces_subcomplexIn hT Y, space_subcomplexIn_eq fun x hx => ?_⟩
  obtain ⟨u, hu, hxu⟩ := Geometry.SimplicialComplex.mem_space_iff.1 (hJ.2 ▸ hx)
  exact ⟨u, hJT hu, hxu, hJ.2 ▸ J.convexHull_subset_space hu⟩

theorem subcomplexIn_mono (T : Geometry.SimplicialComplex ℝ E) {X Y : Set E} (hXY : X ⊆ Y) :
    subcomplexIn T X ≤ subcomplexIn T Y :=
  fun _ hu => ⟨hu.1, hu.2.trans hXY⟩

end Subcomplex

end TopComb.HW
