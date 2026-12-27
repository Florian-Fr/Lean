module

public import TopComb.Polytopes.ConeFaceLattice
public import TopComb.Convex.PolyhedronRecession
public import TauCeti.Analysis.Convex.Polyhedron.Face

/-!
# The faces of a polyhedron and of its homogenization

The homogenization `Set.homogenization P` of a set `P ⊆ E` is the closed cone in `E × ℝ` generated
by the points `(x, 1)` with `x ∈ P`; the last coordinate is called the height.

* `TopComb.Polytopes.homogenizationOrderIso`: **the face lattice of a polytope is the face lattice
  of its homogenization**. The face `F` corresponds to the homogenization of `F`, and the empty face
  to the cone `{0}`.
* `TopComb.Polytopes.sectionOrderIso`: hence every section of the homogenization with an admissible
  hyperplane has the face lattice of `P`. `forall_pos_iff_forall_extremePoints` describes the
  admissible hyperplanes by the vertices, and `image_hyperplaneSection_homogenization` describes the
  section as the image of `P` under a projective map.
* `TopComb.Polytopes.polyhedronFaceOrderIso`: for a polyhedron `P`, bounded or not, the nonempty
  faces of `P` correspond to the faces of the homogenization that contain points of height one.
* `TopComb.Polytopes.faceAtInfinity`: the other faces are contained in the face of all vectors of
  height zero; they correspond to the faces of the recession cone (`recessionFaceOrderIso`). This
  face is `{0}` if and only if the polyhedron is bounded (`faceAtInfinity_eq_bot_iff`).
* `TopComb.Polytopes.ncard_Icc_homogenization_eq_four`: the faces of the homogenization of a
  polyhedron satisfy the diamond property. The faces of an unbounded polyhedron alone do not: the
  interval from `∅` to a ray has three elements (`ncard_faceLattice_Ici`), although the rank
  increases by two.

For an unbounded polyhedron, `PointedCone.Face (homogenization P)` therefore plays the role of the
face lattice.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Section 2.6.
-/

@[expose] public section

open Set Convex Module
open scoped Pointwise

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F : Set E}

theorem face_eq_of_toPointedCone_eq {W : Type*} [AddCommGroup W] [Module ℝ W]
    {C : PointedCone ℝ W} {G H : PointedCone.Face C} (h : G.toPointedCone = H.toPointedCone) :
    G = H :=
  PointedCone.Face.ext fun z => SetLike.ext_iff.1 h z

/-! ### Faces of a closed convex set -/

theorem isClosed_of_isFace (hcl : IsClosed P) (hF : IsFace P F) : IsClosed F :=
  IsExposed.isClosed hF hcl

/-- A closed convex set is determined by its homogenization. -/
theorem homogenization_le_homogenization_iff {F G : Set E} (hG : Convex ℝ G) (hcl : IsClosed G) :
    homogenization F ≤ homogenization G ↔ F ⊆ G :=
  ⟨fun h _ hx => (hG.mem_homogenization_one_iff hcl).1 (h (mem_homogenization_one hx)),
    homogenization_mono⟩

/-- The homogenization of a nonempty face of a closed convex set `P` is a face of the homogenization
of `P`. -/
theorem isFaceOf_homogenization (hP : Convex ℝ P) (hcl : IsClosed P) (hF : IsFace P F)
    (hne : F.Nonempty) : (homogenization F).IsFaceOf (homogenization P) := by
  obtain ⟨l, rfl⟩ := hF hne
  obtain ⟨x₀, hx₀, hmax⟩ := hne
  -- the linear function `l x₀ t - l x` vanishes at the vectors `(x, 1)` with `x` in the face
  let φ : E × ℝ →L[ℝ] ℝ := l x₀ • ContinuousLinearMap.snd ℝ E ℝ - l ∘L ContinuousLinearMap.fst ℝ E ℝ
  have hφ : ∀ x, φ (x, 1) = l x₀ - l x := fun x => by simp [φ]
  have h1 : ∀ z ∈ homogenization P, 0 ≤ φ z := by
    have hle : homogenization P ≤ (PointedCone.positive ℝ ℝ).comap φ.toLinearMap := by
      rw [homogenization_le_iff (isClosed_Ici.preimage φ.continuous)]
      intro p hp
      change 0 ≤ φ (p, 1)
      rw [hφ]
      exact sub_nonneg.2 (hmax p hp)
    exact fun z hz => hle hz
  have hG := PointedCone.isFaceOf_inf_ker (φ := φ.toLinearMap) h1
  set G := homogenization P ⊓ PointedCone.ofSubmodule φ.toLinearMap.ker
  have hslice : {x | (x, (1 : ℝ)) ∈ G} = {x ∈ P | ∀ y ∈ P, l y ≤ l x} := by
    ext x
    have h2 : (x, (1 : ℝ)) ∈ G ↔ (x, (1 : ℝ)) ∈ homogenization P ∧ φ (x, 1) = 0 := Iff.rfl
    rw [mem_ofPred_eq, h2, hP.mem_homogenization_one_iff hcl, hφ, sub_eq_zero]
    refine and_congr_right fun hx => ⟨fun h y hy => h ▸ hmax y hy, fun h => ?_⟩
    exact (h x₀ hx₀).antisymm (hmax x hx)
  have hGcl : IsClosed (G : Set (E × ℝ)) :=
    (isClosed_homogenization P).inter (isClosed_singleton.preimage φ.continuous)
  have h3 := PointedCone.homogenization_slice_one G hGcl
    (fun z hz => homogenization_height_nonneg hz.1) (hslice ▸ ⟨x₀, hx₀, hmax⟩)
  rw [← hslice, h3]
  exact hG

/-! ### Polyhedra -/

section Polyhedron

/-- The points of height one in a face of the homogenization of a polyhedron `P` form a face of
`P`. -/
theorem isFace_slice_homogenization (hP : TauCeti.IsConvexPolyhedron P)
    {G : PointedCone ℝ (E × ℝ)} (hG : G.IsFaceOf (homogenization P)) :
    IsFace P {x | (x, (1 : ℝ)) ∈ G} := by
  have h := PointedCone.IsFaceOf.isExtreme_slice hG 1
  have h1 : {x | (x, (1 : ℝ)) ∈ homogenization P} = P := by
    ext x
    exact hP.convex.mem_homogenization_one_iff hP.isClosed
  rw [h1] at h
  exact h.isExposed_of_isConvexPolyhedron hP (PointedCone.convex_slice G 1)

variable [FiniteDimensional ℝ E]

theorem isClosed_of_isFaceOf {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {C G : PointedCone ℝ W} (hC : C.FG) (hG : G.IsFaceOf C) :
    IsClosed (G : Set W) := by
  obtain ⟨f, -, h⟩ := hG.exists_nonneg_linear_inf_ker hC
  rw [← h]
  exact (isClosed_of_fg hC).inter (isClosed_singleton.preimage f.continuous_of_finiteDimensional)

/-- A face of the homogenization of a polyhedron that contains a point of height one is the
homogenization of the set of its points of height one. -/
theorem homogenization_slice_of_isFaceOf (hP : TauCeti.IsConvexPolyhedron P)
    {G : PointedCone ℝ (E × ℝ)} (hG : G.IsFaceOf (homogenization P))
    (hne : ∃ x, (x, (1 : ℝ)) ∈ G) : homogenization {x | (x, (1 : ℝ)) ∈ G} = G :=
  PointedCone.homogenization_slice_one G (isClosed_of_isFaceOf hP.fg_homogenization hG)
    (fun _ hz => homogenization_height_nonneg (hG.le hz)) hne

/-- **The nonempty faces of a polyhedron**, bounded or not, correspond to the faces of its
homogenization that contain a point of height one: `F` corresponds to its homogenization. -/
noncomputable def polyhedronFaceOrderIso (hP : TauCeti.IsConvexPolyhedron P) :
    {F : FaceLattice P // F.1.Nonempty} ≃o
      {G : PointedCone.Face (homogenization P) // ∃ x, (x, (1 : ℝ)) ∈ G} where
  toFun F := ⟨⟨homogenization F.1.1,
    isFaceOf_homogenization hP.convex hP.isClosed F.1.2 F.2⟩,
    F.2.imp fun _ => mem_homogenization_one⟩
  invFun G := ⟨⟨{x | (x, (1 : ℝ)) ∈ G.1}, isFace_slice_homogenization hP G.1.isFaceOf⟩, G.2⟩
  left_inv F := Subtype.ext <| Subtype.ext <| Set.ext fun _ =>
    (F.1.2.convex hP.convex).mem_homogenization_one_iff (isClosed_of_isFace hP.isClosed F.1.2)
  right_inv G := Subtype.ext <| face_eq_of_toPointedCone_eq <|
    homogenization_slice_of_isFaceOf hP G.1.isFaceOf G.2
  map_rel_iff' {_ G} := homogenization_le_homogenization_iff (G.1.2.convex hP.convex)
    (isClosed_of_isFace hP.isClosed G.1.2)

@[simp] theorem polyhedronFaceOrderIso_toPointedCone (hP : TauCeti.IsConvexPolyhedron P)
    (F : {F : FaceLattice P // F.1.Nonempty}) :
    (polyhedronFaceOrderIso hP F).1.toPointedCone = homogenization F.1.1 := rfl

@[simp] theorem coe_polyhedronFaceOrderIso_symm (hP : TauCeti.IsConvexPolyhedron P)
    (G : {G : PointedCone.Face (homogenization P) // ∃ x, (x, (1 : ℝ)) ∈ G}) :
    ((polyhedronFaceOrderIso hP).symm G).1.1 = {x | (x, (1 : ℝ)) ∈ G.1} := rfl

/-- The dimension of the homogenization of a set `F` is the rank of `F`: it is `dim F + 1`, and `0`
for the empty set. -/
theorem finrank_span_homogenization (F : Set E) :
    finrank ℝ (Submodule.span ℝ (homogenization F : Set (E × ℝ))) = faceRank F := by
  have h : Submodule.span ℝ (homogenization F : Set (E × ℝ)) =
      Submodule.span ℝ ((fun x : E => (x, (1 : ℝ))) '' F) := by
    refine le_antisymm (Submodule.span_le.2 ?_)
      (Submodule.span_mono (by rintro _ ⟨x, hx, rfl⟩; exact mem_homogenization_one hx))
    exact fun z hz => closure_minimal (PointedCone.hull_le_span (R := ℝ) _)
      (Submodule.isClosed_of_finiteDimensional _) (mem_homogenization_iff.1 hz)
  rw [h]
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [finrank_span_prod_one hne, faceRank_of_nonempty hne, affineDim_def]

/-- **The diamond property for polyhedra**, bounded or not: in the face lattice of the
homogenization an interval of length two has four elements. -/
theorem ncard_Icc_homogenization_eq_four (hP : TauCeti.IsConvexPolyhedron P)
    {G H : PointedCone.Face (homogenization P)} (h : G ≤ H)
    (hr : finrank ℝ (Submodule.span ℝ (H.toPointedCone : Set (E × ℝ))) =
      finrank ℝ (Submodule.span ℝ (G.toPointedCone : Set (E × ℝ))) + 2) :
    (Icc G H).ncard = 4 :=
  ncard_Icc_face_eq_four hP.fg_homogenization h hr

end Polyhedron

/-! ### The faces at infinity -/

section Infinity

/-- The face at infinity: the face of all vectors of height zero of the homogenization. -/
def faceAtInfinity (P : Set E) : PointedCone.Face (homogenization P) :=
  ⟨homogenization P ⊓ PointedCone.ofSubmodule (LinearMap.snd ℝ E ℝ).ker,
    PointedCone.isFaceOf_inf_ker fun _ => homogenization_height_nonneg⟩

theorem mem_faceAtInfinity {z : E × ℝ} : z ∈ faceAtInfinity P ↔ z ∈ homogenization P ∧ z.2 = 0 :=
  Iff.rfl

/-- The faces at infinity are the faces without a point of height one. -/
theorem le_faceAtInfinity_iff {G : PointedCone.Face (homogenization P)} :
    G ≤ faceAtInfinity P ↔ ¬ ∃ x, (x, (1 : ℝ)) ∈ G := by
  constructor
  · rintro h ⟨x, hx⟩
    exact one_ne_zero (mem_faceAtInfinity.1 (h hx)).2
  · intro h z hz
    refine mem_faceAtInfinity.2 ⟨G.isFaceOf.le hz, ?_⟩
    by_contra h0
    have hpos := (homogenization_height_nonneg (G.isFaceOf.le hz)).lt_of_ne' h0
    refine h ⟨z.2⁻¹ • z.1, ?_⟩
    have h1 := PointedCone.smul_mem G.toPointedCone (inv_nonneg.2 hpos.le) hz
    have h2 : z.2⁻¹ • z = (z.2⁻¹ • z.1, 1) := Prod.ext rfl (inv_mul_cancel₀ h0)
    rwa [h2] at h1

/-- **The faces at infinity are the faces of the recession cone**: the face `F` of the recession
cone corresponds to `F × {0}`. -/
noncomputable def recessionFaceOrderIso (hP : Convex ℝ P) (hcl : IsClosed P) (hne : P.Nonempty) :
    PointedCone.Face (recessionCone ℝ P) ≃o Iic (faceAtInfinity P) := by
  have hrec : (recessionCone ℝ P).map (LinearMap.inl ℝ E ℝ) =
      (faceAtInfinity P).toPointedCone := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨v, hv, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨(hP.mem_homogenization_zero_iff hne hcl).2 hv, rfl⟩
    · rintro ⟨h, h0⟩
      obtain rfl : t = 0 := h0
      exact ⟨x, (hP.mem_homogenization_zero_iff hne hcl).1 h, rfl⟩
  have hcomap : (homogenization P).comap (LinearMap.inl ℝ E ℝ) = recessionCone ℝ P := by
    ext x
    exact hP.mem_homogenization_zero_iff hne hcl
  exact
  { toFun := fun F => ⟨⟨F.toPointedCone.map (LinearMap.inl ℝ E ℝ),
      (hrec ▸ F.isFaceOf.map _ LinearMap.inl_injective).trans (faceAtInfinity P).isFaceOf⟩, by
      change F.toPointedCone.map _ ≤ (faceAtInfinity P).toPointedCone
      rw [← hrec]
      exact Submodule.map_mono F.isFaceOf.le⟩
    invFun := fun G => ⟨G.1.toPointedCone.comap (LinearMap.inl ℝ E ℝ),
      hcomap ▸ G.1.isFaceOf.comap _⟩
    left_inv := fun F => PointedCone.Face.ext fun x => by
      constructor
      · rintro ⟨y, hy, h⟩
        rwa [← LinearMap.inl_injective h]
      · exact fun hx => ⟨x, hx, rfl⟩
    right_inv := fun G => Subtype.ext <| PointedCone.Face.ext fun z => by
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hz
        have h0 : z.2 = 0 := (mem_faceAtInfinity.1 (G.2 hz)).2
        have h1 : LinearMap.inl ℝ E ℝ z.1 = z := Prod.ext rfl h0.symm
        exact ⟨z.1, by rw [SetLike.mem_coe, PointedCone.mem_comap, h1]; exact hz, h1⟩
    map_rel_iff' := fun {F G} => by
      refine ⟨fun h x hx => ?_, fun h => Submodule.map_mono h⟩
      obtain ⟨y, hy, hxy⟩ := h (⟨x, hx, rfl⟩ :
        LinearMap.inl ℝ E ℝ x ∈ F.toPointedCone.map (LinearMap.inl ℝ E ℝ))
      rwa [← LinearMap.inl_injective hxy] }

theorem mem_recessionFaceOrderIso (hP : Convex ℝ P) (hcl : IsClosed P) (hne : P.Nonempty)
    (F : PointedCone.Face (recessionCone ℝ P)) {x : E} {t : ℝ} :
    (x, t) ∈ (recessionFaceOrderIso hP hcl hne F).1 ↔ x ∈ F ∧ t = 0 := by
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨hy, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- A nonempty polyhedron is bounded if and only if its homogenization has no vector of height zero
other than `0`. -/
theorem faceAtInfinity_eq_bot_iff [FiniteDimensional ℝ E] (hP : TauCeti.IsConvexPolyhedron P)
    (hne : P.Nonempty) :
    (faceAtInfinity P).toPointedCone = ⊥ ↔ Bornology.IsBounded P := by
  have h1 : (faceAtInfinity P).toPointedCone = ⊥ ↔ ∀ v ∈ recessionCone ℝ P, v = 0 := by
    rw [Submodule.eq_bot_iff]
    constructor
    · intro h v hv
      exact congrArg Prod.fst (h (v, 0)
        ⟨(hP.convex.mem_homogenization_zero_iff hne hP.isClosed).2 hv, rfl⟩)
    · rintro h ⟨x, t⟩ ⟨hz, h0⟩
      obtain rfl : t = 0 := h0
      rw [h x ((hP.convex.mem_homogenization_zero_iff hne hP.isClosed).1 hz), Prod.mk_zero_zero]
  rw [h1]
  constructor
  · intro h
    obtain ⟨V, Y, rfl⟩ := hP.isVPolyhedron
    have hV : V.Nonempty := by simpa using hne.of_add_left
    rw [recessionCone_convexHull_add_hull hV] at h
    have h2 : (PointedCone.hull ℝ (Y : Set E) : Set E) = ({0} : Set E) :=
      Subset.antisymm h (singleton_subset_iff.2 (zero_mem _))
    rw [h2, singleton_zero, add_zero]
    exact isBounded_convexHull.2 V.finite_toSet.isBounded
  · intro h v hv
    obtain ⟨u, hu⟩ := hne
    exact eq_zero_of_forall_add_smul_mem h (mem_recessionCone.1 hv u hu)

end Infinity

/-! ### Polytopes -/

section Polytope

variable [FiniteDimensional ℝ E]

/-- The homogenization of a polytope is generated by the points `(x, 1)` with `x ∈ P`; no closure is
needed. -/
theorem homogenization_eq_hull (hP : IsPolytope P) :
    homogenization P = PointedCone.hull ℝ ((fun x : E => (x, (1 : ℝ))) '' P) := by
  refine le_antisymm ?_
    (Submodule.span_le.2 (by rintro _ ⟨x, hx, rfl⟩; exact mem_homogenization_one hx))
  obtain ⟨V, rfl⟩ := hP
  rcases V.eq_empty_or_nonempty with rfl | hV
  · simp
  · have h := homogenization_convexHull_add_hull hV ∅
    have h0 : (PointedCone.hull ℝ ((∅ : Finset E) : Set E) : Set E) = {0} := by simp
    rw [h0, singleton_zero, add_zero] at h
    rw [h]
    refine Submodule.span_mono ?_
    intro z hz
    rcases mem_coneGenerators.1 hz with ⟨v, hv, rfl⟩ | ⟨y, hy, -⟩
    · exact ⟨v, subset_convexHull ℝ _ hv, rfl⟩
    · simp at hy

theorem mem_homogenization_iff_of_isPolytope (hP : IsPolytope P) {z : E × ℝ} :
    z ∈ homogenization P ↔ z = 0 ∨ ∃ t : ℝ, 0 < t ∧ ∃ p ∈ P, z = (t • p, t) := by
  rw [homogenization_eq_hull hP]
  exact hP.convex.mem_hull_heightOne_iff

theorem height_pos_of_isPolytope (hP : IsPolytope P) {z : E × ℝ} (hz : z ∈ homogenization P)
    (h0 : z ≠ 0) : 0 < z.2 := by
  rcases (mem_homogenization_iff_of_isPolytope hP).1 hz with rfl | ⟨t, ht, p, -, rfl⟩
  · exact (h0 rfl).elim
  · exact ht

/-- **The homogenization of a polytope is a pointed cone.** -/
theorem salient_homogenization (hP : IsPolytope P) :
    (homogenization P : ConvexCone ℝ (E × ℝ)).Salient := by
  intro z hz h0 hz'
  have h1 := height_pos_of_isPolytope hP hz h0
  have h2 := homogenization_height_nonneg hz'
  rw [Prod.snd_neg] at h2
  linarith

theorem isConvexPolyhedron_of_isPolytope (hP : IsPolytope P) : TauCeti.IsConvexPolyhedron P :=
  (isPolytope_iff_isConvexPolyhedron_and_isBounded.1 hP).1

theorem isFaceOf_homogenization_of_isPolytope (hP : IsPolytope P) (hF : IsFace P F) :
    (homogenization F).IsFaceOf (homogenization P) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [homogenization_empty]
    exact PointedCone.bot_isFaceOf_iff.2 (salient_homogenization hP)
  · exact isFaceOf_homogenization hP.convex hP.isCompact.isClosed hF hne

/-- **The face lattice of a polytope is the face lattice of its homogenization** (G. M. Ziegler,
*Lectures on Polytopes*, Section 2.6). The face `F` corresponds to the homogenization of `F`; the
empty face corresponds to the cone `{0}`. -/
noncomputable def homogenizationOrderIso (hP : IsPolytope P) :
    FaceLattice P ≃o PointedCone.Face (homogenization P) :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun F : FaceLattice P => (⟨homogenization F.1,
        isFaceOf_homogenization_of_isPolytope hP F.2⟩ : PointedCone.Face (homogenization P)))
      fun _ G => homogenization_le_homogenization_iff (G.2.convex hP.convex)
        (isClosed_of_isFace hP.isCompact.isClosed G.2))
    fun G => by
      have hP' := isConvexPolyhedron_of_isPolytope hP
      by_cases h : ∃ x, (x, (1 : ℝ)) ∈ G
      · refine ⟨⟨_, isFace_slice_homogenization hP' G.isFaceOf⟩, ?_⟩
        exact face_eq_of_toPointedCone_eq
          (homogenization_slice_of_isFaceOf hP' G.isFaceOf h)
      · refine ⟨⊥, PointedCone.Face.ext fun z => ?_⟩
        have h1 : z ∈ homogenization (∅ : Set E) ↔ z = 0 := by
          rw [homogenization_empty, Submodule.mem_bot]
        refine h1.trans ⟨fun hz => hz ▸ G.toPointedCone.zero_mem, fun hz => ?_⟩
        by_contra h0
        exact (height_pos_of_isPolytope hP (G.isFaceOf.le hz) h0).ne'
          (le_faceAtInfinity_iff.2 h hz).2

@[simp] theorem homogenizationOrderIso_toPointedCone (hP : IsPolytope P) (F : FaceLattice P) :
    (homogenizationOrderIso hP F).toPointedCone = homogenization F.1 := rfl

/-- The face of `P` that corresponds to a face `G` of the homogenization consists of the points of
height one of `G`. -/
theorem coe_homogenizationOrderIso_symm (hP : IsPolytope P)
    (G : PointedCone.Face (homogenization P)) :
    ((homogenizationOrderIso hP).symm G).1 = {x | (x, (1 : ℝ)) ∈ G} := by
  obtain ⟨F, rfl⟩ := (homogenizationOrderIso hP).surjective G
  rw [OrderIso.symm_apply_apply]
  ext x
  exact ((F.2.convex hP.convex).mem_homogenization_one_iff
    (isClosed_of_isFace hP.isCompact.isClosed F.2)).symm

/-- **Admissible hyperplanes** (G. M. Ziegler, *Lectures on Polytopes*, Section 2.6). A linear
function is positive on the homogenization of a polytope, except at `0`, if and only if it is
positive at `(v, 1)` for each vertex `v`. -/
theorem forall_pos_iff_forall_extremePoints (hP : IsPolytope P) {κ : Dual ℝ (E × ℝ)} :
    (∀ z ∈ homogenization P, z ≠ 0 → 0 < κ z) ↔ ∀ v ∈ P.extremePoints ℝ, 0 < κ (v, 1) := by
  constructor
  · intro h v hv
    exact h _ (mem_homogenization_one hv.1) fun h0 => one_ne_zero (congrArg Prod.snd h0)
  · intro h z hz h0
    have h1 : P ⊆ projectiveDomain ((0 : E × ℝ →ₗ[ℝ] E).prod κ) := by
      rw [hP.convexHull_extremePoints]
      exact convexHull_subset_projectiveDomain_iff.2 h
    rcases (mem_homogenization_iff_of_isPolytope hP).1 hz with rfl | ⟨t, ht, p, hp, rfl⟩
    · exact (h0 rfl).elim
    · have h2 : ((t • p, t) : E × ℝ) = t • (p, 1) := by simp
      rw [h2, map_smul]
      exact mul_pos ht (h1 hp)

/-- **The sections of the homogenization of a polytope with admissible hyperplanes have the face
lattice of the polytope** (G. M. Ziegler, *Lectures on Polytopes*, Section 2.6). -/
noncomputable def sectionOrderIso (hP : IsPolytope P) {κ : Dual ℝ (E × ℝ)}
    (hκ : ∀ z ∈ homogenization P, z ≠ 0 → 0 < κ z) :
    FaceLattice P ≃o FaceLattice (hyperplaneSection (homogenization P) κ) :=
  (homogenizationOrderIso hP).trans
    (coneFaceOrderIso (isConvexPolyhedron_of_isPolytope hP).fg_homogenization hκ)

@[simp] theorem coe_sectionOrderIso (hP : IsPolytope P) {κ : Dual ℝ (E × ℝ)}
    (hκ : ∀ z ∈ homogenization P, z ≠ 0 → 0 < κ z) (F : FaceLattice P) :
    (sectionOrderIso hP hκ F).1 = hyperplaneSection (homogenization F.1) κ := rfl

/-- **Homogenization followed by dehomogenization is a projective map** (G. M. Ziegler, *Lectures on
Polytopes*, Section 2.6). Let `T w = (π w, κ w)` be a linear map on `E × ℝ` such that `κ` is
positive on `P × {1}`. Then `π` maps the section of the homogenization of `P` with the hyperplane
`κ = 1` onto the image of `P` under the projective map of `T`. -/
theorem image_hyperplaneSection_homogenization {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    (hP : IsPolytope P) {T : E × ℝ →ₗ[ℝ] E' × ℝ} (hT : P ⊆ projectiveDomain T) :
    (fun w => (T w).1) '' hyperplaneSection (homogenization P) (LinearMap.snd ℝ E' ℝ ∘ₗ T) =
      projectiveMap T '' P := by
  ext y
  constructor
  · rintro ⟨w, ⟨hw, hw1⟩, rfl⟩
    have hw1' : (T w).2 = 1 := hw1
    rcases (mem_homogenization_iff_of_isPolytope hP).1 hw with rfl | ⟨t, ht, p, hp, rfl⟩
    · simp at hw1'
    · refine ⟨p, hp, ?_⟩
      have h2 : ((t • p, t) : E × ℝ) = t • (p, 1) := by simp
      have h3 := map_prod_one (ne_of_gt (hT hp))
      dsimp only
      rw [h2, map_smul, h3, smul_smul] at hw1' ⊢
      rw [Prod.smul_snd, smul_eq_mul, mul_one] at hw1'
      rw [hw1', one_smul]
  · rintro ⟨p, hp, rfl⟩
    have h0 : 0 < projectiveDenom T p := hT hp
    refine ⟨(projectiveDenom T p)⁻¹ • (p, 1), ⟨PointedCone.smul_mem _ (inv_pos.2 h0).le
      (mem_homogenization_one hp), ?_⟩, ?_⟩
    · rw [map_smul, smul_eq_mul]
      exact inv_mul_cancel₀ h0.ne'
    · dsimp only
      rw [map_smul]
      rfl

end Polytope

/-! ### The faces of a ray -/

/-- The faces of the ray `[0, ∞)` are `∅`, `{0}` and the ray. -/
theorem isFace_Ici_iff {F : Set ℝ} :
    IsFace (Ici (0 : ℝ)) F ↔ F = ∅ ∨ F = {0} ∨ F = Ici 0 := by
  constructor
  · intro hF
    obtain ⟨g, hg, h⟩ := exists_affineMap_of_isFace hF
    have hg' : ∀ x, g x = x * g.linear 1 + g 0 := fun x => by
      have h1 := g.map_vadd 0 x
      rw [vadd_eq_add, vadd_eq_add, add_zero] at h1
      rw [h1, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    by_cases hy : ∃ y ∈ F, y ≠ 0
    · obtain ⟨y, hy, hy0⟩ := hy
      rw [h] at hy
      have hy1 : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      have h1 := hg 0 self_mem_Ici
      have h2 := hg (2 * y) (by rw [mem_Ici]; positivity)
      have h3 := hy.2
      rw [hg'] at h2 h3
      have h4 : g 0 = 0 := by linarith
      have h5 : g.linear 1 = 0 := by
        rw [h4, add_zero, mul_eq_zero] at h3
        exact h3.resolve_left hy0
      refine Or.inr (Or.inr ?_)
      rw [h]
      ext x
      exact and_iff_left (by rw [hg', h4, h5, mul_zero, add_zero])
    · push Not at hy
      rcases F.eq_empty_or_nonempty with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (hne.subset_singleton_iff.1 hy))
  · rintro (rfl | rfl | rfl)
    · exact isFace_empty _
    · convert isFace_setOf_affineMap_eq_zero (P := Ici (0 : ℝ)) (-LinearMap.id).toAffineMap
        (fun x hx => neg_nonpos.2 hx) using 1
      ext x
      constructor
      · rintro rfl
        exact ⟨self_mem_Ici, neg_zero⟩
      · exact fun hx => neg_eq_zero.1 hx.2
    · exact isFace_self _

/-- **The diamond property does not hold for the faces of an unbounded polyhedron alone**: the ray
`[0, ∞)` has the rank two, but the interval from the empty face to the ray has three elements. -/
theorem ncard_faceLattice_Ici :
    faceRank (Ici (0 : ℝ)) = faceRank (∅ : Set ℝ) + 2 ∧
      (Icc (⊥ : FaceLattice (Ici (0 : ℝ))) ⊤).ncard = 3 := by
  constructor
  · rw [faceRank_empty, faceRank_of_nonempty ⟨0, self_mem_Ici⟩, affineDim_def,
      ← direction_affineSpan, (convex_Ici (0 : ℝ)).interior_nonempty_iff_affineSpan_eq_top.1
        (by rw [interior_Ici]; exact nonempty_Ioi), AffineSubspace.direction_top, finrank_top]
    simp
  · rw [Icc_bot_top, ncard_univ]
    have h : {F : Set ℝ | IsFace (Ici (0 : ℝ)) F} = {∅, {0}, Ici 0} := by
      ext F
      exact isFace_Ici_iff
    change {F : Set ℝ | IsFace (Ici (0 : ℝ)) F}.ncard = 3
    rw [h, ncard_eq_three]
    refine ⟨_, _, _, (singleton_ne_empty 0).symm, (nonempty_Ici.ne_empty).symm, fun h => ?_, rfl⟩
    have h1 : (1 : ℝ) ∈ ({0} : Set ℝ) := h ▸ mem_Ici.2 zero_le_one
    exact one_ne_zero h1

end TopComb.Polytopes
