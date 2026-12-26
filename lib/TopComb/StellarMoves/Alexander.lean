module

public import TopComb.StellarMoves.CutStep
public import TopComb.StellarMoves.StellarType
public import TopComb.PLMfd.Geometric
public import TopComb.PLMfd.PLSimplicial
public import TopComb.PLMfd.Sphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.BiasedDerived

/-!
# Alexander's theorem on stellar moves

Two finite simplicial complexes are piecewise linearly homeomorphic if and only if they are related
by stellar subdivisions and their inverses (J. W. Alexander 1930; M. H. A. Newman 1931).

The proof compares barycentric subdivisions of polyhedral complexes. If two geometric simplicial
complexes `S` and `T` have the same underlying set, then both are cut by all hyperplanes from a
finite set that describes the simplices of `S` and `T`. A cut does not change the stellar type of
the barycentric subdivision (`stellarEquivalentUpToRelabeling_cutComplex`), and the cells of the
two resulting polyhedral complexes are the same.

* `TopComb.StellarMoves.simplexCells S`: the simplices of a geometric simplicial complex as a
  polyhedral complex; its order complex has the stellar type of `S`
  (`sameStellarType_simplexCells`).
* `TopComb.StellarMoves.sameStellarType_of_space_eq`: two finite geometric simplicial complexes with
  the same underlying set have the same stellar type.
* `TopComb.StellarMoves.sameStellarType_iff_plHomeomorphic`: **Alexander's theorem** for finite
  complexes on arbitrary vertex types, and `stellarEquivalentUpToRelabeling_iff_plHomeomorphic` on
  one vertex type.
* `TopComb.StellarMoves.isCombinatorialBall_iff_isPLBall`,
  `TopComb.StellarMoves.isCombinatorialSphere_iff_isPLSphere`: a finite complex is a combinatorial
  ball (sphere) if and only if its realization is a piecewise linear ball (sphere).

## References

* W. B. R. Lickorish, *Simplicial moves on complexes and manifolds*, Geom. Topol. Monogr. 2 (1999),
  299–320, arXiv:math/9911256, Theorem 4.5. The proof there uses a
  different induction.
-/

@[expose] public section

open Set PreAbstractSimplicialComplex PaperLib Geometry

namespace TopComb.StellarMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The simplices of a geometric simplicial complex -/

/-- The simplices of a geometric simplicial complex as a polyhedral complex. -/
def simplexCells (S : SimplicialComplex ℝ E) : GeometricPolyhedralComplex E :=
  geometricOfInterior ((fun s : Finset E => convexHull ℝ (s : Set E)) '' S.faces)
    (by
      rintro _ ⟨s, hs, rfl⟩
      exact (S.nonempty_of_mem_faces hs).to_set.convexHull)
    (by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨s, rfl⟩)
    (by
      classical
      rintro _ ⟨s, hs, rfl⟩ F hF hne
      have hP : Convex.IsPolytope (convexHull ℝ (s : Set E)) := ⟨s, rfl⟩
      have he := Convex.IsFace.eq_convexHull_extremePoints hP hF
      have hsub : (convexHull ℝ (s : Set E)).extremePoints ℝ ∩ F ⊆ (s : Set E) :=
        inter_subset_left.trans extremePoints_convexHull_subset
      have hcoe : ((s.filter (· ∈ (convexHull ℝ (s : Set E)).extremePoints ℝ ∩ F) : Finset E) :
          Set E) = (convexHull ℝ (s : Set E)).extremePoints ℝ ∩ F := by
        ext x
        simp only [Finset.coe_filter, mem_ofPred_eq]
        exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      refine ⟨s.filter (· ∈ (convexHull ℝ (s : Set E)).extremePoints ℝ ∩ F),
        (S.isRelLowerSet_faces hs).2 (Finset.filter_subset _ _) ?_, ?_⟩
      · rw [← Finset.coe_nonempty, hcoe, ← convexHull_nonempty_iff (𝕜 := ℝ), ← he]
        exact hne
      · change convexHull ℝ _ = F
        rw [hcoe, ← he])
    (by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ x hx hxt
      exact convexHull_mono (Finset.coe_subset.2 (subset_of_mem_intrinsicInterior ht hs hx hxt)))

theorem cells_simplexCells (S : SimplicialComplex ℝ E) :
    (simplexCells S).cells = (fun s : Finset E => convexHull ℝ (s : Set E)) '' S.faces := rfl

theorem sUnion_simplexCells (S : SimplicialComplex ℝ E) :
    ⋃₀ (simplexCells S).cells = S.space := by
  rw [cells_simplexCells, sUnion_image]
  rfl

theorem convexHull_subset_iff_of_mem_faces {S : SimplicialComplex ℝ E} {s t : Finset E}
    (hs : s ∈ S.faces) (ht : t ∈ S.faces) :
    convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) ↔ s ⊆ t := by
  refine ⟨fun h => ?_, fun h => convexHull_mono (Finset.coe_subset.2 h)⟩
  obtain ⟨x, hx⟩ := (S.nonempty_of_mem_faces hs).to_set.convexHull.intrinsicInterior
    (convex_convexHull ℝ (s : Set E))
  exact subset_of_mem_intrinsicInterior ht hs hx (h (intrinsicInterior_subset hx))

theorem finite_faces_map {ι κ : Type*} [DecidableEq κ] {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (f : ι → κ) : (K.map f).faces.Finite := by
  rw [faces_map]; exact hK.image _

/-- The order complex of the simplices, the barycentric subdivision, has the same stellar type. -/
theorem sameStellarType_simplexCells [DecidableEq E] [DecidableEq (Set E)]
    {S : SimplicialComplex ℝ E} (hS : S.faces.Finite) :
    SameStellarType S.toPreAbstractSimplicialComplex (faceOrderComplex (simplexCells S).cells) := by
  classical
  set Δ := S.toPreAbstractSimplicialComplex with hΔ
  set C := (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    Δ).toPreAbstractSimplicialComplex with hC
  have hFin : Finite (TauCeti.SetLike.Face Δ) := hS.to_subtype
  have hCf : C.faces.Finite := by
    have := Fintype.ofFinite (TauCeti.SetLike.Face Δ)
    exact Set.toFinite _
  have h1 := stellarEquivalent_biasedDerivedSubdivision (bot_le : ⊥ ≤ Δ) hS
  rw [← map_barycentricSubdivision_eq_biasedDerivedSubdivision_bot, ← hC] at h1
  have h2 : SameStellarType Δ C :=
    (sameStellarType_iff_of_injOn hS hCf Sum.inl_injective.injOn
      (Sum.inr_injective.comp Subtype.val_injective).injOn).2 h1.stellarEquivalentUpToRelabeling
  have h3 : C.map (fun s : TauCeti.SetLike.Face Δ => convexHull ℝ ((s : Finset E) : Set E)) =
      faceOrderComplex (simplexCells S).cells := by
    refine SetLike.ext fun σ => ?_
    rw [mem_map_iff, mem_faceOrderComplex]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      obtain ⟨hne, hch⟩ :=
        TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.1 hρ
      refine ⟨hne.image _, ?_, ?_⟩
      · simp only [Finset.mem_image]
        rintro _ ⟨s, -, rfl⟩
        exact ⟨s.1, s.2, rfl⟩
      · simp only [Finset.mem_image]
        rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
        rw [convexHull_subset_iff_of_mem_faces s.2 t.2, convexHull_subset_iff_of_mem_faces t.2 s.2]
        exact hch s hs t ht
    · rintro ⟨hne, hmem, hch⟩
      have hg : ∀ a : σ, ∃ s : TauCeti.SetLike.Face Δ, convexHull ℝ ((s : Finset E) : Set E) = a :=
        fun a => by
          obtain ⟨s, hs, h⟩ := hmem a a.2
          exact ⟨⟨s, hs⟩, h⟩
      choose g hg using hg
      refine ⟨σ.attach.image g,
        TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.2
          ⟨hne.attach.image g, ?_⟩, ?_⟩
      · simp only [Finset.mem_image]
        rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
        rw [← convexHull_subset_iff_of_mem_faces (g a).2 (g b).2,
          ← convexHull_subset_iff_of_mem_faces (g b).2 (g a).2, hg, hg]
        exact hch a a.2 b b.2
      · rw [Finset.image_image]
        conv_rhs => rw [← Finset.attach_image_val (s := σ)]
        exact Finset.image_congr fun a _ => hg a
  rw [← h3]
  refine h2.trans hS hCf (finite_faces_map hCf _) (sameStellarType_map hCf ?_)
  intro s _ t _ hst
  have hst : convexHull ℝ ((s : Finset E) : Set E) = convexHull ℝ ((t : Finset E) : Set E) := hst
  exact Subtype.ext (((convexHull_subset_iff_of_mem_faces s.2 t.2).1 hst.subset).antisymm
    ((convexHull_subset_iff_of_mem_faces t.2 s.2).1 hst.ge))

/-! ### Cutting by a finite set of hyperplanes -/

/-- The complex that arises from `Γ` if it is cut by the members of a list. -/
def cutList : List (E →ᴬ[ℝ] ℝ) → GeometricPolyhedralComplex E → GeometricPolyhedralComplex E
  | [], Γ => Γ
  | h :: H, Γ => cutList H (cutComplex h Γ)

/-- The polyhedron of all solutions of inequalities `h ≤ 0` and `0 ≤ h` with `h` in a set `H`. -/
def IsDefinedBy (H : Set (E →ᴬ[ℝ] ℝ)) (c : Set E) : Prop :=
  ∃ I ⊆ H, ∃ J ⊆ H, c = {x | (∀ h ∈ I, h x ≤ 0) ∧ ∀ h ∈ J, 0 ≤ h x}

variable {Γ : GeometricPolyhedralComplex E} {H : List (E →ᴬ[ℝ] ℝ)}

theorem finite_cutList (hfin : Γ.cells.Finite) : (cutList H Γ).cells.Finite := by
  induction H generalizing Γ with
  | nil => exact hfin
  | cons h H ih => exact ih (finite_cutFamily hfin Subset.rfl)

theorem sUnion_cutList : ⋃₀ (cutList H Γ).cells = ⋃₀ Γ.cells := by
  induction H generalizing Γ with
  | nil => rfl
  | cons h H ih => exact (ih (Γ := cutComplex h Γ)).trans sUnion_cutComplex

theorem exists_subset_of_mem_cutList {d : Set E} (hd : d ∈ (cutList H Γ).cells) :
    ∃ p ∈ Γ.cells, d ⊆ p := by
  induction H generalizing Γ with
  | nil => exact ⟨d, hd, Subset.rfl⟩
  | cons h H ih =>
    obtain ⟨p, hp, hdp⟩ := ih (Γ := cutComplex h Γ) hd
    obtain ⟨q, hq, hpq, -⟩ := exists_parent Subset.rfl hp
    exact ⟨q, hq, hdp.trans hpq⟩

theorem not_isCut_of_mem_cutList {d : Set E} (hd : d ∈ (cutList H Γ).cells) :
    ∀ h ∈ H, ¬ IsCut h d := by
  induction H generalizing Γ with
  | nil => simp
  | cons h H ih =>
    rintro g (_ | ⟨_, hg⟩)
    · obtain ⟨p, hp, hdp⟩ := exists_subset_of_mem_cutList (Γ := cutComplex h Γ) hd
      exact fun hcut => not_isCut_of_mem_cutComplex hp (hcut.mono hdp)
    · exact ih (Γ := cutComplex h Γ) hd g hg

omit [FiniteDimensional ℝ E] in
theorem IsDefinedBy.half {T : Set (E →ᴬ[ℝ] ℝ)} {c : Set E} (hc : IsDefinedBy T c)
    {h : E →ᴬ[ℝ] ℝ} (hh : h ∈ T) : IsDefinedBy T (half h c) := by
  obtain ⟨I, hI, J, hJ, rfl⟩ := hc
  refine ⟨I, hI, insert h J, insert_subset hh hJ, ?_⟩
  ext x
  simp only [StellarMoves.half, mem_ofPred_eq, forall_mem_insert]
  tauto

omit [FiniteDimensional ℝ E] in
theorem IsDefinedBy.half_neg {T : Set (E →ᴬ[ℝ] ℝ)} {c : Set E} (hc : IsDefinedBy T c)
    {h : E →ᴬ[ℝ] ℝ} (hh : h ∈ T) : IsDefinedBy T (StellarMoves.half (-h) c) := by
  obtain ⟨I, hI, J, hJ, rfl⟩ := hc
  refine ⟨insert h I, insert_subset hh hI, J, hJ, ?_⟩
  ext x
  simp only [StellarMoves.half, mem_ofPred_eq, forall_mem_insert, ContinuousAffineMap.neg_apply,
    Left.nonneg_neg_iff]
  tauto

theorem isDefinedBy_of_mem_cutList {T : Set (E →ᴬ[ℝ] ℝ)} (hH : ∀ h ∈ H, h ∈ T)
    (hΓ : ∀ c ∈ Γ.cells, IsDefinedBy T c) : ∀ d ∈ (cutList H Γ).cells, IsDefinedBy T d := by
  induction H generalizing Γ with
  | nil => exact hΓ
  | cons h H ih =>
    refine ih (Γ := cutComplex h Γ) (fun g hg => hH g (List.mem_cons_of_mem _ hg)) ?_
    have hh := hH h List.mem_cons_self
    rintro d (⟨hd, -⟩ | ⟨c, hc, rfl | rfl | rfl⟩)
    · exact hΓ d hd
    · exact (hΓ c hc.1).half hh
    · exact (hΓ c hc.1).half_neg hh
    · have := ((hΓ c hc.1).half hh).half_neg hh
      convert this using 1
      ext x
      simp only [wall, StellarMoves.half, mem_ofPred_eq, ContinuousAffineMap.neg_apply,
        Left.nonneg_neg_iff]
      exact ⟨fun h => ⟨⟨h.1, h.2.ge⟩, h.2.le⟩, fun h => ⟨h.1.1, le_antisymm h.2 h.1.2⟩⟩

omit [FiniteDimensional ℝ E] in
/-- All cells that are defined by the members of `H` and not cut by them are determined by the signs
at a relative interior point. -/
theorem eq_signCell {d : Set E} {x : E} (hx : x ∈ intrinsicInterior ℝ d)
    (hd : IsDefinedBy {h | h ∈ H} d) (hcut : ∀ h ∈ H, ¬ IsCut h d) :
    d = {y | ∀ h ∈ H, (h x ≤ 0 → h y ≤ 0) ∧ (0 ≤ h x → 0 ≤ h y)} := by
  have hxd := intrinsicInterior_subset hx
  ext y
  constructor
  · intro hy h hh
    rcases lt_trichotomy (h x) 0 with h0 | h0 | h0
    · refine ⟨fun _ => ?_, fun h' => absurd h' (not_le.2 h0)⟩
      have := nonneg_of_not_isCut (h := -h) (fun hc => hcut h hh (isCut_neg.1 hc)) hxd
        (by simpa using h0) hy
      simpa using this
    · have := eq_zero_of_mem_intrinsicInterior hx h0 (hcut h hh) hy
      exact ⟨fun _ => this.le, fun _ => this.ge⟩
    · exact ⟨fun h' => absurd h' (not_le.2 h0), fun _ => nonneg_of_not_isCut (hcut h hh) hxd h0 hy⟩
  · intro hy
    obtain ⟨I, hI, J, hJ, rfl⟩ := hd
    exact ⟨fun h hh => (hy h (hI hh)).1 (hxd.1 h hh), fun h hh => (hy h (hJ hh)).2 (hxd.2 h hh)⟩

/-- **Uniqueness of the cut complex.** If the cells of `Γ` are defined by members of `H`, then the
cells of the complex cut by `H` are determined by `H` and the union of the cells. -/
theorem cells_cutList (hΓ : ∀ c ∈ Γ.cells, IsDefinedBy {h | h ∈ H} c) :
    (cutList H Γ).cells =
      (fun x => {y | ∀ h ∈ H, (h x ≤ 0 → h y ≤ 0) ∧ (0 ≤ h x → 0 ≤ h y)}) '' ⋃₀ Γ.cells := by
  have hdef := isDefinedBy_of_mem_cutList (Γ := Γ) (H := H) (T := {h | h ∈ H}) (fun _ h => h) hΓ
  ext d
  constructor
  · intro hd
    obtain ⟨x, hx⟩ := ((cutList H Γ).nonempty hd).intrinsicInterior
      ((cutList H Γ).isPolytope hd).convex
    refine ⟨x, ?_, (eq_signCell hx (hdef d hd) (not_isCut_of_mem_cutList hd)).symm⟩
    rw [← sUnion_cutList (H := H)]
    exact ⟨d, hd, intrinsicInterior_subset hx⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← sUnion_cutList (H := H)] at hx
    obtain ⟨c, hc, hxc⟩ := hx
    obtain ⟨d, hd, -, hxd⟩ := exists_cell_intrinsicInterior _ hc hxc
    change {y | ∀ h ∈ H, (h x ≤ 0 → h y ≤ 0) ∧ (0 ≤ h x → 0 ≤ h y)} ∈ _
    rw [← eq_signCell hxd (hdef d hd) (not_isCut_of_mem_cutList hd)]
    exact hd

theorem stellarEquivalentUpToRelabeling_cutList [DecidableEq (Set E)] (hfin : Γ.cells.Finite) :
    StellarEquivalentUpToRelabeling (faceOrderComplex Γ.cells)
      (faceOrderComplex (cutList H Γ).cells) := by
  induction H generalizing Γ with
  | nil => exact .refl _
  | cons h H ih =>
    refine .trans ?_ (ih (Γ := cutComplex h Γ) (finite_cutFamily hfin Subset.rfl))
    convert stellarEquivalentUpToRelabeling_cutComplex (h := h) hfin

/-- Finitely many affine functions define all cells of a finite polyhedral complex. -/
theorem exists_finset_isDefinedBy (hfin : Γ.cells.Finite) :
    ∃ F : Set (E →ᴬ[ℝ] ℝ), F.Finite ∧ ∀ c ∈ Γ.cells, IsDefinedBy F c := by
  have h : ∀ c : Γ.cells, ∃ F : Set (E →ᴬ[ℝ] ℝ), F.Finite ∧ IsDefinedBy F c.1 := by
    rintro ⟨c, hc⟩
    obtain ⟨n, g, hg⟩ := TauCeti.isConvexPolyhedron_iff.1 (isConvexPolyhedron_cell hc)
    refine ⟨range g, finite_range g, range g, Subset.rfl, ∅, empty_subset _, ?_⟩
    refine hg.trans ?_
    ext x
    simp
  choose F hF hd using h
  have := hfin.to_subtype
  refine ⟨⋃ c, F c, finite_iUnion hF, fun c hc => ?_⟩
  obtain ⟨I, hI, J, hJ, he⟩ := hd ⟨c, hc⟩
  exact ⟨I, hI.trans (subset_iUnion F ⟨c, hc⟩), J, hJ.trans (subset_iUnion F ⟨c, hc⟩), he⟩

omit [FiniteDimensional ℝ E] in
theorem IsDefinedBy.mono {F G : Set (E →ᴬ[ℝ] ℝ)} (h : F ⊆ G) {c : Set E} (hc : IsDefinedBy F c) :
    IsDefinedBy G c := by
  obtain ⟨I, hI, J, hJ, he⟩ := hc
  exact ⟨I, hI.trans h, J, hJ.trans h, he⟩

/-- **The geometric form of Alexander's theorem.** Two finite geometric simplicial complexes with
the same underlying set have the same stellar type. -/
theorem sameStellarType_of_space_eq [DecidableEq E] {S T : SimplicialComplex ℝ E}
    (hS : S.faces.Finite) (hT : T.faces.Finite) (h : S.space = T.space) :
    SameStellarType S.toPreAbstractSimplicialComplex T.toPreAbstractSimplicialComplex := by
  classical
  have hS' : (simplexCells S).cells.Finite := hS.image _
  have hT' : (simplexCells T).cells.Finite := hT.image _
  obtain ⟨F, hF, hFS⟩ := exists_finset_isDefinedBy hS'
  obtain ⟨G, hG, hGT⟩ := exists_finset_isDefinedBy hT'
  obtain ⟨H, hH⟩ : ∃ H : List (E →ᴬ[ℝ] ℝ), {h | h ∈ H} = F ∪ G :=
    ⟨(hF.union hG).toFinset.toList, by ext; simp⟩
  have e : (cutList H (simplexCells S)).cells = (cutList H (simplexCells T)).cells := by
    rw [cells_cutList (fun c hc => (hFS c hc).mono (hH ▸ subset_union_left)),
      cells_cutList (fun c hc => (hGT c hc).mono (hH ▸ subset_union_right)),
      sUnion_simplexCells, sUnion_simplexCells, h]
  have h1 := stellarEquivalentUpToRelabeling_cutList (H := H) hS'
  have h2 := stellarEquivalentUpToRelabeling_cutList (H := H) hT'
  rw [e] at h1
  have fS := finite_faces_faceOrderComplex hS'
  have fT := finite_faces_faceOrderComplex hT'
  exact ((sameStellarType_simplexCells hS).trans hS fS fT
    ((sameStellarType_iff fS fT).2 (h1.trans h2.symm))).trans hS fT hT
    ((sameStellarType_simplexCells hT).symm hT fT)

/-! ### Complexes that are piecewise linearly homeomorphic -/

section PL

variable {ι κ : Type*}

/-- The standard realization of a complex on a finite vertex set, with the unit vectors as
vertices. -/
noncomputable def unitRealization [Fintype ι] [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) :
    SimplicialComplex ℝ (ι → ℝ) :=
  .ofAffineIndependent (K.map fun i => Pi.single i (1 : ℝ)) (by
    refine AffineIndependent.mono ((affineIndependent_stdFace (Finset.univ : Finset ι))) ?_
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨_, ⟨σ, -, rfl⟩, hx⟩ := hx
    simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hx ⊢
    obtain ⟨i, -, rfl⟩ := hx
    exact ⟨i, Finset.mem_univ _, rfl⟩)

theorem space_unitRealization [Fintype ι] [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) :
    (unitRealization K).space = realizedCoords K := by
  ext z
  rw [SimplicialComplex.mem_space_iff, mem_realizedCoords_iff]
  have hcoe : ∀ σ : Finset ι, z ∈ convexHull ℝ
      ((σ.image fun i => Pi.single i (1 : ℝ) : Finset (ι → ℝ)) : Set (ι → ℝ)) ↔ z ∈ stdFace σ :=
    fun _ => Iff.rfl
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, hz⟩
    obtain ⟨h1, h2, h3⟩ := mem_stdFace_iff.1 ((hcoe σ).1 hz)
    refine ⟨h1, h2, (K.isRelLowerSet_faces hσ).2 (fun i hi => ?_) ?_⟩
    · by_contra h
      exact (Finset.mem_filter.1 hi).2 (h3 i h)
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
      simp only [Finset.mem_univ, not_not, true_implies] at hemp
      simp [hemp] at h2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨_, ⟨_, h3, rfl⟩, (hcoe _).2 (mem_stdFace_iff.2 ⟨h1, h2, fun i hi => ?_⟩)⟩
    by_contra h
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

theorem sameStellarType_unitRealization [Fintype ι] [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) :
    SameStellarType K (unitRealization K).toPreAbstractSimplicialComplex := by
  exact sameStellarType_map (K := K) (Set.toFinite _) (f := fun i : ι => (Pi.single i (1 : ℝ) :
    ι → ℝ)) fun i _ j _ hij => by
      by_contra hne
      have := congrFun hij i
      simp [hne] at this

/-- Triangulations of sets that are piecewise linearly homeomorphic have the same stellar type. -/
theorem sameStellarType_of_plEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [DecidableEq E] [DecidableEq F] {S : SimplicialComplex ℝ E}
    {T : SimplicialComplex ℝ F} {X : Set E} {Y : Set F} (hS : Triangulates S X)
    (hT : Triangulates T Y) (e : PLEquiv X Y) :
    SameStellarType S.toPreAbstractSimplicialComplex T.toPreAbstractSimplicialComplex := by
  obtain ⟨f, g, hf, -, hfe, -⟩ := e.exists_maps
  have hinj : InjOn f X := fun x hx y hy hxy => by
    have := (hfe ⟨x, hx⟩).symm.trans (hxy.trans (hfe ⟨y, hy⟩))
    exact congrArg Subtype.val (e.toHomeomorph.injective (Subtype.ext this))
  have himg : f '' X = Y := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hfe ⟨x, hx⟩]
      exact Subtype.coe_prop _
    · intro hy
      obtain ⟨x, hx⟩ := e.toHomeomorph.surjective ⟨y, hy⟩
      exact ⟨x, x.2, by rw [hfe x, hx]⟩
  obtain ⟨K, L, hK, hL, -, -, hKL⟩ := IsCompactPolyhedron.exists_triangulation_simplicial
    (X := X) ⟨S, hS⟩ hf (P := fun i : Empty => i.elim) (R := fun i : Empty => i.elim)
    (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
  rw [himg] at hL
  -- the simplicial homeomorphism identifies the two triangulations
  have hLK : L.toPreAbstractSimplicialComplex = K.toPreAbstractSimplicialComplex.map f := by
    refine SetLike.ext fun t => ?_
    rw [mem_map_iff]
    constructor
    · intro ht
      have ht : t ∈ L.faces := ht
      obtain ⟨y, hy⟩ := (L.nonempty_of_mem_faces ht).to_set.convexHull.intrinsicInterior
        (convex_convexHull ℝ (t : Set F))
      have hyY : y ∈ Y := by
        rw [← hL.2]
        exact SimplicialComplex.mem_space_iff.2 ⟨t, ht, intrinsicInterior_subset hy⟩
      obtain ⟨x, hx, rfl⟩ := himg.ge hyY
      rw [← hK.2] at hx
      obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
      obtain ⟨hs', A, hA⟩ := hKL s hs
      have hfx : f x ∈ convexHull ℝ ((s.image f : Finset F) : Set F) := by
        have h1 : ((s.image f : Finset F) : Set F) = A '' (s : Set E) := by
          rw [Finset.coe_image]
          exact image_congr fun z hz => hA (subset_convexHull ℝ _ hz)
        have h2 := (A : E →ᵃ[ℝ] F).image_convexHull (s : Set E)
        rw [h1, hA hxs]
        exact h2.le ⟨x, hxs, rfl⟩
      have hts := subset_of_mem_intrinsicInterior hs' ht hy hfx
      obtain ⟨r, hrs, hr⟩ := Finset.subset_image_iff.1 hts
      refine ⟨r, (K.isRelLowerSet_faces hs).2 hrs ?_, hr⟩
      have := L.nonempty_of_mem_faces ht
      rw [← hr] at this
      exact this.of_image
    · rintro ⟨s, hs, rfl⟩
      exact (hKL s hs).1
  have h1 := sameStellarType_of_space_eq hS.1 hK.1 (hS.2.trans hK.2.symm)
  have h2 : SameStellarType K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex := by
    rw [hLK]
    refine sameStellarType_map hK.1 (hinj.mono fun x hx => ?_)
    rw [← hK.2]
    exact SimplicialComplex.mem_space_iff.2 ⟨{x}, hx, by simp⟩
  have h3 := sameStellarType_of_space_eq hL.1 hT.1 (hL.2.trans hT.2.symm)
  exact (h1.trans hS.1 hK.1 hL.1 h2).trans hS.1 hL.1 hT.1 h3

/-- Complexes on finite vertex types with piecewise linearly equivalent realizations have the same
stellar type. -/
theorem sameStellarType_of_plEquiv_realizedCoords [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    (e : PLEquiv (realizedCoords K) (realizedCoords L)) : SameStellarType K L := by
  have hK : Triangulates (unitRealization K) (realizedCoords K) :=
    ⟨finite_faces_map (Set.toFinite _) _, space_unitRealization K⟩
  have hL : Triangulates (unitRealization L) (realizedCoords L) :=
    ⟨finite_faces_map (Set.toFinite _) _, space_unitRealization L⟩
  have fK : K.faces.Finite := Set.toFinite _
  have fL : L.faces.Finite := Set.toFinite _
  exact ((sameStellarType_unitRealization K).trans fK hK.1 hL.1
    (sameStellarType_of_plEquiv hK hL e)).trans fK hL.1 fL
    ((sameStellarType_unitRealization L).symm fL hL.1)

/-- A finite complex is a relabeling of a complex on its finite vertex set. -/
theorem exists_map_val_eq [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) :
    ∃ (V : Finset ι) (K₀ : PreAbstractSimplicialComplex V), K₀.map Subtype.val = K := by
  refine ⟨faceUnion hK, ⟨{σ | σ.map (Function.Embedding.subtype _) ∈ K}, ?_⟩, ?_⟩
  · intro σ hσ
    refine ⟨by simpa using (K.isRelLowerSet_faces hσ).1, fun τ hτσ hτ => ?_⟩
    exact (K.isRelLowerSet_faces hσ).2 (Finset.map_subset_map.2 hτσ) (by simpa using hτ)
  · refine SetLike.ext fun σ => ?_
    rw [mem_map_iff]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      have hτ : τ.map (Function.Embedding.subtype _) ∈ K := hτ
      rwa [Finset.map_eq_image] at hτ
    · intro hσ
      have h : (σ.subtype (· ∈ faceUnion hK)).map (Function.Embedding.subtype _) = σ := by
        rw [Finset.subtype_map, Finset.filter_eq_self]
        exact fun x hx => subset_faceUnion hK hσ hx
      refine ⟨σ.subtype (· ∈ faceUnion hK), ?_, ?_⟩
      · change (σ.subtype (· ∈ faceUnion hK)).map (Function.Embedding.subtype _) ∈ K
        rwa [h]
      · rw [Finset.map_eq_image] at h
        exact h

/-- **Alexander's theorem.** Two finite simplicial complexes are piecewise linearly homeomorphic if
and only if they have the same stellar type, that is, they are related by stellar subdivisions,
their inverses and relabelings of the vertices. -/
theorem sameStellarType_iff_plHomeomorphic [DecidableEq ι] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    (hK : K.faces.Finite) (hL : L.faces.Finite) : SameStellarType K L ↔ PLHomeomorphic K L := by
  refine ⟨SameStellarType.plHomeomorphic, fun h => ?_⟩
  obtain ⟨V, K₀, rfl⟩ := exists_map_val_eq hK
  obtain ⟨W, L₀, rfl⟩ := exists_map_val_eq hL
  have h1 := (PLHomeomorphic.relabeling K₀ ⟨Subtype.val, Subtype.val_injective⟩).trans h
  have h2 := h1.trans (PLHomeomorphic.relabeling L₀ ⟨Subtype.val, Subtype.val_injective⟩).symm
  obtain ⟨e⟩ := PLHomeomorphic.nonempty_plEquiv h2
  have fK : K₀.faces.Finite := Set.toFinite _
  have fL : L₀.faces.Finite := Set.toFinite _
  have h3 := sameStellarType_of_plEquiv_realizedCoords e
  exact (((sameStellarType_map fK Subtype.val_injective.injOn).symm fK hK).trans hK fK fL h3).trans
    hK fL hL (sameStellarType_map fL Subtype.val_injective.injOn)

/-- **Alexander's theorem** for two finite complexes on the same vertex type. -/
theorem stellarEquivalentUpToRelabeling_iff_plHomeomorphic [DecidableEq ι]
    {K L : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) (hL : L.faces.Finite) :
    StellarEquivalentUpToRelabeling K L ↔ PLHomeomorphic K L :=
  (sameStellarType_iff hK hL).symm.trans (sameStellarType_iff_plHomeomorphic hK hL)

/-- A finite complex is a combinatorial ball if and only if its realization is a piecewise linear
ball. -/
theorem isCombinatorialBall_iff_isPLBall [Fintype ι] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {n : ℕ} :
    IsCombinatorialBall K n ↔ IsPLBallE n (realizedCoords K) := by
  refine ⟨isPLBall_realizedCoords_of_isCombinatorialBall, fun ⟨e⟩ => ?_⟩
  obtain ⟨e'⟩ := isPLBall_realizedCoords_of_isCombinatorialBall
    (isCombinatorialBall_simplex (V := (Finset.univ : Finset (Fin (n + 1)))) (n := n) (by simp))
  have h : SameStellarType K (simplex (Finset.univ : Finset (Fin (n + 1)))) :=
    sameStellarType_of_plEquiv_realizedCoords (e.symm.trans e')
  rw [← isCombinatorialBall_map_iff (Sum.inl_injective (β := Fin (n + 1)))]
  refine isCombinatorialBall_iff.2 ⟨Finset.univ.image Sum.inr, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Sum.inr_injective]; simp
  · rw [← map_simplex]; exact h

/-- A finite complex is a combinatorial sphere if and only if its realization is a piecewise linear
sphere. -/
theorem isCombinatorialSphere_iff_isPLSphere [Fintype ι] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {n : ℕ} :
    IsCombinatorialSphere K n ↔ IsPLSphere n (realizedCoords K) := by
  refine ⟨isPLSphere_realizedCoords_of_isCombinatorialSphere, fun ⟨e⟩ => ?_⟩
  obtain ⟨e'⟩ := isPLSphere_realizedCoords_of_isCombinatorialSphere
    (isCombinatorialSphere_simplexBoundary (V := (Finset.univ : Finset (Fin (n + 2)))) (n := n)
      (by simp))
  have h : SameStellarType K (simplexBoundary (Finset.univ : Finset (Fin (n + 2)))) :=
    sameStellarType_of_plEquiv_realizedCoords (e.symm.trans e')
  rw [← isCombinatorialSphere_map_iff (Sum.inl_injective (β := Fin (n + 2)))]
  refine isCombinatorialSphere_iff.2 ⟨Finset.univ.image Sum.inr, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Sum.inr_injective]; simp
  · have h2 := map_simplexBoundary (Finset.univ : Finset (Fin (n + 2)))
      (⟨Sum.inr, Sum.inr_injective⟩ : _ ↪ ι ⊕ Fin (n + 2))
    have h2 : (simplexBoundary (Finset.univ : Finset (Fin (n + 2)))).map Sum.inr =
      simplexBoundary (Finset.univ.image (Sum.inr : _ → ι ⊕ Fin (n + 2))) := h2
    rw [← h2]; exact h

end PL

end TopComb.StellarMoves
