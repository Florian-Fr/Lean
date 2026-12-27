module

public import TopComb.Polytopes.CentralProjections
public import TopComb.Polytopes.RegularComplexes

/-!
# Schlegel diagrams and diagrams

* `TopComb.Polytopes.schlegelDiagram hP hF hy`: **the Schlegel diagram** of a polytope `P` based at
  a facet `F`: the images of the faces different from `P` and `F` under the central projection to
  the hyperplane of `F` from a point `y` beyond `F`. The cells are described by
  `TopComb.Polytopes.mem_cells_schlegelDiagram_iff`.
* `TopComb.Polytopes.sUnion_cells_schlegelDiagram`: **it subdivides the facet `F`**, and
  `TopComb.Polytopes.schlegelOrderIso`: **its cells are isomorphic to the nonempty faces of `P`
  different from `P` and `F`.**
* `TopComb.GeometricPolyhedralComplex.IsDiagram Γ d`: **a `d`-diagram**, a finite complex that
  subdivides a `d`-polytope `Q` such that every cell meets the relative boundary of `Q` in a face of
  `Q`.
* `TopComb.GeometricPolyhedralComplex.IsSchlegelFunction Γ f`: the function `f` vanishes on the
  relative boundary of the underlying set, is negative on the relative interior, and every cell is
  the set on which `f` agrees with an affine function below `f`. A Schlegel diagram has such a
  function (`TopComb.Polytopes.exists_isSchlegelFunction`), and a finite complex with such a
  function is a diagram (`TopComb.GeometricPolyhedralComplex.IsSchlegelFunction.isDiagram`) and is
  regular (`TopComb.GeometricPolyhedralComplex.IsSchlegelFunction.isRegular`).
* `TopComb.Polytopes.isDiagram_schlegelDiagram`: **the Schlegel diagram of a `(d + 1)`-polytope is a
  `d`-diagram.**

## References

* G. M. Ziegler, *Lectures on Polytopes*, Sections 5.2 and 5.3.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Γ : GeometricPolyhedralComplex E}
  {C G K : Set E} {d : ℕ} {f : E → ℝ}

/-! ### Diagrams -/

/-- **A `d`-diagram** (G. M. Ziegler, *Lectures on Polytopes*, Definition 5.7): a finite polyhedral
complex whose underlying set `Q` is a `d`-dimensional polytope, such that every cell meets the
relative boundary `Q \ relint Q` in a face of `Q`. -/
structure IsDiagram (Γ : GeometricPolyhedralComplex E) (d : ℕ) : Prop where
  finite : Γ.cells.Finite
  nonempty : Γ.cells.Nonempty
  isPolytope : IsPolytope (⋃₀ Γ.cells)
  affineDim_eq : affineDim (⋃₀ Γ.cells) = d
  isFace_inter : ∀ C ∈ Γ.cells,
    IsFace (⋃₀ Γ.cells) (C ∩ (⋃₀ Γ.cells \ intrinsicInterior ℝ (⋃₀ Γ.cells)))

theorem sUnion_cells_nonempty (h : Γ.cells.Nonempty) : (⋃₀ Γ.cells).Nonempty := by
  obtain ⟨C, hC⟩ := h
  exact (Γ.nonempty hC).mono (subset_sUnion_of_mem hC)

/-- A face of a polytope `Q` that does not meet the relative interior is a proper face. -/
theorem _root_.TopComb.Polytopes.ne_of_subset_diff_intrinsicInterior [FiniteDimensional ℝ E]
    {Q : Set E} (hQ : Convex ℝ Q) (hne : Q.Nonempty) (h : G ⊆ Q \ intrinsicInterior ℝ Q) :
    G ≠ Q := by
  rintro rfl
  obtain ⟨x, hx⟩ := hne.intrinsicInterior hQ
  exact (h (intrinsicInterior_subset hx)).2 hx

/-- A proper face of a polytope `Q` does not meet the relative interior. -/
theorem _root_.TopComb.Polytopes.subset_diff_intrinsicInterior [FiniteDimensional ℝ E] {Q : Set E}
    (hQ : IsPolytope Q) (hG : IsFace Q G) (hGQ : G ≠ Q) : G ⊆ Q \ intrinsicInterior ℝ Q :=
  fun _ hx => ⟨hG.subset hx, fun h =>
    hGQ ((mem_intrinsicInterior_iff hQ (hG.subset hx)).1 h G hG hx)⟩

namespace IsDiagram

variable [FiniteDimensional ℝ E]

/-- The underlying polytope of a diagram of positive dimension is not a cell. -/
theorem sUnion_notMem (h : Γ.IsDiagram d) (hd : 1 ≤ d) : ⋃₀ Γ.cells ∉ Γ.cells := by
  intro hQ
  have h1 := h.isFace_inter _ hQ
  rw [inter_eq_right.2 sdiff_subset] at h1
  obtain ⟨F, hF, -⟩ := exists_isFacet_notMem_of_affineDim_pos h.isPolytope
    (by rw [h.affineDim_eq]; exact hd) (0 : E)
  obtain ⟨F', hF', x, hx, hxF⟩ : ∃ F', IsFacet (⋃₀ Γ.cells) F' ∧ ∃ x ∈ F', x ∉ F := by
    obtain ⟨z, hz⟩ := hF.2.1
    obtain ⟨F', hF', hzF⟩ := exists_isFacet_notMem_of_affineDim_pos h.isPolytope
      (by rw [h.affineDim_eq]; exact hd) z
    refine ⟨F', hF', ?_⟩
    by_contra! h2
    exact hzF ((hF'.eq_of_subset h.isPolytope hF.1 hF.2.2.1 h2).symm ▸ hz)
  have h2 := ne_of_subset_diff_intrinsicInterior h.isPolytope.convex
    (sUnion_cells_nonempty h.nonempty) (Subset.refl (_ \ _))
  have h3 := hF.eq_of_subset h.isPolytope h1 h2
    (subset_diff_intrinsicInterior h.isPolytope hF.1 hF.2.2.1)
  have h4 := subset_diff_intrinsicInterior h.isPolytope hF'.1 hF'.2.2.1 hx
  exact hxF (h3.symm ▸ h4)

/-- **The cells in the boundary of a diagram are the nonempty proper faces of its underlying
polytope.** -/
theorem mem_cells_and_subset_iff (h : Γ.IsDiagram d) :
    G ∈ Γ.cells ∧ G ⊆ ⋃₀ Γ.cells \ intrinsicInterior ℝ (⋃₀ Γ.cells) ↔
      IsFace (⋃₀ Γ.cells) G ∧ G.Nonempty ∧ G ≠ ⋃₀ Γ.cells := by
  constructor
  · rintro ⟨hG, hG'⟩
    have h1 := h.isFace_inter G hG
    rw [inter_eq_left.2 hG'] at h1
    exact ⟨h1, Γ.nonempty hG, ne_of_subset_diff_intrinsicInterior h.isPolytope.convex
      (sUnion_cells_nonempty h.nonempty) hG'⟩
  · rintro ⟨hG, hne, hGQ⟩
    have hG' := subset_diff_intrinsicInterior h.isPolytope hG hGQ
    refine ⟨?_, hG'⟩
    obtain ⟨x, hx⟩ := hne.intrinsicInterior (hG.convex h.isPolytope.convex)
    have hxG := intrinsicInterior_subset hx
    obtain ⟨C, hC, hxC⟩ := hG.subset hxG
    -- the face `C ∩ ∂Q` of `Q` contains a relative interior point of `G`
    have h1 := h.isFace_inter C hC
    have h2 : IsFace G (G ∩ (C ∩ (⋃₀ Γ.cells \ intrinsicInterior ℝ (⋃₀ Γ.cells)))) :=
      Polytopes.isFace_of_subset (hG.inter h1) hG inter_subset_left
    have h3 := (mem_intrinsicInterior_iff (h.isPolytope.of_isFace hG) hxG).1 hx _ h2
      ⟨hxG, hxC, hG' hxG⟩
    have hGC : G ⊆ C := fun z hz => (h3.symm.subset hz).2.1
    have h4 := hG.inter_of_subset (subset_sUnion_of_mem hC)
    rw [inter_eq_left.2 hGC] at h4
    exact Γ.mem_of_isFace hC h4 hne

/-- A vertex of the underlying polytope of a diagram is a vertex of the diagram; more precisely, the
vertices of the underlying polytope are the vertices of the diagram in the relative boundary if the
dimension is positive. -/
theorem mem_extremePoints_iff (h : Γ.IsDiagram d) (hd : 1 ≤ d) {v : E} :
    v ∈ (⋃₀ Γ.cells).extremePoints ℝ ↔
      v ∈ Γ.vertices ∧ v ∉ intrinsicInterior ℝ (⋃₀ Γ.cells) := by
  have hne : ({v} : Set E) ≠ ⋃₀ Γ.cells := fun h' => by
    have := h.affineDim_eq
    rw [← h', affineDim_singleton] at this
    omega
  have h1 := h.mem_cells_and_subset_iff (G := {v})
  rw [singleton_subset_iff] at h1
  rw [← isFace_singleton_iff h.isPolytope, mem_vertices_iff]
  constructor
  · intro hv
    have h2 := h1.2 ⟨hv, singleton_nonempty v, hne⟩
    exact ⟨h2.1, h2.2.2⟩
  · rintro ⟨hv, hv'⟩
    exact (h1.1 ⟨hv, ⟨{v}, hv, rfl⟩, hv'⟩).1

end IsDiagram

/-- **A criterion for diagrams**: it is enough to check the condition for a family of cells such
that every cell lies in one of them. -/
theorem isDiagram_of_forall_exists [FiniteDimensional ℝ E] (hfin : Γ.cells.Finite)
    (hne : Γ.cells.Nonempty) (hconv : Convex ℝ (⋃₀ Γ.cells)) (hd : affineDim (⋃₀ Γ.cells) = d)
    (h : ∀ C ∈ Γ.cells, ∃ D ∈ Γ.cells, C ⊆ D ∧
      IsFace (⋃₀ Γ.cells) (D ∩ (⋃₀ Γ.cells \ intrinsicInterior ℝ (⋃₀ Γ.cells)))) :
    Γ.IsDiagram d := by
  have hQ := isPolytope_sUnion hfin hconv
  refine ⟨hfin, hne, hQ, hd, fun C hC => ?_⟩
  obtain ⟨D, hD, hCD, hDf⟩ := h C hC
  have h1 : C ∩ (⋃₀ Γ.cells \ intrinsicInterior ℝ (⋃₀ Γ.cells)) =
      C ∩ (D ∩ (⋃₀ Γ.cells \ intrinsicInterior ℝ (⋃₀ Γ.cells))) := by
    rw [← inter_assoc, inter_eq_left.2 hCD]
  rw [h1]
  exact hDf.trans hQ ((isFace_of_subset hC hD hCD).inter_of_subset inter_subset_left)

/-! ### Schlegel functions -/

/-- **A Schlegel function** of a complex `Γ` with the underlying set `Q`: it is zero on the relative
boundary of `Q`, negative on the relative interior, and every cell is the set of the points at which
the function agrees with an affine function below it. -/
structure IsSchlegelFunction (Γ : GeometricPolyhedralComplex E) (f : E → ℝ) : Prop where
  nonpos : ∀ x ∈ ⋃₀ Γ.cells, f x ≤ 0
  eq_zero_iff : ∀ x ∈ ⋃₀ Γ.cells, f x = 0 ↔ x ∉ intrinsicInterior ℝ (⋃₀ Γ.cells)
  exists_affineMap : ∀ C ∈ Γ.cells, ∃ ℓ : E →ᵃ[ℝ] ℝ, ∀ x ∈ ⋃₀ Γ.cells,
    ℓ x ≤ f x ∧ (ℓ x = f x ↔ x ∈ C)

namespace IsSchlegelFunction

variable [FiniteDimensional ℝ E]

/-- **A finite complex with a Schlegel function and a convex underlying set is a diagram.** -/
theorem isDiagram (h : Γ.IsSchlegelFunction f) (hfin : Γ.cells.Finite) (hne : Γ.cells.Nonempty)
    (hconv : Convex ℝ (⋃₀ Γ.cells)) : Γ.IsDiagram (affineDim (⋃₀ Γ.cells)) := by
  refine ⟨hfin, hne, isPolytope_sUnion hfin hconv, rfl, fun C hC => ?_⟩
  obtain ⟨ℓ, hℓ⟩ := h.exists_affineMap C hC
  convert isFace_setOf_affineMap_eq_zero ℓ fun x hx => (hℓ x hx).1.trans (h.nonpos x hx) using 1
  ext x
  constructor
  · rintro ⟨hxC, hx, hxi⟩
    exact ⟨hx, ((hℓ x hx).2.2 hxC).trans ((h.eq_zero_iff x hx).2 hxi)⟩
  · rintro ⟨hx, h0⟩
    have h1 : f x = 0 := (h.nonpos x hx).antisymm (h0 ▸ (hℓ x hx).1)
    exact ⟨(hℓ x hx).2.1 (h0.trans h1.symm), hx, (h.eq_zero_iff x hx).1 h1⟩

/-- **A finite complex with a Schlegel function and a convex underlying set is regular.** -/
theorem isRegular (h : Γ.IsSchlegelFunction f) (hfin : Γ.cells.Finite)
    (hconv : Convex ℝ (⋃₀ Γ.cells)) : Γ.IsRegular :=
  (isRegular_iff_exists_function hfin hconv).2 ⟨f, h.exists_affineMap⟩

end IsSchlegelFunction

end TopComb.GeometricPolyhedralComplex

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P F G C : Set E} {l : StrongDual ℝ E} {c : ℝ} {x y : E}

/-! ### Schlegel diagrams -/

/-- The nonempty faces of `P` different from `P` and `F` form a subcomplex of the boundary complex.
-/
def deletedFaceComplex (hP : IsPolytope P) (hF : IsFacet P F) : GeometricPolyhedralComplex E :=
  (properFaceComplex hP).restrict {G | IsFace P G ∧ G.Nonempty ∧ G ≠ P ∧ G ≠ F}
    (fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩) fun G hG K hK hne => by
      have h1 := (properFaceComplex hP).mem_of_isFace ⟨hG.1, hG.2.1, hG.2.2.1⟩ hK hne
      exact ⟨h1.1, hne, h1.2.2, fun h =>
        hG.2.2.2 (hF.eq_of_subset hP hG.1 hG.2.2.1 (h ▸ hK.subset)).symm⟩

theorem mem_cells_deletedFaceComplex (hP : IsPolytope P) (hF : IsFacet P F) :
    G ∈ (deletedFaceComplex hP hF).cells ↔ IsFace P G ∧ G.Nonempty ∧ G ≠ P ∧ G ≠ F := Iff.rfl

/-- **The central projection preserves the faces** of the faces different from `P` and `F`. -/
theorem preservesFaces_centralProjection (hP : IsPolytope P) (hl : ∀ x ∈ P, l x ≤ c)
    (hF : IsFacet P F) (hFl : F = {x ∈ P | l x = c}) (hy : IsBeyond P F y) :
    (deletedFaceComplex hP hF).PreservesFaces (centralProjection l c y) := by
  have hly := lt_apply_of_isBeyond hl hF hFl hy
  have hinj : InjOn (centralProjection l c y) (⋃₀ (deletedFaceComplex hP hF).cells) :=
    injOn_centralProjection hP hl hF hFl hy
  have hlt : ∀ G ∈ (deletedFaceComplex hP hF).cells, ∀ x ∈ G, l x < l y := fun G hG x hx =>
    (hl x (hG.1.subset hx)).trans_lt hly
  have hdom : ∀ G ∈ (deletedFaceComplex hP hF).cells,
      G ⊆ projectiveDomain (centralProjectionLinear l c y) := fun G hG x hx =>
    mem_projectiveDomain_centralProjectionLinear.2 (hlt G hG x hx)
  have heq : ∀ G ∈ (deletedFaceComplex hP hF).cells,
      EqOn (centralProjection l c y) (projectiveMap (centralProjectionLinear l c y)) G :=
    fun G hG x hx => centralProjection_eq_projectiveMap (hlt G hG x hx)
  refine ⟨hinj, fun G hG => ?_, fun G hG K hK => ?_, fun G hG K hK => ?_⟩
  · rw [(heq G hG).image_eq]
    exact (hP.of_isFace hG.1).image_projectiveMap (hdom G hG)
  · rw [(heq G hG).image_eq, ((heq G hG).mono hK.subset).image_eq]
    exact isFace_image_projectiveMap (hG.1.convex hP.convex) (hdom G hG)
      ((hinj.mono (subset_sUnion_of_mem hG)).congr (heq G hG)) hK
  · rw [(heq G hG).image_eq] at hK
    rw [(heq G hG).inter_preimage_eq]
    exact isFace_inter_preimage_projectiveMap (hdom G hG) hK

/-- On the half-space of `P` the central projection does not depend on the choice of the inequality
for the facet. -/
theorem centralProjection_congr (hl : ∀ x ∈ P, l x ≤ c) (hF : IsFacet P F)
    (hFl : F = {x ∈ P | l x = c}) (hy : IsBeyond P F y) {l' : StrongDual ℝ E} {c' : ℝ}
    (hl' : ∀ x ∈ P, l' x ≤ c') (hFl' : F = {x ∈ P | l' x = c'}) (hx : x ∈ P) :
    centralProjection l c y x = centralProjection l' c' y x := by
  obtain ⟨t, ht, h⟩ := eq_smul_of_isFacet hF (h := functionalSub l c) (h' := functionalSub l' c')
    (fun z hz => by simpa using hl z hz) (fun z hz => by simpa using hl' z hz)
    (by simpa [sub_eq_zero] using hFl) (by simpa [sub_eq_zero] using hFl')
  have h1 := h y hy.1
  have h2 := h x (subset_affineSpan ℝ P hx)
  simp only [functionalSub_apply] at h1 h2
  have h3 : projectionRatio l' c' y x = projectionRatio l c y x := by
    rw [projectionRatio, projectionRatio, show c' - l' y = t * (c - l y) by linarith,
      show l' x - l' y = t * (l x - l y) by linarith, mul_div_mul_left _ _ ht.ne']
  rw [centralProjection, centralProjection, h3]

/-- **The Schlegel diagram** of the polytope `P` based at the facet `F`, for a point `y` beyond `F`
(G. M. Ziegler, *Lectures on Polytopes*, Definition 5.5): the images of the nonempty faces different
from `P` and `F` under the central projection from `y` to the hyperplane of `F`. The projection is
taken for a chosen inequality of the facet; by `mem_cells_schlegelDiagram_iff` every other valid
inequality gives the same cells. -/
noncomputable def schlegelDiagram (hP : IsPolytope P) (hF : IsFacet P F) (hy : IsBeyond P F y) :
    GeometricPolyhedralComplex E :=
  (deletedFaceComplex hP hF).map
    (centralProjection (exists_functional_of_isFacet hF).choose
      (exists_functional_of_isFacet hF).choose_spec.choose y)
    (preservesFaces_centralProjection hP (exists_functional_of_isFacet hF).choose_spec.choose_spec.1
      hF (exists_functional_of_isFacet hF).choose_spec.choose_spec.2 hy)

section

variable (hP : IsPolytope P) (hF : IsFacet P F) (hy : IsBeyond P F y)

/-- **The cells of the Schlegel diagram** for an arbitrary inequality `l x ≤ c` of the facet. -/
theorem mem_cells_schlegelDiagram_iff (hl : ∀ x ∈ P, l x ≤ c) (hFl : F = {x ∈ P | l x = c}) :
    C ∈ (schlegelDiagram hP hF hy).cells ↔
      ∃ G, (IsFace P G ∧ G.Nonempty ∧ G ≠ P ∧ G ≠ F) ∧ centralProjection l c y '' G = C := by
  refine exists_congr fun G => and_congr_right fun hG => ?_
  have h := (exists_functional_of_isFacet hF).choose_spec.choose_spec
  exact Eq.congr_left (image_congr fun x hx =>
    centralProjection_congr h.1 hF h.2 hy hl hFl (hG.1.subset hx))

/-- The Schlegel diagram as an image, for an arbitrary inequality of the facet. -/
theorem schlegelDiagram_eq_map (hl : ∀ x ∈ P, l x ≤ c) (hFl : F = {x ∈ P | l x = c}) :
    schlegelDiagram hP hF hy = (deletedFaceComplex hP hF).map (centralProjection l c y)
      (preservesFaces_centralProjection hP hl hF hFl hy) :=
  GeometricPolyhedralComplex.ext_cells fun _ => mem_cells_schlegelDiagram_iff hP hF hy hl hFl

/-- **The Schlegel diagram subdivides the facet** at which it is based (G. M. Ziegler, *Lectures on
Polytopes*, Proposition 5.6). -/
theorem sUnion_cells_schlegelDiagram : ⋃₀ (schlegelDiagram hP hF hy).cells = F := by
  obtain ⟨l, c, hl, hFl⟩ := exists_functional_of_isFacet hF
  rw [schlegelDiagram_eq_map hP hF hy hl hFl, GeometricPolyhedralComplex.sUnion_cells_map]
  exact image_centralProjection hP hl hF hFl hy

theorem finite_cells_schlegelDiagram : (schlegelDiagram hP hF hy).cells.Finite :=
  GeometricPolyhedralComplex.finite_cells_map _
    (hP.finite_faces.subset fun _ h => h.1)

theorem cells_schlegelDiagram_nonempty : (schlegelDiagram hP hF hy).cells.Nonempty := by
  obtain ⟨x, hx⟩ := hF.2.1
  rw [← sUnion_cells_schlegelDiagram hP hF hy] at hx
  exact ⟨_, hx.choose_spec.1⟩

/-- **The cells of the Schlegel diagram are isomorphic to the nonempty faces of `P` different from
`P` and `F`** (G. M. Ziegler, *Lectures on Polytopes*, Proposition 5.6). -/
noncomputable def schlegelOrderIso :
    (deletedFaceComplex hP hF).cells ≃o (schlegelDiagram hP hF hy).cells :=
  GeometricPolyhedralComplex.mapOrderIso _

theorem coe_schlegelOrderIso (hl : ∀ x ∈ P, l x ≤ c) (hFl : F = {x ∈ P | l x = c})
    (G : (deletedFaceComplex hP hF).cells) :
    (schlegelOrderIso hP hF hy G).1 = centralProjection l c y '' G.1 := by
  have h := (exists_functional_of_isFacet hF).choose_spec.choose_spec
  exact image_congr fun x hx =>
    centralProjection_congr h.1 hF h.2 hy hl hFl (G.2.1.subset hx)

/-- The Schlegel diagram is combinatorially equivalent to the complex of the faces different from
`P` and `F`. -/
theorem combinatoriallyEquivalent_schlegelDiagram :
    (deletedFaceComplex hP hF).CombinatoriallyEquivalent (schlegelDiagram hP hF hy) :=
  GeometricPolyhedralComplex.combinatoriallyEquivalent_iff.2 ⟨schlegelOrderIso hP hF hy⟩

/-- A face of `P` in the facet `F` is mapped to itself, and it lies in the relative boundary of
`F`. -/
theorem coe_schlegelOrderIso_of_subset (G : (deletedFaceComplex hP hF).cells) (hG : G.1 ⊆ F) :
    (schlegelOrderIso hP hF hy G).1 = G.1 := by
  obtain ⟨l, c, hl, hFl⟩ := exists_functional_of_isFacet hF
  rw [coe_schlegelOrderIso hP hF hy hl hFl]
  exact (image_congr fun x hx => centralProjection_of_eq (lt_apply_of_isBeyond hl hF hFl hy)
    (hFl.subset (hG hx)).2).trans (image_id' _)

/-- **A Schlegel diagram has a Schlegel function**: the ratio of the projection minus one, taken at
the preimage in the faces different from `P` and `F`. A cell lies in the relative boundary of `F` if
and only if it is the image of a face contained in `F`. -/
theorem exists_isSchlegelFunction :
    (∃ f, (schlegelDiagram hP hF hy).IsSchlegelFunction f) ∧
      ∀ G : (deletedFaceComplex hP hF).cells,
        (schlegelOrderIso hP hF hy G).1 ⊆ F \ intrinsicInterior ℝ F ↔ G.1 ⊆ F := by
  obtain ⟨l, c, hl, hFl⟩ := exists_functional_of_isFacet hF
  have hly := lt_apply_of_isBeyond hl hF hFl hy
  set U : Set E := ⋃₀ {G | IsFace P G ∧ G.Nonempty ∧ G ≠ P ∧ G ≠ F} with hU
  have hUP : U ⊆ P := sUnion_subset fun G hG => hG.1.subset
  have hinj : InjOn (centralProjection l c y) U := injOn_centralProjection hP hl hF hFl hy
  have himage : centralProjection l c y '' U = F := image_centralProjection hP hl hF hFl hy
  let f : E → ℝ := fun x =>
    projectionRatio l c y (Function.invFunOn (centralProjection l c y) U x) - 1
  have hf : ∀ x ∈ U, f (centralProjection l c y x) = projectionRatio l c y x - 1 := fun x hx => by
    simp only [f, hinj.leftInvOn_invFunOn hx]
  have hFP : IsPolytope F := hP.of_isFace hF.1
  -- the zeros of the function
  have hzero : ∀ x ∈ U, projectionRatio l c y x - 1 = 0 ↔
      centralProjection l c y x ∉ intrinsicInterior ℝ F := by
    intro x hx
    rw [sub_eq_zero, projectionRatio_eq_one_iff hly (hl x (hUP hx))]
    constructor
    · intro h h'
      rw [centralProjection_of_eq hly h] at h'
      obtain ⟨G, ⟨hG, hne, hGP, hGF⟩, hxG⟩ := hx
      have hxF := intrinsicInterior_subset h'
      have h1 := (mem_intrinsicInterior_iff hFP hxF).1 h' _
        (isFace_of_subset (hF.1.inter hG) hF.1 inter_subset_left) ⟨hxF, hxG⟩
      exact hGF (hF.eq_of_subset hP hG hGP (inter_eq_left.1 h1)).symm
    · intro h
      have hxF : centralProjection l c y x ∈ F := himage.subset (mem_image_of_mem _ hx)
      rw [mem_intrinsicInterior_iff hFP hxF] at h
      push Not at h
      obtain ⟨K, hK, hxK, hKF⟩ := h
      have h1 : centralProjection l c y x ∈ U := ⟨K, ⟨hF.1.trans hP hK, ⟨_, hxK⟩, fun h' =>
        hF.2.2.1 (hF.1.subset.antisymm (h' ▸ hK.subset)), hKF⟩, hxK⟩
      have h2 : l (centralProjection l c y x) = c := (hFl.subset hxF).2
      have h3 := hinj h1 hx (centralProjection_of_eq hly h2)
      rwa [h3] at h2
  refine ⟨⟨f, ?_, ?_, ?_⟩, fun G => ?_⟩
  · rw [sUnion_cells_schlegelDiagram, ← himage]
    rintro _ ⟨x, hx, rfl⟩
    rw [hf x hx]
    linarith [projectionRatio_le_one hly (hl x (hUP hx))]
  · rw [sUnion_cells_schlegelDiagram]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := himage.symm.subset hz
    rw [hf x hx, hzero x hx]
  · intro C hC
    obtain ⟨G, hG, rfl⟩ := (mem_cells_schlegelDiagram_iff hP hF hy hl hFl).1 hC
    obtain ⟨ℓ, hℓ⟩ := exists_affineMap_ratio hP hl hF hFl hy hG.1 hG.2.1 hG.2.2.1 hG.2.2.2
    refine ⟨ℓ, ?_⟩
    rw [sUnion_cells_schlegelDiagram, ← himage]
    rintro _ ⟨x, hx, rfl⟩
    rw [hf x hx]
    refine ⟨(hℓ x (hUP hx)).1, (hℓ x (hUP hx)).2.trans ⟨mem_image_of_mem _, ?_⟩⟩
    rintro ⟨x', hx', h⟩
    rwa [← hinj ⟨G, hG, hx'⟩ hx h]
  · constructor
    · intro h x hx
      have hxU : x ∈ U := ⟨G.1, G.2, hx⟩
      rw [coe_schlegelOrderIso hP hF hy hl hFl] at h
      have h1 := (hzero x hxU).2 (h (mem_image_of_mem _ hx)).2
      rw [sub_eq_zero, projectionRatio_eq_one_iff hly (hl x (hUP hxU))] at h1
      exact hFl.symm.subset ⟨hUP hxU, h1⟩
    · intro h
      rw [coe_schlegelOrderIso_of_subset hP hF hy G h]
      exact subset_diff_intrinsicInterior hFP (isFace_of_subset G.2.1 hF.1 h) G.2.2.2.2

/-- **The Schlegel diagram of a `(d + 1)`-polytope is a `d`-diagram** (G. M. Ziegler, *Lectures on
Polytopes*, Section 5.3). -/
theorem isDiagram_schlegelDiagram {d : ℕ} (hd : affineDim P = d + 1) :
    (schlegelDiagram hP hF hy).IsDiagram d := by
  obtain ⟨⟨f, hf⟩, -⟩ := exists_isSchlegelFunction hP hF hy
  have hU := sUnion_cells_schlegelDiagram hP hF hy
  have h := hf.isDiagram (finite_cells_schlegelDiagram hP hF hy)
    (cells_schlegelDiagram_nonempty hP hF hy) (hU.symm ▸ hF.1.convex hP.convex)
  have h1 : affineDim (⋃₀ (schlegelDiagram hP hF hy).cells) = d := by
    have := hF.2.2.2
    rw [hU]
    omega
  rwa [h1] at h

/-- **A Schlegel diagram is a regular subdivision of the facet** (G. M. Ziegler, *Lectures on
Polytopes*, Proposition 5.9). -/
theorem isRegular_schlegelDiagram : (schlegelDiagram hP hF hy).IsRegular := by
  obtain ⟨⟨f, hf⟩, -⟩ := exists_isSchlegelFunction hP hF hy
  exact hf.isRegular (finite_cells_schlegelDiagram hP hF hy)
    ((sUnion_cells_schlegelDiagram hP hF hy).symm ▸ hF.1.convex hP.convex)

end

end TopComb.Polytopes
