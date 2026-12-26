module

public import TopComb.CellPosets.CWPosets
public import TopComb.CellPosets.EuclideanRealization

/-!
# Section 12: regular cell complexes and their face posets

A. Björner, *Topological methods*, items 12.4 and 12.5, pp. 1860–1862.

A cell complex is a CW complex `X`; `RelCWComplex.closedCell n i` is the closure of the cell `i` of
dimension `n`, `RelCWComplex.openCell n i` is the open cell, and `RelCWComplex.cellFrontier n i` is
the boundary. The class `CW.IsRegularCW` says that the characteristic maps are injective on the
closed balls. The face poset `CW.FacePoset X` is the set of the closed cells, ordered by inclusion;
a closed cell `F` has the dimension `F.dim`, and `F.1` is the set of its points. The complexes may
be infinite unless a finiteness assumption is stated.
-/

public section

open Set Metric Topology AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb
open TopComb.CW TopComb.CellPosets

universe u

namespace TopologicalMethods

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [IsRegularCW (univ : Set X)]

/-- **12.4 (i)** (p. 1861): in a regular cell complex the boundary of a closed cell `F` is the union
of the open cells that belong to closed cells properly contained in `F`. -/
theorem item_12_4_i (F : FacePoset X) : RelCWComplex.cellFrontier F.dim F.cell =
    ⋃ G : FacePoset X, ⋃ _ : G < F, RelCWComplex.openCell G.dim G.cell := by
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · intro hx
    refine ⟨FacePoset.carrier x, lt_of_le_of_ne (FacePoset.mem_iff_carrier_le.1 ?_) ?_,
      FacePoset.mem_openCell_carrier x⟩
    · rw [← FacePoset.closedCell_cell F]
      exact RelCWComplex.cellFrontier_subset_closedCell _ _ hx
    · intro h
      have h1 : x ∈ RelCWComplex.openCell F.dim F.cell := h ▸ FacePoset.mem_openCell_carrier x
      have h2 := cellInv_mem_sphere _ hx
      rw [mem_sphere_zero_iff_norm] at h2
      exact (mem_ball_zero_iff.1 (cellInv_mem_ball _ h1)).ne h2
  · rintro ⟨G, hG, hx⟩
    refine FacePoset.subset_cellFrontier_of_lt hG ?_
    rw [← FacePoset.closedCell_cell G]
    exact RelCWComplex.openCell_subset_closedCell _ _ hx

/-- **12.4 (i), closed cells** (p. 1861): in a regular cell complex the boundary of a closed cell
`F` is the union of the closed cells that are properly contained in `F`. -/
theorem item_12_4_i_closed (F : FacePoset X) : RelCWComplex.cellFrontier F.dim F.cell =
    ⋃ G : FacePoset X, ⋃ _ : G < F, G.1 := by
  refine Subset.antisymm ?_ (iUnion₂_subset fun G hG => FacePoset.subset_cellFrontier_of_lt hG)
  rw [item_12_4_i F]
  refine iUnion₂_mono fun G _ => ?_
  conv_rhs => rw [← FacePoset.closedCell_cell G]
  exact RelCWComplex.openCell_subset_closedCell _ _

/-- **12.4 (i), balls and spheres** (p. 1861): in a regular cell complex a closed cell of dimension
`d` is homeomorphic to the `d`-ball, by a homeomorphism that maps the boundary of the cell onto the
`(d - 1)`-sphere. The ball and the sphere are those of the maximum norm of `ℝ^d`. -/
theorem item_12_4_i_homeomorph {d : ℕ} (i : RelCWComplex.cell (univ : Set X) d) :
    ∃ e : RelCWComplex.closedCell d i ≃ₜ closedBall (0 : Fin d → ℝ) 1,
      ∀ x, (e x : Fin d → ℝ) ∈ sphere (0 : Fin d → ℝ) 1 ↔
        (x : X) ∈ RelCWComplex.cellFrontier d i := by
  refine ⟨{ toFun := fun x => ⟨cellInv d i x.1, cellInv_mem i x.2⟩
            invFun := fun v => ⟨RelCWComplex.map d i v.1, v.1, v.2, rfl⟩
            left_inv := fun x => Subtype.ext (map_cellInv i x.2)
            right_inv := fun v => Subtype.ext (cellInv_map i v.2)
            continuous_toFun := (continuousOn_cellInv i).domRestrict.subtype_mk _
            continuous_invFun := (RelCWComplex.continuousOn d i).domRestrict.subtype_mk _ },
    fun x => ⟨fun hx => ⟨_, hx, map_cellInv i x.2⟩, fun hx => cellInv_mem_sphere i hx⟩⟩

/-- **12.4 (ii)** (p. 1861): a regular cell complex is homeomorphic to the order complex of its face
poset. The homeomorphism identifies every closed cell `F` with the subcomplex of the chains of cells
that are contained in `F`. -/
theorem item_12_4_ii : ∃ e : (orderComplex (FacePoset X)).Realization ≃ₜ X,
    ∀ x (F : FacePoset X), e x ∈ F.1 ↔ ∀ G ∈ x.1.support, G ≤ F :=
  ⟨FacePoset.realizationHomeomorph X, fun x F => by
    simpa only [Finsupp.mem_support_iff] using FacePoset.realizationHomeomorph_mem_iff x F⟩

/-- **12.4, regular cell complexes in `ℝ^{2d+1}`** (p. 1861): let `X` be a finite regular cell
complex of dimension at most `d`. There are a geometric simplicial complex `Γ` in `ℝ^{2d+1}` and a
homeomorphism `e` from its space to `X`. The simplices of `Γ` are spanned by the points `f F` for
the cells `F` in a chain of cells. Every closed cell `F` is a triangulated ball: it is the union of
the simplices on the chains of cells contained in `F`, a cone with the apex `f F` over the union of
the simplices on the chains of cells properly contained in `F`, which is the boundary of the
cell. -/
theorem item_12_4_euclidean [DecidableEq (FacePoset X)]
    (hfin : RelCWComplex.Finite (univ : Set X)) {d : ℕ}
    (hd : ∀ (n : ℕ) (_ : RelCWComplex.cell (univ : Set X) n), n ≤ d) :
    ∃ (Γ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (2 * d + 1))))
      (f : FacePoset X → EuclideanSpace ℝ (Fin (2 * d + 1))) (e : Γ.space ≃ₜ X),
      Function.Injective f ∧ Γ.faces = {s | ∃ σ ∈ orderComplex (FacePoset X), σ.image f = s} ∧
      (∀ (x : Γ.space) (F : FacePoset X), e x ∈ F.1 ↔ ∃ σ ∈ orderComplex (FacePoset X),
        (∀ c ∈ σ, c ≤ F) ∧ (x : EuclideanSpace ℝ (Fin (2 * d + 1))) ∈ convexHull ℝ (σ.image f)) ∧
      ∀ (x : Γ.space) (F : FacePoset X), e x ∈ RelCWComplex.cellFrontier F.dim F.cell ↔
        ∃ σ ∈ orderComplex (FacePoset X), (∀ c ∈ σ, c < F) ∧
          (x : EuclideanSpace ℝ (Fin (2 * d + 1))) ∈ convexHull ℝ (σ.image f) :=
  exists_simplicialComplex_euclidean hfin hd

/-- **12.5** (p. 1862): a finite poset `P` is isomorphic to the face poset of a regular cell complex
if and only if for every `x` the order complex of `P_{< x}` is homeomorphic to a sphere. The sphere
is the unit sphere of `ℝ^n`; it is empty for `n = 0`, that is, for the minimal elements `x`. -/
theorem item_12_5 {P : Type u} [PartialOrder P] [Finite P] :
    (∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      IsRegularCW (univ : Set X) ∧ RelCWComplex.Finite (univ : Set X) ∧
        Nonempty (P ≃o FacePoset X)) ↔
      ∀ x : P, ∃ n : ℕ, Nonempty ((orderComplex (Iio x)).Realization ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  constructor
  · rintro ⟨X, _, _, _, _, -, ⟨φ⟩⟩
    exact (hasSphericalLowerIntervals_facePoset X).of_orderIso φ.symm
  · intro h
    have := Fintype.ofFinite P
    obtain ⟨C, h1, h2, φ, -⟩ := exists_isRegularCW (Q := P) h
    exact ⟨_, inferInstance, inferInstance, C, h1, h2, ⟨φ⟩⟩

end TopologicalMethods
