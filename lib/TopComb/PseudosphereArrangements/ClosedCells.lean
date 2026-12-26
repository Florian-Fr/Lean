module

public import TopComb.PseudosphereArrangements.Cells
public import TopComb.PseudosphereArrangements.SphereBalls

/-!
# Closed cells of arrangements of pseudospheres

Let the signs `σ x e` describe an arrangement of pseudospheres in `Z`, let `Z_A` be a flat, let `F`
be a finite set of elements and let `Y` be a sign vector without zeros on `F`.

* `closedCell Z σ A F Y`: the points of `Z_A` that lie on the closed sides `Y f` for `f ∈ F`.
* `cellBoundary Z σ A F Y`: the points of the closed cell with a zero on `F`.
* `coCell Z σ A F Y`: the points of `Z_A` that lie on one of the closed sides `-Y f`.

If there is a point with the signs `Y`, then the boundary is the frontier of the closed cell in
`Z_A` (`IsArrangement.closedCell_inter_closure`).

The structure `HasBallCells` says that in all flats the closed cells and their complements are balls
with this boundary, and that a pseudosphere that meets the interior of a cell cuts its boundary into
two balls.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb.PseudosphereArrangements

variable {X E : Type*} [TopologicalSpace X] {Z : Set X} {σ : X → E → SignType}
  {A : Set E} {F : Finset E} {Y : E → SignType} {x y : X} {e : E} {s : SignType}

/-- The points of the flat of `A` on the closed sides `Y f`, `f ∈ F`. -/
def closedCell (Z : Set X) (σ : X → E → SignType) (A : Set E) (F : Finset E) (Y : E → SignType) :
    Set X :=
  {x ∈ flat Z σ A | ∀ f ∈ F, σ x f = 0 ∨ σ x f = Y f}

/-- The points of the closed cell with a zero on `F`. -/
def cellBoundary (Z : Set X) (σ : X → E → SignType) (A : Set E) (F : Finset E)
    (Y : E → SignType) : Set X :=
  {x ∈ closedCell Z σ A F Y | ∃ f ∈ F, σ x f = 0}

/-- The points of the flat of `A` on one of the closed sides `-Y f`, `f ∈ F`. -/
def coCell (Z : Set X) (σ : X → E → SignType) (A : Set E) (F : Finset E) (Y : E → SignType) :
    Set X :=
  {x ∈ flat Z σ A | ∃ f ∈ F, σ x f = 0 ∨ σ x f = -Y f}

/-- All closed cells of the arrangement and their complements are balls, and a pseudosphere that
meets the interior of a cell cuts the boundary of the cell into two balls. -/
structure HasBallCells (Z : Set X) (σ : X → E → SignType) : Prop where
  /-- The closed cells are balls. -/
  closedCell : ∀ {A : Set E} {F : Finset E} {Y : E → SignType} {j : ℕ}, IsTopSphere j (flat Z σ A) →
    F.Nonempty → (∀ f ∈ F, Y f ≠ 0) → (cell Z σ A F Y).Nonempty →
    IsBallPair j (closedCell Z σ A F Y) (cellBoundary Z σ A F Y)
  /-- The complements of the cells are balls. -/
  coCell : ∀ {A : Set E} {F : Finset E} {Y : E → SignType} {j : ℕ}, IsTopSphere j (flat Z σ A) →
    F.Nonempty → (∀ f ∈ F, Y f ≠ 0) → (cell Z σ A F Y).Nonempty →
    IsBallPair j (coCell Z σ A F Y) (cellBoundary Z σ A F Y)
  /-- The parts of the boundary of a cell on the two sides of a pseudosphere are balls. -/
  side : ∀ {A : Set E} {F : Finset E} {Y : E → SignType} {j : ℕ} {e : E},
    IsTopSphere (j + 1) (flat Z σ A) → F.Nonempty → (∀ f ∈ F, Y f ≠ 0) → Y e ≠ 0 →
    (∃ x ∈ cell Z σ A F Y, σ x e = 0) → (∃ x ∈ flat Z σ A, σ x e ≠ 0) →
    IsBallPair j {x ∈ cellBoundary Z σ A F Y | σ x e = 0 ∨ σ x e = Y e}
      {x ∈ cellBoundary Z σ A F Y | σ x e = 0}

omit [TopologicalSpace X] in
theorem closedCell_subset : closedCell Z σ A F Y ⊆ flat Z σ A := fun _ hx => hx.1

omit [TopologicalSpace X] in
theorem cell_subset_closedCell : cell Z σ A F Y ⊆ closedCell Z σ A F Y := fun _ hx =>
  ⟨hx.1, fun f hf => Or.inr (hx.2 f hf)⟩

private theorem sign_aux : ∀ a b : SignType, b ≠ 0 → (¬(a = 0 ∨ a = b) ↔ a = -b) := by decide

private theorem neg_ne_zero' : ∀ b : SignType, b ≠ 0 → -b ≠ 0 := by decide

omit [TopologicalSpace X] in
/-- The complement of the closed cell together with the boundary. -/
theorem coCell_eq (hY : ∀ f ∈ F, Y f ≠ 0) : coCell Z σ A F Y =
    (flat Z σ A \ closedCell Z σ A F Y) ∪ cellBoundary Z σ A F Y := by
  ext x
  constructor
  · rintro ⟨hx, f, hf, hxf⟩
    by_cases hxc : x ∈ closedCell Z σ A F Y
    · refine Or.inr ⟨hxc, f, hf, ?_⟩
      by_contra h0
      exact (sign_aux _ _ (hY f hf)).2 (hxf.resolve_left h0) (hxc.2 f hf)
    · exact Or.inl ⟨hx, hxc⟩
  · rintro (⟨hx, hxc⟩ | ⟨hxc, f, hf, hxf⟩)
    · have h1 : ∃ f ∈ F, ¬(σ x f = 0 ∨ σ x f = Y f) := by
        by_contra! h
        exact hxc ⟨hx, fun f hf => by
          have := h f hf
          tauto⟩
      obtain ⟨f, hf, hxf⟩ := h1
      exact ⟨hx, f, hf, Or.inr ((sign_aux _ _ (hY f hf)).1 hxf)⟩
    · exact ⟨hxc.1, f, hf, Or.inl hxf⟩

namespace IsArrangement

variable (h : IsArrangement Z σ)

include h

theorem isClosed_flat [T2Space X] (A : Set E) : IsClosed (flat Z σ A) := by
  rcases (flat Z σ A).eq_empty_or_nonempty with h0 | h0
  · rw [h0]
    exact isClosed_empty
  · obtain ⟨j, hj⟩ := h.sphere A h0
    exact hj.isCompact.isClosed

theorem isCompact_flat (A : Set E) : IsCompact (flat Z σ A) := by
  rcases (flat Z σ A).eq_empty_or_nonempty with h0 | h0
  · rw [h0]
    exact isCompact_empty
  · obtain ⟨j, hj⟩ := h.sphere A h0
    exact hj.isCompact

/-- The points on closed sides form a closed set. -/
theorem isClosed_closedCell [T2Space X] (A : Set E) (F : Finset E) (Y : E → SignType) :
    IsClosed (closedCell Z σ A F Y) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  have hxA : x ∈ flat Z σ A :=
    closure_minimal closedCell_subset (h.isClosed_flat A) hx
  refine ⟨hxA, fun f hf => or_iff_not_imp_left.2 fun h0 => ?_⟩
  have h1 : ∃ᶠ z in 𝓝[flat Z σ A] x, z ∈ PseudosphereArrangements.closedCell Z σ A F Y := by
    rw [frequently_nhdsWithin_iff]
    exact (mem_closure_iff_frequently.1 hx).mono fun z hz => ⟨hz, hz.1⟩
  obtain ⟨z, hz, hz'⟩ := (h1.and_eventually (h.eventually_eq hxA h0)).exists
  exact hz'.symm.trans ((hz.2 f hf).resolve_left (hz' ▸ h0))

/-- **The boundary of a closed cell is its frontier.** -/
theorem closedCell_inter_closure (hY : ∀ f ∈ F, Y f ≠ 0) (hne : (cell Z σ A F Y).Nonempty) :
    closedCell Z σ A F Y ∩ closure (flat Z σ A \ closedCell Z σ A F Y) =
      cellBoundary Z σ A F Y := by
  obtain ⟨y, hy⟩ := hne
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    refine ⟨hx, ?_⟩
    by_contra! h0
    have h1 : x ∈ cell Z σ A F Y := ⟨hx.1, fun f hf => (hx.2 f hf).resolve_left (h0 f hf)⟩
    have h2 : ∃ᶠ z in 𝓝[flat Z σ A] x, z ∈ flat Z σ A \ closedCell Z σ A F Y := by
      rw [frequently_nhdsWithin_iff]
      exact (mem_closure_iff_frequently.1 hx').mono fun z hz => ⟨hz, hz.1⟩
    obtain ⟨z, hz, hz'⟩ := (h2.and_eventually (h.cell_mem_nhdsWithin hY h1)).exists
    exact hz.2 (cell_subset_closedCell hz')
  · rintro ⟨hx, f, hf, hxf⟩
    refine ⟨hx, mem_closure_iff_frequently.2 ?_⟩
    have h1 := h.frequently_eq hx.1 hxf hy.1 (hy.2 f hf ▸ hY f hf) (neg_ne_zero' _ (hY f hf))
    refine ((h1.and_eventually self_mem_nhdsWithin).filter_mono nhdsWithin_le_nhds).mono ?_
    exact fun z hz => ⟨hz.2, fun hz' => (sign_aux _ _ (hY f hf)).2 hz.1 (hz'.2 f hf)⟩

/-- The closure of a cell. -/
theorem closure_cell [T2Space X] (hne : (cell Z σ A F Y).Nonempty) :
    closure (cell Z σ A F Y) = closedCell Z σ A F Y := by
  refine (closure_minimal cell_subset_closedCell (h.isClosed_closedCell A F Y)).antisymm
    fun x hx => ?_
  obtain ⟨y, hy⟩ := hne
  have h1 := h.mem_closure_cell hx.1 hy.1 F
  refine closure_mono (fun z hz => mem_cell.2
    ⟨(mem_cell.1 hz).1, fun f hf => ((mem_cell.1 hz).2 f hf).trans ?_⟩) h1
  by_cases h0 : σ x f = 0
  · rw [SignVector.comp_of_eq_zero h0, hy.2 f hf]
  · rw [SignVector.comp_of_ne_zero h0, (hx.2 f hf).resolve_left h0]

/-- Cells of dimension zero are points, and their complements also. -/
theorem isBallPair_zero [T2Space X] (hA : IsTopSphere 0 (flat Z σ A)) (hF : F.Nonempty)
    (hY : ∀ f ∈ F, Y f ≠ 0) (hne : (cell Z σ A F Y).Nonempty) :
    IsBallPair 0 (closedCell Z σ A F Y) (cellBoundary Z σ A F Y) ∧
      IsBallPair 0 (coCell Z σ A F Y) (cellBoundary Z σ A F Y) := by
  obtain ⟨x, hx⟩ := hne
  have h0 : ∀ z ∈ flat Z σ A, ∀ f ∈ F, σ z f ≠ 0 := by
    intro z hz f hf hzf
    obtain ⟨j, hj⟩ := (h.cut A f ⟨x, hx.1⟩).resolve_left
      fun h' => hY f hf ((hx.2 f hf).symm.trans (h' x hx.1))
    obtain rfl := hj.isTopSphere.dim_eq hA
    exact hj.zeros_eq_empty.subset ⟨hz, hzf⟩
  have h1 : cellBoundary Z σ A F Y = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨hz, f, hf, hzf⟩ := hz
    exact h0 z hz.1 f hf hzf
  obtain ⟨f, hf⟩ := hF
  obtain ⟨j, hj⟩ := (h.cut A f ⟨x, hx.1⟩).resolve_left
    fun h' => h0 x hx.1 f hf (h' x hx.1)
  obtain rfl := hj.isTopSphere.dim_eq hA
  -- the closed cell is a side of `f`, as this side is a point
  have h2 := hj.isBallPair (hY f hf)
  have h3 : closedCell Z σ A F Y = {z ∈ flat Z σ A | σ z f = 0 ∨ σ z f = Y f} := by
    refine Subset.antisymm (fun z hz => ⟨hz.1, hz.2 f hf⟩) fun z hz => ?_
    obtain ⟨-, e, -⟩ := h2
    have h4 : e.symm ⟨z, hz⟩ = e.symm ⟨x, hx.1, Or.inr (hx.2 f hf)⟩ :=
      Subtype.ext (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
    have h5 : z = x := congrArg Subtype.val (e.symm.injective h4)
    exact h5 ▸ cell_subset_closedCell hx
  have h4 : IsBallPair 0 (closedCell Z σ A F Y) ∅ := by
    rw [h3]
    rwa [hj.zeros_eq_empty] at h2
  rw [coCell_eq hY, h1, union_empty]
  exact ⟨h4, h4.sdiff_of_isTopSphere_zero hA closedCell_subset⟩

end IsArrangement

end TopComb.PseudosphereArrangements
