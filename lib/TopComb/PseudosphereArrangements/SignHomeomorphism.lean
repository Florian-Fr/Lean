module

public import TopComb.PseudosphereArrangements.ClosedCells

/-!
# Homeomorphisms that preserve signs

Let `σ` and `σ'` be sign functions on subsets `Z` and `Z'` of two spaces, with values in the sign
vectors on the same set `E`. A function `f` that restricts to a homeomorphism of `Z` with `Z'` and
satisfies `σ' (f x) = σ x` is called sign preserving (`IsSignHomeomorph`). Such a function carries
arrangements to arrangements, and flats and cells to flats and cells.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb.PseudosphereArrangements

variable {X X' X'' E E' : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
  {Z : Set X} {Z' : Set X'} {Z'' : Set X''} {σ : X → E → SignType} {σ' : X' → E → SignType}
  {σ'' : X'' → E → SignType} {f : X → X'} {g : X' → X''}

/-- The function `f` is continuous on `Z`, maps `Z` bijectively to `Z'` and preserves signs. -/
structure IsSignHomeomorph (Z : Set X) (σ : X → E → SignType) (Z' : Set X')
    (σ' : X' → E → SignType) (f : X → X') : Prop where
  continuousOn : ContinuousOn f Z
  bijOn : BijOn f Z Z'
  sign_eq : ∀ x ∈ Z, σ' (f x) = σ x

namespace IsSignHomeomorph

theorem comp (hg : IsSignHomeomorph Z' σ' Z'' σ'' g) (hf : IsSignHomeomorph Z σ Z' σ' f) :
    IsSignHomeomorph Z σ Z'' σ'' (g ∘ f) where
  continuousOn := hg.continuousOn.comp hf.continuousOn hf.bijOn.mapsTo
  bijOn := hg.bijOn.comp hf.bijOn
  sign_eq x hx := (hg.sign_eq _ (hf.bijOn.mapsTo hx)).trans (hf.sign_eq x hx)

/-- The inverse, for a nonempty compact set `Z`. -/
theorem exists_symm [T2Space X'] (hf : IsSignHomeomorph Z σ Z' σ' f) (hZ : IsCompact Z)
    (hne : Z.Nonempty) : ∃ g, IsSignHomeomorph Z' σ' Z σ g := by
  obtain ⟨e, he⟩ := exists_homeomorph_of_bijOn hZ hf.continuousOn hf.bijOn
  obtain ⟨g, h1, h2, h3⟩ := exists_bijOn_of_homeomorph e.symm hne
  refine ⟨g, h1, h2, fun x hx => ?_⟩
  have h4 : f (g x) = x := by
    rw [h3 ⟨x, hx⟩, ← he, e.apply_symm_apply]
  rw [← hf.sign_eq _ (h2.mapsTo hx), h4]

theorem comp_sign (hf : IsSignHomeomorph Z σ Z' σ' f) (φ : E' → E) :
    IsSignHomeomorph Z (fun x e => σ x (φ e)) Z' (fun x e => σ' x (φ e)) f where
  continuousOn := hf.continuousOn
  bijOn := hf.bijOn
  sign_eq x hx := funext fun e => congrFun (hf.sign_eq x hx) (φ e)

variable (hf : IsSignHomeomorph Z σ Z' σ' f)

include hf

/-- The restriction to a subset that is given by the signs. -/
theorem bijOn_sep (P : (E → SignType) → Prop) :
    BijOn f {x ∈ Z | P (σ x)} {x ∈ Z' | P (σ' x)} := by
  refine ⟨fun x hx => ⟨hf.bijOn.mapsTo hx.1, by rw [hf.sign_eq x hx.1]; exact hx.2⟩,
    hf.bijOn.injOn.mono fun x hx => hx.1, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hf.bijOn.surjOn hy.1
  exact ⟨x, ⟨hx, by rw [← hf.sign_eq x hx]; exact hy.2⟩, rfl⟩

theorem isTopSphere [T2Space X'] {j : ℕ} {P : (E → SignType) → Prop}
    (h : IsTopSphere j {x ∈ Z | P (σ x)}) : IsTopSphere j {x ∈ Z' | P (σ' x)} := by
  obtain ⟨e, -⟩ := exists_homeomorph_of_bijOn h.isCompact
    (hf.continuousOn.mono fun x hx => hx.1) (hf.bijOn_sep P)
  exact h.map fun φ => φ.trans e

theorem isCut [T2Space X'] {j : ℕ} {P : (E → SignType) → Prop} {e : E}
    (h : IsCut j {x ∈ Z | P (σ x)} fun x => σ x e) :
    IsCut j {x ∈ Z' | P (σ' x)} fun x => σ' x e := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_bijOn h.isTopSphere.isCompact
    (hf.continuousOn.mono fun x hx => hx.1) (hf.bijOn_sep P)
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨ψ.trans φ, fun x => ?_⟩
  rw [← hψ, Homeomorph.trans_apply, hφ]
  exact congrFun (hf.sign_eq _ (ψ x).2.1) e

theorem isBallPair [T2Space X'] {j : ℕ} {P Q : (E → SignType) → Prop}
    (h : IsBallPair j {x ∈ Z | P (σ x)} {x ∈ Z | Q (σ x)}) :
    IsBallPair j {x ∈ Z' | P (σ' x)} {x ∈ Z' | Q (σ' x)} := by
  refine h.image (hf.continuousOn.mono fun x hx => hx.1) (hf.bijOn_sep P) (fun x hx => ?_)
    fun y hy => ?_
  · rw [mem_ofPred_eq, mem_ofPred_eq, hf.sign_eq x hx.1]
    exact and_congr_left fun _ => ⟨fun _ => hx.1, fun _ => hf.bijOn.mapsTo hx.1⟩
  · obtain ⟨x, hx, rfl⟩ := (hf.bijOn_sep Q).surjOn hy
    exact (hf.bijOn_sep P).mapsTo (h.subset hx)

theorem nonempty_sep {P : (E → SignType) → Prop} (h : {x ∈ Z' | P (σ' x)}.Nonempty) :
    {x ∈ Z | P (σ x)}.Nonempty := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨x, hx, -⟩ := (hf.bijOn_sep P).surjOn hy
  exact ⟨x, hx⟩

/-- Sign preserving homeomorphisms carry arrangements to arrangements. -/
theorem isArrangement [T2Space X'] (h : IsArrangement Z σ) : IsArrangement Z' σ' where
  sphere A hA := by
    obtain ⟨j, hj⟩ := h.sphere A (hf.nonempty_sep (P := fun Y => ∀ e ∈ A, Y e = 0) hA)
    exact ⟨j, hf.isTopSphere (P := fun Y => ∀ e ∈ A, Y e = 0) hj⟩
  cut A e hA := by
    refine (h.cut A e (hf.nonempty_sep (P := fun Y => ∀ e ∈ A, Y e = 0) hA)).imp
      (fun h1 y hy => ?_) fun ⟨j, hj⟩ => ⟨j, hf.isCut (P := fun Y => ∀ e ∈ A, Y e = 0) hj⟩
    obtain ⟨x, hx, rfl⟩ := (hf.bijOn_sep fun Y => ∀ e ∈ A, Y e = 0).surjOn hy
    rw [hf.sign_eq x hx.1]
    exact h1 x hx

end IsSignHomeomorph

/-! ### Sets of cells in terms of signs -/

section Sets

/-- The sign vectors of the points of a cell. -/
def CellSign (A : Set E) (F : Finset E) (Y W : E → SignType) : Prop :=
  (∀ e ∈ A, W e = 0) ∧ ∀ f ∈ F, W f = Y f

/-- The sign vectors of the points of a closed cell. -/
def ClosedSign (A : Set E) (F : Finset E) (Y W : E → SignType) : Prop :=
  (∀ e ∈ A, W e = 0) ∧ ∀ f ∈ F, W f = 0 ∨ W f = Y f

/-- The sign vectors of the points of the boundary of a closed cell. -/
def BoundarySign (A : Set E) (F : Finset E) (Y W : E → SignType) : Prop :=
  ClosedSign A F Y W ∧ ∃ f ∈ F, W f = 0

/-- The sign vectors of the points of the complement of a cell. -/
def CoSign (A : Set E) (F : Finset E) (Y W : E → SignType) : Prop :=
  (∀ e ∈ A, W e = 0) ∧ ∃ f ∈ F, W f = 0 ∨ W f = -Y f

omit [TopologicalSpace X]

variable (Z σ) (A : Set E) (F : Finset E) (Y : E → SignType) (e : E)

theorem cell_eq_sep : cell Z σ A F Y = {x ∈ Z | CellSign A F Y (σ x)} := by
  ext x
  exact and_assoc

theorem closedCell_eq_sep : closedCell Z σ A F Y = {x ∈ Z | ClosedSign A F Y (σ x)} := by
  ext x
  exact and_assoc

theorem cellBoundary_eq_sep : cellBoundary Z σ A F Y = {x ∈ Z | BoundarySign A F Y (σ x)} := by
  ext x
  exact ⟨fun h => ⟨h.1.1.1, ⟨h.1.1.2, h.1.2⟩, h.2⟩, fun h => ⟨⟨⟨h.1, h.2.1.1⟩, h.2.1.2⟩, h.2.2⟩⟩

theorem coCell_eq_sep : coCell Z σ A F Y = {x ∈ Z | CoSign A F Y (σ x)} := by
  ext x
  exact and_assoc

theorem sep_cellBoundary_eq_sep (p : SignType → Prop) : {x ∈ cellBoundary Z σ A F Y | p (σ x e)} =
    {x ∈ Z | (fun W => BoundarySign A F Y W ∧ p (W e)) (σ x)} := by
  rw [cellBoundary_eq_sep]
  ext x
  exact and_assoc

end Sets

/-- Sign preserving homeomorphisms carry closed cells that are balls to such cells. -/
theorem IsSignHomeomorph.hasBallCells [T2Space X] [T2Space X']
    (hf : IsSignHomeomorph Z σ Z' σ' f) (hZ : IsCompact Z) (h : HasBallCells Z σ) :
    HasBallCells Z' σ' := by
  have hflat : ∀ {A : Set E} {j}, IsTopSphere j (flat Z' σ' A) → IsTopSphere j (flat Z σ A) := by
    intro A j hA
    obtain ⟨x, hx, -⟩ := (hf.bijOn_sep fun Y => ∀ e ∈ A, Y e = 0).surjOn hA.nonempty.some_mem
    obtain ⟨g, hg⟩ := hf.exists_symm hZ ⟨x, hx.1⟩
    exact hg.isTopSphere (P := fun Y => ∀ e ∈ A, Y e = 0) hA
  have hcell : ∀ {A : Set E} {F : Finset E} {Y : E → SignType}, (cell Z' σ' A F Y).Nonempty →
      (cell Z σ A F Y).Nonempty := by
    intro A F Y
    rw [cell_eq_sep, cell_eq_sep]
    exact hf.nonempty_sep (P := CellSign A F Y)
  refine ⟨fun hA hF hY hne => ?_, fun hA hF hY hne => ?_, ?_⟩
  · have h1 := h.closedCell (hflat hA) hF hY (hcell hne)
    rw [closedCell_eq_sep, cellBoundary_eq_sep] at h1 ⊢
    exact hf.isBallPair (P := ClosedSign _ _ _) (Q := BoundarySign _ _ _) h1
  · have h1 := h.coCell (hflat hA) hF hY (hcell hne)
    rw [coCell_eq_sep, cellBoundary_eq_sep] at h1 ⊢
    exact hf.isBallPair (P := CoSign _ _ _) (Q := BoundarySign _ _ _) h1
  · rintro A F Y j e hA hF hY hYe ⟨y, hy, hye⟩ ⟨w, hw, hwe⟩
    rw [cell_eq_sep] at hy
    obtain ⟨x, hx, rfl⟩ := (hf.bijOn_sep (CellSign A F Y)).surjOn hy
    obtain ⟨v, hv, rfl⟩ := (hf.bijOn_sep fun Y => ∀ e ∈ A, Y e = 0).surjOn hw
    have h1 := h.side (hflat hA) hF hY hYe
      ⟨x, by rwa [cell_eq_sep], (congrFun (hf.sign_eq x hx.1) e).symm.trans hye⟩
      ⟨v, hv, fun h0 => hwe ((congrFun (hf.sign_eq v hv.1) e).trans h0)⟩
    have h2 := fun p => sep_cellBoundary_eq_sep Z σ A F Y e p
    have h3 := fun p => sep_cellBoundary_eq_sep Z' σ' A F Y e p
    rw [h2 (· = 0), h2 (fun a => a = 0 ∨ a = Y e)] at h1
    rw [h3 (· = 0), h3 (fun a => a = 0 ∨ a = Y e)]
    exact hf.isBallPair (P := fun W => BoundarySign A F Y W ∧ (W e = 0 ∨ W e = Y e))
      (Q := fun W => BoundarySign A F Y W ∧ W e = 0) h1

/-- The restriction of an arrangement to some of the elements also has closed cells that are balls.
-/
theorem HasBallCells.comp (h : HasBallCells Z σ) {φ : E' → E} (hφ : Function.Injective φ) :
    HasBallCells Z fun x e => σ x (φ e) := by
  classical
  have hflat : ∀ A, flat Z (fun x e => σ x (φ e)) A = flat Z σ (φ '' A) := fun A => by
    ext x
    simp [mem_flat]
  -- extend a sign vector
  obtain ⟨ext', hext⟩ : ∃ ext' : (E' → SignType) → E → SignType, ∀ Y e, ext' Y (φ e) = Y e :=
    ⟨fun Y => Function.extend φ Y 0, fun Y e => hφ.extend_apply Y 0 e⟩
  let ψ : E' ↪ E := ⟨φ, hφ⟩
  have hcell : ∀ A F Y, cell Z (fun x e => σ x (φ e)) A F Y =
      cell Z σ (φ '' A) (F.map ψ) (ext' Y) := fun A F Y => by
    ext x
    simp [mem_cell, hflat, ψ, hext]
  have hclosed : ∀ A F Y, PseudosphereArrangements.closedCell Z (fun x e => σ x (φ e)) A F Y =
      PseudosphereArrangements.closedCell Z σ (φ '' A) (F.map ψ) (ext' Y) := fun A F Y => by
    ext x
    simp [PseudosphereArrangements.closedCell, hflat, ψ, hext]
  have hbd : ∀ A F Y, cellBoundary Z (fun x e => σ x (φ e)) A F Y =
      cellBoundary Z σ (φ '' A) (F.map ψ) (ext' Y) := fun A F Y => by
    ext x
    simp [cellBoundary, hclosed, ψ]
  have hco : ∀ A F Y, PseudosphereArrangements.coCell Z (fun x e => σ x (φ e)) A F Y =
      PseudosphereArrangements.coCell Z σ (φ '' A) (F.map ψ) (ext' Y) := fun A F Y => by
    ext x
    simp [PseudosphereArrangements.coCell, hflat, ψ, hext]
  have hY : ∀ {F : Finset E'} {Y : E' → SignType}, (∀ f ∈ F, Y f ≠ 0) →
      ∀ f ∈ F.map ψ, ext' Y f ≠ 0 := by
    intro F Y h f hf
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hf
    exact (hext Y e).symm ▸ h e he
  refine ⟨fun hA hF h1 hne => ?_, fun hA hF h1 hne => ?_, fun {A F Y j e} hA hF h1 h2 h3 h4 => ?_⟩
  · rw [hclosed, hbd]
    exact h.closedCell (hflat _ ▸ hA) (hF.map) (hY h1) (hcell _ _ _ ▸ hne)
  · rw [hco, hbd]
    exact h.coCell (hflat _ ▸ hA) (hF.map) (hY h1) (hcell _ _ _ ▸ hne)
  · rw [hbd]
    have h5 := h.side (Y := ext' Y) (e := φ e) (hflat _ ▸ hA) (hF.map (f := ψ)) (hY h1)
      ((hext Y e).symm ▸ h2) (by rw [← hcell]; exact h3) (by rw [← hflat]; exact h4)
    rwa [hext] at h5

end TopComb.PseudosphereArrangements
