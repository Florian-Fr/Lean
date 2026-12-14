module

public import TopComb.Unknot.WedgeLemma
public import TopComb.Unknot.Expansion
public import TopComb.PLMfd.Absorb
public import TopComb.Unknot.LocatedRefine
public import TopComb.Unknot.ExpansionTools

@[expose] public section

/-!
# Lemma 20 with boundary contacts recorded (for C3)

Zeeman, *Seminar on combinatorial topology*, Ch. IV, Lemma 20. C3 for the column
(`collapseNbhd_of_chain`) consumes a chain `P ↘ V` of prism collapses each of which records how its
prism meets `∂P`: `PrismCollapseIn` (contact only in the kept part, or a local facet model
`PrismFacetModel`), with every intermediate set a compact polyhedron. This file re-derives the chain
of `TopComb.collapses_column` in that form.

`TopComb.L20Contact.FacetModel` and `TopComb.L20Contact.StepIn` are `PrismFacetModel` and
`PrismCollapseIn` (`Expansion.lean`) by definition, so `ChainIn P P X` is literally the hypothesis
of `collapseNbhd_of_chain`.

## The contacts, step by step

* **Part 1, `P ↘ L₀ = base ∪ X ∪ ↓X`** (the sweep from the top): vertical prisms over the simplices
  of a triangulation of `Q`, from the envelope of `L₀` up to the top facet. Facet model: the side
  facets of the column are tangent (the prisms are vertical), the top facet is the top (every prism
  reaches it), the base facet is kept (it can only meet the bottom). `TopComb.L20Contact.chain_part1`.
* **Part 2, `L₀ ↘ L_N`** (Zeeman's steps, the `bA` wedges and the sweeps under `abḂ`): every removed
  point lies strictly below a point of `X`, strictly above the base, over the interior of `Q`, so in
  the interior of `P`: contact only in kept parts (`TopComb.L20Contact.chain_of_interior`).
* **The arc `[foot, pt] ↘ pt`**: a segment whose free end `foot` lies on the base facet only; the
  base facet is its top facet (`TopComb.L20Contact.stepC_arc`).
* **The base simplex `Q × {lo} ↘ foot`**: **not covered here.** The cones `conv(foot, τ)` of
  `collapses_convexHull_point` over faces `τ` of codimension `≥ 2` in the base have their free face
  `τ` in two or more side facets at once, none of which contains the cone, so `FacetModel` (one top
  facet) fails for them. This step is taken as the hypothesis `BaseStepStmt` (a face-respecting
  collapse of the base), proved in `TopComb.Unknot.BaseStep` (`baseStepStmt`).

## Main results

* `TopComb.L20Contact.chain_of_interior`: a collapse whose removed set misses `∂P` is a chain of
  `StepIn P` steps.
* `TopComb.L20Contact.ElemCollapse.isCompactPolyhedron`: elementary collapses preserve compact
  polyhedra.
* `TopComb.L20Contact.facetModel_vertical`: vertical prisms reaching the top facet satisfy the facet
  model of the column.
* `TopComb.L20Contact.chainC_column_base`: **Lemma 20 with contacts up to the base and the arc**
  (unconditional): `P ↘ base ∪ X ∪ [foot, pt]`.
* `TopComb.L20Contact.stepC_arc`: the arc step.
* `TopComb.L20Contact.chainIn_column`: **Lemma 20 with contacts**, `P ↘ X` as a `ChainIn` chain,
  given the base step `TopComb.L20Contact.BaseStepStmt`.
-/

noncomputable section

open Set Finset

namespace TopComb

namespace L20Contact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The contact vocabulary (the definitions of `Expansion.lean`) -/

/-- **A local facet model of `P` along a prism**: `TopComb.PrismFacetModel`
(`Expansion.lean`), under a local name. -/
def FacetModel (P : Set E) {k : ℕ} (φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E)
    (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) : Prop :=
  PrismFacetModel P φ a b

/-- The contact clause of `StepIn`, without `X ⊆ P`: a prism collapse meeting `∂P` only in its kept
part, or along a facet model. -/
def StepC (P X Y : Set E) : Prop :=
  ∃ k φ a b, IsPrismCollapse X Y k φ a b ∧
    ((∀ p ∈ prism a b, φ p ∈ frontier P → p ∈ prismKept a b) ∨ FacetModel P φ a b)

/-- **`X ↘ Y` by a prism inside `P`, with its contact with `∂P` recorded**:
`TopComb.PrismCollapseIn`. -/
def StepIn (P X Y : Set E) : Prop :=
  PrismCollapseIn P X Y

/-- **The chain C3 consumes** (`collapseNbhd_of_chain`): `StepIn P` steps through compact
polyhedra. -/
def ChainIn (P : Set E) : Set E → Set E → Prop :=
  Relation.ReflTransGen fun X Y => StepIn P X Y ∧ IsCompactPolyhedron Y

theorem StepC.elemCollapse {P X Y : Set E} (h : StepC P X Y) : ElemCollapse X Y := by
  obtain ⟨k, φ, a, b, hc, -⟩ := h
  exact ⟨k, φ, a, b, hc⟩

theorem StepC.subset {P X Y : Set E} (h : StepC P X Y) : Y ⊆ X :=
  h.elemCollapse.subset

theorem stepIn_iff {P X Y : Set E} : StepIn P X Y ↔ StepC P X Y ∧ X ⊆ P := by
  constructor
  · rintro ⟨k, φ, a, b, hc, hXP, hct⟩
    exact ⟨⟨k, φ, a, b, hc, hct⟩, hXP⟩
  · rintro ⟨⟨k, φ, a, b, hc, hct⟩, hXP⟩
    exact ⟨k, φ, a, b, hc, hXP, hct⟩

theorem chainC_subset {P X Y : Set E} (h : Relation.ReflTransGen (StepC P) X Y) : Y ⊆ X := by
  induction h with
  | refl => exact subset_rfl
  | tail _ hst ih => exact hst.subset.trans ih

/-- A chain of `StepC P` steps starting inside `P` is a chain of `StepIn P` steps. -/
theorem chainIn_of_chainC {P X Y : Set E} (h : Relation.ReflTransGen (StepC P) X Y)
    (hXP : X ⊆ P) : Relation.ReflTransGen (StepIn P) X Y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail Z Z' hXZ hZZ' ih =>
    exact ih.tail (stepIn_iff.2 ⟨hZZ', (chainC_subset hXZ).trans hXP⟩)

theorem chainC_of_chainIn {P X Y : Set E} (h : Relation.ReflTransGen (StepIn P) X Y) :
    Relation.ReflTransGen (StepC P) X Y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact ih.tail (stepIn_iff.1 hst).1

/-- Adding a closed set `W` meeting `X` only in `Y` keeps a `StepC` step (same prism data). -/
theorem StepC.union_right {P X Y W : Set E} (h : StepC P X Y) (hW : IsClosed W)
    (hWX : W ∩ X ⊆ Y) : StepC P (X ∪ W) (Y ∪ W) := by
  obtain ⟨k, φ, a, b, ⟨had, hinj, hY, rfl, hCY⟩, hct⟩ := h
  refine ⟨k, φ, a, b, ⟨had, hinj, hY.union hW, by rw [union_right_comm], ?_⟩, hct⟩
  rw [inter_union_distrib_left, hCY, union_eq_left]
  intro x ⟨hxC, hxW⟩
  rw [← hCY]
  exact ⟨hxC, hWX ⟨hxW, Or.inr hxC⟩⟩

theorem chainC_union_right {P X Y W : Set E} (h : Relation.ReflTransGen (StepC P) X Y)
    (hW : IsClosed W) (hWX : W ∩ X ⊆ Y) :
    Relation.ReflTransGen (StepC P) (X ∪ W) (Y ∪ W) := by
  revert hWX
  induction h with
  | refl => exact fun _ => Relation.ReflTransGen.refl
  | @tail Z Z' hXZ hZZ' ih =>
    intro hWX
    have hZ'Z : Z' ⊆ Z := hZZ'.subset
    have hZX : Z ⊆ X := chainC_subset hXZ
    refine (ih fun x hx => hZ'Z (hWX hx)).tail (hZZ'.union_right hW fun x hx => ?_)
    exact hWX ⟨hx.1, hZX hx.2⟩

/-! ### Steps away from the boundary -/

/-- The removed part of an elementary collapse is the image of the free part of its prism. -/
theorem IsPrismCollapse.mem_of_not_kept {X Y : Set E} {k : ℕ}
    {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E} {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ}
    (h : IsPrismCollapse X Y k φ a b) {p : (Fin (k + 1) → ℝ) × ℝ} (hp : p ∈ prism a b)
    (hpk : p ∉ prismKept a b) : φ p ∈ X ∧ φ p ∉ Y := by
  obtain ⟨-, hinj, -, rfl, hCY⟩ := h
  refine ⟨Or.inr ⟨p, hp, rfl⟩, fun hY => hpk ?_⟩
  have : φ p ∈ φ '' prism a b ∩ Y := ⟨⟨p, hp, rfl⟩, hY⟩
  rw [hCY] at this
  obtain ⟨p', hp', hpp'⟩ := this
  rwa [← hinj (prismKept_subset_prism a b hp') hp hpp']

/-- **Collapses away from `∂P`.** If `X ⊆ P` collapses onto `Y` and no removed point lies on the
frontier of `P`, every elementary step meets `∂P` only in its kept part. -/
theorem chain_of_interior {P X Y : Set E} (h : Collapses X Y) (hXP : X ⊆ P)
    (hfr : ∀ x ∈ X, x ∉ Y → x ∉ frontier P) : Relation.ReflTransGen (StepIn P) X Y := by
  suffices H : ∀ Z, Relation.ReflTransGen ElemCollapse X Z → Collapses Z Y →
      Relation.ReflTransGen (StepC P) X Z by
    exact chainIn_of_chainC (H Y h (Collapses.refl Y)) hXP
  intro Z hXZ
  induction hXZ with
  | refl => exact fun _ => Relation.ReflTransGen.refl
  | @tail Z Z' hXZ hZZ' ih =>
    intro hZ'Y
    have hZZ'Y : Collapses Z Y := (hZZ'.collapses).trans hZ'Y
    refine (ih hZZ'Y).tail ?_
    obtain ⟨k, φ, a, b, hc⟩ := hZZ'
    refine ⟨k, φ, a, b, hc, Or.inl fun p hp hpfr => ?_⟩
    by_contra hpk
    obtain ⟨hpZ, hpZ'⟩ := IsPrismCollapse.mem_of_not_kept (X := Z) hc hp hpk
    exact hfr _ (Collapses.subset hXZ hpZ) (fun hY => hpZ' (Collapses.subset hZ'Y hY)) hpfr

/-! ### Polyhedrality -/

section Polyhedral

variable [FiniteDimensional ℝ E]

theorem isCell_prism {k : ℕ} (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) : IsConvexCell (prism a b) := by
  let G := (Fin (k + 1) → ℝ) × ℝ
  let A : G →ᴬ[ℝ] ℝ := ⟨a.comp (LinearMap.fst ℝ _ ℝ).toAffineMap,
    (a.comp (LinearMap.fst ℝ _ ℝ).toAffineMap).continuous_of_finiteDimensional⟩
  let B : G →ᴬ[ℝ] ℝ := ⟨b.comp (LinearMap.fst ℝ _ ℝ).toAffineMap,
    (b.comp (LinearMap.fst ℝ _ ℝ).toAffineMap).continuous_of_finiteDimensional⟩
  let t : G →ᴬ[ℝ] ℝ := (ContinuousLinearMap.snd ℝ _ ℝ).toContinuousAffineMap
  let f : G →ᴬ[ℝ] (Fin (k + 1) → ℝ) := (ContinuousLinearMap.fst ℝ _ ℝ).toContinuousAffineMap
  have hS : prism a b = f ⁻¹' modelSimplex k ∩ {p | (A - t) p ≤ 0} ∩ {p | (t - B) p ≤ 0} := by
    ext p
    simp [prism, A, B, t, f, and_assoc]
    exact Iff.rfl
  refine ⟨?_, isCompact_prism a b⟩
  rw [hS]
  exact (((isCell_modelSimplex k).1.preimage f).inter (TauCeti.isConvexPolyhedron_setOf_le _)).inter
    (TauCeti.isConvexPolyhedron_setOf_le _)


/-- A hyperplane `{g = 0}` is a convex polyhedron. -/
theorem isConvexPolyhedron_setOf_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (g : V →ᴬ[ℝ] ℝ) : TauCeti.IsConvexPolyhedron {x : V | g x = 0} := by
  have : {x : V | g x = 0} = {x | g x ≤ 0} ∩ {x | (-g) x ≤ 0} := by
    ext x; simp [le_antisymm_iff, and_comm]
  rw [this]
  exact (TauCeti.isConvexPolyhedron_setOf_le _).inter (TauCeti.isConvexPolyhedron_setOf_le _)

theorem isCompactPolyhedron_prismKept {k : ℕ} (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) :
    IsCompactPolyhedron (prismKept a b) := by
  let G := (Fin (k + 1) → ℝ) × ℝ
  let A : G →ᴬ[ℝ] ℝ := ⟨a.comp (LinearMap.fst ℝ _ ℝ).toAffineMap,
    (a.comp (LinearMap.fst ℝ _ ℝ).toAffineMap).continuous_of_finiteDimensional⟩
  let t : G →ᴬ[ℝ] ℝ := (ContinuousLinearMap.snd ℝ _ ℝ).toContinuousAffineMap
  let x : Fin (k + 1) → (G →ᴬ[ℝ] ℝ) := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ _ ℝ)).toContinuousAffineMap
  have hS : prismKept a b =
      (prism a b ∩ {p | (t - A) p = 0}) ∪ ⋃ i, (prism a b ∩ {p | x i p = 0}) := by
    ext p
    simp only [prismKept, mem_ofPred_eq, mem_union, mem_inter_iff, mem_iUnion]
    simp [A, t, x, sub_eq_zero, and_or_left]
    exact Iff.rfl
  have hP := (isCell_prism a b).isCompactPolyhedron
  rw [hS]
  exact (hP.inter_convexPolyhedron (isConvexPolyhedron_setOf_eq _)).union
    (IsCompactPolyhedron.iUnion fun i => hP.inter_convexPolyhedron (isConvexPolyhedron_setOf_eq _))

/-- **Elementary collapses preserve compact polyhedra**: `Y = cl(X \ C) ∪ K` for the prism image
`C` and its kept part `K`. -/
theorem ElemCollapse.isCompactPolyhedron {X Y : Set E} (h : ElemCollapse X Y)
    (hX : IsCompactPolyhedron X) : IsCompactPolyhedron Y := by
  obtain ⟨k, φ, a, b, -, -, hY, rfl, hCY⟩ := h
  let φc : ((Fin (k + 1) → ℝ) × ℝ) →ᴬ[ℝ] E := ⟨φ, φ.continuous_of_finiteDimensional⟩
  have hC : IsCompactPolyhedron (φ '' prism a b) :=
    (isCell_prism a b).isCompactPolyhedron.image (TauCeti.isPLOn_continuousAffineMap φc _)
  have hK : IsCompactPolyhedron (φ '' prismKept a b) :=
    (isCompactPolyhedron_prismKept a b).image (TauCeti.isPLOn_continuousAffineMap φc _)
  have heq : Y = closure ((Y ∪ φ '' prism a b) \ φ '' prism a b) ∪ φ '' prismKept a b := by
    apply Set.Subset.antisymm
    · intro y hy
      by_cases hyC : y ∈ φ '' prism a b
      · exact Or.inr (hCY ▸ ⟨hyC, hy⟩)
      · exact Or.inl (subset_closure ⟨Or.inl hy, hyC⟩)
    · refine union_subset ?_ ?_
      · exact closure_minimal (fun y hy => hy.1.resolve_right hy.2) hY
      · rw [← hCY]; exact inter_subset_right
  rw [heq]
  exact (hX.closure_sdiff hC).union hK

/-- Along a chain of `StepIn P` steps from a compact polyhedron, every set is a compact
polyhedron: the chain is a `ChainIn P`. -/
theorem chainIn_of_steps {P X Y : Set E} (h : Relation.ReflTransGen (StepIn P) X Y)
    (hX : IsCompactPolyhedron X) : ChainIn P X Y := by
  suffices H : ChainIn P X Y ∧ IsCompactPolyhedron Y from H.1
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, hX⟩
  | @tail Z Z' _ hZZ' ih =>
    have hZ' : IsCompactPolyhedron Z' := by
      obtain ⟨k, φ, a, b, hc, -⟩ := hZZ'
      exact ElemCollapse.isCompactPolyhedron ⟨k, φ, a, b, hc⟩ ih.2
    exact ⟨ih.1.tail ⟨hZZ', hZ'⟩, hZ'⟩

end Polyhedral


/-! ### The column and its facets -/

section Column

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The column `conv e × [lo, top]`, as in `TopComb.collapses_column`. -/
def colP {n : ℕ} (e : Fin (n + 1) → F) (lo top : ℝ) : Set (F × ℝ) :=
  {q | q.1 ∈ convexHull ℝ (range e) ∧ lo ≤ q.2 ∧ q.2 ≤ top}

/-- The barycentric coordinates of a full-dimensional simplex, as continuous affine maps. -/
def coordC {n : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) (i : Fin (n + 1)) : F →ᴬ[ℝ] ℝ :=
  ⟨B.coord i, (B.coord i).continuous_of_finiteDimensional⟩

/-- The index type of the facets of the column: the sides `inl i`, the base `inr (inl ())`, the
top `inr (inr ())`. -/
abbrev ColIdx (n : ℕ) : Type := Fin (n + 1) ⊕ (Unit ⊕ Unit)

/-- The base facet. -/
abbrev colLo {n : ℕ} : ColIdx n := .inr (.inl ())

/-- The top facet. -/
abbrev colTop {n : ℕ} : ColIdx n := .inr (.inr ())

/-- The facet functionals of the column. -/
def colLam {n : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) (lo top : ℝ) :
    ColIdx n → (F × ℝ) →ᴬ[ℝ] ℝ
  | .inl i => (coordC B i).comp (ContinuousLinearMap.fst ℝ F ℝ).toContinuousAffineMap
  | .inr (.inl _) =>
    (ContinuousLinearMap.snd ℝ F ℝ).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ lo
  | .inr (.inr _) =>
    ContinuousAffineMap.const ℝ _ top - (ContinuousLinearMap.snd ℝ F ℝ).toContinuousAffineMap

@[simp] theorem colLam_inl {n : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) (lo top : ℝ)
    (i : Fin (n + 1)) (q : F × ℝ) : colLam B lo top (.inl i) q = B.coord i q.1 := rfl

@[simp] theorem colLam_lo {n : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) (lo top : ℝ) (q : F × ℝ) :
    colLam B lo top colLo q = q.2 - lo := rfl

@[simp] theorem colLam_top {n : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) (lo top : ℝ) (q : F × ℝ) :
    colLam B lo top colTop q = top - q.2 := rfl

theorem colLam_linear_inl {n : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) (lo top : ℝ)
    (i : Fin (n + 1)) (u : F × ℝ) :
    (colLam B lo top (.inl i)).contLinear u = (B.coord i).linear u.1 := rfl

theorem colLam_linear_lo {n : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) (lo top : ℝ) (u : F × ℝ) :
    (colLam B lo top colLo).contLinear u = u.2 := by
  simp [colLam]

theorem colLam_linear_top {n : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) (lo top : ℝ) (u : F × ℝ) :
    (colLam B lo top colTop).contLinear u = -u.2 := by
  simp [colLam]

/-- **The column is cut out by its facet functionals.** -/
theorem mem_colP_iff {n : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) (lo top : ℝ) (q : F × ℝ) :
    q ∈ colP (⇑B) lo top ↔ ∀ l, 0 ≤ colLam B lo top l q := by
  constructor
  · rintro ⟨h1, h2, h3⟩ (i | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · rw [B.convexHull_eq_nonneg_coord] at h1
      exact h1 i
    · rw [colLam_lo]; linarith
    · rw [colLam_top]; linarith
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rw [B.convexHull_eq_nonneg_coord]
      exact fun i => h (.inl i)
    · have := h colLo
      rw [colLam_lo] at this
      linarith
    · have := h colTop
      rw [colLam_top] at this
      linarith

/-- **Vertical prisms reaching the top facet satisfy the facet model of the column**: the side
facets are tangent, the top facet is the top, the base facet is kept. -/
theorem facetModel_vertical {n k : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) {lo top : ℝ}
    (p : Fin (k + 1) → F) {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ} (had : PrismAdmissible a b)
    (ha : ∀ x ∈ modelSimplex k, lo ≤ a x) (hb : ∀ x ∈ modelSimplex k, b x = top) :
    FacetModel (colP (⇑B) lo top) (prismMap p) a b := by
  classical
  have hlin : (prismMap p).linear (0, 1) = ((0 : F), (1 : ℝ)) := by
    simp [prismMap]
  -- a point of the prism
  set x₀ : Fin (k + 1) → ℝ := Pi.single 0 1
  have hx₀ : x₀ ∈ modelSimplex k := single_mem_modelSimplex 0
  have hp₀ : (x₀, a x₀) ∈ prism a b := ⟨hx₀, le_rfl, had.1 x₀ hx₀⟩
  set y₀ : F := (prismMap p (x₀, a x₀)).1
  set c : F := Finset.univ.centroid ℝ ⇑B
  refine ⟨univ, ColIdx n, inferInstance, colLam B lo top,
    fun l => match l with | .inl _ => 1 | .inr (.inl _) => 0 | .inr (.inr _) => 2,
    isOpen_univ, subset_univ _, fun y _ => mem_colP_iff B lo top y, ?_, ?_, ?_, ?_,
    (c -ᵥ y₀, 0), ?_⟩
  · -- the base is kept
    rintro (i | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hl q hq h0
    · simp at hl
    · rw [colLam_lo, prismMap_apply, sub_eq_zero] at h0
      refine ⟨hq, Or.inl (le_antisymm ?_ hq.2.1)⟩
      simp only at h0
      rw [h0]; exact ha _ hq.1
    · simp at hl
  · -- the sides are tangent
    rintro (i | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hl
    · rw [colLam_linear_inl, hlin]; simp
    · simp at hl
    · simp at hl
  · -- the top
    rintro (i | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hl
    · simp at hl
    · simp at hl
    · refine ⟨by rw [colLam_linear_top, hlin]; norm_num, fun x hx => ?_⟩
      rw [colLam_top, prismMap_apply, hb x hx, sub_self]
  · rintro (i | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) (j | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hl hl' <;> simp_all
  · rintro (i | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hl hvan
    · rw [colLam_linear_inl]
      have h0 : B.coord i y₀ = 0 := hvan _ hp₀
      show 0 < (B.coord i).linear (c -ᵥ y₀)
      rw [AffineMap.linear_apply_vsub, h0, B.coord_apply_centroid (Finset.mem_univ i)]
      simp only [vsub_eq_sub, sub_zero, Finset.card_univ, Fintype.card_fin]
      positivity
    · simp at hl
    · simp at hl

end Column


/-! ### Vertical prism cells reaching the top of the column -/

section VerticalCells

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **A vertical prism reaching the top is an annotated collapse cell of the column.** -/
theorem isCellR_geomPrism {n k : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) {lo top : ℝ}
    {p : Fin (k + 1) → F} (hp : AffineIndependent ℝ p) {β γ : F →ᵃ[ℝ] ℝ}
    (hle : ∀ y ∈ convexHull ℝ (range p), β y ≤ γ y) (hlt : OpenSimplexLT p β γ)
    (hβlo : ∀ y ∈ convexHull ℝ (range p), lo ≤ β y)
    (hγ : ∀ y ∈ convexHull ℝ (range p), γ y = top) :
    IsCellR (StepC (colP (⇑B) lo top)) (geomPrism p β γ) (geomKept p β γ) := by
  have hmem : ∀ x ∈ modelSimplex k, simplexBaryMap p x ∈ convexHull ℝ (range p) := fun x hx =>
    simplexBaryMap_image_modelSimplex p ▸ mem_image_of_mem _ hx
  have had : PrismAdmissible (β.comp (simplexBaryMap p)) (γ.comp (simplexBaryMap p)) :=
    ⟨fun x hx => hle _ (hmem x hx), fun x hx hpos => hlt x hx hpos⟩
  have hinj : InjOn (prismMap p) (prism (β.comp (simplexBaryMap p)) (γ.comp (simplexBaryMap p))) := by
    rintro ⟨x, t⟩ ⟨hx, -⟩ ⟨x', t'⟩ ⟨hx', -⟩ h
    simp only [prismMap_apply, Prod.mk.injEq] at h
    rw [Prod.mk.injEq]
    exact ⟨injOn_simplexBaryMap hp hx hx' h.1, h.2⟩
  have hcell := isCollapseCell_image_prism (prismMap p) had hinj
  refine ⟨hcell.isClosed, hcell.subset, fun Y hY hCY => ?_⟩
  refine ⟨k, prismMap p, _, _, ⟨had, hinj, hY, rfl, hCY⟩, Or.inr ?_⟩
  exact facetModel_vertical B p had (fun x hx => hβlo _ (hmem x hx))
    (fun x hx => hγ _ (hmem x hx))

end VerticalCells


/-! ### The annotated sweep -/

section Sweep

open Geometry TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Cells reaching the top of the column are annotated collapse cells** (`isCollapseCell_cell`).
-/
theorem isCellR_cell {n : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) {lo top : ℝ} {s : Finset F}
    (hs : AffineIndependent ℝ ((↑) : s → F)) (hne : s.Nonempty) {β γ : F →ᵃ[ℝ] ℝ}
    (hle : ∀ y ∈ convexHull ℝ (s : Set F), β y ≤ γ y) (hlt : ∀ y ∈ openHull s, β y < γ y)
    (hβlo : ∀ y ∈ convexHull ℝ (s : Set F), lo ≤ β y)
    (hγ : ∀ y ∈ convexHull ℝ (s : Set F), γ y = top) :
    IsCellR (StepC (colP (⇑B) lo top)) (cell β γ s) (cellKept β γ s) := by
  obtain ⟨k, p, hp, hrange, hcell, hkept, hopen⟩ := exists_enum_cell hs hne β γ
  rw [← hcell, ← hkept]
  refine isCellR_geomPrism B hp (fun y hy => hle y (hrange ▸ hy)) ?_
    (fun y hy => hβlo y (hrange ▸ hy)) (fun y hy => hγ y (hrange ▸ hy))
  intro x hx hpos
  exact hlt _ (hopen x hx hpos)

/-- **Prismwise collapse over a triangulated base, up to the top of the column**
(`collapses_prismComplex`, annotated). -/
theorem chainC_prismComplex {n : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) {lo top : ℝ}
    (L : Geometry.SimplicialComplex ℝ F)
    (A : Set (Finset F)) (hAfin : A.Finite) (hA : A ⊆ L.faces) (β γ : Finset F → F →ᵃ[ℝ] ℝ)
    {Y : Set (F × ℝ)} (hY : IsClosed Y)
    (hle : ∀ s ∈ A, ∀ y ∈ convexHull ℝ (s : Set F), β s y ≤ γ s y)
    (hlt : ∀ s ∈ A, ∀ y ∈ openHull s, β s y < γ s y)
    (hbot : ∀ s ∈ A, ∀ y ∈ convexHull ℝ (s : Set F), (y, β s y) ∈ Y)
    (hwall : ∀ s ∈ A, ∀ q ∈ cell (β s) (γ s) s, q.1 ∉ openHull s →
      q ∈ Y ∪ ⋃ (s' ∈ A) (_ : s'.card < s.card), cell (β s') (γ s') s')
    (hfree : ∀ s ∈ A, ∀ q ∈ cell (β s) (γ s) s, q.1 ∈ openHull s → β s q.1 < q.2 → q ∉ Y)
    (hβlo : ∀ s ∈ A, ∀ y ∈ convexHull ℝ (s : Set F), lo ≤ β s y)
    (hγ : ∀ s ∈ A, ∀ y ∈ convexHull ℝ (s : Set F), γ s y = top) :
    Relation.ReflTransGen (StepC (colP (⇑B) lo top)) (Y ∪ ⋃ s ∈ A, cell (β s) (γ s) s) Y := by
  classical
  have : Finite A := hAfin.to_subtype
  let C : A → Set (F × ℝ) := fun s => cell (β s) (γ s) s
  let K : A → Set (F × ℝ) := fun s => cellKept (β s) (γ s) s
  have hC : ∀ s : A, IsCellR (StepC (colP (⇑B) lo top)) (C s) (K s) := fun s =>
    isCellR_cell B (L.indep (hA s.2)) (L.nonempty_of_mem_faces (hA s.2)) (hle s s.2)
      (hlt s s.2) (hβlo s s.2) (hγ s s.2)
  have h := chain_iUnion_cells _ C K (fun s => (s : Finset F).card) hC hY ?_ ?_ ?_
  · convert h using 2
    ext q
    simp only [mem_iUnion, exists_prop, Subtype.exists, C]
  · -- (h1) kept parts
    rintro s q ⟨hq, h | h⟩
    · left
      rw [show q = (q.1, β s q.1) from Prod.ext rfl h]
      exact hbot s s.2 q.1 hq.1
    · rcases hwall s s.2 q hq h with hqY | hq'
      · exact Or.inl hqY
      · right
        obtain ⟨s', hs', hcard, hqs'⟩ := by simpa only [mem_iUnion, exists_prop] using hq'
        exact mem_iUnion₂.2 ⟨⟨s', hs'⟩, hcard, hqs'⟩
  · -- (h2) free parts miss the other cells of no larger dimension
    rintro s s' hne hcard
    refine Set.eq_empty_iff_forall_notMem.2 fun q ⟨⟨hqC, hqK⟩, hqC'⟩ => ?_
    have hopen : q.1 ∈ openHull s := by
      by_contra h
      exact hqK ⟨hqC, Or.inr h⟩
    have hinter := L.inter_subset_convexHull (hA s.2) (hA s'.2) ⟨hqC.1, hqC'.1⟩
    rw [← Finset.coe_inter] at hinter
    have hss : s.1 ∩ s'.1 ⊂ s.1 := by
      refine Finset.inter_subset_left.ssubset_of_ne fun heq => hne ?_
      have hsub : s.1 ⊆ s'.1 := heq ▸ Finset.inter_subset_right
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard).symm
    exact (not_mem_openFace_iff hqC.1).2 ⟨_, hss, hinter⟩ hopen
  · -- (h3) free parts miss `Y`
    rintro s
    refine Set.eq_empty_iff_forall_notMem.2 fun q ⟨⟨hqC, hqK⟩, hqY⟩ => ?_
    have hopen : q.1 ∈ openHull s := by
      by_contra h
      exact hqK ⟨hqC, Or.inr h⟩
    have hlt' : β s q.1 < q.2 := lt_of_le_of_ne hqC.2.1 fun h => hqK ⟨hqC, Or.inl h.symm⟩
    exact hfree s s.2 q hqC hopen hlt' hqY

/-- **The sweep from the top of the column, annotated** (`collapses_under` with top pieces
at the height `top`, from the same preparation `exists_sweep_under`). Let `(D, g)` and `(E, f)`
be finite families of graph pieces over a cell `Q`, the bottom ones `≥ lo` and covering `Q`. Let
`Y` be closed with `under Q lo D g ⊆ Y` and `(under Q lo E f \ under Q lo D g) ∩ Y = ∅`. Then
`Y ∪ under Q lo E f ↘ Y`. -/
theorem chainC_under {n : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) {top : ℝ} {Q : Set F}
    (hQ : IsConvexCell Q) (lo : ℝ)
    {J M : Type*} [Finite J] [Finite M] (D : J → Set F) (g : J → F →ᴬ[ℝ] ℝ)
    (E : M → Set F) (f : M → F →ᴬ[ℝ] ℝ) (hD : ∀ j, IsConvexCell (D j)) (hE : ∀ l, IsConvexCell (E l))
    (hglo : ∀ j, ∀ y ∈ D j, lo ≤ g j y)
    (hcov : ∀ y ∈ Q, ∃ j, y ∈ D j) {Y : Set (F × ℝ)} (hY : IsClosed Y)
    (hunder : under Q lo D g ⊆ Y) (hdisj : (under Q lo E f \ under Q lo D g) ∩ Y = ∅)
    (hftop : ∀ l, ∀ y ∈ E l, f l y = top) :
    Relation.ReflTransGen (StepC (colP (⇑B) lo top)) (Y ∪ under Q lo E f) Y := by
  obtain ⟨L, A, β, γ, hAfin, hA, hcover, hle, hlt, hbot, hwall, hfree, hβlo, hγ⟩ :=
    exists_sweep_under hQ lo D g E f hD hE hglo hcov hunder hdisj
  rw [hcover]
  refine chainC_prismComplex B L A hAfin hA β γ hY hle hlt hbot hwall hfree hβlo ?_
  intro s hsA y hy
  obtain ⟨l, hl, hγl⟩ := hγ s hsA
  rw [hγl]
  exact hftop l y (hl hy)

end Sweep


/-! ### Lemma 20 with contacts -/

section Assembly

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem colP_eq_prod {n : ℕ} (e : Fin (n + 1) → F) (lo top : ℝ) :
    colP e lo top = convexHull ℝ (range e) ×ˢ Icc lo top := rfl

theorem isCell_colP {n : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) (lo top : ℝ) :
    IsConvexCell (colP (⇑B) lo top) := by
  refine ⟨?_, ?_⟩
  · have : colP (⇑B) lo top = {q | ∀ l, (-(colLam B lo top l)) q ≤ 0} := by
      ext q
      rw [mem_colP_iff]
      simp
    rw [this]
    exact TauCeti.isConvexPolyhedron_setOf_forall _
  · rw [colP_eq_prod]
    exact ((finite_range _).isCompact_convexHull (𝕜 := ℝ)).prod isCompact_Icc

omit [FiniteDimensional ℝ F] in
/-- Points over the interior of `Q`, strictly between `lo` and `top`, are off the frontier of the
column. -/
theorem notMem_frontier_colP {n : ℕ} (e : Fin (n + 1) → F) {lo top : ℝ} {q : F × ℝ}
    (h1 : q.1 ∈ interior (convexHull ℝ (range e))) (h2 : lo < q.2) (h3 : q.2 < top) :
    q ∉ frontier (colP e lo top) := by
  intro hq
  refine hq.2 (interior_maximal ?_ (isOpen_interior.prod isOpen_Ioo) ⟨h1, h2, h3⟩)
  rw [colP_eq_prod]
  exact prod_mono interior_subset Ioo_subset_Icc_self

/-- The arc model: `(x, t) ↦ pt + t • (foot - pt)`, a segment collapsed from its end `foot`. -/
def arcMap (pt foot : F × ℝ) : ((Fin 1 → ℝ) × ℝ) →ᵃ[ℝ] F × ℝ :=
  ((LinearMap.snd ℝ (Fin 1 → ℝ) ℝ).smulRight (foot - pt)).toAffineMap + AffineMap.const ℝ _ pt

omit [FiniteDimensional ℝ F] in
theorem arcMap_apply (pt foot : F × ℝ) (q : (Fin 1 → ℝ) × ℝ) :
    arcMap pt foot q = pt + q.2 • (foot - pt) := by
  simp [arcMap, add_comm]

theorem mem_modelSimplex_zero {x : Fin 1 → ℝ} : x ∈ modelSimplex 0 ↔ x = fun _ => 1 := by
  constructor
  · rintro ⟨-, h⟩
    funext i
    fin_cases i
    simpa using h
  · rintro rfl
    exact ⟨fun _ => zero_le_one, by simp⟩

/-- **The arc step** `[foot, pt] ↘ pt`, with `foot = (pt.1, lo)`, records its contact with the
column: the base facet is its top facet (`foot` is its free end), the side facets miss it, and the
top facet can only meet its kept end `pt`. -/
theorem stepC_arc {n : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) {lo top : ℝ} {pt : F × ℝ}
    (hpt1 : pt.1 ∈ interior (convexHull ℝ (range ⇑B))) (hlo : lo < pt.2) (htop : pt.2 ≤ top) :
    StepC (colP (⇑B) lo top) (convexHull ℝ (range ![(pt.1, lo), pt])) {pt} := by
  set foot : F × ℝ := (pt.1, lo)
  have hfp : foot - pt = ((0 : F), lo - pt.2) := by ext <;> simp [foot]
  let a : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ 0
  let b : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ 1
  have hprism : ∀ q : (Fin 1 → ℝ) × ℝ, q ∈ prism a b ↔ q.1 = (fun _ => 1) ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 := by
    intro q
    simp [prism, mem_modelSimplex_zero, a, b]
  have hkept : ∀ q : (Fin 1 → ℝ) × ℝ, q ∈ prismKept a b ↔ q ∈ prism a b ∧ q.2 = 0 := by
    intro q
    refine ⟨fun ⟨hq, h⟩ => ⟨hq, ?_⟩, fun ⟨hq, h⟩ => ⟨hq, Or.inl h⟩⟩
    rcases h with h | ⟨i, hi⟩
    · simpa [a] using h
    · have := ((hprism q).1 hq).1
      rw [this] at hi
      exact absurd hi one_ne_zero
  have hne : foot - pt ≠ 0 := by
    rw [hfp]
    intro h
    have := congrArg Prod.snd h
    simp only [Prod.snd_zero] at this
    linarith
  have hseg : arcMap pt foot '' prism a b = convexHull ℝ (range ![foot, pt]) := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, convexHull_pair, segment_symm, segment_eq_image_lineMap]
    ext y
    simp only [Set.mem_image, hprism, arcMap_apply, AffineMap.lineMap_apply_module', Set.mem_Icc]
    constructor
    · rintro ⟨q, ⟨-, h0, h1⟩, rfl⟩
      exact ⟨q.2, ⟨h0, h1⟩, by simp only [smul_sub]; abel⟩
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      exact ⟨((fun _ => 1), t), ⟨rfl, h0, h1⟩, by simp only [smul_sub]; abel⟩
  have hkeptim : arcMap pt foot '' prismKept a b = {pt} := by
    ext y
    rw [mem_singleton_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [arcMap_apply, ((hkept q).1 hq).2, zero_smul, add_zero]
    · rintro rfl
      refine ⟨((fun _ => 1), 0), (hkept _).2 ⟨(hprism _).2 ⟨rfl, le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
      simp [arcMap_apply]
  have hptmem : pt ∈ arcMap pt foot '' prism a b :=
    ⟨((fun _ => 1), 0), (hprism _).2 ⟨rfl, le_rfl, zero_le_one⟩, by simp [arcMap_apply]⟩
  refine ⟨0, arcMap pt foot, a, b, ⟨⟨fun x _ => by simp [a, b], fun x _ _ => by simp [a, b]⟩,
    ?_, isClosed_singleton, ?_, ?_⟩, Or.inr ?_⟩
  · rintro q hq q' hq' h
    rw [arcMap_apply, arcMap_apply, add_right_inj] at h
    have ht := smul_left_injective ℝ hne h
    exact Prod.ext (((hprism q).1 hq).1.trans ((hprism q').1 hq').1.symm) ht
  · rw [← hseg, Set.singleton_union, insert_eq_of_mem hptmem]
  · rw [hkeptim, Set.inter_eq_right, Set.singleton_subset_iff]
    exact hptmem
  -- the facet model
  have hlin : (arcMap pt foot).linear (0, 1) = foot - pt := by simp [arcMap]
  have hfst : ∀ q, (arcMap pt foot q).1 = pt.1 := fun q => by
    rw [arcMap_apply, hfp]; simp
  have hsnd : ∀ q, (arcMap pt foot q).2 = pt.2 + q.2 * (lo - pt.2) := fun q => by
    rw [arcMap_apply, hfp]; simp
  have hcoord : ∀ i, 0 < B.coord i pt.1 := by
    rw [B.interior_convexHull] at hpt1
    exact hpt1
  refine ⟨univ, ColIdx n, inferInstance, colLam B lo top,
    fun l => match l with | .inl _ => 0 | .inr (.inl _) => 2 | .inr (.inr _) => 0,
    isOpen_univ, subset_univ _, fun y _ => mem_colP_iff B lo top y, ?_, ?_, ?_, ?_, 0, ?_⟩
  · rintro (i | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hl q hq h0
    · rw [colLam_inl, hfst] at h0
      exact absurd h0 (hcoord i).ne'
    · simp at hl
    · rw [colLam_top, hsnd, sub_eq_zero] at h0
      obtain ⟨-, ht0, -⟩ := (hprism q).1 hq
      have : q.2 * (lo - pt.2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (by linarith)
      have hq2 : q.2 = 0 := by nlinarith
      exact (hkept q).2 ⟨hq, hq2⟩
  · rintro (i | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hl <;> simp at hl
  · rintro (i | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hl
    · simp at hl
    · refine ⟨?_, fun x _ => ?_⟩
      · rw [colLam_linear_lo, hlin, hfp]
        simp only
        linarith
      · rw [colLam_lo, hsnd]
        simp [b]
    · simp at hl
  · rintro (i | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) (j | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hl hl' <;> simp_all
  · rintro (i | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hl <;> simp at hl


/-- **The base step** (interface; see the module docstring): the base simplex `Q × {lo}`
collapses onto any point of `interior Q × {lo}` by steps recording their contact with the
column. `collapses_convexHull_point` gives the bare collapse, but its cones over faces of
codimension `≥ 2` have their free faces in two side facets at once and violate `FacetModel`; a
face-respecting collapse (or a corner kind in `FacetModel`) is needed. -/
def BaseStepStmt {n : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) (lo top : ℝ) : Prop :=
  ∀ y ∈ interior (convexHull ℝ (range ⇑B)),
    Relation.ReflTransGen (StepC (colP (⇑B) lo top)) (base (convexHull ℝ (range ⇑B)) lo) {(y, lo)}

/-- **Lemma 20 with boundary contacts, up to the base and the arc** (unconditional): the column
collapses onto `base ∪ X ∪ [foot, pt]` by steps recording their contacts. Let `Q = conv B` be a full-dimensional simplex and `P = Q × [lo, top]`
the column. Let `X` lie over the interior of `Q`, strictly above `lo` and at most at `top`, with a
linear sunny collapse sequence to a point through finite unions of non-vertical simplices. Then
`P ↘ X` by a chain of `StepIn P` steps through compact polyhedra. -/
theorem chainC_column_base {n : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) {lo top : ℝ}
    {X : Set (F × ℝ)}
    (hXint : ∀ q ∈ X, q.1 ∈ interior (convexHull ℝ (range ⇑B)))
    (hXlo : ∀ q ∈ X, lo < q.2) (hXtop : ∀ q ∈ X, q.2 ≤ top)
    {N : ℕ} {Y : ℕ → Set (F × ℝ)} {dim : ℕ → ℕ} {c : ∀ k, Fin (dim k + 2) → F × ℝ}
    (hseq : IsSunnySeq N Y dim c) (hY0 : Y 0 = X) {pt : F × ℝ} (hYN : Y N = {pt})
    (hpoly : ∀ k ≤ N, IsNonverticalPoly (convexHull ℝ (range ⇑B)) (Y k)) :
    Relation.ReflTransGen (StepC (colP (⇑B) lo top)) (colP (⇑B) lo top)
      (base (convexHull ℝ (range ⇑B)) lo ∪ X ∪ downAbove lo {pt}) := by
  set Q := convexHull ℝ (range ⇑B) with hQdef
  set P := colP (⇑B) lo top with hPdef
  have hQ : IsConvexCell Q :=
    ⟨B.ind.range.isConvexPolyhedron_convexHull, (finite_range _).isCompact_convexHull (𝕜 := ℝ)⟩
  have hYX : ∀ k ≤ N, Y k ⊆ X := fun k hk => hY0 ▸ hseq.antitone (Nat.zero_le k) hk
  have hXc : IsClosed X := hY0 ▸ (hpoly 0 (Nat.zero_le N)).isCompact.isClosed
  have hXQ : ∀ q ∈ X, q.1 ∈ Q := fun q hq => (hpoly 0 (Nat.zero_le N)).fst_mem (hY0 ▸ hq)
  have hptX : pt ∈ X := hYX N le_rfl (hYN ▸ rfl)
  have hlotop : lo ≤ top := (hXlo pt hptX).le.trans (hXtop pt hptX)
  have hrep : ∀ k ≤ N, HasUnderRep Q lo (Y k) := fun k hk =>
    (hpoly k hk).hasUnderRep hQ fun q hq => (hXlo q (hYX k hk hq)).le
  have hcQ : ∀ k < N, projHull (c k) ⊆ Q := by
    intro k hk y hy
    have : y ∈ (LinearMap.fst ℝ F ℝ) '' convexHull ℝ (range (c k)) := by
      rw [LinearMap.image_convexHull, ← range_comp]
      exact hy
    obtain ⟨q, hq, rfl⟩ := this
    exact hXQ q (hYX k hk.le (hseq.simplex_subset hk hq))
  have hwedge : ∀ k < N, WedgeCond Q lo (c k) (Y (k + 1)) := by
    intro k hk
    have hσ := hseq.simplex_subset hk
    refine wedgeCond_of_cell (hseq.nonvertical k hk) (hpoly (k + 1) hk)
      (fun q hq => hXlo q (hYX k hk.le (hσ hq))) (hseq.cell k hk) fun q hq hqV p hp hp1 => ?_
    exact hseq.sunny k hk q (hσ hq) hqV p (hseq.antitone (Nat.le_succ k) hk hp) hp1
  -- part 1: the column onto `L₀`, swept from the top facet
  have h1 : Relation.ReflTransGen (StepC P) P (base Q lo ∪ X ∪ downAbove lo (Y 0)) := by
    obtain ⟨n₀, D, g, hD, hglo, hcov, hU⟩ := hrep 0 (Nat.zero_le N)
    have hL0 : base Q lo ∪ X ∪ downAbove lo (Y 0) = X ∪ under Q lo D g := by
      rw [hU]
      ext q
      simp only [mem_union]
      tauto
    have hP : P = (X ∪ under Q lo D g) ∪
        under Q lo (fun _ : Fin 1 => Q) (fun _ => ContinuousAffineMap.const ℝ F top) := by
      apply Set.Subset.antisymm
      · rintro q ⟨h1, h2, h3⟩
        exact Or.inr ⟨h1, h2, 0, h1, h3⟩
      · rintro q ((hq | hq) | ⟨h1, h2, _j, _hj, h3⟩)
        · exact ⟨hXQ q hq, (hXlo q hq).le, hXtop q hq⟩
        · rw [hU] at hq
          rcases hq with ⟨h1, h2⟩ | ⟨h2, p, hp, hp1, hp2⟩
          · exact ⟨h1, h2.ge, h2 ▸ hlotop⟩
          · rw [hY0] at hp
            exact ⟨hp1 ▸ hXQ p hp, h2, hp2.trans (hXtop p hp)⟩
        · exact ⟨h1, h2, h3⟩
    rw [hL0]
    conv_lhs => rw [hP]
    refine chainC_under B hQ lo D g _ _ hD (fun _ => hQ) hglo hcov
      (hXc.union (isClosed_under hQ.2.isClosed lo D g fun j => (hD j).2.isClosed))
      subset_union_right ?_ (fun _ _ _ => rfl)
    refine eq_empty_iff_forall_notMem.2 fun q ⟨⟨_, hqD⟩, hqL⟩ => hqD ?_
    rcases hqL with hqX | hqD'
    · rw [hU]
      exact Or.inr ⟨(hXlo q hqX).le, q, hY0 ▸ hqX, rfl, le_rfl⟩
    · exact hqD'
  -- part 2: Zeeman's steps, away from the boundary
  have h2 : Relation.ReflTransGen (StepC P) (base Q lo ∪ X ∪ downAbove lo (Y 0))
      (base Q lo ∪ X ∪ downAbove lo (Y N)) := by
    have hcol := collapses_sunnySeq hQ lo hXc (fun q hq => (hXlo q hq).le) hseq hY0 hcQ hrep hwedge
    have hsub : base Q lo ∪ X ∪ downAbove lo (Y 0) ⊆ P := by
      rintro q ((⟨h1, h2⟩ | hq) | ⟨h2, p, hp, hp1, hp2⟩)
      · exact ⟨h1, h2.ge, h2 ▸ hlotop⟩
      · exact ⟨hXQ q hq, (hXlo q hq).le, hXtop q hq⟩
      · rw [hY0] at hp
        exact ⟨hp1 ▸ hXQ p hp, h2, hp2.trans (hXtop p hp)⟩
    refine chainC_of_chainIn (chain_of_interior hcol hsub ?_)
    rintro q ((hqb | hqX) | ⟨h2, p, hp, hp1, hp2⟩) hqN
    · exact absurd (Or.inl (Or.inl hqb)) hqN
    · exact absurd (Or.inl (Or.inr hqX)) hqN
    · rw [hY0] at hp
      have hqX : q ∉ X := fun h => hqN (Or.inl (Or.inr h))
      have hlt : q.2 < p.2 := lt_of_le_of_ne hp2 fun h => hqX (Prod.ext hp1 h ▸ hp)
      have hlo' : lo < q.2 := lt_of_le_of_ne h2 fun h =>
        hqN (Or.inl (Or.inl ⟨hp1 ▸ hXQ p hp, h.symm⟩))
      exact notMem_frontier_colP (⇑B) (hp1 ▸ hXint p hp) hlo' (hlt.trans_le (hXtop p hp))
  rw [← hYN]
  exact h1.trans h2

/-- **Zeeman's Lemma 20 with boundary contacts** (`collapses_column`, annotated for C3), given the
base step. Let `Q = conv B` be a full-dimensional simplex and `P = Q × [lo, top]` the column. Let
`X` lie over the interior of `Q`, strictly above `lo` and at most at `top`, with a linear sunny
collapse sequence to a point through finite unions of non-vertical simplices. Then `P ↘ X` by a
chain of `StepIn P` steps through compact polyhedra. -/
theorem chainIn_column {n : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) {lo top : ℝ}
    (hbase : BaseStepStmt B lo top) {X : Set (F × ℝ)}
    (hXint : ∀ q ∈ X, q.1 ∈ interior (convexHull ℝ (range ⇑B)))
    (hXlo : ∀ q ∈ X, lo < q.2) (hXtop : ∀ q ∈ X, q.2 ≤ top)
    {N : ℕ} {Y : ℕ → Set (F × ℝ)} {dim : ℕ → ℕ} {c : ∀ k, Fin (dim k + 2) → F × ℝ}
    (hseq : IsSunnySeq N Y dim c) (hY0 : Y 0 = X) {pt : F × ℝ} (hYN : Y N = {pt})
    (hpoly : ∀ k ≤ N, IsNonverticalPoly (convexHull ℝ (range ⇑B)) (Y k)) :
    ChainIn (colP (⇑B) lo top) (colP (⇑B) lo top) X := by
  set Q := convexHull ℝ (range ⇑B) with hQdef
  set P := colP (⇑B) lo top with hPdef
  have hYX : ∀ k ≤ N, Y k ⊆ X := fun k hk => hY0 ▸ hseq.antitone (Nat.zero_le k) hk
  have hXc : IsClosed X := hY0 ▸ (hpoly 0 (Nat.zero_le N)).isCompact.isClosed
  have hptX : pt ∈ X := hYX N le_rfl (hYN ▸ rfl)
  have h12 := chainC_column_base B hXint hXlo hXtop hseq hY0 hYN hpoly
  -- part 3: the base (interface) and the arc
  have hpt := hXlo pt hptX
  set foot : F × ℝ := (pt.1, lo)
  have hseg := downAbove_singleton (lo := lo) hpt.le
  have hsegc : IsClosed (downAbove lo {pt}) := by
    rw [hseg]
    exact ((finite_range _).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hfootseg : foot ∈ downAbove lo {pt} := ⟨le_rfl, pt, rfl, rfl, hpt.le⟩
  have h3 : Relation.ReflTransGen (StepC P) (base Q lo ∪ (X ∪ downAbove lo {pt}))
      ({foot} ∪ (X ∪ downAbove lo {pt})) := by
    refine chainC_union_right (hbase pt.1 (hXint pt hptX)) (hXc.union hsegc) ?_
    rintro q ⟨hq | hq, hqb⟩
    · exact absurd hqb.2 (hXlo q hq).ne'
    · obtain ⟨-, p, rfl, hp1, -⟩ := hq
      exact Prod.ext hp1 hqb.2
  have hXseg : X ∩ downAbove lo {pt} ⊆ {pt} := by
    rintro q ⟨hqX, _, p, hp, hq1, hq2⟩
    rw [mem_singleton_iff] at hp
    rw [hp] at hq1 hq2
    by_contra hne
    have hqY : q ∉ Y N := by rw [hYN]; exact hne
    cases N with
    | zero => exact hqY (hY0 ▸ hqX)
    | succ k =>
      obtain ⟨j, hjk, hqj, hqj1⟩ := hseq.exists_removed (hY0 ▸ hqX) k hqY
      have := hseq.sunny j (Nat.lt_succ_of_le hjk) q hqj hqj1 pt
        (hseq.antitone (hjk.trans (Nat.le_succ k)) le_rfl (hYN ▸ rfl)) hq1.symm
      exact hne (Prod.ext hq1 (le_antisymm hq2 this))
  have h4 : StepC P (downAbove lo {pt} ∪ X) ({pt} ∪ X) := by
    rw [hseg]
    refine (stepC_arc B (hXint pt hptX) hpt (hXtop pt hptX)).union_right hXc ?_
    rw [← hseg]
    exact fun q hq => hXseg ⟨hq.1, hq.2⟩
  have e2 : {foot} ∪ (X ∪ downAbove lo {pt}) = downAbove lo {pt} ∪ X := by
    rw [Set.union_comm X, ← Set.union_assoc, Set.singleton_union, insert_eq_of_mem hfootseg]
  have e3 : {pt} ∪ X = X := by rw [Set.singleton_union, insert_eq_of_mem hptX]
  have hchain : Relation.ReflTransGen (StepC P) P X := by
    have := h12
    rw [Set.union_assoc] at this
    have h34 := h3.trans (e2 ▸ Relation.ReflTransGen.single h4)
    rw [e3] at h34
    exact this.trans h34
  exact chainIn_of_steps (chainIn_of_chainC hchain subset_rfl) (isCell_colP B lo top).isCompactPolyhedron

/-- `chainIn_column` in the exact form of the hypothesis of `collapseNbhd_of_chain`, for
the column `Q ×ˢ Icc lo top`. -/
theorem prismCollapseIn_chain_column {n : ℕ} (B : AffineBasis (Fin (n + 1)) ℝ F) {lo top : ℝ}
    (hbase : BaseStepStmt B lo top) {X : Set (F × ℝ)}
    (hXint : ∀ q ∈ X, q.1 ∈ interior (convexHull ℝ (range ⇑B)))
    (hXlo : ∀ q ∈ X, lo < q.2) (hXtop : ∀ q ∈ X, q.2 ≤ top)
    {N : ℕ} {Y : ℕ → Set (F × ℝ)} {dim : ℕ → ℕ} {c : ∀ k, Fin (dim k + 2) → F × ℝ}
    (hseq : IsSunnySeq N Y dim c) (hY0 : Y 0 = X) {pt : F × ℝ} (hYN : Y N = {pt})
    (hpoly : ∀ k ≤ N, IsNonverticalPoly (convexHull ℝ (range ⇑B)) (Y k)) :
    Relation.ReflTransGen
      (fun X' Y' => PrismCollapseIn (convexHull ℝ (range ⇑B) ×ˢ Icc lo top) X' Y' ∧
        IsCompactPolyhedron Y')
      (convexHull ℝ (range ⇑B) ×ˢ Icc lo top) X :=
  chainIn_column B hbase hXint hXlo hXtop hseq hY0 hYN hpoly

end Assembly

end L20Contact

end TopComb
