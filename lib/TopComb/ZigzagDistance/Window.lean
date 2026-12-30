module

public import TopComb.ZigzagDistance.Decomposition

/-!
# Restriction of zigzag modules

Precomposition with a functor of index posets pulls back every summand.
For an interval of timestamps this gives the bars of Definition 1 and
equation (1) of arXiv:1903.08298. Empty summands are permitted.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.BoundaryZigzag
open scoped Classical

universe u

namespace TopComb.ZigzagDistance

variable {P : Type} [PartialOrder P] {τ : P → ℝ}
  {a b c : P} {S : Set P} {k : Type u} [Field k] {M : P ⥤ ModuleCat.{u} k}

variable {A B : Type*}

/-- Vertex support of a real interval of timestamps. -/
def trace (τ : P → ℝ) (w : Point) : Set P := τ ⁻¹' Set.Icc w.birth w.death

/-- Inclusion of the subposet of vertices in the window. -/
def includeWindow (τ : P → ℝ) (w : Point) : ↥(trace τ w) ⥤ P where
  obj p := p.val
  map f := homOfLE (leOfHom f : _ ≤ _)

/-- Restriction of a diagram to a range of timestamps. -/
abbrev localModule (τ : P → ℝ) (M : P ⥤ ModuleCat.{u} k) (w : Point) :=
  includeWindow τ w ⋙ M

/-- Real timestamp of a vertex in a window. -/
def localTime (τ : P → ℝ) (w : Point) (p : trace τ w) := τ p.val

omit [PartialOrder P] in
theorem trace_project (τ : P → ℝ) (w p : Point) :
    trace (localTime τ w) (p.project w) = (Subtype.val ⁻¹' trace τ p) := by
  ext x
  have hx : w.birth ≤ τ x.val ∧ τ x.val ≤ w.death := x.property
  simp only [trace, Point.project]
  constructor
  · exact fun h => ⟨(le_max_left _ _).trans h.1, h.2.trans (min_le_left _ _)⟩
  exact fun h => ⟨max_le h.1 ((min_le_right _ _).trans hx.1),
    le_min h.2 (hx.2.trans (le_max_right _ _))⟩

/-- Pulling back along a functor of index posets preserves interval bases. -/
def pullback {Q : Type} [PartialOrder Q] (f : Q ⥤ P) {J : A → Set P}
    (E : IntervalDecomposition M J) :
    IntervalDecomposition (f ⋙ M) (fun i => f.obj ⁻¹' J i) where
  basis p := E.basis (f.obj p)
  map_basis_of_mem h i hi ht := E.map_basis_of_mem (leOfHom (f.map (homOfLE h))) i hi ht
  map_basis_of_notMem h i hi ht := E.map_basis_of_notMem (leOfHom (f.map (homOfLE h))) i hi ht

/-- Equation (1) of arXiv:1903.08298. The clipped endpoints describe a
decomposition of the restricted zigzag. -/
def restricted {X : A → Point} (E : IntervalDecomposition M (fun i => trace τ (X i)))
    (w : Point) : IntervalDecomposition (localModule τ M w)
      (fun i => trace (localTime τ w) ((X i).project w)) := by
  simp only [trace_project]
  exact pullback (includeWindow τ w) E

variable {Q : Type} [PartialOrder Q] {σ : Q → ℝ} {N : Q ⥤ ModuleCat.{u} k}

/-- Theorem 2 of arXiv:1903.08298 for any two given diagrams, with no finiteness
restriction on the label sets or the vector spaces. -/
theorem restrict_diagrams {X : A → Point} {Y : B → Point}
    (E : IntervalDecomposition M (fun i => trace τ (X i)))
    (F : IntervalDecomposition N (fun i => trace σ (Y i))) (w : Point) :
    Nonempty (IntervalDecomposition (localModule τ M w)
      (fun i => trace (localTime τ w) ((X i).project w))) ∧
    Nonempty (IntervalDecomposition (localModule σ N w)
      (fun i => trace (localTime σ w) ((Y i).project w))) ∧
    distance (fun i => (X i).project w) (fun i => (Y i).project w) ≤ distance X Y :=
  ⟨⟨restricted E w⟩, ⟨restricted F w⟩, distance_project X Y w⟩

/-- The global diagram of a pointwise finite zigzag. -/
def Axis.diagram [Finite P] (h : Axis τ) (M : P ⥤ ModuleCat.{u} k)
    [IsPointwiseFinite M] : Barcode τ M :=
  Classical.choice (h.exists_barcode M)

/-- The diagram after clipping a barcode to the prescribed window. -/
def Barcode.localPoints (D : Barcode τ M) (w : Point) (i : D.Label) :=
  (D.point i).project w

/-- Theorem 2 of arXiv:1903.08298, using the diagrams of the two zigzags.
The orientations and the two sets of indices can be chosen independently. -/
theorem zigzag_distance [Finite P] [Finite Q] (h : Axis τ) (h' : Axis σ)
    (M : P ⥤ ModuleCat.{u} k) (N : Q ⥤ ModuleCat.{u} k)
    [IsPointwiseFinite M] [IsPointwiseFinite N] (w : Point) :
    distance ((h.diagram M).localPoints w) ((h'.diagram N).localPoints w) ≤
      distance (h.diagram M).point (h'.diagram N).point :=
  distance_project _ _ w

end TopComb.ZigzagDistance
