module

public import TopComb.ZigzagDistance.Window
public import TopComb.PersistenceModules.Decomposition

/-!
# Local matching distance for multiparameter modules

Corollary 7 of arXiv:1903.08298. Restrict the canonical barcode on each positive
line to the portion inside a product of real intervals. The estimate also
allows a prescribed set of lines, for instance a normalized choice of slopes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set TopComb.PersistenceModules
open scoped ENNReal

universe u

namespace TopComb.ZigzagDistance

/-- Use the poset category on the parameter space. -/
local instance parameterCategory (d : ℕ) : SmallCategory (Fin d → ℝ) :=
  Preorder.smallCategory _

/-- A parametrized line with strictly positive coordinate slopes. -/
structure Slice (d : ℕ) where
  /-- Point on the line. -/
  offset : Fin d → ℝ
  /-- Direction. -/
  slope : Fin d → ℝ
  pos : ∀ i, 0 < slope i

namespace Slice

variable {d : ℕ} {k : Type u} [Field k] (L : Slice d)
  (M N : (Fin d → ℝ) ⥤ ModuleCat.{u} k)

/-- The coordinatewise monotone parametrization. -/
def path : ℝ →o (Fin d → ℝ) where
  toFun t i := L.offset i + t * L.slope i
  monotone' := fun _ _ h i => add_le_add_right (mul_le_mul_of_nonneg_right h (L.pos i).le) _

/-- A one-parameter slice of a persistence module. -/
abbrev along := L.path.monotone.functor ⋙ M

/-- Weight of the line. In positive finite dimension the infimum is a minimum. -/
def weight : ℝ≥0∞ := ⨅ i, ENNReal.ofReal (L.slope i)

/-- The portion of a line in the product of intervals `W`. -/
def sectionSet (W : Fin d → Set ℝ) := {t | ∀ i, L.path t i ∈ W i}

theorem section_connected {W : Fin d → Set ℝ} (h : ∀ i, (W i).OrdConnected) :
    (L.sectionSet W).OrdConnected := by
  refine ⟨fun _ ha _ hb _ ht i => ?_⟩
  exact (h i).out (ha i) (hb i) ⟨L.path.monotone ht.1 i, L.path.monotone ht.2 i⟩

theorem along_finite [IsPointwiseFinite M] : IsPointwiseFinite (L.along M) :=
  fun t => ‹IsPointwiseFinite M› (L.path t)

theorem along_connected [IsPointwiseFinite M] :
    ∀ i, (barcode (L.along M) i).OrdConnected := by
  have := L.along_finite M
  exact (intervalDecomposition _).ordConnected

/-- Equation (2) of arXiv:1903.08298. -/
theorem line_distance [IsPointwiseFinite M] [IsPointwiseFinite N]
    {W : Fin d → Set ℝ} (h : ∀ i, (W i).OrdConnected) :
    bottleneckDist (cut (barcode (L.along M)) (L.sectionSet W))
      (cut (barcode (L.along N)) (L.sectionSet W)) ≤
      bottleneckDist (barcode (L.along M)) (barcode (L.along N)) :=
  bottleneck_cut (L.along_connected M) (L.along_connected N) (L.section_connected h)

/-- The local bars describe the restriction of the module to the line inside the box. -/
def localDecomposition [IsPointwiseFinite M] (W : Fin d → Set ℝ)
    {Q : Type} [PartialOrder Q] (f : Q ⥤ ℝ) (hf : ∀ q, f.obj q ∈ L.sectionSet W) :
    IntervalDecomposition (f ⋙ L.along M)
      (fun i => f.obj ⁻¹' cut (barcode (L.along M)) (L.sectionSet W) i) := by
  have := L.along_finite M
  have he (i) : f.obj ⁻¹' cut (barcode (L.along M)) (L.sectionSet W) i =
      f.obj ⁻¹' barcode (L.along M) i :=
    Set.ext fun q => ⟨fun h => h.1, fun h => ⟨h, hf q⟩⟩
  simp only [he]
  exact pullback f (intervalDecomposition (L.along M))

end Slice

variable {d : ℕ} {k : Type u} [Field k] (M N : (Fin d → ℝ) ⥤ ModuleCat.{u} k)

/-- Weighted supremum over the chosen positive lines. -/
def matching (lines : Set (Slice d)) : ℝ≥0∞ :=
  ⨆ L ∈ lines, L.weight * bottleneckDist (barcode (L.along M)) (barcode (L.along N))

/-- Weighted supremum with each line restricted to the box. -/
def localMatching (lines : Set (Slice d)) (W : Fin d → Set ℝ) : ℝ≥0∞ :=
  ⨆ L ∈ lines, L.weight * bottleneckDist (cut (barcode (L.along M)) (L.sectionSet W))
    (cut (barcode (L.along N)) (L.sectionSet W))

/-- Corollary 7 of arXiv:1903.08298. Taking `lines = Set.univ` uses every positive line. -/
theorem localMatching_le [IsPointwiseFinite M] [IsPointwiseFinite N]
    (lines : Set (Slice d)) {W : Fin d → Set ℝ} (h : ∀ i, (W i).OrdConnected) :
    localMatching M N lines W ≤ matching M N lines :=
  iSup_mono fun L => iSup_mono fun _ => mul_le_mul_right (L.line_distance M N h) _

/-- Corollary 7 for any given line diagrams, allowing arbitrary
multiplicities and arbitrary dimensions of the component spaces. -/
theorem localMatching_given {A B : Slice d → Type*}
    {U : ∀ L, A L → Set ℝ} {V : ∀ L, B L → Set ℝ}
    (D : ∀ L : Slice d, IntervalDecomposition (L.along M) (U L))
    (E : ∀ L : Slice d, IntervalDecomposition (L.along N) (V L))
    (lines : Set (Slice d)) {W : Fin d → Set ℝ} (h : ∀ i, (W i).OrdConnected) :
    (⨆ L ∈ lines, L.weight * bottleneckDist (cut (U L) (L.sectionSet W))
      (cut (V L) (L.sectionSet W))) ≤
      ⨆ L ∈ lines, L.weight * bottleneckDist (U L) (V L) :=
  iSup_mono fun L => iSup_mono fun _ => mul_le_mul_right
    (bottleneck_cut (D L).ordConnected (E L).ordConnected (L.section_connected h)) _

end TopComb.ZigzagDistance
