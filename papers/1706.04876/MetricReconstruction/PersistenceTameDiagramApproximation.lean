module

public import MetricReconstruction.PersistenceTameDiagramGrid
public import MetricReconstruction.PersistenceBottleneck

@[expose] public section

/-!
# Comparing finite barcode approximations

The approximation shifts add to the shift of an interleaving of the original
modules. The finite barcode matching theorem gives the corresponding
bottleneck bound for the finite approximations.
-/

noncomputable section

open CategoryTheory PaperLib.CategoryTheory CategoryTheory.Limits
open scoped NNReal ENNReal

namespace MetricReconstruction

variable {k : Type*} [Field k] {V W : ℝ≥0 ⥤ ModuleCat k}

/-- Bottleneck stability of finite barcode approximations, with the two
approximation shifts included in the error bound. -/
theorem persistenceBottleneckDistance_le_of_finite_approximants
    {A B : Type} [Finite A] [Finite B] (barsA : A → PersistenceBar)
    (barsB : B → PersistenceBar) (hA : ∀ a, (barsA a).death ≠ ⊤)
    (hB : ∀ b, (barsB b).death ≠ ⊤) {εA εB : ℝ≥0}
    (IA : Interleaving V (barModule k barsA) (zero_le : 0 ≤ εA))
    (IB : Interleaving W (barModule k barsB) (zero_le : 0 ≤ εB)) :
    persistenceBottleneckDistance barsA barsB ≤
      (εA : ℝ≥0∞) + interleavingDist (AddMonoidHom.id NNReal) monotone_id V W + εB := by
  let d := interleavingDist (AddMonoidHom.id NNReal) monotone_id (C := ModuleCat k)
  calc
    _ ≤ d (barModule k barsA) (barModule k barsB) :=
      persistenceBottleneckDistance_le_interleavingDist barsA barsB hA hB k
    _ ≤ d (barModule k barsA) W + d W (barModule k barsB) :=
      interleavingDist_triangle _ _ _ _ _
    _ ≤ (d (barModule k barsA) V + d V W) + d W (barModule k barsB) :=
      add_le_add (interleavingDist_triangle _ _ _ _ _) le_rfl
    _ ≤ _ := add_le_add
      (add_le_add (interleavingDist_le_of_interleaving (σ := AddMonoidHom.id NNReal) IA.symm) le_rfl)
      (interleavingDist_le_of_interleaving (σ := AddMonoidHom.id NNReal) IB)

/-- Two eventually zero q-tame modules admit finite barcode approximations
with controlled bottleneck distance and arbitrarily small approximation shifts. -/
theorem exists_finite_approximants_bottleneckDistance_le_of_qTame
    (hV : IsQTamePersistenceModule V) (hW : IsQTamePersistenceModule W)
    {LV LW : ℝ≥0}
    (hVzero : ∀ t : ℝ≥0, LV ≤ t → IsZero (V.obj t))
    (hWzero : ∀ t : ℝ≥0, LW ≤ t → IsZero (W.obj t))
    {εA εB : ℝ≥0} (hεA : 0 < εA) (hεB : 0 < εB) :
    ∃ (A B : Type) (_ : Finite A) (_ : Finite B) (barsA : A → PersistenceBar)
      (barsB : B → PersistenceBar),
      (∀ a, (barsA a).death ≠ ⊤) ∧ (∀ b, (barsB b).death ≠ ⊤) ∧
      Nonempty (Interleaving V (barModule k barsA) (zero_le : 0 ≤ εA)) ∧
      Nonempty (Interleaving W (barModule k barsB) (zero_le : 0 ≤ εB)) ∧
      persistenceBottleneckDistance barsA barsB ≤
        (εA : ℝ≥0∞) + interleavingDist (AddMonoidHom.id NNReal) monotone_id V W + εB := by
  obtain ⟨A, hA, barsA, hAfin, ⟨IA⟩⟩ := hV.exists_interleaving_finiteBarcode hVzero hεA
  obtain ⟨B, hB, barsB, hBfin, ⟨IB⟩⟩ := hW.exists_interleaving_finiteBarcode hWzero hεB
  exact ⟨A, B, hA, hB, barsA, barsB, hAfin, hBfin, ⟨IA⟩, ⟨IB⟩,
    persistenceBottleneckDistance_le_of_finite_approximants barsA barsB hAfin hBfin IA IB⟩

end MetricReconstruction
