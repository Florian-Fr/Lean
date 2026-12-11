module

public import TopologicalFLM.CellularBetti
public import TopologicalFLM.InputVertexOrder
public import TopologicalFLM.FaceDimensionComparison

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb

open FieldMatrix TapeMachine.Bound
variable {F : Type} [Field F] [DecidableEq F]

/-- The basis-size computation agrees with singular cohomology for every valid full face list,
in any presentation order and with any injective labeling. -/
theorem normalized_betti {V : Type} [dec : DecidableEq V] {K : AbstractSimplicialComplex V}
    {e : V → Label} (he : Function.Injective e) {xs : Raw} (hl : Lists K e xs) (d : ℕ) :
    rank F (normalize xs) d = Module.finrank F (HF F K.Realization d) := by
  obtain ⟨ws,eq,full⟩ := hl.normalize he
  obtain ⟨ord,P⟩ := inputVertexOrder e he ws full (show Simple (labeled e ws) from by rw [eq];exact simple_norm xs)
  rw [← eq]
  change (basisFaces (F := F) (labeled e ws) d).length = _
  rw [basisFaces_map e he]
  have eqDec : dec = ord.toDecidableEq := Subsingleton.elim _ _
  rw [eqDec]
  exact @ordered_betti V F ord _ K ws P _ d

/-- An executable vector of all singular Betti numbers, padded by zero on lookup. -/
def bettiNumbers (F : Type) [Field F] [DecidableEq F] (xs : Raw) :=
  let s := normalize xs
  enum (dimension s+1) (rank F s)

theorem bettiNumbers_poly [Fintype F] [Wire F] (faith : Faithful F) : Poly (bettiNumbers F) :=
  poly_enum (dimension_poly.comp normalize_poly).inc (rank_poly faith (normalize_poly.comp left) right)

theorem finite_field_betti_program [Fintype F] : Poly (bettiNumbers F) := by
  let : Wire F := finiteWire F
  exact bettiNumbers_poly (finiteWire_faithful F)

theorem bettiNumbers_correct {V : Type} [DecidableEq V] {K : AbstractSimplicialComplex V}
    {e : V → Label} (he : Function.Injective e) {xs : Raw} (hl : Lists K e xs) (d : ℕ) :
    entry 0 (bettiNumbers F xs) d = Module.finrank F (HF F K.Realization d) := by
  rw [← normalized_betti he hl]
  by_cases hd : d < dimension (normalize xs)+1
  · exact entry_enum _ _ _ ⟨d,hd⟩
  · rw [(above_dimension (F := F) (normalize xs) d (by omega)).2.1]
    simp [entry,bettiNumbers,List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hd :
      (enum (dimension (normalize xs)+1) (rank F (normalize xs))).length ≤ d)]

theorem allTables_betti {V : Type} [DecidableEq V] {K : AbstractSimplicialComplex V}
    {e : V → Label} (he : Function.Injective e) {xs : Raw} (hl : Lists K e xs)
    (d : Fin ((allTables F xs).1+1)) :
    (entry [] (allTables F xs).2.1 d.val).length = Module.finrank F (HF F K.Realization d.val) := by
  change (entry [] (enum _ (basisFaces (F := F) (normalize xs))) d.val).length = _
  exact (congrArg List.length (entry_enum [] (dimension (normalize xs)+1) (basisFaces (F := F) (normalize xs))
    ⟨d.val,d.isLt⟩)).trans (normalized_betti he hl d.val)

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
