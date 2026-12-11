module

public import TopologicalFLM.VerifiedFaceAlgebra

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb
open FieldMatrix TapeMachine.Bound
variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F]

def dimensionStep (n : ℕ) (w : List V) := max n (w.length-1)
def dimension (s : Facets V) := s.foldl dimensionStep 0

omit [DecidableEq V] in
theorem dimension_le_iff (s : Facets V) (n k : ℕ) :
    s.foldl dimensionStep n ≤ k ↔ n ≤ k ∧ ∀ w ∈ s, w.length-1 ≤ k := by
  induction s generalizing n with
  | nil => simp
  | cons w s ih => rw [List.foldl_cons,ih];simp [dimensionStep,and_assoc]

omit [DecidableEq V] in
theorem dimension_poly [Wire V] : Poly (dimension (V := V)) := by
  have m : Poly (fun t : ℕ × List V => dimensionStep t.1 t.2) := by
    have h : Poly (fun t : ℕ × List V => t.2.length-1) := (BinaryMatrix.length_poly.comp right).minus (fixed 1)
    exact (left.chooseLE h h left).congr (by intro x;rw [dimensionStep,max_def])
  apply fold_poly [] m ident (fixed 0) var
  intro s i _
  rw [size_nat]
  exact (dimension_le_iff _ _ _).mpr ⟨Nat.zero_le _,fun w hw =>
    (Nat.sub_le ..).trans ((length_le w).trans (mem_le (List.mem_of_mem_take hw)))⟩

theorem above_dimension (s : Facets V) (d : ℕ) (hd : dimension s < d) :
    level s d = [] ∧ rank F s d = 0 ∧ Hspace F s d = ⊥ := by
  have hc := ((dimension_le_iff s 0 (dimension s)).mp le_rfl).2
  have emp : level s d = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw;obtain ⟨hm,hl⟩ := mem_level.mp hw;have := hc w hm;omega
  have hb : basisFaces (F := F) s d = [] := by
    apply List.length_eq_zero_iff.mp
    exact Nat.le_zero.mp ((select_rank _ _ _).trans (by change (level s d).length ≤ 0;simp [emp]))
  refine ⟨emp,by simp [rank,hb],?_⟩
  apply (basisFaces_spec (F := F) s d).1.symm.trans
  rw [hb,qspan,space_nil,Submodule.map_bot]
  rfl

/-- The dimension, all cohomology bases, and the tables for all pairs of possible input degrees. -/
def allTables (F : Type) [Field F] [DecidableEq F] (s : Raw) := let d := dimension (normalize s);(d,tables F (s,d))

theorem allTables_poly [Fintype F] [Wire F] (faith : Faithful F) : Poly (allTables F) := by
  have hd := dimension_poly.comp normalize_poly
  exact hd.pair ((tables_poly faith).comp (ident.pair hd))

theorem allTables_above (s : Raw) (d : ℕ) (hd : (allTables F s).1 < d) : Hspace F (normalize s) d = ⊥ :=
  (above_dimension _ _ hd).2.2

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
