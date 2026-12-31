import RandomThresholds.ActualMergerWitness
import RandomThresholds.LowerChartFill
import RandomThresholds.PruningVertexChart
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open TriComplex AbstractSimplicialComplex

theorem chart_original_face_count {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (U : Finset (Fin n)) : Nat.card ((originalTriComplex K).ChartF U) ≤ U.card^3 := by
  let f (x : (originalTriComplex K).ChartF U) : {v // v ∈ U} × {v // v ∈ U} × {v // v ∈ U} :=
    (⟨x.1.val.1,x.2 0 false⟩,⟨x.1.val.2.1,x.2 1 false⟩,⟨x.1.val.2.2,x.2 2 true⟩)
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (congrArg (fun x => x.1.val) h)
      (Prod.ext (congrArg (fun x => x.2.1.val) h) (congrArg (fun x => x.2.2.val) h))
  calc
    _ ≤ Nat.card ({v // v ∈ U} × {v // v ∈ U} × {v // v ∈ U}) := Nat.card_le_card_of_injective f hf
    _ = U.card^3 := by simp [Nat.card_eq_fintype_card,pow_succ,mul_assoc]

/-- Original labels in the indicated class representatives. -/
def chartOriginalLabels {n : ℕ} (P : MergePartition (Fin n)) (U : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter (fun v => P.classLabel v ∈ U)

theorem chartOriginalLabels_bound {n : ℕ} (P : MergePartition (Fin n)) (U : Finset (Fin n))
    (L : ℕ) (hP : PartitionSmall L P) : (chartOriginalLabels P U).card ≤ U.card*L := by
  have hsub : chartOriginalLabels P U ⊆ U.biUnion P.block := by
    intro v hv
    have hu := (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨P.classLabel v,hu,
      (P.block_unique (P.block_mem v) (P.classLabel_mem v)).symm ▸ P.mem_block v⟩
  calc
    _ ≤ (U.biUnion P.block).card := card_le_card hsub
    _ ≤ ∑ v ∈ U,(P.block v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ U,L := sum_le_sum fun v _ => (hP _ (P.block_mem v)).le
    _ = _ := by simp

/-- Unlike flag simplicial-image charts, LM charts retain every original
trigon, even if its three folded edge identities agree with another trigon.
The bound counts original triples in the union of the selected classes. -/
theorem chart_lm_face_count {n : ℕ} (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
    (U : Finset (Fin n)) (L : ℕ) (hP : PartitionSmall L P) :
    Nat.card (((actualLMTriComplex Y).digonQuotient P.classLabel).ChartF U) ≤ (U.card*L)^3 := by
  let X := actualLMTriComplex Y
  let Q := X.digonQuotient P.classLabel
  let A := chartOriginalLabels P U
  have hh (x : Q.ChartF U) (i : Fin 3) :
      P.classLabel (X.start (X.boundary x.1.val i)) ∈ U := by
    rw [← X.trigon_start P.classLabel x.1 i]
    exact x.2 i (Q.boundary x.1 i).2
  let f (x : Q.ChartF U) : {v // v ∈ A} × {v // v ∈ A} × {v // v ∈ A} :=
    (⟨x.1.val.val.1,mem_filter.mpr ⟨mem_univ _,hh x 0⟩⟩,
      ⟨x.1.val.val.2.1,mem_filter.mpr ⟨mem_univ _,hh x 1⟩⟩,
      ⟨x.1.val.val.2.2,mem_filter.mpr ⟨mem_univ _,hh x 2⟩⟩)
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (congrArg (fun x => x.1.val) h)
      (Prod.ext (congrArg (fun x => x.2.1.val) h) (congrArg (fun x => x.2.2.val) h))
  calc
    _ ≤ Nat.card ({v // v ∈ A} × {v // v ∈ A} × {v // v ∈ A}) := Nat.card_le_card_of_injective f hf
    _ = A.card^3 := by simp [Nat.card_eq_fintype_card,pow_succ,mul_assoc]
    _ ≤ (U.card*L)^3 := Nat.pow_le_pow_left (chartOriginalLabels_bound P U L hP) 3

end RandomThresholds
