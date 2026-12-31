import RandomThresholds.LocalGlobalCapInclusion
import RandomThresholds.LocalGlobalChartRange
import RandomThresholds.PruningWitnessedCap

/-! A restricted ambient cap family needs compressed witnesses only
for its permitted caps. We embed its actual disk into the already
verified larger cap target solely to reuse the finite chart
machinery; no compression hypothesis for globally null ambient
loops is used. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex RandomThresholds.TriComplex RandomThresholds.Pruning Finset
noncomputable section
set_option linter.unusedSectionVars false

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F) (r C : ℕ)

variable {X r C}
local notation "S" => WitnessedCap X r C
local notation "T" => shortNullCap (K:=X.barycentric) r

theorem witnessedInclusion : ∀ c : CapIndex X.barycentric, S c→T c := fun _ h => ⟨h.1,witnessedCap_null h⟩

variable {b : ℕ} {γ : WeakDrawnCircle (multiCapComplex (WitnessedCap X r C)) b} (d : WeakDrawnDisk γ)

abbrev witnessedOldDisk : WeakDrawnDisk (γ.map (includeCapVertex_simplicial (witnessedInclusion (X:=X) (r:=r) (C:=C)))) := d.map (includeCapVertex_simplicial (witnessedInclusion (X:=X) (r:=r) (C:=C)))

theorem witnessedOldDisk_touched (c : {c : CapIndex X.barycentric // T c})
    (hc : c∈touchedCaps (witnessedOldDisk d)) : S c.val := by
  classical
  let : DecidableEq {c : CapIndex X.barycentric // T c} := Classical.decEq _
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hc
  cases H : d.vertexMap v with
  | inl x =>
    simp [witnessedOldDisk,WeakDrawnDisk.map,Function.comp_def,includeCapVertex,H,capOfVertex] at hv
  | inr x =>
    have he : c=includeCapIndex witnessedInclusion x.1 := by
      simpa [witnessedOldDisk,WeakDrawnDisk.map,Function.comp_def,includeCapVertex,H,capOfVertex] using hv
    rw [he]
    exact x.1.property

/-- Select a single actual bounded chart for every cap touched by a
drawing in the restricted ambient family. The larger cap target is
only used for the old chart data; no extra caps are selected. -/
theorem witnessedDiskChart : Nonempty (CappedDiskChart X (witnessedOldDisk d) C) := by
  classical
  let : DecidableEq {c : CapIndex X.barycentric // T c} := Classical.decEq _
  let dd := witnessedOldDisk d
  let ok (c : {c : CapIndex X.barycentric // T c}) (U : Finset V) : Prop :=
    ∀ W, U⊆W → ∃ hR : Pruning.capRim X c.val⊆W,
      (X.vertexChart W).liftClass (chartCircle X c.val W hR).edgeLoop =
        WordClass.id ((X.vertexChart W).anchor ((chartCircle X c.val W hR).vertex 0))
  have hs : ∀ c∈touchedCaps dd, ∃ U, U.card≤C*(r+1)+3*(r+1) ∧ ok c U := by
    intro c hc
    obtain ⟨A,hA,hnull⟩ := witnessedCap_chartNull (witnessedOldDisk_touched d c hc)
    exact ⟨A,by rw [Nat.add_mul] at hA; exact hA,hnull⟩
  let A : {c : CapIndex X.barycentric // T c} → Finset V :=
    fun c => if h : c∈touchedCaps dd then Classical.choose (hs c h) else ∅
  have hA (c : {c : CapIndex X.barycentric // T c}) (hc : c∈touchedCaps dd) :
      (A c).card≤C*(r+1)+3*(r+1) ∧ ok c (A c) := by
    unfold A
    rw [dite_eq_left hc]
    exact Classical.choose_spec (hs c hc)
  let U := touchedSupport dd X.cellVertices A
  have hU : U.card≤3*dd.domain.area*(C*(r+1)+3*(r+1)) := by
    apply (touchedSupport_card dd X.cellVertices A _ ?_ ?_).trans
    · exact Nat.mul_le_mul_right _ dd.domain.card_vertices_le_three_area
    · intro x _
      have h := cellVertices_card_le X x
      omega
    · exact fun c hc => (hA c hc).1
  have hbase : ∀ x∈touchedBase dd, X.cellVertices x⊆U :=
    fun x hx => touchedSupport_base dd X.cellVertices A hx
  have hcap (c : {c : CapIndex X.barycentric // T c}) (hc : c∈touchedCaps dd) :
      ∃ hR : Pruning.capRim X c.val⊆U, (X.vertexChart U).liftClass (chartCircle X c.val U hR).edgeLoop =
        WordClass.id ((X.vertexChart U).anchor ((chartCircle X c.val U hR).vertex 0)) :=
    (hA c hc).2 U (touchedSupport_cap dd X.cellVertices A hc)
  let hR (c : {c : CapIndex X.barycentric // T c}) (hc : c∈touchedCaps dd) : Pruning.capRim X c.val⊆U :=
    Classical.choose (hcap c hc)
  exact ⟨⟨U,hU,hbase,hR,fun c hc => Classical.choose_spec (hcap c hc)⟩⟩

end
end RandomThresholds.LocalGlobal
