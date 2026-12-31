import RandomThresholds.PruningCapNullWitness

/-! Consume the geometric short-word compression hypothesis, not
a separate ad hoc cap compression assumption. The resulting finite
actual chart transports the null class of every touched permitted cap. -/
namespace RandomThresholds.Pruning
open TriComplex AbstractSimplicialComplex LocalGlobal TopComb
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)
variable {r b : ℕ}
variable {γ : WeakDrawnCircle (multiCapComplex (shortNullCap (K:=X.barycentric) r)) b}
variable (d : WeakDrawnDisk γ)

/-- Precise geometric compression interface: each short genuine null
original word admits a typed null witness in a chart of additive
vertex cost O(length+1). This is the output needed from the entropy
argument on minimum actual support. -/
def ShortWordCompression (r C : ℕ) : Prop :=
  ∀ (a : V) (w : List (Dart E)), w.length ≤ r → X.PathRel a a w [] →
    ∃ A : Finset V, A.card ≤ C*(w.length+1) ∧
      Nonempty (CompressedWord (X:=X) a w A)

structure CappedDiskChart (C : ℕ) where
  support : Finset V
  bound : support.card ≤ 3*d.domain.area*(C*(r+1)+3*(r+1))
  base : ∀ x ∈ touchedBase d, X.cellVertices x ⊆ support
  rim : ∀ c ∈ touchedCaps d, capRim X c.val ⊆ support
  capNull : ∀ c (hc : c ∈ touchedCaps d),
    (X.vertexChart support).liftClass (chartCircle X c.val support (rim c hc)).edgeLoop =
      WordClass.id ((X.vertexChart support).anchor ((chartCircle X c.val support (rim c hc)).vertex 0))

theorem cappedDiskChart_of_compression (C : ℕ) (compress : ShortWordCompression X r C) :
    Nonempty (CappedDiskChart X d C) := by
  classical
  let ok := fun c : {c : CapIndex X.barycentric // shortNullCap r c} =>
    fun A : Finset V => Nonempty (CompressedWord (X:=X) (chosenRimWord X c.val).ambientBase (chosenRimWord X c.val).ambientWord A)
  have hs (c : {c : CapIndex X.barycentric // shortNullCap r c}) :
      ∃ A, ok c A ∧ A.card ≤ C*(r+1) := by
    let R := chosenRimWord X c.val
    have hl : R.ambientWord.length ≤ r := R.ambientLength.trans c.2.1
    obtain ⟨A,hA,hB⟩ := compress R.ambientBase R.ambientWord hl (R.ambientNull c.2.2)
    exact ⟨A,hB,hA.trans (Nat.mul_le_mul_left C (by omega))⟩
  obtain ⟨U,hU,hbase,hcaps⟩ := chart_support_of_caps X d C ok hs
  let rim : ∀ c ∈ touchedCaps d, capRim X c.val ⊆ U :=
    fun c hc => by obtain ⟨A,hA,hok,hR⟩ := hcaps c hc; exact hR
  refine ⟨⟨U,hU,hbase,rim,?_⟩⟩
  intro c hc
  obtain ⟨A,hA,⟨B⟩,hR⟩ := hcaps c hc
  exact (chosenRimWord X c.val).chartNull B hA (rim c hc)

#print axioms cappedDiskChart_of_compression
end
end RandomThresholds.Pruning
