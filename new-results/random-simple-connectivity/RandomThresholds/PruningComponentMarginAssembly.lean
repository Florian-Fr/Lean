import RandomThresholds.PruningIndexedCleanFamily
import RandomThresholds.PruningComponentMargin

/-! Combine per-active-component genuine clean disk families and
exact local bounds into the actual global geometric margin, allowing
empty local families and empty total leaf budget. -/
namespace RandomThresholds.Pruning
open Finset TriComplex
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F] [Nonempty E]
variable (X : TriComplex V E F) {M : ℕ} (A : ActiveConfig X M) (L r : ℕ)

noncomputable local instance : Finite (ActiveY X A).NormalVertex :=
  Finite.of_surjective (Quotient.mk (ActiveY X A).linkSetoid) Quotient.mk_surjective
noncomputable local instance : Finite (ActiveComponent X A) :=
  Finite.of_surjective (ActiveY X A).normalize.componentVertex (by
    intro c
    obtain ⟨v⟩ := (ActiveY X A).normalize.component_nonempty c
    exact ⟨v.1,v.2⟩)
noncomputable local instance : Fintype (ActiveComponent X A) := Fintype.ofFinite _

abbrev ActiveIndex := {c : ActiveComponent X A // c∈activeComponents X A}

structure ComponentDiskSupply where
  J : ActiveIndex X A → Type
  finite : ∀ c, Fintype (J c)
  disks : ∀ c, IndexedCleanDisks (J:=J c) X A L
  contained : ∀ c j, (disks c).disk j⊆terminalFaceLabels X c.1
  localSparsity : ∀ c∈activeComponents X A, componentEdges X A c≤4*componentVertices X A c
  localMargin : ∀ c : ActiveIndex X A, c.1∉smallClosedComponents X A →
    componentVertices X A c.1≤r*(componentFreeEdges X A c.1).card ∨
    componentVertices X A c.1≤r*@Fintype.card (J c) (finite c)

variable {X A L r} (C : ComponentDiskSupply X A L r)
attribute [instance] ComponentDiskSupply.finite

def ComponentDiskSupply.allDisks : IndexedCleanDisks (J:=Sigma C.J) X A L where
  patch j := (C.disks j.1).patch j.2
  faceInj j := (C.disks j.1).faceInj j.2
  edgeInj j := (C.disks j.1).edgeInj j.2
  edgesOld j := (C.disks j.1).edgesOld j.2
  diskOld j := (C.disks j.1).diskOld j.2
  disk j := (C.disks j.1).disk j.2
  disk_spec j := (C.disks j.1).disk_spec j.2
  disjoint := by
    rintro ⟨i,a⟩ ⟨j,b⟩ hn
    by_cases hij : i=j
    · subst j
      exact (C.disks i).disjoint a b (fun he=>hn (by rw [he]))
    · have hne : i.1≠j.1 := fun he=>hij (Subtype.ext he)
      exact Finset.disjoint_left.mpr (fun _ hf hg => Finset.disjoint_left.mp (terminalFaceLabels_disjoint X A i.1 j.1 hne) (C.contained i a hf) (C.contained j b hg))
  size j := (C.disks j.1).size j.2
  three j := (C.disks j.1).three j.2
  connected j := (C.disks j.1).connected j.2
  internal j := (C.disks j.1).internal j.2
  active j := (C.disks j.1).active j.2

def ComponentDiskSupply.leafCount (c : ActiveComponent X A) : ℕ := by
  classical
  exact if hc : c∈activeComponents X A then Fintype.card (C.J ⟨c,hc⟩) else 0

theorem ComponentDiskSupply.sum_leafCount :
    (∑ c∈activeComponents X A,C.leafCount c)=Fintype.card (Sigma C.J) := by
  classical
  rw [Fintype.card_sigma]
  rw [← sum_attach]
  apply sum_congr rfl
  intro c _
  simp [ComponentDiskSupply.leafCount,c.2]

include C in
theorem ComponentDiskSupply.margin : Nonempty (GeometricComponentMargin X A L r) := by
  classical
  have hlocal (c : ActiveComponent X A) (hc : c∈activeComponents X A)
      (hs : c∉smallClosedComponents X A) :
      componentVertices X A c ≤ r*(componentFreeEdges X A c).card ∨
      componentVertices X A c ≤ r*C.leafCount c := by
    simpa [ComponentDiskSupply.leafCount,hc] using C.localMargin ⟨c,hc⟩ hs
  by_cases hne : Nonempty (Sigma C.J)
  · let := hne
    obtain ⟨D,hD⟩ := C.allDisks.goodFamily
    exact ⟨⟨some D,C.leafCount,by rw [C.sum_leafCount]; exact hD.ge,
      C.localSparsity,hlocal⟩⟩
  · have hz : Fintype.card (Sigma C.J)=0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
    exact ⟨⟨none,C.leafCount,by rw [C.sum_leafCount,hz]; exact Nat.zero_le _,C.localSparsity,hlocal⟩⟩

#print axioms ComponentDiskSupply.margin
end
end RandomThresholds.Pruning
