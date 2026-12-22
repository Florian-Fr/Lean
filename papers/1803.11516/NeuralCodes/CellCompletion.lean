module

public import NeuralCodes.ChainCertificate
public import NeuralCodes.CellSkeleton
public import NeuralCodes.CellWhitehead
public import NeuralCodes.CellRealization
public import NeuralCodes.RelativeCollapse

/-!
# Recognition by a finite enlargement

First find a complex which collapses onto the input. Keep its two-skeleton
and change the higher faces. Splittings in degrees two and three certify
the remaining homology conditions for a three-dimensional output.
-/

@[expose] public section

namespace NeuralCodes.Cells

open PreAbstractSimplicialComplex TopComb.SetChain

/-- There are no chains in degrees above the dimension bound. -/
theorem hZero_above {x : Rows} {d j : ℕ} (hs : sparseLists d x) (hj : d ≤ j) :
    HZero ℤ (augmented x) j := by
  intro z hz _
  have h : z = 0 := by
    ext s
    by_contra hn
    obtain ⟨he | he, hc⟩ := (supp_iff ℤ).mp hz s hn
    · simp [he] at hc
    have := face_bound _ _ hs _ he
    omega
  exact ⟨0, Submodule.zero_mem _, (map_zero _).trans h.symm⟩

/-- A finite expansion and a replacement of its higher faces, with two chain tests. -/
abbrev Certificate := Rows × Rows × (Table × Table) × (Table × Table)

def Check (x : Rows) (c : Certificate) : Prop :=
  CollapsesTo (listComplex c.1) (listComplex x) ∧
    (∀ s : Finset ℕ, s.card ≤ 3 → (s ∈ listComplex c.1 ↔ s ∈ listComplex c.2.1)) ∧
    sparseLists 4 c.2.1 ∧ Pass 2 c.2.1 c.2.2.1 ∧ Pass 3 c.2.1 c.2.2.2

open Primrec in
theorem check_prim : PrimrecRel Check :=
  (collapse_prim.comp (fst.comp snd) fst).and
    ((skeleton_prim.comp (fst.comp snd) (fst.comp (snd.comp snd))).and
    (((primrec_sparseLists 4).comp (fst.comp (snd.comp snd))).and
    (((pass_prim 2).comp (fst.comp (snd.comp snd)) (fst.comp (snd.comp (snd.comp snd)))).and
      ((pass_prim 3).comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp (snd.comp snd)))))))

/-- Every accepted output is contractible exactly when the input is simply connected. -/
theorem Check.correct {x : Rows} {c : Certificate} (h : Check x c) :
    IsContractible (listComplex c.2.1) ↔ Simple x := by
  obtain ⟨hc, hs, hd, h₂, h₃⟩ := h
  have he := (nonempty_homotopyEquiv_of_collapsesTo hc).some
  have hh : ∀ j, 2 ≤ j → HZero ℤ (augmented c.2.1) j := by
    intro j hj
    by_cases h : j = 2
    · subst j
      exact ((splitting_iff _ _).mpr ⟨_, h₂⟩).hZero
    by_cases h' : j = 3
    · subst j
      exact ((splitting_iff _ _).mpr ⟨_, h₃⟩).hZero
    exact hZero_above hd (by omega)
  unfold augmented at hh
  rw [contractible_iff_hZero, and_iff_left hh]
  exact ((he.simplyConnectedSpace_iff).trans (simple_skeleton hs)).symm

/-- No effectivity is required of the witnesses in this condition. -/
def Completion (x : Rows) : Prop :=
  ∃ y z : Rows, CollapsesTo (listComplex y) (listComplex x) ∧
    (∀ s : Finset ℕ, s.card ≤ 3 → (s ∈ listComplex y ↔ s ∈ listComplex z)) ∧
    sparseLists 4 z ∧ ∀ j, 1 ≤ j → HZero ℤ (augmented z) j

theorem Completion.certificate {x : Rows} (h : Completion x) : ∃ c, Check x c := by
  obtain ⟨y, z, hc, hs, hd, hz⟩ := h
  have hfin : (augmented z).Finite := by
    rw [← augmented_eq]
    exact Finset.finite_toSet _
  have aux (j : ℕ) (hj : 2 ≤ j) :=
    (splitting_iff j z).mp (splitting_of_hZero hfin (augmented_down z) hj
      (hz (j - 1) (by omega)) (hz j (by omega)))
  obtain ⟨a, ha⟩ := aux 2 le_rfl
  obtain ⟨b, hb⟩ := aux 3 (by decide)
  exact ⟨(y, z, a, b), hc, hs, hd, ha, hb⟩

end NeuralCodes.Cells
