module

public import NeuralCodes.Basic
public import NeuralCodes.CellHomology
public import TopComb.Simplicial.Homology.Bridge
import TopComb.Connectivity.Bridge
import TopComb.Connectivity.CompactSubsets

/-!
# Contractibility from integral simplicial homology

For a simply connected realization, vanishing integral homology from degree
two onwards forces all homotopy groups to vanish by Hurewicz. The realization
has CW type, so Whitehead's theorem gives a contraction. Passing to the active
vertex set lets us apply this criterion to precomplexes on natural numbers.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb TopComb.SetChain

private theorem hZero_of_contractible_realization {α : Type} [LinearOrder α]
    (K : AbstractSimplicialComplex α) [ContractibleSpace K.Realization] (j : ℕ) (hj : 1 ≤ j) :
    HZero ℤ (cxFaces K) j := by
  cases j with
  | zero => omega
  | succ m =>
    exact (isZero_singularHomology_iff_hZero ℤ m).mp
      (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace _ _ (Nat.succ_ne_zero m))

/-- Whitehead's criterion in terms of simplicial chains on the faces of a complex. -/
theorem contractible_realization_iff {α : Type} [LinearOrder α]
    (K : AbstractSimplicialComplex α) :
    ContractibleSpace K.Realization ↔
      SimplyConnectedSpace K.Realization ∧ ∀ j, 2 ≤ j → HZero ℤ (cxFaces K) j := by
  constructor
  · intro hc
    exact ⟨inferInstance, fun j hj => hZero_of_contractible_realization K j (by omega)⟩
  · rintro ⟨hs, hz⟩
    let _ := K.realizationCWComplex
    obtain ⟨x⟩ := (inferInstance : Nonempty K.Realization)
    apply TauCeti.contractibleSpace_of_subsingleton_homotopyGroup x
    intro n
    have h : TopologicalSpace.IsConnBelow (n + 2) K.Realization := by
      apply isConnBelow_add_two_of_homology
      rintro (_ | m) hj _
      · omega
      exact (isZero_singularHomology_iff_hZero ℤ m).mpr (hz (m + 1) hj)
    exact ((TopologicalSpace.isConnBelow_iff _ _).mp h).2 x (n + 1) (Nat.lt_succ_self _)

/-- The criterion on arbitrary natural number labels, including unused labels. -/
theorem contractible_iff_hZero (K : PreAbstractSimplicialComplex ℕ) :
    IsContractible K ↔ SimplyConnectedSpace (Nerve.Poly K) ∧
      ∀ j, 2 ≤ j → HZero ℤ {s | s = ∅ ∨ s ∈ K} j := by
  let e : (PreCx.toCx K).Realization ≃ₜ Nerve.Poly K :=
    PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top K)
  rw [IsContractible, ← e.contractibleSpace_iff,
    ← e.toHomotopyEquiv.simplyConnectedSpace_iff, contractible_realization_iff]
  simp only [hZero_active]

/-- Contractibility also gives the vanishing of integral homology in degree one. -/
theorem hZero_of_contractible {K : PreAbstractSimplicialComplex ℕ} (h : IsContractible K)
    (j : ℕ) (hj : 1 ≤ j) : HZero ℤ {s | s = ∅ ∨ s ∈ K} j := by
  have : ContractibleSpace (PreCx.toCx K).Realization :=
    (PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top K)).contractibleSpace_iff.mpr h
  exact (hZero_active K j).mp (hZero_of_contractible_realization _ _ hj)

end NeuralCodes.Cells
