module

public import TopComb.ShortIE.Coordinates
public import TopComb.CohenMacaulay.SubspaceLattice
public import Mathlib.Data.ZMod.Basic

/-! # Counting subspaces of a binary vector space

For Theorem 1.2 of arXiv:1207.2591 it suffices to keep the field
fixed and vary the even ambient dimension `2k`. There are between
`2^(k²)` and `2^(k² + 2k)` subspaces, counting the zero subspace.
-/

@[expose] public section
noncomputable section
namespace TopComb.ShortIE

open Finset Module

/-- Binary vector space of even dimension. -/
abbrev Binary (k : ℕ) := Fin (2*k) → ZMod 2

/-- The lattice of all subspaces. -/
abbrev Spaces (k : ℕ) := Submodule (ZMod 2) (Binary k)

theorem binary_dim (k : ℕ) : finrank (ZMod 2) (Binary k) = 2*k := by simp [Binary]

theorem field_card : Nat.card (ZMod 2) = 2 := by
  rw [Nat.card_eq_fintype_card,ZMod.card]

variable {k : ℕ}

theorem binary_complements {U W : Spaces k} (h : IsCompl U W) :
    Nat.card {R : Spaces k // IsCompl U R} =
      2 ^ (finrank (ZMod 2) U * finrank (ZMod 2) W) := by
  rw [natCard_isCompl h,field_card]

theorem count_lower (k : ℕ) : 2^(k^2) ≤ Nat.card (Spaces k) := by
  obtain ⟨U,hu⟩ := half_dimension (Pi.basisFun (ZMod 2) (Fin (2*k)))
  obtain ⟨W,hw⟩ := U.exists_isCompl
  have h := Submodule.finrank_add_eq_of_isCompl hw
  rw [hu,binary_dim] at h
  have hv : finrank (ZMod 2) W = k := by omega
  have h' := binary_complements hw
  rw [hu,hv,← sq] at h'
  rw [← h']
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem count_upper (k : ℕ) : Nat.card (Spaces k) ≤ 2^(k^2+2*k) := by
  classical
  let := Fintype.ofFinite (Spaces k)
  let b := Pi.basisFun (ZMod 2) (Fin (2*k))
  let C (S : Finset (Fin (2*k))) : Finset (Spaces k) :=
    univ.filter (fun W => IsCompl (coordinate b S) W)
  have hu : (univ : Finset (Spaces k)) ⊆ univ.biUnion C := by
    intro W _
    obtain ⟨S,hs⟩ := coordinate_complement b W
    exact mem_biUnion.mpr ⟨S,mem_univ _,mem_filter.mpr ⟨mem_univ _,hs.symm⟩⟩
  have hc (S : Finset (Fin (2*k))) : #(C S) ≤ 2^(k^2) := by
    obtain ⟨W,hw⟩ := (coordinate b S).exists_isCompl
    have h := Submodule.finrank_add_eq_of_isCompl hw
    rw [binary_dim] at h
    have he := binary_complements hw
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at he
    unfold C
    rw [he]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [sq_nonneg ((finrank (ZMod 2) (coordinate b S) : ℤ) - k)]
  rw [Nat.card_eq_fintype_card,← card_univ]
  refine (card_le_card hu).trans (card_biUnion_le.trans
    ((sum_le_sum (fun S _ => hc S)).trans ?_))
  simp [pow_add,mul_comm]

end TopComb.ShortIE
