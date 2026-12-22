module

public import TopComb.BurnsideRing.Idempotents
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Connectedness of the integral Burnside spectrum

The connectedness criterion for solvability, after A. Dress, *A characterisation of solvable
groups*, Math. Z. 110 (1969).
The clopen subsets of the prime spectrum correspond to idempotents of the integral ring.
The mark at the trivial subgroup ensures that the spectrum is nonempty.
-/

@[expose] public section

open TopologicalSpace PrimeSpectrum

namespace TopComb.BurnsideRing

/-- A finite group is solvable exactly when the prime spectrum of its integral Burnside ring is
connected; the characterization of solvability after Dress (1969). -/
theorem isSolvable_iff_connected_spectrum {G : Type*} [Group G] [Finite G] :
    Group.IsSolvable G ↔ ConnectedSpace (PrimeSpectrum (BurnsideRing G)) := by
  let : Nontrivial (BurnsideRing G) := nontrivial_of_ne 0 1 fun h => by
    have hz := congrArg (mark (⊥ : Subgroup G)) h
    simp at hz
  let E := isIdempotentElemEquivClopens (R := BurnsideRing G)
  have hbot : (E.symm ⊥).val = 0 := by
    exact congrArg Subtype.val isIdempotentElemEquivClopens_symm_bot
  have htop : (E.symm ⊤).val = 1 := by
    exact congrArg Subtype.val isIdempotentElemEquivClopens_symm_top
  rw [isSolvable_iff_idempotents, connectedSpace_iff_clopen]
  constructor
  · refine fun H => ⟨inferInstance, fun U hU => ?_⟩
    let C : Clopens (PrimeSpectrum (BurnsideRing G)) := ⟨U, hU⟩
    rcases H _ (E.symm C).property with h | h
    · have hc : C = ⊥ := E.symm.injective (Subtype.ext (h.trans hbot.symm))
      left
      change (C : Set (PrimeSpectrum (BurnsideRing G))) = ∅
      rw [hc]
      rfl
    · have hc : C = ⊤ := E.symm.injective (Subtype.ext (h.trans htop.symm))
      right
      change (C : Set (PrimeSpectrum (BurnsideRing G))) = Set.univ
      rw [hc]
      rfl
  · rintro ⟨_, H⟩ e he
    let C := E ⟨e, he⟩
    have hv : (E.symm C).val = e := congrArg Subtype.val (E.symm_apply_apply ⟨e, he⟩)
    rcases H C C.isClopen with h | h
    · left
      rw [← hv, show C = ⊥ from Clopens.ext h, hbot]
    · right
      rw [← hv, show C = ⊤ from Clopens.ext h, htop]

end TopComb.BurnsideRing
