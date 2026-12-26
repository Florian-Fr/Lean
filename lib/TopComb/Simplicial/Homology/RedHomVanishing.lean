module

public import TopComb.Simplicial.Homology.Join
public import TopComb.Simplicial.OrientedChains

/-!
# Vanishing reduced homology

* `TopComb.subsingleton_redHom_iff`: the reduced homology module `H̃_d(S; R)` is zero if and only if
  every cycle in this degree is a boundary, in the sense of `TopComb.SetChain.Acyc`. The condition
  `TopComb.SetChain.HZero R S d` is the same as `Acyc R S (d + 1)`, by
  `TopComb.SetChain.hZero_iff_acyc`.
-/

public section

namespace TopComb

/-- The reduced homology in degree `d` is zero if and only if every cycle whose faces have `d + 1`
vertices is a boundary. -/
theorem subsingleton_redHom_iff {ι R : Type*} [CommRing R] [LinearOrder ι] {S : Set (Finset ι)}
    {d : ℕ} : Subsingleton (SetChain.RedHom R S d) ↔ SetChain.Acyc R S (d + 1) := by
  constructor
  · intro h z hz hbz
    obtain ⟨y, hy, hby⟩ := SetChain.homClass_eq_zero_iff.1
      (Subsingleton.elim (SetChain.homClass R S d ⟨z, hz, hbz⟩) 0)
    exact ⟨y, hy, hby⟩
  · refine fun h => subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨⟨z, hz, hbz⟩, rfl⟩ := SetChain.homClass_surjective d x
    obtain ⟨y, hy, hby⟩ := h z hz hbz
    exact SetChain.homClass_eq_zero_iff.2 ⟨y, hy, hby⟩

end TopComb
