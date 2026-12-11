module

public import TopologicalFLM.Rank

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Signed
open TopComb.Signed
variable {X : Type*} [InvolutiveNeg X]
def join (P : Finset X) : Label ↥P → X := Sum.elim Subtype.val (fun i => -i.val)

/-- Choose exactly one representative from each pair, retaining the exact vertex count. -/
theorem representatives {S : Set X} (hf : S.Finite) (hs : ∀ x ∈ S, -x ∈ S)
    (hn : ∀ x ∈ S, -x ≠ x) :
    ∃ P : Finset X, (↑P : Set X) ⊆ S ∧ range (join P) = S ∧ Function.Injective (join P) ∧
      2*P.card = S.ncard := by
  classical
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  let P := hf.toFinset.filter (fun x => x < -x)
  have mem (x) : x ∈ P ↔ x ∈ S ∧ x < -x := by simp [P]
  have sub : (↑P : Set X) ⊆ S := fun x hx => ((mem x).mp hx).1
  have dis (i j : ↥P) : i.val ≠ -j.val := by
    intro he
    have h1 := ((mem _).mp i.property).2
    have h2 := ((mem _).mp j.property).2
    rw [he,neg_neg] at h1
    exact h1.not_gt h2
  have he : range (join P) = S := by
    ext x
    constructor
    · rintro ⟨(i|i),rfl⟩
      · exact sub i.property
      · exact hs _ (sub i.property)
    · intro hx
      rcases lt_or_gt_of_ne (hn _ hx) with h|h
      · exact ⟨.inr ⟨-x,(mem _).mpr ⟨hs _ hx,by simpa⟩⟩,neg_neg _⟩
      · exact ⟨.inl ⟨x,(mem _).mpr ⟨hx,h⟩⟩,rfl⟩
  have hi : Function.Injective (join P) := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (dis i j h).elim
    · exact (dis j i h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (neg_injective h))
  refine ⟨P,sub,he,hi,?_⟩
  rw [← he,Set.ncard_range_of_injective hi]
  simp [Nat.card_eq_fintype_card,two_mul]
end Signed

end TopologicalFLM
