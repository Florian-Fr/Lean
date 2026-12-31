import RandomThresholds.PlanarEnumerationLMTwoPoleWitness
namespace RandomThresholds.PlanarEnumeration
open Finset
open scoped Classical
noncomputable section

/-- The bare triangular disk has exactly two true triangle tests under
the two-pole construction. On four distinct labels this is the
zero-interior witness. -/
def lmBareTwoPoleFaces : Finset (Finset (Fin 4)) := {{0,2,3},{1,2,3}}

theorem lmBareTwoPoleFaces_card : lmBareTwoPoleFaces.card=2 := by decide

theorem lmBareTwoPoleFaces_strict
    (W : Finset (Fin 4)) (h0 : 0∈W) (h1 : 1∈W) (h2 : 2∈W)
    (T : Finset (Finset (Fin 4))) (hT : T⊆lmBareTwoPoleFaces)
    (hTW : ∀ f∈T, f⊆W) :
    T.card≤2*(W.card-3) ∧
      (T.card=2*(W.card-3) →
        (W={0,1,2} ∧ T=∅) ∨ (W=Finset.univ ∧ T=lmBareTwoPoleFaces)) := by
  have hW0 : ({0,1,2}:Finset (Fin 4))⊆W := by simp [insert_subset_iff,h0,h1,h2]
  have hW3 : 3≤W.card := (by decide : 3≤({0,1,2}:Finset (Fin 4)).card).trans (card_le_card hW0)
  have hW4 : W.card≤4 := by exact (card_le_card (subset_univ W)).trans (by decide)
  have hTc := card_le_card hT
  rw [lmBareTwoPoleFaces_card] at hTc
  by_cases h3 : 3∈W
  · have hfull : W=Finset.univ := by
      apply eq_univ_of_forall
      intro v
      fin_cases v <;> assumption
    have hcard : W.card=4 := by rw [hfull,card_univ]; decide
    refine ⟨by omega,fun he => Or.inr ⟨hfull,eq_of_subset_of_card_le hT ?_⟩⟩
    rw [lmBareTwoPoleFaces_card]
    omega
  · have hsubset : W⊆{0,1,2} := by
      intro v hv
      fin_cases v <;> simp_all
    have hW : W={0,1,2} := subset_antisymm hsubset hW0
    have hT0 : T=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro f hf
      have hh := hT hf
      simp [lmBareTwoPoleFaces] at hh
      have hmem : (3:Fin 4)∈f := by rcases hh with rfl|rfl <;> decide
      exact h3 (hTW f hf hmem)
    exact ⟨by simp [hT0],fun _ => Or.inl ⟨hW,hT0⟩⟩

#print axioms lmBareTwoPoleFaces_strict
end
end RandomThresholds.PlanarEnumeration
