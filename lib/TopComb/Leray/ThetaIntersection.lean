module

public import TopComb.Leray.ThetaNumber

/-!
# The theta-number of an intersection

The theta-number of Bıyıkoğlu and Civan is subadditive under intersections of complexes:
`θ(⋂ Sⱼ) ≤ ∑ θ(Sⱼ)`. This is the analogue of the inequality of Kalai and Meshulam for Leray numbers.

* `TopComb.Leray.ThetaLE.inter`: the case of two complexes;
* `TopComb.Leray.thetaNumber_iInter_le_sum`: the case of a finite family.

## References

* S. Selvaraja, *Collapsibility of Vietoris–Rips complexes of hypercube graphs in codimension two*,
  arXiv:2611.20820, Proposition 2.5.
-/

@[expose] public section

noncomputable section

open Finset TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*} [DecidableEq α] {S T : Set (Finset α)}

/-- **Subadditivity of the theta-number**: if `θ(S) ≤ a` and `θ(T) ≤ b`, then `θ(S ∩ T) ≤ a + b`
(Proposition 2.5 of arXiv:2611.20820 for two complexes). -/
theorem ThetaLE.inter {a b : ℕ} (hS : IsLowerSet S) (hT : IsLowerSet T) (h : ThetaLE a S)
    (h' : ThetaLE b T) : ThetaLE (a + b) (S ∩ T) := by
  induction h generalizing T with
  | simplex a τ =>
    convert (h'.induced hT τ).mono (Nat.le_add_left b a) using 1
    exact Set.inter_comm _ _
  | @step a S v hv hc _ _ ih1 ih2 =>
    have h1 := ih1 (isLowerSet_vertexDeletion hS) hT h'
    by_cases hvT : {v} ∈ T
    · have h2 := ih2 (isLowerSet_link hS _) (isLowerSet_link hT _) (h'.link hT hvT)
      have e1 : vertexDeletion (S ∩ T) v = vertexDeletion S v ∩ T := by
        ext s
        simp only [mem_vertexDeletion, Set.mem_inter_iff]
        tauto
      have e2 : Leray.link (S ∩ T) {v} = Leray.link S {v} ∩ Leray.link T {v} := by
        ext s
        simp only [mem_link, Set.mem_inter_iff]
        tauto
      exact .of_vertex (hS.inter hT) ⟨hv, hvT⟩ (by omega) (e1 ▸ h1) (e2 ▸ h2)
    · convert h1 using 1
      ext s
      simp only [mem_vertexDeletion, Set.mem_inter_iff]
      exact ⟨fun h => ⟨⟨h.1, fun hs => hvT (hT (singleton_subset_iff.2 hs) h.2)⟩, h.2⟩,
        fun h => ⟨h.1.1, h.2⟩⟩

theorem thetaNumber_inter_le (hS : IsLowerSet S) (hT : IsLowerSet T) :
    thetaNumber (S ∩ T) ≤ thetaNumber S + thetaNumber T := by
  by_cases h1 : thetaNumber S = ⊤
  · simp [h1]
  by_cases h2 : thetaNumber T = ⊤
  · simp [h2]
  obtain ⟨a, ha, hac⟩ := exists_thetaNumber_eq h1
  obtain ⟨b, hb, hbc⟩ := exists_thetaNumber_eq h2
  rw [ha, hb]
  exact_mod_cast thetaNumber_le_iff.2 (hac.inter hS hT hbc)

/-- **Subadditivity of the theta-number** for a finite nonempty family of complexes: `θ(⋂ Sⱼ)` is at
most `∑ θ(Sⱼ)` (Proposition 2.5 of arXiv:2611.20820). -/
theorem thetaNumber_iInter_le_sum {ι : Type*} [Fintype ι] [Nonempty ι] (S : ι → Set (Finset α))
    (hS : ∀ j, IsLowerSet (S j)) : thetaNumber (⋂ j, S j) ≤ ∑ j, thetaNumber (S j) := by
  classical
  suffices key : ∀ J : Finset ι, J.Nonempty →
      thetaNumber (⋂ j ∈ J, S j) ≤ ∑ j ∈ J, thetaNumber (S j) by
    simpa using key univ univ_nonempty
  intro J hJ
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton j => simp
  | cons j J hj _ ih =>
    rw [sum_cons, cons_eq_insert, set_biInter_insert]
    exact (thetaNumber_inter_le (hS j) (isLowerSet_iInter₂ fun i _ => hS i)).trans
      (add_le_add_right ih _)

end TopComb.Leray
