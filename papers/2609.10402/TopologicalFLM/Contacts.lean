module

public import TopologicalFLM.Rank
public import TopologicalFLM.Projective

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

open Examples Signed

/-- The extremal witness has both same-sign and opposite-sign contacts. -/
theorem signed_contacts {I : Type*} [Fintype I] [Nonempty I] (d : ℕ) (S : I → Set (Sphere d))
    (ho : ∀ i, IsClosed (S i)) (hc : ∀ x, ∃ i, x ∈ S i ∨ -x ∈ S i)
    (hd : ∀ i x, x ∈ S i → -x ∉ S i) :
    ∃ C : Finset I, 0 < C.card ∧
      (d : ℝ)/(4*Real.log (2*(Fintype.card I : ℝ))^2) ≤ C.card ∧
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j →
        (∃ x, x ∈ S i ∧ x ∈ S j) ∧ (∃ x, x ∈ S i ∧ -x ∈ S j)) := by
  let τ := antipode d
  have hi : Function.Involutive τ := neg_neg
  let G := data S hi hd
  let R := fun i j => (∃ x, x ∈ S i ∧ x ∈ S j) ∧ (∃ x, x ∈ S i ∧ -x ∈ S j)
  obtain ⟨C,hpos,hr,hC⟩ := witness G rfl R (fun a b _ h h' => both hi h h')
  have hcv (x : Sphere d) : ∃ i, x ∈ family S τ i := by
    obtain ⟨i,h|h⟩ := hc x
    · exact ⟨.inl i,h⟩
    · exact ⟨.inr i,h⟩
  have h := Flag.closed_bound G hi (family S τ)
    (by rintro (i|i); exact ho i; exact (ho i).preimage τ.continuous) hcv
    (fun i x h => (sheet _ hi i x).mpr h) (fun i j x a b => ⟨x,a,b⟩) hpos hr
  rw [index_sphere, WithTop.coe_le_coe, Fintype.card_sum, Nat.cast_add, ← two_mul] at h
  have hn : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast (Fintype.card_pos (α := I))
  have hl := Real.log_pos (show 1 < 2*(Fintype.card I : ℝ) by linarith)
  exact ⟨C,hpos,(div_le_iff₀ (by positivity)).mpr (by linarith),hC⟩

/-- Corollary 34, with the sets labeled by an arbitrary finite type. -/
theorem antipodal_contacts {I : Type*} [Fintype I] (d : ℕ) (S : I → Set (Sphere d))
    (ho : ∀ i, IsClosed (S i)) (hc : ∀ x, ∃ i, x ∈ S i)
    (hd : ∀ i x, x ∈ S i → -x ∉ S i) :
    ∃ C : Finset I, (d : ℝ)/(4*Real.log (2*(Fintype.card I : ℝ))^2) ≤ C.card ∧
      ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∃ x, x ∈ S i ∧ -x ∈ S j := by
  obtain ⟨x⟩ := sphere_nonempty d
  obtain ⟨i,_⟩ := hc x
  have : Nonempty I := ⟨i⟩
  obtain ⟨C,_,h,hC⟩ := signed_contacts d S ho (fun x => (hc x).imp fun _ h => .inl h) hd
  exact ⟨C,h,fun i hi j hj hn => (hC i hi j hj hn).2⟩

end TopologicalFLM
