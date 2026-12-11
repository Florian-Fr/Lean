module

public import TopologicalFLM.Sign

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Sign
open Signed
variable {I J : Type*} (A : I → J → ℝ)

private theorem relative (a b : Label J) (h : pair A a b) (h' : pair A a (flip J b)) :
    pair A (.inl (base a)) (.inl (base b)) ∧ pair A (.inl (base a)) (.inr (base b)) := by
  have step (x y : Label J) (h : pair A x y) : pair A (flip J x) (flip J y) := by
    obtain ⟨r,u,v⟩ := h
    exact ⟨flip I r,(hit_flip A _ _).mpr u,(hit_flip A _ _).mpr v⟩
  rcases a with a|a <;> rcases b with b|b
  · exact ⟨h,h'⟩
  · exact ⟨h',h⟩
  · exact ⟨step _ _ h',step _ _ h⟩
  · exact ⟨step _ _ h,step _ _ h'⟩

variable [Fintype J] [Nonempty J]

theorem pair_bound : index (neg A) ≤ ↑(4*(d2 A : ℝ)*Real.log (2*(Fintype.card J : ℝ))^2 : ℝ) := by
  classical
  cases isEmpty_or_nonempty (points A) with
  | inl h =>
    rw [index_empty,WithTop.coe_le_coe]
    exact le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity)
  | inr h =>
    obtain ⟨x⟩ := h
    obtain ⟨a,ha⟩ := x.property.2
    have hex : ∃ i, x.val i ≠ 0 := by
      by_contra! he; simpa [he] using x.property.1.2
    obtain ⟨i,hi⟩ := hex
    have hh : ∃ b, hit A b (.inl (base i)) := by
      rcases i with i|i
      · exact ⟨a,ha _ hi⟩
      · exact ⟨flip I a,(hit_flip A _ _).mpr (ha _ hi)⟩
    have hs : PairShattered A {base i} := by simpa [PairShattered] using hh
    have hpos : 0 < d2 A := by change 1 ≤ dimension (PairShattered A); simpa using dim_le hs
    let R := fun i j => pair A (.inl i) (.inl j) ∧ pair A (.inl i) (.inr j)
    obtain ⟨C,_,hr,hC⟩ := Signed.witness (graph A) rfl R (fun a b _ h h' => relative A a b h h')
    have hle : C.card ≤ d2 A := by
      by_cases h : C.card ≤ 1
      · exact h.trans hpos
      apply dim_le
      refine ⟨?_,hC⟩
      intro i hi
      have : ∃ j ∈ C, i ≠ j := by
        by_contra! h'
        exact h (Finset.card_le_one.mpr fun a ha b hb => (h' _ ha).symm.trans (h' _ hb))
      obtain ⟨j,hj,hij⟩ := this
      obtain ⟨b,hb,_⟩ := (hC i hi j hj hij).1
      exact ⟨b,hb⟩
    have H := Flag.flag_bound (graph A) hpos (fun D hD => (hr D hD).trans hle) (neg A)
      ⟨Subtype.val,continuous_subtype_val⟩ (fun p => p.property.1) (fun _ => rfl) (by
        intro p i j hi hj
        obtain ⟨a,ha⟩ := p.property.2
        exact ⟨a,ha _ hi,ha _ hj⟩)
    simpa [Fintype.card_sum,two_mul] using H

/-- Theorem 30, equation (35). -/
theorem shattering_bound [Fintype I] [Nonempty I] :
    index (neg A) ≤ min ↑(4*Real.log (2*(Fintype.card J : ℝ))*Real.log (2*(Fintype.card I : ℝ)) : ℝ)
      ↑(4*(d2 A : ℝ)*Real.log (2*(Fintype.card J : ℝ))^2 : ℝ) :=
  le_min (row_bound A) (pair_bound A)
end Sign

end TopologicalFLM
