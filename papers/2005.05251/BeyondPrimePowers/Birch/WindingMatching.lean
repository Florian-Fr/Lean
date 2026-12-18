module

public import BeyondPrimePowers.Birch.ComponentLabels
public import BeyondPrimePowers.Birch.EdgeLabels

@[expose] public section

/-!
# A small matching for the winding labels of a drawing
-/

namespace BeyondPrimePowers.Birch

open Finset Set TopComb.Planar

noncomputable section

variable {N : ℕ} (D : Drawing N) {p : ℂ} (hp : p ∉ D.trace)

/-- The graph of odd integer edge increments for a choice of lifts. -/
def Drawing.edgeLabel (l : D.VertexLifts hp) : EdgeLabel (Fin (N + 1)) where
  label i j := D.edgeIncrement hp l i j
  symm i j := by rw [D.edgeIncrement_swap hp l j i, Int.cast_neg, ZMod.neg_eq_self_mod_two]
  diag i := by simp

theorem Drawing.edgeLabel_triple (l : D.VertexLifts hp) (a b c : Fin (N+1)) :
    (D.edgeLabel hp l).triple a b c = (D.triangleIndex hp l a b c : ZMod 2) := by
  simp only [EdgeLabel.triple, Drawing.edgeLabel, Drawing.triangleIndex, Int.cast_add]

private theorem cast_small_index {k : ℤ} (h : -1 ≤ k ∧ k ≤ 1) :
    ((k : ZMod 2) = 1 ↔ Odd k) ∧ ((k : ZMod 2) = 0 ↔ k = 0) := by
  have hk : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl | rfl <;> decide

theorem Drawing.edgeLabel_noLinkFiveCycle (l : D.VertexLifts hp) :
    (D.edgeLabel hp l).NoLinkFiveCycle := by
  intro u v hSide hChord
  apply D.no_link_fiveCycle hp l u v
  · intro i hi
    have hh := hSide i
    rw [D.edgeLabel_triple hp l, hi, Int.cast_zero] at hh
    exact zero_ne_one hh
  · intro i
    have hh := hChord i
    rw [D.edgeLabel_triple hp l] at hh
    exact ((cast_small_index (D.triangleIndex_bound hp l u (v i) (v (i + 2)))).2).mp hh

theorem Drawing.inside_of_oddTriple (l : D.VertexLifts hp) {T : Finset (Fin (N+1))}
    (hT : (D.edgeLabel hp l).IsOddTriple T) :
    Bornology.IsBounded (connectedComponentIn (D.toFun '' threeCycle T)ᶜ p) := by
  obtain ⟨i,j,k,rfl,h⟩ := hT
  have hne : ¬(i = j ∨ j = k ∨ i = k) := fun he =>
    zero_ne_one (((D.edgeLabel hp l).triple_eq_zero_of_eq he).symm.trans h)
  have hij : i ≠ j := fun he => hne (Or.inl he)
  have hjk : j ≠ k := fun he => hne (Or.inr (Or.inl he))
  have hki : k ≠ i := fun he => hne (Or.inr (Or.inr he.symm))
  rw [D.edgeLabel_triple hp l] at h
  exact (D.triangleIndex_odd_iff hp l hij hjk hki).mp
    ((cast_small_index (D.triangleIndex_bound hp l i j k)).1.mp h)

/-- Switching the binary labels comes from shifting the real lifts by whole turns. -/
theorem Drawing.edgeLabel_switch (l : D.VertexLifts hp) (s : Fin (N+1) → ZMod 2) :
    ∃ l' : D.VertexLifts hp, D.edgeLabel hp l' = (D.edgeLabel hp l).switch s := by
  classical
  let shift (i : Fin (N+1)) : ℤ := if s i = 1 then 1 else 0
  have hs (i) : (shift i : ZMod 2) = s i := by
    rcases bit_eq_zero_or_one (s i) with h | h <;> simp [shift,h]
  let l' (i) := (l i).shift (shift i)
  refine ⟨l', ?_⟩
  have h : (D.edgeLabel hp l').label = ((D.edgeLabel hp l).switch s).label := by
    funext i j
    change (D.edgeIncrement hp l' i j : ZMod 2) =
      (D.edgeIncrement hp l i j : ZMod 2) + s i + s j
    rw [D.edgeParity_shift hp l shift,hs,hs]
  generalize D.edgeLabel hp l' = G at *
  generalize (D.edgeLabel hp l).switch s = G' at *
  cases G
  cases G'
  cases h
  rfl

/-- At a point off the drawing with no packing of `q` surrounding triangles, the vertex
arguments can be chosen so the labeled graph has matching number smaller than `q`. -/
theorem Drawing.exists_lifts_no_matching {q : ℕ} (hN : N + 1 = 3 * q)
    (hNo : ¬ ∃ P,
      IsPacking 3 (fun T => Bornology.IsBounded (connectedComponentIn (D.toFun '' threeCycle T)ᶜ p)) P ∧
      P.card = q) :
    ∃ l : D.VertexLifts hp, ∀ K, IsPacking 2 (D.edgeLabel hp l).IsEdge K → K.card < q := by
  let l (i : Fin (N+1)) := principalLift (D.vertexDirection hp i)
  have hNoOdd : ¬∃ P, IsPacking 3 (D.edgeLabel hp l).IsOddTriple P ∧ P.card = q := by
    rintro ⟨P,hP,hc⟩
    exact hNo ⟨P,⟨fun e he => ⟨(hP.1 e he).1,D.inside_of_oddTriple hp l (hP.1 e he).2⟩,hP.2⟩,hc⟩
  obtain ⟨s,hs⟩ := (D.edgeLabel hp l).exists_switch_no_matching
    (by simpa using hN) (D.edgeLabel_noLinkFiveCycle hp l) hNoOdd
  obtain ⟨l',hl'⟩ := D.edgeLabel_switch hp l s
  rw [←hl'] at hs
  exact ⟨l',hs⟩

/-- The normalized lifts and their deletion and component label data at a viewpoint. -/
theorem Drawing.exists_viewpoint_labels {q : ℕ} (hN : N + 1 = 3 * q)
    (hNo : ¬ ∃ P,
      IsPacking 3 (fun T => Bornology.IsBounded (connectedComponentIn (D.toFun '' threeCycle T)ᶜ p)) P ∧
      P.card = q) :
    ∃ l : D.VertexLifts hp, Nonempty (ComponentLabels (D.edgeLabel hp l) q) := by
  obtain ⟨l, h⟩ := D.exists_lifts_no_matching hp hN hNo
  exact ⟨l, (D.edgeLabel hp l).exists_componentLabels (by simpa using hN) h⟩

end

end BeyondPrimePowers.Birch
