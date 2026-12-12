module

public import RandomInvolution.Defs

@[expose] public section

/-!
# The quotient `Z̃(G)/(ℤ/2)` is `Z(G)`

Lemma 10 of arXiv:2210.11316 (`lemma_10`): the faces of the quotient complex `Z̃(G)/(ℤ/2)` are
the nonempty sets that split into two cliques with no edge between them. Theorem 11, first
sentence (`theorem_11`): these are exactly the faces of `Z(G)`.

In a split `τ = τ₁ ⊔ τ₂` into non-adjacent cliques, two distinct vertices of `τ` are adjacent iff
they lie on the same side, so every triangle spans three edges or one. Conversely, for a face `τ`
of `Z(G)` and a vertex `u ∈ τ`, the vertices equal or adjacent to `u` and the other vertices form
such a split, by the parity of the triangles through `u`.
-/

noncomputable section
open Finset TopComb

namespace RandomInvolution

variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

theorem image_base (ω : Finset (Signed.Label V)) :
    ω.image Signed.base = ω.toLeft ∪ ω.toRight := by
  ext v
  simp only [mem_image, mem_union, mem_toLeft, mem_toRight]
  constructor
  · rintro ⟨(x|x), hx, rfl⟩
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (h|h)
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩

/-- **Lemma 10 of arXiv:2210.11316.** A set `τ` is a face of `Z̃(G)/(ℤ/2)` iff it is nonempty
and splits into two disjoint cliques `τ₁`, `τ₂` of `G` with no edge between them. -/
theorem lemma_10 (τ : Finset V) : τ ∈ quotFaces G ↔
    ∃ τ₁ τ₂ : Finset V, Disjoint τ₁ τ₂ ∧ τ₁ ∪ τ₂ = τ ∧ τ.Nonempty ∧
      G.IsClique (τ₁ : Set V) ∧ G.IsClique (τ₂ : Set V) ∧ ∀ v ∈ τ₁, ∀ w ∈ τ₂, ¬ G.Adj v w := by
  simp only [quotFaces, faces_sepData, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ω, ⟨hne, h₁, h₂, hd, hn⟩, rfl⟩
    exact ⟨ω.toLeft, ω.toRight, hd, (image_base ω).symm, hne.image _, h₁, h₂, hn⟩
  · rintro ⟨τ₁, τ₂, hd, rfl, hne, h₁, h₂, hn⟩
    refine ⟨τ₁.disjSum τ₂, ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨v, hv⟩ := hne
      rcases mem_union.mp hv with hv | hv
      · exact ⟨_, inl_mem_disjSum.mpr hv⟩
      · exact ⟨_, inr_mem_disjSum.mpr hv⟩
    · simpa [sepJoin] using ⟨h₁, h₂, hd, hn⟩
    · rw [image_base, toLeft_disjSum, toRight_disjSum]

variable [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- If adjacency among three distinct vertices is "lying on the same side", the triangle spans
three edges or one. -/
theorem odd_triangleEdges_of_side {a b c : V} (s : V → Prop)
    (hab : G.Adj a b ↔ (s a ↔ s b)) (hac : G.Adj a c ↔ (s a ↔ s c))
    (hbc : G.Adj b c ↔ (s b ↔ s c)) : Odd (triangleEdges G a b c) := by
  unfold triangleEdges
  by_cases ha : s a <;> by_cases hb : s b <;> by_cases hc : s c <;>
    simp [hab, hac, hbc, ha, hb, hc, Nat.odd_iff]

omit [DecidableEq V] in
theorem adj_of_odd {a b c : V} (h : Odd (triangleEdges G a b c)) (hab : G.Adj a b)
    (hac : G.Adj a c) : G.Adj b c := by
  by_contra hbc
  simp [triangleEdges, hab, hac, hbc, Nat.odd_iff] at h

omit [DecidableEq V] in
theorem adj_of_odd' {a b c : V} (h : Odd (triangleEdges G a b c)) (hab : ¬ G.Adj a b)
    (hac : ¬ G.Adj a c) : G.Adj b c := by
  by_contra hbc
  simp [triangleEdges, hab, hac, hbc, Nat.odd_iff] at h

omit [DecidableEq V] in
theorem not_adj_of_odd {a b c : V} (h : Odd (triangleEdges G a b c)) (hab : G.Adj a b)
    (hac : ¬ G.Adj a c) : ¬ G.Adj b c := by
  intro hbc
  simp [triangleEdges, hab, hac, hbc, Nat.odd_iff] at h

/-- **Theorem 11 of arXiv:2210.11316**, first sentence: `Z̃(G)/(ℤ/2) = Z(G)`. -/
theorem theorem_11 : quotFaces G = Zfaces G := by
  ext τ
  rw [lemma_10]
  constructor
  · rintro ⟨τ₁, τ₂, hd, rfl, hne, h₁, h₂, hn⟩
    -- two distinct vertices of `τ₁ ∪ τ₂` are adjacent iff they lie on the same side
    have key : ∀ x ∈ τ₁ ∪ τ₂, ∀ y ∈ τ₁ ∪ τ₂, x ≠ y → (G.Adj x y ↔ (x ∈ τ₁ ↔ y ∈ τ₁)) := by
      intro x hx y hy hxy
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · simp only [hx, hy, iff_true]
        exact h₁ (mem_coe.mpr hx) (mem_coe.mpr hy) hxy
      · have hy' : y ∉ τ₁ := fun h => Finset.disjoint_left.mp hd h hy
        simp only [hx, hy', iff_false, not_true_eq_false]
        exact hn x hx y hy
      · have hx' : x ∉ τ₁ := fun h => Finset.disjoint_left.mp hd h hx
        simp only [hx', hy, false_iff, not_true_eq_false, iff_false]
        exact fun h => hn y hy x hx (G.adj_symm h)
      · have hx' : x ∉ τ₁ := fun h => Finset.disjoint_left.mp hd h hx
        have hy' : y ∉ τ₁ := fun h => Finset.disjoint_left.mp hd h hy
        simp only [hx', hy', iff_self, iff_true]
        exact h₂ (mem_coe.mpr hx) (mem_coe.mpr hy) hxy
    exact ⟨hne, fun a ha b hb c hc hab hac hbc => odd_triangleEdges_of_side G (· ∈ τ₁)
      (key a ha b hb hab) (key a ha c hc hac) (key b hb c hc hbc)⟩
  · rintro ⟨hne, hodd⟩
    obtain ⟨u, hu⟩ := hne
    refine ⟨τ.filter (fun w => w = u ∨ G.Adj u w), τ.filter (fun w => w ≠ u ∧ ¬ G.Adj u w),
      ?_, ?_, ⟨u, hu⟩, ?_, ?_, ?_⟩
    · refine Finset.disjoint_left.mpr fun w hw hw' => ?_
      simp only [mem_filter] at hw hw'
      rcases hw.2 with h | h
      · exact hw'.2.1 h
      · exact hw'.2.2 h
    · ext w
      simp only [mem_union, mem_filter]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact h.1
      · intro hw
        by_cases h : w = u ∨ G.Adj u w
        · exact Or.inl ⟨hw, h⟩
        · push Not at h
          exact Or.inr ⟨hw, h⟩
    · intro a ha b hb hab
      simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
      rcases ha.2 with rfl | ha' <;> rcases hb.2 with rfl | hb'
      · exact (hab rfl).elim
      · exact hb'
      · exact G.adj_symm ha'
      · have hau : a ≠ u := fun e => G.loopless.irrefl a (e ▸ ha')
        have hbu : b ≠ u := fun e => G.loopless.irrefl b (e ▸ hb')
        exact adj_of_odd G (hodd u hu a ha.1 b hb.1 hau.symm hbu.symm hab) ha' hb'
    · intro a ha b hb hab
      simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
      exact adj_of_odd' G (hodd u hu a ha.1 b hb.1 ha.2.1.symm hb.2.1.symm hab) ha.2.2 hb.2.2
    · intro a ha b hb
      simp only [mem_filter] at ha hb
      rcases ha.2 with rfl | ha'
      · exact hb.2.2
      · have hau : a ≠ u := fun e => G.loopless.irrefl a (e ▸ ha')
        have hab : a ≠ b := by
          rintro rfl
          exact hb.2.2 ha'
        exact not_adj_of_odd G (hodd u hu a ha.1 b hb.1 hau.symm hb.2.1.symm hab) ha' hb.2.2

end RandomInvolution
