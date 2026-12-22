module

public import TopComb.Simplicial.EdgePathPresentation
public import TopComb.Simplicial.Homology.Bridge

/-!
# Triangle labels for the edge-path presentation

A three-element face labels a relator via its increasing enumeration. Two different
faces may yield the same word after the tree edges are omitted.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb

variable {V : Type} [LinearOrder V] (K : AbstractSimplicialComplex V)

/-- A triangle of the complex, with distinct vertices. -/
abbrev Tri := {s : Finset V // s ∈ K ∧ s.card = 3}

theorem tri_sorted (s : Tri K) : ∃ a b c, a < b ∧ b < c ∧ s.val = {a, b, c} := by
  let f := s.val.orderEmbOfFin s.property.2
  have h₀ : f 0 < f 1 := f.strictMono (by decide)
  have h₁ : f 1 < f 2 := f.strictMono (by decide)
  refine ⟨_, _, _, h₀, h₁, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨s.val.orderEmbOfFin_mem _ _, s.val.orderEmbOfFin_mem _ _,
      s.val.orderEmbOfFin_mem _ _⟩
  · rw [s.property.2]
    exact (Finset.card_eq_three.mpr ⟨_, _, _, h₀.ne, (h₀.trans h₁).ne, h₁.ne, rfl⟩).ge

/-- The edge relator obtained by traversing the triangle in increasing order. -/
noncomputable def triWord (v : V) (s : Tri K) : FreeGroup (EdgeGen K v) :=
  let f := s.val.orderEmbOfFin s.property.2
  edgeLetter K v (f 0) (f 1) * edgeLetter K v (f 1) (f 2) * (edgeLetter K v (f 0) (f 2))⁻¹

theorem triWord_eq (v : V) (s : Tri K) {a b c : V} (hab : a < b) (hbc : b < c)
    (he : s.val = {a, b, c}) :
    triWord K v s = edgeLetter K v a b * edgeLetter K v b c * (edgeLetter K v a c)⁻¹ := by
  have e : ![a, b, c] = ⇑(s.val.orderEmbOfFin s.property.2) := by
    apply Finset.orderEmbOfFin_unique
    · intro i
      rw [he]
      fin_cases i <;> simp
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact hab
      · exact hbc
  simp only [triWord, ← e]
  rfl

/-- On a connected complex the triangle words give exactly the edge-path relations. -/
theorem range_triWord (v : V) (h : ∀ a, EdgeReachable K v a) :
    Set.range (triWord K v) = edgeRels K v := by
  ext r
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨a, b, c, hab, hbc, he⟩ := tri_sorted K s
    refine ⟨a, b, c, hab, hbc, ?_, h a, triWord_eq K v s hab hbc he⟩
    exact K.isTriangle_iff.mpr ⟨s.val, s.property.1, by simp [he]⟩
  · rintro ⟨a, b, c, hab, hbc, ht, _, rfl⟩
    obtain ⟨σ, hσ, ha, hb, hc⟩ := K.isTriangle_iff.mp ht
    have hm : ({a, b, c} : Finset V) ∈ K := by
      apply (K.isRelLowerSet_faces hσ).2
      · simp [Finset.insert_subset_iff, ha, hb, hc]
      · simp
    have he : ({a, b, c} : Finset V).card = 3 :=
      Finset.card_eq_three.mpr ⟨_, _, _, hab.ne, (hab.trans hbc).ne, hbc.ne, rfl⟩
    exact ⟨⟨_, hm, he⟩, triWord_eq K v _ hab hbc rfl⟩

end NeuralCodes.Cells
