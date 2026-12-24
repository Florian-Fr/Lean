module

public import TopComb.CechBorel.ProjectiveInvolution
public import TopComb.CechBorel.ProjectiveCircle

/-! # Real and complex cohomology projective spaces under group actions -/

@[expose] public section

open MulAction TopComb.Cech

namespace TopComb.CechBorel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {h : ℕ}

/-- The real projective trichotomy. In the connected case, restriction in
degree one is bijective. Height zero is allowed for either of the two components. -/
theorem real_projective_fixed {G : Type} [Group G] [MulAction G X] [ContinuousConstSMul G X]
    (hG : Nat.card G = 2) (hX : Finitistic X) (hh : 2 ≤ h)
    (hP : IsCohomologyProjectiveSpace (ZMod 2) X h 1) :
    (fixedPoints G X = ∅ ∧ Odd h) ∨
      (ConnectedSpace (fixedPoints G X) ∧
        IsCohomologyProjectiveSpace (ZMod 2) (fixedPoints G X) h 1 ∧
        Function.Bijective (groupMap (R := ZMod 2) (continuous_subtype_val :
          Continuous (Subtype.val : fixedPoints G X → X)) 1)) ∨
      ∃ C D : ConnectedComponents (fixedPoints G X), C ≠ D ∧
        (∀ E, E = C ∨ E = D) ∧ ∃ a b, IsCohomologyProjectiveSpace (ZMod 2) (componentSet C) a 1 ∧
          IsCohomologyProjectiveSpace (ZMod 2) (componentSet D) b 1 ∧ a + b + 1 = h := by
  rcases exists_involution_fixed hG hX hh le_rfl hP with hem | ⟨hc, ⟨m, hm, hp⟩, hi⟩ |
    ⟨hcard, _, ht, hp, he⟩
  · exact Or.inl hem
  · obtain rfl : m = 1 := by omega
    exact Or.inr (Or.inl ⟨hc, hp, hi⟩)
  · obtain ⟨C, D, hne, hpair⟩ := Nat.card_eq_two_iff.mp hcard
    rw [← finsum_mem_univ, ← hpair, finsum_mem_pair hne] at he
    exact Or.inr (Or.inr ⟨C, D, hne, fun E => hpair.symm.subset (Set.mem_univ E),
      ht C, ht D, hp C, hp D, by omega⟩)

/-- For a circle acting on a cohomology complex projective space, every fixed
component has generator degree two. The total number of cohomology generators,
counting the unit of each component, is preserved. -/
theorem complex_projective_fixed [MulAction Circle X] [ContinuousSMul Circle X]
    (hfin : (Set.range fun x : X => stabilizer Circle x).Finite) (hX : Finitistic X)
    (hB : Finitistic (orbitRel.Quotient Circle X)) (hP : IsCohomologyProjectiveSpace ℤ X h 2) :
    (fixedPoints Circle X).Nonempty ∧ Finite (ConnectedComponents (fixedPoints Circle X)) ∧
      ∃ d : ConnectedComponents (fixedPoints Circle X) → ℕ,
        (∀ C, IsCohomologyProjectiveSpace ℤ (componentSet C) (d C) 2) ∧
        ∑ᶠ C, (d C + 1) = h + 1 ∧
        ∀ C, 1 ≤ d C → Function.Bijective (groupMap (R := ℤ)
          (continuous_subtype_val.comp continuous_subtype_val : Continuous
            ((Subtype.val : fixedPoints Circle X → X) ∘
              (Subtype.val : componentSet C → fixedPoints Circle X))) 2) := by
  obtain ⟨hne, hf, _, d, n, hp, hs, hn, hr⟩ :=
    exists_circle_fixed_projective_components hfin hX hB (by decide) even_two hP
  have he (C) : n C = 2 := by
    obtain ⟨hl, hu, k, hk⟩ := hn C
    omega
  exact ⟨hne, hf, d, fun C => he C ▸ hp C, hs, fun C hc => hr C hc (he C)⟩

end TopComb.CechBorel
