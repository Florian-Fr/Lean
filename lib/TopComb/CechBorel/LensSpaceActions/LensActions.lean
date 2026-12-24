module

public import TopComb.CechBorel.LensSpaceActions.LensFixedPoints

/-!
# Actions of `ℤ_p` on mod `p` cohomology lens spaces

Let `p` be an odd prime.

* `CechBorel.IsCohomologyLensSpace p X m`: `X ∼_p Lᵐ`. For `m = 2n + 1` the ring `Ȟ^*(X; ℤ_p)` is
  `ℤ_p[a, b]/(a², bⁿ⁺¹)`, and for `m = 2n` it is `ℤ_p[a, b]/(a², bⁿ⁺¹, a bⁿ)`, where `deg a = 1` and
  `b = β(a)` for the Bockstein operation `β`.
* `CechBorel.lens_fixedPoints_odd` (Exercise VII.8): if `ℤ_p` acts on a finitistic space
  `X ∼_p L²ⁿ⁺¹`, then the fixed point set is empty or the union of at most `p` components
  `F_i ∼_p L^{2k_i+1}`, with `∑ (k_i + 1) = n + 1`.
* `CechBorel.lens_fixedPoints_even` (Exercise VII.9): if `ℤ_p` acts on a finitistic space
  `X ∼_p L²ⁿ`, then the fixed point set is not empty, it has at most `p` components, one of them is
  `∼_p L^{2k_1}` and the others are `∼_p L^{2k_i+1}`, with `∑ (k_i + 1) = n + 1`.

The components are open and closed in the fixed point set. The spaces are paracompact Hausdorff
spaces in the lowest universe.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Exercises VII.8 and VII.9, p. 429.
-/

@[expose] public section

noncomputable section

open TopComb.Cech

universe u

namespace TopComb.CechBorel

/-- **Mod `p` cohomology lens spaces**, `X ∼_p Lᵐ`: there is a class `a ∈ Ȟ¹(X; ℤ_p)` such that, for
`b = β(a)`, the ring `Ȟ^*(X; ℤ_p)` is `ℤ_p[a, b]/(a², bⁿ⁺¹)` if `m = 2n + 1` and
`ℤ_p[a, b]/(a², bⁿ⁺¹, a bⁿ)` if `m = 2n` (Bredon, *Introduction to Compact Transformation Groups*,
Exercises VII.8 and VII.9, p. 429). The ring structure is given by the relations and the basis
`bʲ`, `a bʲ`. -/
def IsCohomologyLensSpace (p : ℕ) [Fact p.Prime] (X : Type u) [TopologicalSpace X] (m : ℕ) : Prop :=
  IsLensRing p X (m / 2 + 1) ((m + 1) / 2)

variable {p : ℕ} [Fact p.Prime]

theorem isCohomologyLensSpace_odd_iff {X : Type u} [TopologicalSpace X] {n : ℕ} :
    IsCohomologyLensSpace p X (2 * n + 1) ↔ IsLensRing p X (n + 1) (n + 1) := by
  rw [IsCohomologyLensSpace, show (2 * n + 1) / 2 = n by omega,
    show (2 * n + 1 + 1) / 2 = n + 1 by omega]

theorem isCohomologyLensSpace_even_iff {X : Type u} [TopologicalSpace X] {n : ℕ} :
    IsCohomologyLensSpace p X (2 * n) ↔ IsLensRing p X (n + 1) n := by
  rw [IsCohomologyLensSpace, show 2 * n / 2 = n by omega, show (2 * n + 1) / 2 = n by omega]

variable {G X : Type} [Group G] [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X] {n : ℕ}

/-- **Actions of `ℤ_p` on cohomology lens spaces of odd dimension** (Bredon, *Introduction to
Compact Transformation Groups*, Exercise VII.8, p. 429): let `p` be an odd prime and let a group of
order `p` act on a finitistic space `X ∼_p L²ⁿ⁺¹`. Then the fixed point set is empty, or it has at
most `p` components `F_i`, which are open and closed in it, with `F_i ∼_p L^{2k_i+1}` and
`∑ (k_i + 1) = n + 1`. -/
theorem lens_fixedPoints_odd (hG : Nat.card G = p) (hp : p ≠ 2) (hX : Finitistic X)
    (h : IsCohomologyLensSpace p X (2 * n + 1)) :
    MulAction.fixedPoints G X = ∅ ∨
      Finite (ConnectedComponents (MulAction.fixedPoints G X)) ∧
        Nat.card (ConnectedComponents (MulAction.fixedPoints G X)) ≤ p ∧
        (∀ C : ConnectedComponents (MulAction.fixedPoints G X), IsClopen (componentSet C)) ∧
        ∃ k : ConnectedComponents (MulAction.fixedPoints G X) → ℕ,
          (∀ C, IsCohomologyLensSpace p (componentSet C) (2 * k C + 1)) ∧
            ∑ᶠ C, (k C + 1) = n + 1 := by
  refine (MulAction.fixedPoints G X).eq_empty_or_nonempty.imp id fun hF => ?_
  obtain ⟨h1, h2, h3, r, s, h4, h5, h6⟩ :=
    exists_lens_fixedPoints hG hp hX (isCohomologyLensSpace_odd_iff.1 h) hF
  have := Fintype.ofFinite (ConnectedComponents (MulAction.fixedPoints G X))
  rw [finsum_eq_sum_of_fintype] at h5 h6
  have hrs : ∀ C, s C = r C := fun C =>
    (Finset.sum_eq_sum_iff_of_le fun C _ => (h4 C).2.1).1 (h6.trans h5.symm) C (Finset.mem_univ C)
  have hr : ∀ C, r C - 1 + 1 = r C := fun C => Nat.sub_add_cancel (h4 C).1
  refine ⟨h1, h2, h3, fun C => r C - 1, fun C => ?_, ?_⟩
  · rw [isCohomologyLensSpace_odd_iff, hr]
    exact (congrArg (IsLensRing p (componentSet C) (r C)) (hrs C)).mp (h4 C).2.2
  · rw [finsum_eq_sum_of_fintype]
    exact (Finset.sum_congr rfl fun C _ => hr C).trans h5

/-- **Actions of `ℤ_p` on cohomology lens spaces of even dimension** (Bredon, *Introduction to
Compact Transformation Groups*, Exercise VII.9, p. 429): let `p` be an odd prime and let a group of
order `p` act on a finitistic space `X ∼_p L²ⁿ`. Then the fixed point set is not empty and has at
most `p` components `F_i`, which are open and closed in it. For one of them, `F_1`, one has
`F_1 ∼_p L^{2k_1}`, for the others `F_i ∼_p L^{2k_i+1}`, and `∑ (k_i + 1) = n + 1`. -/
theorem lens_fixedPoints_even (hG : Nat.card G = p) (hp : p ≠ 2) (hX : Finitistic X)
    (h : IsCohomologyLensSpace p X (2 * n)) :
    (MulAction.fixedPoints G X).Nonempty ∧
      Finite (ConnectedComponents (MulAction.fixedPoints G X)) ∧
      Nat.card (ConnectedComponents (MulAction.fixedPoints G X)) ≤ p ∧
      (∀ C : ConnectedComponents (MulAction.fixedPoints G X), IsClopen (componentSet C)) ∧
      ∃ (C₁ : ConnectedComponents (MulAction.fixedPoints G X))
        (k : ConnectedComponents (MulAction.fixedPoints G X) → ℕ),
        IsCohomologyLensSpace p (componentSet C₁) (2 * k C₁) ∧
          (∀ C, C ≠ C₁ → IsCohomologyLensSpace p (componentSet C) (2 * k C + 1)) ∧
            ∑ᶠ C, (k C + 1) = n + 1 := by
  classical
  have h' := isCohomologyLensSpace_even_iff.1 h
  have hF := nonempty_fixedPoints_of_isLensRing hG hX h'
  obtain ⟨h1, h2, h3, r, s, h4, h5, h6⟩ := exists_lens_fixedPoints hG hp hX h' hF
  have := Fintype.ofFinite (ConnectedComponents (MulAction.fixedPoints G X))
  rw [finsum_eq_sum_of_fintype] at h5 h6
  have hr : ∀ C, r C - 1 + 1 = r C := fun C => Nat.sub_add_cancel (h4 C).1
  -- exactly one component has more even than odd classes
  obtain ⟨C₁, -, hC₁⟩ : ∃ C ∈ Finset.univ, s C < r C := by
    by_contra hne
    push Not at hne
    have := Finset.sum_le_sum hne
    omega
  have e1 := Finset.add_sum_erase _ r (Finset.mem_univ C₁)
  have e2 := Finset.add_sum_erase _ s (Finset.mem_univ C₁)
  have hle := Finset.sum_le_sum fun C (_ : C ∈ Finset.univ.erase C₁) => (h4 C).2.1
  have hs₁ : s C₁ = r C₁ - 1 := by omega
  have hrs : ∀ C, C ≠ C₁ → s C = r C := fun C hC =>
    (Finset.sum_eq_sum_iff_of_le fun C _ => (h4 C).2.1).1 (by omega) C
      (Finset.mem_erase.2 ⟨hC, Finset.mem_univ C⟩)
  refine ⟨hF, h1, h2, h3, C₁, fun C => r C - 1, ?_, fun C hC => ?_, ?_⟩
  · rw [isCohomologyLensSpace_even_iff, hr]
    exact (congrArg (IsLensRing p (componentSet C₁) (r C₁)) hs₁).mp (h4 C₁).2.2
  · rw [isCohomologyLensSpace_odd_iff, hr]
    exact (congrArg (IsLensRing p (componentSet C) (r C)) (hrs C hC)).mp (h4 C).2.2
  · rw [finsum_eq_sum_of_fintype]
    exact (Finset.sum_congr rfl fun C _ => hr C).trans h5

end TopComb.CechBorel
