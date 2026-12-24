module

public import TopComb.CechBorel.QuaternionicPGroup

/-!
# Circle actions on integral cohomology quaternionic projective spaces

Let the circle `𝕋 = S¹` act with finitely many orbit types on a finitistic space `X ∼_ℤ Pʰ(4)`, with
`X/𝕋` finitistic. The components `C` of the fixed set have the types `C ∼_ℤ Pᵏ(4)` or `C ∼_ℤ Pᵏ(2)`;
at most one of them has the type `Pᵏ(4)` with `k ≥ 1`, and for this component the restriction
`Ȟ⁴(X; ℤ) → Ȟ⁴(C; ℤ)` is an isomorphism (`CechBorel.exists_circle_quaternionic_components`).

These are the first two statements of Theorem VII.5.2 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 394. The fixed set is the fixed set of a finite
`3`-subgroup of the circle, and the reduction mod `3` of `C ∼_ℤ Pᵏ(4)` is `C ∼₃ Pᵏ(4)`.
-/

@[expose] public section

noncomputable section

open MulAction Set TopComb.Smith

universe u

/-- For `h = 0` the degree of the generator is arbitrary, for all coefficient rings. -/
theorem TopComb.Cech.IsCohomologyProjectiveSpace.zero_degree_ring {R : Type} [CommRing R]
    {Y : Type u} [TopologicalSpace Y] {n : ℕ} (hY : Cech.IsCohomologyProjectiveSpace R Y 0 n)
    (m : ℕ) : Cech.IsCohomologyProjectiveSpace R Y 0 m := by
  obtain ⟨a, ha⟩ := hY
  have h0 := ha.pow_eq_zero
  rw [zero_add, pow_one] at h0
  refine ⟨0, ?_⟩
  rw [show DirectSum.of (Cech.CohomologyGroup R Y) m 0 = DirectSum.of _ n a from
    (map_zero _).trans h0.symm]
  exact ha

namespace TopComb.CechBorel

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X]

/-- **At most one component of quaternionic type for circle actions** (Bredon, *Introduction to
Compact Transformation Groups*, Theorem VII.5.2, p. 394): at most one component `C` of `X^𝕋` has the
type `C ∼_ℤ Pᵏ(4)` with `k ≥ 1`. -/
theorem eq_of_quaternionic_components_circle
    (hfin : (Set.range fun x : X => stabilizer Circle x).Finite) (hX : Cech.Finitistic X) {h : ℕ}
    (hP : Cech.IsCohomologyProjectiveSpace ℤ X h 4)
    {C C' : ConnectedComponents (fixedPoints Circle X)} {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (hC : Cech.IsCohomologyProjectiveSpace ℤ (Cech.componentSet C) k 4)
    (hC' : Cech.IsCohomologyProjectiveSpace ℤ (Cech.componentSet C') k' 4) : C = C' := by
  obtain ⟨N, hN, hH⟩ := Cech.exists_stabilizer_le_circleRoots hfin
  have hS : fixedPoints (Cech.circleRoots (3 ^ N)) X = fixedPoints Circle X :=
    fixedPoints_circleRoots hN hH (Nat.lt_pow_self (by omega))
  have h1 : NeZero (3 ^ N) := ⟨pow_ne_zero _ (by omega)⟩
  have h2 : Finite (Cech.circleRoots (3 ^ N)) := Cech.finite_circleRoots (Nat.pos_of_neZero _)
  exact eq_of_quaternionic_components_pGroup (IsPGroup.of_card (card_circleRoots (3 ^ N))) hX
    (hP.reduce 3 (by omega)) hS hk hk' (hC.reduce 3 (by omega)) (hC'.reduce 3 (by omega))

/-- **Circle actions on integral cohomology quaternionic projective spaces** (Bredon, *Introduction
to Compact Transformation Groups*, Theorem VII.5.2, p. 394, the first two statements). Let the
circle act with finitely many orbit types on `X ∼_ℤ Pʰ(4)`, with `X` and `X/𝕋` finitistic. Then
every component `C` of `X^𝕋` has the type `C ∼_ℤ Pᵏ(4)` with `k ≥ 1` or `C ∼_ℤ Pᵏ(2)`, at most one
component has the type `Pᵏ(4)` with `k ≥ 1`, and `Ȟ⁴(X; ℤ) → Ȟ⁴(C; ℤ)` is an isomorphism for this
component. -/
theorem exists_circle_quaternionic_components
    (hfin : (Set.range fun x : X => stabilizer Circle x).Finite) (hX : Cech.Finitistic X)
    (hB : Cech.Finitistic (orbitRel.Quotient Circle X)) {h : ℕ}
    (hP : Cech.IsCohomologyProjectiveSpace ℤ X h 4) :
    (∀ C : ConnectedComponents (fixedPoints Circle X), ∃ k,
      (1 ≤ k ∧ Cech.IsCohomologyProjectiveSpace ℤ (Cech.componentSet C) k 4 ∧
        Function.Bijective (Cech.groupMap (R := ℤ)
          (continuous_subtype_val.comp continuous_subtype_val : Continuous
            ((Subtype.val : fixedPoints Circle X → X) ∘
              (Subtype.val : Cech.componentSet C → fixedPoints Circle X))) 4)) ∨
      Cech.IsCohomologyProjectiveSpace ℤ (Cech.componentSet C) k 2) ∧
    ∀ (C C' : ConnectedComponents (fixedPoints Circle X)) (k k' : ℕ), 1 ≤ k → 1 ≤ k' →
      Cech.IsCohomologyProjectiveSpace ℤ (Cech.componentSet C) k 4 →
      Cech.IsCohomologyProjectiveSpace ℤ (Cech.componentSet C') k' 4 → C = C' := by
  refine ⟨fun C => ?_, fun C C' k k' hk hk' hC hC' =>
    eq_of_quaternionic_components_circle hfin hX hP hk hk' hC hC'⟩
  obtain ⟨-, -, -, h', n', h1, -, h2, h3⟩ :=
    exists_circle_fixed_projective_components hfin hX hB (by omega) (by decide) hP
  obtain ⟨h4, h5, j, hj⟩ := h2 C
  rcases (by omega : n' C = 2 ∨ n' C = 4) with h6 | h6
  · exact ⟨h' C, Or.inr (h6 ▸ h1 C)⟩
  rcases Nat.eq_zero_or_pos (h' C) with h0 | h0
  · exact ⟨0, Or.inr ((h0 ▸ h1 C).zero_degree_ring 2)⟩
  · exact ⟨h' C, Or.inl ⟨h0, h6 ▸ h1 C, h3 C h0 h6⟩⟩

end TopComb.CechBorel
