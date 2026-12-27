module

public import TopComb.SegmentDivision.EquivariantDegreeZero
public import TopComb.SegmentDivision.FreeActionMaps

/-!
# Free actions of symmetric groups and maps off the diagonal of `ℝ^n`

* `TopComb.SegmentDivision.exists_equivariant_map_forall_not_diagonal_of_odd`: for odd `n` that is
  not a prime power, every compact Hausdorff space with a free action of the symmetric group `𝔖_n`
  has an equivariant map to `ℝ^n` without values on the diagonal. This is Theorem 5.1 of
  S. Avvakumov, R. Karasev, *Envy-free division using mapping degree*, arXiv:1907.11183.
-/

@[expose] public section

namespace TopComb.SegmentDivision

/-- Let `n` be odd and not a prime power. Every compact Hausdorff space `X` with a free continuous
action of the symmetric group `𝔖_n` has a continuous equivariant map to `ℝ^n` with the permutation
action such that no value is on the diagonal. This is Theorem 5.1 of S. Avvakumov, R. Karasev,
*Envy-free division using mapping degree*, arXiv:1907.11183. The assumption `n ≥ 2` excludes
`n = 1`, where every value is on the diagonal. -/
theorem exists_equivariant_map_forall_not_diagonal_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    (hpp : ¬ IsPrimePow n) {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction (Equiv.Perm (Fin n)) X] [ContinuousConstSMul (Equiv.Perm (Fin n)) X]
    (hfree : ∀ (π : Equiv.Perm (Fin n)) (x : X), π • x = x → π = 1) :
    ∃ F : X → Fin n → ℝ, Continuous F ∧
      (∀ (π : Equiv.Perm (Fin n)) (x : X), F (π • x) = F x ∘ π.symm) ∧
      ∀ x, ¬ ∃ u, ∀ i, F x i = u := by
  obtain ⟨f, hnull, hf⟩ := exists_nullhomotopic_equivariant_simplexBoundary_map hn hodd hpp
  exact exists_equivariant_map_forall_not_diagonal_of_nullhomotopic f hnull hf hfree

end TopComb.SegmentDivision
