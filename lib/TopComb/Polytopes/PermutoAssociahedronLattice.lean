module

public import TopComb.Polytopes.PermutoAssociahedronEdges

/-!
# The lattice of the partially bracketed ordered partitions

The partially bracketed ordered partitions of `n` letters with a least element added are the face
lattice of the permuto-associahedron. Hence they form a lattice that is graded, atomic and
coatomic.

* `TopComb.Polytopes.BracketedPartition.exists_isLUB`,
  `TopComb.Polytopes.BracketedPartition.exists_isGLB`: suprema and infima exist.
* `TopComb.Polytopes.BracketedPartition.isAtomistic_withBot`,
  `TopComb.Polytopes.BracketedPartition.isCoatomistic_withBot`.
* `TopComb.Polytopes.BracketedPartition.rank`: the rank function, with the values `0` at the least
  element, `n` at the greatest element, and `n - 1 - b` at the other elements with `b` pairs of
  brackets.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Definition 9.13.
-/

@[expose] public section

namespace TopComb.Polytopes.BracketedPartition

open Finset Convex OrderedPartition

variable {n : ℕ}

private theorem fact_isPolytope (n : ℕ) : Fact (IsPolytope (permutoAssociahedron n)) :=
  ⟨isPolytope_permutoAssociahedron n⟩

/-- Every set of elements has a supremum. -/
theorem exists_isLUB (hn : 2 ≤ n) (S : Set (WithBot (BracketedPartition n))) : ∃ b, IsLUB S b := by
  have := fact_isPolytope n
  let e := permutoAssociahedronFaceOrderIso hn
  exact ⟨e.symm (sSup (e '' S)), e.isLUB_image.1 (isLUB_sSup _)⟩

/-- Every set of elements has an infimum. -/
theorem exists_isGLB (hn : 2 ≤ n) (S : Set (WithBot (BracketedPartition n))) : ∃ b, IsGLB S b := by
  have := fact_isPolytope n
  let e := permutoAssociahedronFaceOrderIso hn
  exact ⟨e.symm (sInf (e '' S)), e.isGLB_image.1 (isGLB_sInf _)⟩

/-- Every element is the supremum of a set of atoms. -/
theorem isAtomistic_withBot (hn : 2 ≤ n) : IsAtomistic (WithBot (BracketedPartition n)) := by
  have := fact_isPolytope n
  let e := permutoAssociahedronFaceOrderIso hn
  refine ⟨fun b => ?_⟩
  obtain ⟨s, h1, h2⟩ := IsAtomistic.isLUB_atoms (e b)
  refine ⟨e ⁻¹' s, ?_, fun a ha => (e.isAtom_iff a).1 (h2 _ ha)⟩
  rw [← e.symm_apply_apply b]
  exact e.isLUB_preimage.2 (by simpa using h1)

/-- Every element is the infimum of a set of coatoms. -/
theorem isCoatomistic_withBot (hn : 2 ≤ n) : IsCoatomistic (WithBot (BracketedPartition n)) := by
  have := fact_isPolytope n
  exact isCoatomistic_of_orderIso (permutoAssociahedronFaceOrderIso hn)

open scoped Classical in
/-- The rank of an element: `0` for the least element, `n` for the greatest element, and `n - 1 - b`
for the other elements, where `b` is the number of pairs of brackets. -/
noncomputable def rank : WithBot (BracketedPartition n) → ℕ
  | ⊥ => 0
  | (A : BracketedPartition n) => if A.partition.IsProper then n - 1 - A.brackets.card else n

theorem rank_bot : rank (⊥ : WithBot (BracketedPartition n)) = 0 := rfl

theorem rank_top : rank ((⊤ : BracketedPartition n) : WithBot (BracketedPartition n)) = n :=
  ite_eq_right (eq_top_iff_partition.1 rfl)

/-- The number of brackets of an element other than the greatest one is `n - 1` minus its rank. -/
theorem rank_add_card_brackets (hn : 2 ≤ n) {A : BracketedPartition n}
    (hA : A.partition.IsProper) :
    rank (A : WithBot (BracketedPartition n)) + A.brackets.card = n - 1 := by
  have h := affineDim_permutoFace hn hA
  have h1 : rank (A : WithBot (BracketedPartition n)) = n - 1 - A.brackets.card := ite_eq_left hA
  omega

/-- The rank of an element is the dimension of its face plus one. -/
theorem rank_eq_faceRank (hn : 2 ≤ n) (x : WithBot (BracketedPartition n)) :
    rank x = faceRank (permutoAssociahedronFaceOrderIso hn x).1 := by
  cases x with
  | bot => rw [permutoAssociahedronFaceOrderIso_bot, faceRank_empty, rank_bot]
  | coe A =>
    rw [permutoAssociahedronFaceOrderIso_coe, faceRank_of_nonempty (permutoFace_nonempty hn A)]
    by_cases hA : A.partition.IsProper
    · have h1 := affineDim_permutoFace hn hA
      have h2 := rank_add_card_brackets hn hA
      omega
    · rw [eq_top_iff_partition.2 hA, rank_top, permutoFace_top, affineDim_permutoAssociahedron hn]
      omega

theorem rank_strictMono (hn : 2 ≤ n) :
    StrictMono (rank : WithBot (BracketedPartition n) → ℕ) := fun x y h => by
  rw [rank_eq_faceRank hn, rank_eq_faceRank hn]
  exact faceRank_lt (isPolytope_permutoAssociahedron n)
    ((permutoAssociahedronFaceOrderIso hn).lt_iff_lt.2 h)

/-- **The poset is graded**: the rank grows by one in each covering relation. -/
theorem rank_covBy (hn : 2 ≤ n) {x y : WithBot (BracketedPartition n)} (h : x ⋖ y) :
    rank y = rank x + 1 := by
  rw [rank_eq_faceRank hn, rank_eq_faceRank hn]
  have := faceRank_covBy (isPolytope_permutoAssociahedron n)
    ((apply_covBy_apply_iff (permutoAssociahedronFaceOrderIso hn)).2 h)
  omega

/-- An element of rank `n - 2` lies below exactly two coatoms. -/
theorem ncard_isCoatom_of_rank_add_two (hn : 2 ≤ n) {x : WithBot (BracketedPartition n)}
    (hx : rank x + 2 = n) : {y | IsCoatom y ∧ x ≤ y}.ncard = 2 := by
  have := fact_isPolytope n
  let e := permutoAssociahedronFaceOrderIso hn
  have htop : rank (⊤ : WithBot (BracketedPartition n)) = n := rank_top
  have hx1 : x < ⊤ := lt_top_iff_ne_top.2 fun h => by rw [h, htop] at hx; omega
  have h1 : grade ℕ (e ⊤) = grade ℕ (e x) + 2 := by
    rw [grade_faceLattice, grade_faceLattice, ← rank_eq_faceRank hn, ← rank_eq_faceRank hn, htop,
      hx]
  obtain ⟨a, b, hab, h2⟩ := Order.isThinPoset_iff_exists_Ioo_eq_pair.1
    (isThinPoset_faceLattice (P := permutoAssociahedron n)) (e x) (e ⊤) (e.monotone hx1.le) h1
  have h3 : {y | IsCoatom y ∧ x ≤ y} = e ⁻¹' {a, b} := by
    ext y
    rw [← h2, Set.mem_preimage, Set.mem_Ioo, e.lt_iff_lt, e.lt_iff_lt]
    constructor
    · rintro ⟨h4, h5⟩
      refine ⟨lt_of_le_of_ne h5 fun h => ?_, h4.lt_top⟩
      have h6 := rank_covBy hn (covBy_top_iff.2 h4)
      rw [htop, ← h] at h6
      omega
    · rintro ⟨h4, h5⟩
      refine ⟨⟨h5.ne, fun z hz => ?_⟩, h4.le⟩
      by_contra h6
      have h7 := rank_strictMono hn h4
      have h8 := rank_strictMono hn hz
      have h9 := rank_strictMono hn (lt_top_iff_ne_top.2 h6)
      omega
  rw [h3, Set.ncard_preimage_of_injective_subset_range e.injective
    (by rw [e.surjective.range_eq]; exact Set.subset_univ _), Set.ncard_pair hab]

/-- **The atoms** are the completely bracketed permutations. -/
theorem isAtom_withBot_iff (hn : 0 < n) {x : WithBot (BracketedPartition n)} :
    IsAtom x ↔ ∃ (σ : Equiv.Perm (Fin n)) (t : BinaryTree Unit) (ht : t.numNodes + 1 = n),
      x = bracketedPermutation σ t ht := by
  cases x with
  | bot => exact iff_of_false (fun h => h.1 rfl) (by simp)
  | coe A =>
    have h : IsAtom (A : WithBot (BracketedPartition n)) ↔ IsMin A := by
      constructor
      · intro h B hB
        by_contra hcon
        exact WithBot.coe_ne_bot (h.2 B (WithBot.coe_lt_coe.2 (lt_of_le_not_ge hB hcon)))
      · refine fun h => ⟨WithBot.coe_ne_bot, fun B hB => ?_⟩
        cases B with
        | bot => rfl
        | coe B => exact ((WithBot.coe_lt_coe.1 hB).not_ge (h (WithBot.coe_lt_coe.1 hB).le)).elim
    rw [h, isMin_iff_exists_bracketedPermutation hn]
    simp only [WithBot.coe_inj, eq_comm]

/-- **The coatoms** are the ordered partitions with at least two blocks and without brackets. -/
theorem isCoatom_withBot_iff (hn : 2 ≤ n) {x : WithBot (BracketedPartition n)} :
    IsCoatom x ↔ ∃ φ : OrderedPartition n, φ.IsProper ∧ x = ofPartition φ := by
  cases x with
  | bot =>
    refine iff_of_false (fun h => ?_) (by simp)
    obtain ⟨σ, t, ht, -⟩ := exists_bracketedPermutation_le (n := n) (by omega) ⊤
    let φ : OrderedPartition n := ofPerm σ
    have hφ : φ.IsProper := by
      refine ⟨σ ⟨1, by omega⟩, σ ⟨0, by omega⟩, ?_⟩
      rw [ofPerm_rel, σ.symm_apply_apply, σ.symm_apply_apply, Fin.le_def]
      simp
    have h1 := h.2 (ofPartition φ) (WithBot.bot_lt_coe _)
    exact eq_top_iff_partition.1 (WithBot.coe_injective h1) hφ
  | coe A =>
    have h : IsCoatom (A : WithBot (BracketedPartition n)) ↔ IsCoatom A := by
      constructor
      · exact fun h => ⟨fun h1 => h.1 (h1 ▸ rfl), fun B hB =>
          WithBot.coe_injective (h.2 B (WithBot.coe_lt_coe.2 hB))⟩
      · refine fun h => ⟨fun h1 => h.1 (WithBot.coe_injective h1), fun B hB => ?_⟩
        cases B with
        | bot => exact (not_lt_bot hB).elim
        | coe B => exact congrArg _ (h.2 B (WithBot.coe_lt_coe.1 hB))
    rw [h, BracketedPartition.isCoatom_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨A.partition, h1, congrArg _ ?_⟩
      obtain ⟨φ, B⟩ := A
      simp only at h2
      subst h2
      rfl
    · rintro ⟨φ, hφ, h1⟩
      rw [WithBot.coe_injective h1]
      exact ⟨hφ, rfl⟩

end TopComb.Polytopes.BracketedPartition
