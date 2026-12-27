module

public import TopComb.Polytopes.PermutoAssociahedronLattice

/-!
# Lecture 9: partially bracketed ordered partitions

G. M. Ziegler, *Lectures on Polytopes*, Definition 9.13, p. 312, with the claims after it, and a
property used on p. 318.

The letters are the elements of `Fin n`, with `n ≥ 2`. An ordered partition is a total preorder. An
element of `BracketedPartition n` is an ordered partition with a set `brackets`; a member of this
set is the set of the letters inside a pair of brackets. The ordered partition with one block is
allowed; it is the greatest element of the poset, and all other elements have at least two blocks.
The least element is added by `WithBot`. A complete bracketing of `n` factors is given by a binary
tree with `n - 1` inner nodes, or by a triangulation of a polygon with the vertices `0, …, n`: the
chord `(i, j)` stands for the brackets around the factors at the places `i, …, j - 1`, counted from
`0`.
-/

public section

open TopComb TopComb.Polytopes TopComb.Polytopes.OrderedPartition
  TopComb.Polytopes.BracketedPartition TopComb.Subdivisions Convex

namespace LecturesOnPolytopes

variable {n : ℕ}

/-- **Definition 9.13, the elements** (p. 312). The letters inside a pair of brackets form a union
of consecutive blocks; there are at least two blocks inside; the pair does not enclose everything;
and two pairs are nested or disjoint. -/
theorem definition_9_13_elements (A : BracketedPartition n) :
    (∀ S ∈ A.brackets, A.partition.IsInterval S ∧ (∃ a ∈ S, ∃ b ∈ S, ¬A.partition.1 a b) ∧
      S ≠ Finset.univ) ∧
    ∀ S ∈ A.brackets, ∀ T ∈ A.brackets, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T :=
  ⟨fun S hS => ⟨A.isInterval S hS, A.exists_not S hS, A.ne_univ S hS⟩, A.nested⟩

/-- **Definition 9.13, the order** (p. 312). For an element `B` with at least two blocks, `A ≤ B`
holds if and only if `B` arises from `A` by steps of the following form: a pair of brackets is
removed, and the blocks inside may be united if there are no other brackets inside. -/
theorem definition_9_13_order {A B : BracketedPartition n} (hB : B.partition.IsProper) :
    A ≤ B ↔ Relation.ReflTransGen (fun A B : BracketedPartition n =>
      ∃ (S : Finset (Fin n)) (hS : S ∈ A.brackets), B.brackets = A.brackets.erase S ∧
        (B.partition = A.partition ∨ ((∀ T ∈ A.brackets, ¬T ⊂ S) ∧
          B.partition = A.partition.merge S (A.isInterval S hS)))) A B :=
  le_iff_reflTransGen hB

/-- **Definition 9.13, the greatest element** (p. 312). It is the only element that does not have
two different blocks. -/
theorem definition_9_13_top {A : BracketedPartition n} : A = ⊤ ↔ ∀ i j, A.partition.1 i j := by
  rw [eq_top_iff_partition, IsProper]
  push Not
  rfl

/-- **The lattice of Definition 9.13** (p. 312). Suprema and infima exist, every element is a
supremum of atoms and an infimum of coatoms. -/
theorem page_312_lattice (hn : 2 ≤ n) :
    (∀ S : Set (WithBot (BracketedPartition n)), (∃ b, IsLUB S b) ∧ ∃ b, IsGLB S b) ∧
      IsAtomistic (WithBot (BracketedPartition n)) ∧
      IsCoatomistic (WithBot (BracketedPartition n)) :=
  ⟨fun S => ⟨exists_isLUB hn S, exists_isGLB hn S⟩, isAtomistic_withBot hn,
    isCoatomistic_withBot hn⟩

/-- **The poset of Definition 9.13 is graded of length `n`** (p. 312). The rank function has the
value `0` at the least element, `n` at the greatest element, and `n - 1 - b` at an element with at
least two blocks and `b` pairs of brackets. -/
theorem page_312_graded (hn : 2 ≤ n) : ∃ r : WithBot (BracketedPartition n) → ℕ,
    StrictMono r ∧ (∀ x y, x ⋖ y → r y = r x + 1) ∧ r ⊥ = 0 ∧ r ⊤ = n ∧
      ∀ A : BracketedPartition n, A.partition.IsProper → r A + A.brackets.card = n - 1 :=
  ⟨rank, rank_strictMono hn, fun _ _ => rank_covBy hn, rank_bot, rank_top,
    fun _ => rank_add_card_brackets hn⟩

/-- **The coatoms** (p. 312) are the ordered partitions with at least two blocks and without
brackets. -/
theorem page_312_coatoms (hn : 2 ≤ n) {x : WithBot (BracketedPartition n)} :
    IsCoatom x ↔ ∃ φ : OrderedPartition n, φ.IsProper ∧ x = ofPartition φ :=
  isCoatom_withBot_iff hn

/-- **The atoms** (p. 312) are the completely bracketed permutations. -/
theorem page_312_atoms (hn : 2 ≤ n) {x : WithBot (BracketedPartition n)} :
    IsAtom x ↔ ∃ (σ : Equiv.Perm (Fin n)) (t : BinaryTree Unit) (ht : t.numNodes + 1 = n),
      x = bracketedPermutation σ t ht :=
  isAtom_withBot_iff (by omega)

/-- **The number of the atoms** (p. 312) is `n!` times the Catalan number `C_(n - 1)`. -/
theorem page_312_atoms_ncard (hn : 2 ≤ n) :
    {x : WithBot (BracketedPartition n) | IsAtom x}.ncard = n.factorial * catalan (n - 1) := by
  rw [← ncard_isMin_bracketedPartition (by omega),
    ← Set.ncard_image_of_injective {A : BracketedPartition n | IsMin A} WithBot.coe_injective]
  refine congrArg Set.ncard (Set.ext fun x => ?_)
  rw [Set.mem_ofPred_eq, isAtom_withBot_iff (by omega)]
  constructor
  · rintro ⟨σ, t, ht, rfl⟩
    exact ⟨_, (isMin_iff_exists_bracketedPermutation (by omega)).2 ⟨σ, t, ht, rfl⟩, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨σ, t, ht, rfl⟩ := (isMin_iff_exists_bracketedPermutation (by omega)).1 hA
    exact ⟨σ, t, ht, rfl⟩

/-- **The two types of edges** (p. 312), for `n ≥ 3`. Two completely bracketed permutations lie
below a common element of rank two if and only if either the permutations are equal and the
bracketings differ in one pair, or the bracketings are equal and the permutations differ by the
exchange of two neighboring letters that are enclosed by a pair of brackets. -/
theorem page_312_edges (hn : 3 ≤ n) {σ τ : Equiv.Perm (Fin n)} {s t : BinaryTree Unit}
    (hs : s.numNodes + 1 = n) (ht : t.numNodes + 1 = n) (hne : ¬(σ = τ ∧ s = t)) :
    (∃ A : BracketedPartition n, rank (A : WithBot (BracketedPartition n)) = 2 ∧
      bracketedPermutation σ s hs ≤ A ∧ bracketedPermutation τ t ht ≤ A) ↔
      (σ = τ ∧ ∃ D ∈ chords s 0, D ∉ chords t 0 ∧ ∀ p ∈ chords s 0, p ≠ D → p ∈ chords t 0) ∨
      (s = t ∧ ∃ i j : Fin n, (j : ℕ) = i + 1 ∧ ((i : ℕ), (i : ℕ) + 2) ∈ chords s 0 ∧
        τ = σ * Equiv.swap i j) := by
  rw [← isEdge_segment_permutedTreeVector_iff hn hs ht, isEdge_segment_iff_exists (by omega) hs ht,
    and_iff_right hne]
  refine exists_congr fun A => and_congr_left fun _ => ?_
  rw [rank_eq_faceRank (by omega), permutoAssociahedronFaceOrderIso_coe,
    faceRank_of_nonempty (permutoFace_nonempty (by omega) A)]
  omega

/-- **The case `n = 3`** (p. 312). The poset is the face lattice of a polytope of dimension two with
twelve vertices. -/
theorem page_312_twelve_gon : ∃ P : Set (Fin 3 → ℝ), IsPolytope P ∧ affineDim P = 2 ∧
    (P.extremePoints ℝ).ncard = 12 ∧
      Nonempty (WithBot (BracketedPartition 3) ≃o FaceLattice P) := by
  refine ⟨permutoAssociahedron 3, isPolytope_permutoAssociahedron 3,
    affineDim_permutoAssociahedron (by norm_num), ?_,
    ⟨permutoAssociahedronFaceOrderIso (by norm_num)⟩⟩
  rw [ncard_extremePoints_permutoAssociahedron (by norm_num), catalan_two]
  rfl

/-- **Elements below two coatoms** (p. 318). An element of rank `n - 2` lies below exactly two
coatoms. -/
theorem page_318_two_coatoms (hn : 2 ≤ n) {x : WithBot (BracketedPartition n)}
    (hx : rank x + 2 = n) : {y | IsCoatom y ∧ x ≤ y}.ncard = 2 :=
  ncard_isCoatom_of_rank_add_two hn hx

end LecturesOnPolytopes
