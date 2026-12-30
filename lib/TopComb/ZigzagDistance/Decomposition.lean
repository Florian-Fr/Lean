module

public import TopComb.ZigzagDistance.Endpoints
public import TopComb.ZigzagDistance.Splitting

/-!
# Interval decompositions for arbitrary finite zigzags

The line can be split off using the complement construction for alternating
paths. Induction on the sum of the dimensions gives the decomposition used
in Section 2 of arXiv:1903.08298 with a timestamp on each vertex.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.BoundaryZigzag
open scoped Classical

universe u

namespace TopComb.ZigzagDistance

variable {P : Type} [PartialOrder P] {τ : P → ℝ}
  {a b c : P} {S : Set P} {k : Type u} [Field k] {M : P ⥤ ModuleCat.{u} k}

/-- A nonempty finite zigzag with arbitrary orientations, or the empty diagram. -/
def Axis (τ : P → ℝ) : Prop := IsEmpty P ∨ ∃ a, Route τ Set.univ a

/-- The decomposition of a finite zigzag into intervals. Every summand has
an initial and a final vertex, with all intermediate vertices present. -/
theorem Axis.decomposition [Finite P] (h : Axis τ)
    (M : P ⥤ ModuleCat.{u} k) [IsPointwiseFinite M] :
    ∃ (A : Type) (_ : Finite A) (J : A → Set P),
      (∀ i, Consecutive τ (J i) Set.univ) ∧ Nonempty (IntervalDecomposition M J) := by
  let _ := Fintype.ofFinite P
  generalize hn : ∑ p, finrank k (M.obj p) = n
  induction n using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    by_cases he : ∃ p ∈ (Set.univ : Set P), Nontrivial (M.obj p)
    · obtain ⟨a, path⟩ := h.resolve_left (fun h => h.false he.choose)
      obtain ⟨D, hd, hD⟩ := path.summand he
      have := hd.complement_finite
      have hl := hd.complement_smaller hD.choose_spec.1
      rw [hn] at hl
      obtain ⟨A, hA, J, hJ, ⟨E⟩⟩ := ih _ hl hd.complement rfl
      refine ⟨Option A, inferInstance, Compatible.bars D J, ?_, ⟨hd.insert E⟩⟩
      rintro (_ | i)
      · exact hD
      exact hJ i
    have hz (p : P) : Subsingleton (M.obj p) :=
      not_nontrivial_iff_subsingleton.mp fun h => he ⟨p, Set.mem_univ _, h⟩
    refine ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, ⟨?_⟩⟩
    exact
      { basis := fun p => Basis.empty _
        map_basis_of_mem := fun _ i => i.elim
        map_basis_of_notMem := fun _ i => i.elim }

/-- A finite persistence diagram with multiplicities, including length-zero bars. -/
structure Barcode (τ : P → ℝ) (M : P ⥤ ModuleCat.{u} k) where
  /-- Occurrence labels. -/
  Label : Type
  finite : Finite Label
  /-- The endpoints, in real coordinates. -/
  point : Label → Point
  birth : ∀ i, (point i).birth ∈ Set.range τ
  death : ∀ i, (point i).death ∈ Set.range τ
  /-- Compatible bases on the closed intervals, including both endpoints. -/
  decomposition : IntervalDecomposition M
    (fun i => τ ⁻¹' Set.Icc (point i).birth (point i).death)

/-- Existence of the diagrams used in Theorem 2 of arXiv:1903.08298. -/
theorem Axis.exists_barcode [Finite P] (h : Axis τ)
    (M : P ⥤ ModuleCat.{u} k) [IsPointwiseFinite M] : Nonempty (Barcode τ M) := by
  obtain ⟨A, hA, J, hJ, ⟨E⟩⟩ := h.decomposition M
  have hb (i : A) : ∃ x y, x ∈ J i ∧ y ∈ J i ∧
      J i = {p ∈ Set.univ | τ x ≤ τ p ∧ τ p ≤ τ y} := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hJ i
    exact ⟨x, y, hx, hy, hxy⟩
  choose x y hx hy hxy using hb
  have hle (i) : τ (x i) ≤ τ (y i) := by
    have hi := hy i
    rw [hxy i] at hi
    exact hi.2.1
  refine ⟨⟨A, hA, fun i => ⟨_, _, hle i⟩, fun i => ⟨x i, rfl⟩, fun i => ⟨y i, rfl⟩, ?_⟩⟩
  convert E using 1
  ext i p
  rw [hxy i]
  simp

end TopComb.ZigzagDistance
