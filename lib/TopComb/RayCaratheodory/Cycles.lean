module

public import Mathlib.Order.WellFoundedSet

@[expose] public section

/-!
# Short directed circuits in a multipartite tournament

In the absence of triangles and alternating four-cycles, every directed
walk reduces to an edge or to a two-step walk between vertices of the
same colour. A finite directed graph without sources has a circuit.
-/

namespace TopComb.RayCaratheodory

variable {V C : Type} (colour : V → C) (edge : V → V → Prop)

/-- In a finite orientation of a complete multipartite graph without
sources, either there is a triangle or there is a two-colour square. -/
theorem short_circuit [Finite V] [Nonempty V]
    (diff : ∀ a b, edge a b → colour a ≠ colour b)
    (orient : ∀ a b, colour a ≠ colour b → edge a b ∨ edge b a)
    (asym : ∀ a b, edge a b → ¬edge b a)
    (incoming : ∀ a, ∃ b, edge b a) :
    (∃ a b c, edge a b ∧ edge b c ∧ edge c a) ∨
    ∃ a b c d, edge a b ∧ edge b c ∧ edge c d ∧ edge d a ∧
      colour a = colour c ∧ colour b = colour d := by
  by_contra bad
  have skip {a b c} (ab : edge a b) (bc : edge b c) (ne : colour a ≠ colour c) : edge a c :=
    (orient a c ne).resolve_right (fun ca => bad (Or.inl ⟨a, b, c, ab, bc, ca⟩))
  have walk {a b} (h : Relation.TransGen edge a b) :
      edge a b ∨ colour a = colour b ∧ ∃ c, edge a c ∧ edge c b := by
    induction h with
    | single h => exact Or.inl h
    | @tail c d _ cd ih =>
      rcases ih with ac | ⟨e, b, ab, bc⟩
      · by_cases u : colour a = colour d
        · exact Or.inr ⟨u, c, ac, cd⟩
        · exact Or.inl (skip ac cd u)
      have ne : colour a ≠ colour d := by rw [e]; exact diff _ _ cd
      left
      by_cases f : colour b = colour d
      · exact (orient a d ne).resolve_right fun da =>
          bad (Or.inr ⟨a, b, c, d, ab, bc, cd, da, e, f⟩)
      · exact skip ab (skip bc cd f) ne
  have irr : Std.Irrefl (Relation.TransGen edge) := by
    refine ⟨fun a h => ?_⟩
    rcases walk h with aa | ⟨_, b, ab, ba⟩
    · exact diff a a aa rfl
    · exact asym a b ab ba
  have tr : IsTrans V (Relation.TransGen edge) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  obtain ⟨a, _, minimal⟩ := (Finite.wellFounded_of_trans_of_irrefl
    (Relation.TransGen edge)).has_min Set.univ Set.univ_nonempty
  obtain ⟨b, h⟩ := incoming a
  exact minimal b (Set.mem_univ b) (.single h)

end TopComb.RayCaratheodory
