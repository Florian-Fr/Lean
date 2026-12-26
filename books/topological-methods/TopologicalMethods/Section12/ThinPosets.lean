module

public import TopComb.ConstructibleComplexes.RegularCells

/-!
# Section 12: thin posets with a constructible order complex

A. Björner, *Topological methods*, Theorem 12.6, p. 1862.

For a poset `P`, the poset `WithBot P` is `P` with a new minimum, and `WithBot (WithTop P)` is `P`
with a new minimum and a new maximum. A graded poset is thin if every interval of rank two has four
elements; this is `Order.IsThinPoset`. The predicate `IsConstructible K (d + 1)` says that the
simplicial complex `K` is constructible of dimension `d`; then all its facets have dimension `d`, so
that `P` is pure of rank `d`.
-/

public section

open Set Metric Topology AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb
open TopComb.ConstructibleComplexes
open scoped ContinuousMap

universe u

namespace TopologicalMethods

/-- A poset is isomorphic to the poset of the elements above the new minimum. -/
theorem section_12_nonempty_orderIso_Ioi (P : Type*) [PartialOrder P] :
    Nonempty (P ≃o Ioi (⊥ : WithBot P)) := by
  let e : P ↪o WithBot P := WithBot.coeOrderHom
  have he : range e = Ioi ⊥ := by
    ext x
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨p, rfl⟩
      exact WithBot.bot_lt_coe p
    · obtain ⟨p, rfl⟩ := WithBot.ne_bot_iff_exists.1 (show (⊥ : WithBot P) < x from h).ne'
      exact ⟨p, rfl⟩
  rw [← he]
  exact ⟨OrderEmbedding.orderIso⟩

/-- A poset is isomorphic to the poset of the elements between the new minimum and the new
maximum. -/
theorem section_12_nonempty_orderIso_Ioo (P : Type*) [PartialOrder P] :
    Nonempty (P ≃o Ioo (⊥ : WithBot (WithTop P)) ⊤) := by
  let e : P ↪o WithBot (WithTop P) :=
    (WithTop.coeOrderHom : P ↪o WithTop P).trans WithBot.coeOrderHom
  have he : range e = Ioo ⊥ ⊤ := by
    ext x
    refine ⟨?_, fun ⟨h₀, h₁⟩ => ?_⟩
    · rintro ⟨p, rfl⟩
      exact ⟨WithBot.bot_lt_coe _, WithBot.coe_lt_coe.2 (WithTop.coe_lt_top p)⟩
    · obtain ⟨y, rfl⟩ := WithBot.ne_bot_iff_exists.1 h₀.ne'
      obtain ⟨p, rfl⟩ := WithTop.ne_top_iff_exists.1 fun h : y = ⊤ => h₁.ne (congrArg _ h)
      exact ⟨p, rfl⟩
  rw [← he]
  exact ⟨OrderEmbedding.orderIso⟩

variable {P : Type u} [PartialOrder P] [Finite P]

/-- **Theorem 12.6 (i)** (p. 1862): let `P` be a finite poset whose order complex is constructible
of dimension `d`, and suppose that `P` with a new minimum is graded and thin. Then `P` is isomorphic
to the face poset of a finite regular cell complex that is homotopy equivalent to a wedge of
`d`-spheres. -/
theorem theorem_12_6_i {d : ℕ} [GradeOrder ℕ (WithBot P)]
    (hthin : Order.IsThinPoset (WithBot P))
    (h : IsConstructible (orderComplex P).toPreAbstractSimplicialComplex (d + 1)) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      CW.IsRegularCW (univ : Set X) ∧ RelCWComplex.Finite (univ : Set X) ∧
        Nonempty (P ≃o CW.FacePoset X) ∧ ∃ m, Nonempty (X ≃ₕ TopCat.sphereBouquet m d) := by
  have : Finite (WithBot P) := inferInstanceAs (Finite (Option P))
  obtain ⟨φ⟩ := section_12_nonempty_orderIso_Ioi P
  obtain ⟨hm, C, h1, h2, ⟨ψ⟩⟩ := exists_regular_sphereWedge_of_isThinPoset hthin
    (isConstructible_orderComplex_of_orderIso φ h)
  exact ⟨_, inferInstance, inferInstance, C, h1, h2, ⟨φ.trans ψ⟩, hm⟩

/-- **Theorem 12.6 (ii)** (p. 1862): let `P` be a finite poset whose order complex is constructible
of dimension `d`, and suppose that `P` with a new minimum and a new maximum is graded and thin. Then
`P` is isomorphic to the face poset of a finite regular cell decomposition of the `d`-sphere. -/
theorem theorem_12_6_ii {d : ℕ} [GradeOrder ℕ (WithBot (WithTop P))]
    (hthin : Order.IsThinPoset (WithBot (WithTop P)))
    (h : IsConstructible (orderComplex P).toPreAbstractSimplicialComplex (d + 1)) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      CW.IsRegularCW (univ : Set X) ∧ RelCWComplex.Finite (univ : Set X) ∧
        Nonempty (P ≃o CW.FacePoset X) ∧
        Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  have : Finite (WithBot (WithTop P)) := inferInstanceAs (Finite (Option (Option P)))
  obtain ⟨φ⟩ := section_12_nonempty_orderIso_Ioo P
  obtain ⟨hm, C, h1, h2, ⟨ψ⟩⟩ := exists_regular_sphere_of_isThinPoset hthin
    (isConstructible_orderComplex_of_orderIso φ h)
  exact ⟨_, inferInstance, inferInstance, C, h1, h2, ⟨φ.trans ψ⟩, hm⟩

end TopologicalMethods
