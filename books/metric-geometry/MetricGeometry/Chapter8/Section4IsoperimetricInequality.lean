module

public import TopComb.LinearIsoperimetry.HyperbolicGroups
public import TopComb.NonpositiveCurvatureGroups.Overview

/-!
# Chapter 8, Section 4: the linear isoperimetric inequality for groups

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 296–298: 8.4.30, 8.4.31, 8.4.33.

A group `Γ` with the generators `g_1, …, g_k` is given by `P : Group.Generators Γ ι` with a finite
type `ι`. A word in the letters `g_i`, `g_i⁻¹` is a list of pairs `(i, b)`, where `b` is `true` for
`g_i` and `false` for `g_i⁻¹`, and its value is `P.wordProd ω`. The relations are a set `R` of
words.
-/

@[expose] public section

open Set TauCeti TopComb.GromovHyperbolic TopComb.LengthSpaces TopComb.LinearIsoperimetry
  TopComb.NonpositiveCurvatureGroups

namespace MetricGeometry

variable {Γ ι : Type*} [Group Γ] {P : Group.Generators Γ ι} {R : Set (List (ι × Bool))}

/-- **Simple modifications** (p. 296): a simple modification of a word is the insertion or the
deletion of a relation, or the insertion or the deletion of a generator next to its inverse. -/
theorem simpleModification_iff {ω ω' : List (ι × Bool)} : SimpleModification R ω ω' ↔
    (∃ u v, ∃ r ∈ R, ω = u ++ v ∧ ω' = u ++ r ++ v) ∨
    (∃ u v, ∃ r ∈ R, ω = u ++ r ++ v ∧ ω' = u ++ v) ∨
    (∃ u v i b, ω = u ++ v ∧ ω' = u ++ [(i, b), (i, !b)] ++ v) ∨
    ∃ u v i b, ω = u ++ [(i, b), (i, !b)] ++ v ∧ ω' = u ++ v := by
  constructor
  · rintro (⟨u, v, hr⟩ | ⟨u, v, hr⟩ | ⟨u, v, i, b⟩ | ⟨u, v, i, b⟩)
    · exact .inl ⟨u, v, _, hr, rfl, rfl⟩
    · exact .inr (.inl ⟨u, v, _, hr, rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨u, v, i, b, rfl, by simp⟩))
    · exact .inr (.inr (.inr ⟨u, v, i, b, by simp, rfl⟩))
  · rintro (⟨u, v, r, hr, rfl, rfl⟩ | ⟨u, v, r, hr, rfl, rfl⟩ | ⟨u, v, i, b, rfl, rfl⟩ |
      ⟨u, v, i, b, rfl, rfl⟩)
    · exact .insertRelator u v hr
    · exact .deleteRelator u v hr
    · simpa using SimpleModification.insertPair (R := R) u v i b
    · simpa using SimpleModification.deletePair (R := R) u v i b

/-- **The words with the same value** (p. 296): let `Γ` be the group with the generators `P` and the
relations `R`. Two words have the same value if and only if one of them can be transformed into the
other one by a sequence of simple modifications. -/
theorem section_8_4_wordProd_eq_iff
    (hR : Subgroup.normalClosure (FreeGroup.mk '' R) = P.lift.ker) {ω ω' : List (ι × Bool)} :
    P.wordProd ω = P.wordProd ω' ↔ ∃ n, TransformsIn R n ω ω' :=
  (isPresentation_iff_normalClosure.2 hR).wordProd_eq_iff

/-- The modifications of p. 296 without the insertion of a generator next to its inverse. -/
inductive RestrictedModification (R : Set (List (ι × Bool))) :
    List (ι × Bool) → List (ι × Bool) → Prop
  | insertRelator (u v : List (ι × Bool)) {r : List (ι × Bool)} (hr : r ∈ R) :
      RestrictedModification R (u ++ v) (u ++ r ++ v)
  | deleteRelator (u v : List (ι × Bool)) {r : List (ι × Bool)} (hr : r ∈ R) :
      RestrictedModification R (u ++ r ++ v) (u ++ v)
  | deletePair (u v : List (ι × Bool)) (i : ι) (b : Bool) :
      RestrictedModification R (u ++ [(i, b), (i, !b)] ++ v) (u ++ v)

/-- **The insertion of a generator next to its inverse is necessary** (p. 296): in the free group
with the generators `a`, `b` the words `a a⁻¹ b` and `b a a⁻¹` have the same value, and without such
insertions none of them can be transformed into the other one. -/
theorem section_8_4_insertion_necessary :
    let ω : List (Fin 2 × Bool) := [(0, true), (0, false), (1, true)]
    let ω' : List (Fin 2 × Bool) := [(1, true), (0, true), (0, false)]
    FreeGroup.mk ω = FreeGroup.mk ω' ∧
      ¬ Relation.ReflTransGen (RestrictedModification ∅) ω ω' ∧
      ¬ Relation.ReflTransGen (RestrictedModification ∅) ω' ω := by
  intro ω ω'
  have hlen {u v : List (Fin 2 × Bool)} (h : Relation.ReflTransGen (RestrictedModification ∅) u v) :
      u = v ∨ v.length < u.length := by
    induction h with
    | refl => exact .inl rfl
    | tail _ h ih =>
      have h1 : ∀ {u v : List (Fin 2 × Bool)}, RestrictedModification ∅ u v →
          v.length < u.length := by
        rintro _ _ (⟨u, v, hr⟩ | ⟨u, v, hr⟩ | ⟨u, v, i, b⟩)
        · exact hr.elim
        · exact hr.elim
        · simp only [List.length_append, List.length_cons, List.length_nil]
          omega
      rcases ih with rfl | ih
      · exact .inr (h1 h)
      · exact .inr ((h1 h).trans ih)
  refine ⟨?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (Quot.sound (r := FreeGroup.Red.Step) (b := [(1, true)]) ?_).trans
      (Quot.sound (r := FreeGroup.Red.Step) (b := [(1, true)]) ?_).symm
    · exact FreeGroup.Red.Step.not (L₁ := []) (x := (0 : Fin 2)) (b := true)
    · exact FreeGroup.Red.Step.not (L₁ := [((1 : Fin 2), true)]) (x := (0 : Fin 2)) (b := true)
  · rcases hlen h with h | h <;> simp [ω, ω'] at h
  · rcases hlen h with h | h <;> simp [ω, ω'] at h

/-- **Definition 8.4.30** (p. 296): the group satisfies a linear isoperimetric inequality if there
is a constant `C` such that every word of length `n` whose value is the identity can be transformed
into the empty word in at most `C n` simple modifications. -/
theorem definition_8_4_30 : SatisfiesLinearIsoperimetricInequality P R ↔
    ∃ C : ℕ, ∀ ω, P.wordProd ω = 1 → TransformsIn R (C * ω.length) ω [] :=
  Iff.rfl

/-- **Definition 8.4.31** (p. 297), the implication from Definition 8.4.25: a hyperbolic group is
finitely presented, and it satisfies a linear isoperimetric inequality for each presentation with
finitely many generators. -/
theorem definition_8_4_31 [Finite ι] (h : IsHyperbolicGroup Γ) :
    (∃ R : Set (List (ι × Bool)), R.Finite ∧
      Subgroup.normalClosure (FreeGroup.mk '' R) = P.lift.ker) ∧
    ∀ R : Set (List (ι × Bool)), Subgroup.normalClosure (FreeGroup.mk '' R) = P.lift.ker →
      SatisfiesLinearIsoperimetricInequality P R := by
  refine ⟨?_, fun R hR ↦ (isPresentation_iff_normalClosure.2 hR)
    |>.satisfiesLinearIsoperimetricInequality_of_isHyperbolicGroup h⟩
  obtain ⟨R, h1, h2⟩ := exists_finite_isPresentation P h
  exact ⟨R, h1, isPresentation_iff_normalClosure.1 h2⟩

/-- **Exercise 8.4.33** (p. 298): the fundamental group of a compact length space of curvature at
most `κ < 0`, for example of a compact manifold of negative curvature, satisfies a linear
isoperimetric inequality for each presentation with finitely many generators. -/
theorem exercise_8_4_33 {X : Type*} [MetricSpace X] [IsLengthSpace X] [CompactSpace X] {κ : ℝ}
    (hκ : κ < 0) [CurvatureLE κ X] (x : X) [Finite ι]
    (P : Group.Generators (FundamentalGroup X x) ι) {R : Set (List (ι × Bool))}
    (hR : Subgroup.normalClosure (FreeGroup.mk '' R) = P.lift.ker) :
    SatisfiesLinearIsoperimetricInequality P R :=
  (definition_8_4_31 (isHyperbolicGroup_fundamentalGroup hκ x)).2 R hR

end MetricGeometry
