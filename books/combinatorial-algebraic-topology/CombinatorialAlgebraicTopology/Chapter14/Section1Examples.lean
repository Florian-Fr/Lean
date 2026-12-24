module

public import TopComb.AcyclicCat.QuotientExamples
public import TopComb.Morse.PartitionQuotient

/-!
# Chapter 14, Section 1: Examples of quotients of order complexes

D. N. Kozlov, *Combinatorial Algebraic Topology*, Examples 14.5, 14.6 and 14.7, p. 248.

For a poset `P`, `Δ(P)` is the nerve of `P`; its simplices of dimension `m` are the increasing
sequences `x₀ ≤ ⋯ ≤ xₘ`. The quotient by an action is `orbitSSet`, and its realization is the
topological quotient by `orbitsRealizationHomeomorph`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial Convexity
open TopComb TopComb.AcyclicCat

namespace CombinatorialAlgebraicTopology

/-- **Example 14.5** (p. 248), the orbits. Two chains of subsets of `[n]` lie in the same orbit of
the symmetric group if and only if the sequences of the cardinalities of their members are equal. -/
theorem example_14_5_orbits (n : ℕ) {m : ℕ} (s t : (nerve (Finset (Fin n))) _⦋m⦌) :
    (∃ g : Equiv.Perm (Fin n), ∀ i : Fin (m + 1), (s.obj i).map g.toEmbedding = t.obj i) ↔
      ∀ i : Fin (m + 1), (s.obj i).card = (t.obj i).card :=
  ⟨fun ⟨_, h⟩ i => (Finset.card_map _).symm.trans (congrArg Finset.card (h i)),
    exists_permFinsetAction_eq s.monotone t.monotone⟩

/-- **Example 14.5** (p. 248). The quotient `Δ(B_n)/S_n` is a simplex of dimension `n`: there is an
isomorphism with the standard simplex that maps the orbit of a chain to the sequence of the
cardinalities of its members. -/
theorem example_14_5 (n : ℕ) :
    ∃ e : orbitSSet (posetNerveAction (permFinsetAction (Fin n))) ≅ (Δ[n] : SSet.{0}),
      ∀ (m : ℕ) (s : (nerve (Finset (Fin n))) _⦋m⦌) (i : Fin (m + 1)),
        ((e.hom.app (op ⦋m⦌)
          ((orbitsπ (posetNerveAction (permFinsetAction (Fin n)))).app (op ⦋m⦌) s)) i : ℕ) =
            (s.obj i).card :=
  ⟨booleanQuotientIso n, fun _ s i => booleanQuotientIso_hom_app n s i⟩

/-- **Example 14.5** (p. 248), the space. The topological quotient of `Δ(B_n)` by the symmetric
group is homeomorphic to the geometric standard simplex of dimension `n`. -/
theorem example_14_5_space (n : ℕ) :
    Nonempty (RealizationOrbits (posetNerveAction (permFinsetAction (Fin n))) ≃ₜ
      StdSimplex ℝ (Fin (n + 1))) :=
  ⟨(orbitsRealizationHomeomorph _).trans (booleanQuotientHomeomorph n)⟩

/-- **Example 14.6** (p. 248). Let `P` be the ordinal sum of `n + 1` copies of the antichain with
two elements. There is a homeomorphism of `Δ(P)` with the sphere of dimension `n` such that the
nontrivial element of `ℤ₂`, which interchanges the two elements of every copy, acts as the antipodal
map. The topological quotient of `Δ(P)` by `ℤ₂` is homeomorphic to the real projective space of
dimension `n`; the homeomorphism is induced by the first one. -/
theorem example_14_6 (n : ℕ) :
    ∃ h : SSet.toTop.obj (nerve (TwoPointLevels (n + 1))) ≃ₜ Examples.Sphere n,
      (∀ z, h (SSet.toTop.map (nerveAction (diagonalAction (n + 1)) boolSwap).asHom z) = -h z) ∧
      ∃ e : RealizationOrbits (nerveAction (diagonalAction (n + 1))) ≃ₜ
          TauCeti.RealProjectiveSpace n,
        ∀ z, e (Quotient.mk _ z) = TauCeti.RealProjectiveSpace.mk n (h z) :=
  ⟨levelsNerveHomeomorph n, levelsNerveHomeomorph_swap, exists_levelsOrbitHomeomorph n⟩

/-- **Example 14.6** (p. 248), the quotient of the order complex. The realization of `Δ(P)/ℤ₂` is
homeomorphic to the real projective space of dimension `n`. -/
theorem example_14_6_quotient (n : ℕ) :
    Nonempty (SSet.toTop.obj (orbitSSet (nerveAction (diagonalAction (n + 1)))) ≃ₜ
      TauCeti.RealProjectiveSpace n) :=
  ⟨levelsQuotientHomeomorph n⟩

/-- **Example 14.7** (p. 248), the action. The symmetric group acts on the partitions of `[n]` that
are different from the smallest and the largest one: `x` and `y` lie in the same block of `g(r)` if
and only if `g⁻¹(x)` and `g⁻¹(y)` lie in the same block of `r`. -/
theorem example_14_7_action (n : ℕ) (g : Equiv.Perm (Fin n)) (r : ProperPartition (Fin n))
    (x y : Fin n) : (permPartitionAction (Fin n) g r).1 x y ↔ r.1 (g⁻¹ x) (g⁻¹ y) := Iff.rfl

/-- **Example 14.7** (p. 248), the quotient complex. The quotient `Δ(Π̄_n)/S_n` is a regular trisp;
its simplices are the orbits of the simplices of `Δ(Π̄_n)`. -/
theorem example_14_7 (n : ℕ) :
    partitionQuotient (Fin n) = orbitSSet (posetNerveAction (permPartitionAction (Fin n))) ∧
      (partitionQuotient (Fin n)).Nonsingular ∧
      ∀ (m : ℕ) (s t : (nerve (ProperPartition (Fin n))) _⦋m⦌),
        (show (partitionQuotient (Fin n)) _⦋m⦌ from
          (orbitsπ (posetNerveAction (permPartitionAction (Fin n)))).app (op ⦋m⦌) s) =
            (orbitsπ (posetNerveAction (permPartitionAction (Fin n)))).app (op ⦋m⦌) t ↔
          ∃ g : Equiv.Perm (Fin n), ∀ i : Fin (m + 1),
            permPartitionAction (Fin n) g (t.obj i) = s.obj i := by
  refine ⟨rfl, inferInstance, fun m s t => (orbitsπ_eq_iff _).trans (exists_congr fun g => ?_)⟩
  exact ⟨fun h i => congrArg (fun r : (nerve (ProperPartition (Fin n))) _⦋m⦌ => r.obj i) h,
    fun h => nerveSimplex_ext h⟩

end CombinatorialAlgebraicTopology
