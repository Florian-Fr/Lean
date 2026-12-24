module

public import TopComb.AcyclicCat.QuotientRegular
public import TopComb.AcyclicCat.QuotientSmallPosets
public import TopComb.Trisp.QuotientComplexExamples

/-!
# Chapter 14, Section 1: Quotients of simplicial actions

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 14.1.2, pp. 245–248: the Conditions (S1)
and (S2), Example 14.1 and Propositions 14.2, 14.3 and 14.4.

A group `G` acts on an abstract simplicial complex `K` by an action on the vertices that maps
simplices to simplices; the topological quotient is the space `orbitRel.Quotient G K.Realization` of
the orbits. The orbits of the simplices are the elements of `SimplexOrbit K G`, and the orbit of `σ`
is `simplexOrbitMk G σ`.

A trisp is given by its gluing data `S`, and an action is a homomorphism `ρ : G →* End S`. The
quotient is `orbitGluing ρ`, and `orbitsπ ρ` maps a simplex to its orbit.
-/

@[expose] public section

noncomputable section

open Set Topology Topology.RelCWComplex MulAction CategoryTheory Opposite TauCeti.SetLike
open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TopComb TopComb.GluingData TopComb.AcyclicCat
open scoped Simplicial

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

universe w v u

namespace CombinatorialAlgebraicTopology

section Simplicial

variable {V : Type u} (K : AbstractSimplicialComplex V) (G : Type v) [Group G] [MulAction G V]

/-- **Condition (S1)** (p. 246): if `g(σ) = σ` for a simplex `σ`, then `g` fixes the vertices
of `σ`. -/
theorem condition_S1 : FixesInvariantFaces K G ↔
    ∀ g : G, ∀ σ ∈ K, σ.map ⟨(g • ·), MulAction.injective g⟩ = σ → ∀ v ∈ σ, g • v = v := Iff.rfl

/-- **Condition (S2)** (p. 246): for every group element `g` and every simplex `σ`, the element `g`
fixes the elements of `g(σ) ∩ σ`. -/
theorem condition_S2 : Smith.ConditionA K G ↔
    ∀ g : G, ∀ σ ∈ K, ∀ v ∈ σ.map ⟨(g • ·), MulAction.injective g⟩, v ∈ σ → g • v = v := by
  constructor
  · intro h g σ hσ v hv hv'
    obtain ⟨w, hw, hwv⟩ := Finset.mem_map.1 hv
    exact h g hσ v hv' ⟨w, hw, hwv⟩
  · intro h g σ hσ v hv ⟨w, hw, hwv⟩
    exact h g σ hσ v (Finset.mem_map.2 ⟨w, hw, hwv⟩) hv

variable {K G} in
/-- Condition (S2) implies Condition (S1) (p. 246). -/
theorem condition_S2_implies_S1 (h : Smith.ConditionA K G) : FixesInvariantFaces K G :=
  h.fixesInvariantFaces

/-- **The reflection of an interval** (p. 246). The group `ℤ₂` acts on the interval with the
vertices `0` and `1` by interchanging the vertices. Condition (S1) does not hold. The topological
quotient is an interval; one of its end points is the orbit of the vertices, and the other end point
is the orbit of the midpoint, which is not a vertex. -/
theorem section_14_1_2_interval :
    ¬ FixesInvariantFaces (⊤ : AbstractSimplicialComplex (ZMod 2)) (Multiplicative (ZMod 2)) ∧
      ∃ e : orbitRel.Quotient (Multiplicative (ZMod 2))
          (⊤ : AbstractSimplicialComplex (ZMod 2)).Realization ≃ₜ unitInterval,
        (∀ x, e (Quotient.mk _ x) = 1 ↔
          ∃ v, x = (⊤ : AbstractSimplicialComplex (ZMod 2)).vertex v) ∧
        ∀ x, e (Quotient.mk _ x) = 0 ↔ x.1 0 = 1 / 2 ∧ x.1 1 = 1 / 2 := by
  obtain ⟨e, he⟩ := exists_intervalOrbitHomeomorph
  exact ⟨not_fixesInvariantFaces_interval, e, intervalOrbitHomeomorph_eq_one_iff he,
    intervalOrbitHomeomorph_eq_zero_iff he⟩

/-- **Example 14.1** (p. 246). The cyclic group with three elements acts on the hollow triangle by
the cyclic shift of the vertices. Condition (S1) holds and Condition (S2) does not hold. -/
theorem example_14_1 :
    FixesInvariantFaces (simplexBoundaryUniv (ZMod 3)) (Multiplicative (ZMod 3)) ∧
      ¬ Smith.ConditionA (simplexBoundaryUniv (ZMod 3)) (Multiplicative (ZMod 3)) :=
  ⟨fixesInvariantFaces_hollowTriangle, not_conditionA_hollowTriangle⟩

variable [K.IsSimplicialAction G]

/-- **Proposition 14.2(1)** (p. 246). Let a finite group `G` act on a simplicial complex `K` with
Condition (S1). Then `K/G` is a CW complex. Its cells of dimension `n` are the orbits of the
simplices of dimension `n`; the open cell and the closed cell of the orbit of `σ` are the images of
the open simplex and of the closed simplex `σ`. The complex `K` can be infinite. -/
theorem proposition_14_2_1 [Finite G] (h : FixesInvariantFaces K G) :
    ∃ (_ : CWComplex (univ : Set (orbitRel.Quotient G K.Realization)))
      (e : ∀ n : ℕ, {α : SimplexOrbit K G // α.card = n + 1} ≃
        cell (univ : Set (orbitRel.Quotient G K.Realization)) n),
      ∀ (n : ℕ) (σ : Face K) (hσ : σ.1.card = n + 1),
        openCell n (e n ⟨simplexOrbitMk G σ, (SimplexOrbit.card_mk σ).trans hσ⟩) =
          Quotient.mk (orbitRel G K.Realization) '' {x | x.1.support = σ.1} ∧
        closedCell n (e n ⟨simplexOrbitMk G σ, (SimplexOrbit.card_mk σ).trans hσ⟩) =
          Quotient.mk (orbitRel G K.Realization) '' {x | x.1.support ⊆ σ.1} :=
  exists_realizationOrbitCWComplex h

/-- **Proposition 14.2(2)** (p. 246). If the action satisfies Condition (S2), then `K/G` is a
generalized simplicial complex. Its cells are the orbits of the simplices, `[σ] ≤ [τ]` if a group
element maps `σ` into `τ`, and the vertices of `[σ]` are the orbits of the vertices of `σ`. The
space of this complex is the topological quotient, and the image of the closed simplex `σ` is the
simplex `[σ]`. The complex and the group can be infinite. -/
theorem proposition_14_2_2 (h : Smith.ConditionA K G) :
    ∃ (L : GeneralizedComplex (orbitRel.Quotient G V)) (c : SimplexOrbit K G ≃ L.Cell),
      (∀ σ τ : Face K, c (simplexOrbitMk G σ) ≤ c (simplexOrbitMk G τ) ↔
        ∃ g : G, σ.1.map ⟨(g • ·), MulAction.injective g⟩ ⊆ τ.1) ∧
      (∀ (σ : Face K) (z : orbitRel.Quotient G V),
        z ∈ L.vert (c (simplexOrbitMk G σ)) ↔ ∃ v ∈ σ.1, orbitQuotMk G v = z) ∧
      ∃ e : orbitRel.Quotient G K.Realization ≃ₜ L.Space, ∀ σ : Face K,
        e '' (Quotient.mk (orbitRel G K.Realization) '' {x | x.1.support ⊆ σ.1}) =
          range (GeneralizedComplex.cellPoint (c (simplexOrbitMk G σ))) :=
  ⟨quotientComplex K G h, Equiv.refl _, fun _ _ => SimplexOrbit.mk_le_mk_iff,
    fun _ _ => SimplexOrbit.mem_vert_mk, quotientComplexHomeomorph K G h,
    image_quotientComplexHomeomorph h⟩

end Simplicial

section Trisps

variable {G : Type w} [Group G] {S : GluingData.{u}} (ρ : G →* End S)

/-- **Proposition 14.3(1)** (p. 247). The quotient of a trisp by a group action is a trisp whose
simplices are the orbits of the simplices, and its space is the topological quotient. The trisp and
the group can be infinite. -/
theorem proposition_14_3_1 :
    (∀ n : ℕ, Function.Surjective
      (fun s : S.Simplex n => (show (orbitGluing ρ).Simplex n from (orbitsπ ρ).app _ s))) ∧
    (∀ (n : ℕ) (s s' : S.Simplex n),
      (show (orbitGluing ρ).Simplex n from (orbitsπ ρ).app _ s) = (orbitsπ ρ).app _ s' ↔
        ∃ g : G, (ρ g).asHom.app _ s' = s) ∧
    Nonempty ((orbitGluing ρ).Space ≃ₜ RealizationOrbits (toSSetAction ρ)) :=
  ⟨fun _ => orbitsπ_surjective ρ _, fun _ _ _ => orbitsπ_eq_iff ρ,
    ⟨orbitGluingSpaceHomeomorph ρ⟩⟩

/-- **The formula (14.1)** (p. 247): `B_f(X/G)([σ]) = [B_f(X)(σ)]`. -/
theorem display_14_1 {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : S.Simplex n) :
    face (S := orbitGluing ρ) f ((orbitsπ ρ).app _ s) = (orbitsπ ρ).app _ (face f s) :=
  face_orbitsπ ρ f s

/-- The first step in the proof of **Proposition 14.3(1)** (p. 247): Condition (S1) holds for every
action on a trisp. -/
theorem proposition_14_3_1_S1 {n : ℕ} {s : S.Simplex n} {g : G} (h : (ρ g).asHom.app _ s = s)
    (i : Fin (n + 1)) : (ρ g).asHom.app _ (vertex s i) = vertex s i :=
  vertex_fixed ρ h i

/-- **Condition (S2)** for an action on a trisp (p. 247): every group element `g` fixes the common
vertices of `g(σ)` and `σ`. -/
theorem condition_S2_trisp : FixesCommonVertices ρ ↔
    ∀ (g : G) (n : ℕ) (s : S.Simplex n) (i j : Fin (n + 1)),
      vertex ((ρ g).asHom.app _ s) i = vertex s j → (ρ g).asHom.app _ (vertex s j) = vertex s j :=
  Iff.rfl

/-- **Proposition 14.3(2)** (p. 247). The quotient of a regular trisp by an action with
Condition (S2) is regular. -/
theorem proposition_14_3_2 (hS : S.IsRegular) (hρ : FixesCommonVertices ρ) :
    (orbitGluing ρ).IsRegular :=
  isRegular_orbits ρ hS hρ

/-- **Proposition 14.3(2)** (p. 247), with the converse. For an action on a regular trisp, the
quotient is regular if and only if Condition (S2) holds. -/
theorem proposition_14_3_2_iff (hS : S.IsRegular) :
    (orbitGluing ρ).IsRegular ↔ FixesCommonVertices ρ :=
  isRegular_orbitGluing_iff ρ hS

end Trisps

section Nerves

variable {C : Type u} [Category.{v} C] [IsAcyclicCat C] {G : Type w} [Group G]
  (ρ : G →* End (Cat.of C))

/-- **Proposition 14.4** (p. 247). Let a group `G` act on an acyclic category `C`, and let `G` be
finite or let `C` have finitely many objects. Then `Δ(C)/G` is a regular trisp; its simplices are
the orbits of the simplices of `Δ(C)`. The action satisfies Condition (S2). -/
theorem proposition_14_4 (h : Finite G ∨ Finite C) :
    (orbitGluing (nerveGluingAction ρ)).IsRegular ∧ FixesCommonVertices (nerveGluingAction ρ) ∧
      ∀ (n : ℕ) (s s' : (nerveGluing C).Simplex n),
        (show (orbitGluing (nerveGluingAction ρ)).Simplex n from
          (orbitsπ (nerveGluingAction ρ)).app _ s) = (orbitsπ (nerveGluingAction ρ)).app _ s' ↔
            ∃ g : G, (nerveGluingAction ρ g).asHom.app _ s' = s := by
  have h₁ : HasAntichainOrbits ρ := by
    obtain _ | _ := h
    · exact .of_finite_group
    · exact .of_finite_objects
  exact ⟨(isRegular_orbitGluing_nerveGluingAction_iff ρ).2 h₁,
    (fixesCommonVertices_nerveGluingAction_iff ρ).2 h₁, fun _ _ _ => orbitsπ_eq_iff _⟩

/-- A step in the proof of **Proposition 14.4** (p. 247): if there is a morphism between `x` and
`g(x)`, in one of the two directions, then `g(x) = x`. The group is finite or the category has
finitely many objects. -/
theorem proposition_14_4_fixed (h : Finite G ∨ Finite C) (g : G) (x : C)
    (hx : Nonempty (x ⟶ (act ρ g).obj x) ∨ Nonempty ((act ρ g).obj x ⟶ x)) :
    (act ρ g).obj x = x := by
  have h₁ : HasAntichainOrbits ρ := by
    obtain _ | _ := h
    · exact .of_finite_group
    · exact .of_finite_objects
  obtain ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ := hx
  · exact h₁ f
  · exact h₁.eq (SameObjOrbit.symm ⟨g, rfl⟩) f

/-- **Proposition 14.4** (p. 247), without finiteness. The trisp `Δ(C)/G` is regular if and only if
there is no morphism between two different objects of an orbit. -/
theorem proposition_14_4_iff : (orbitGluing (nerveGluingAction ρ)).IsRegular ↔
    ∀ (g : G) (x : C), Nonempty (x ⟶ (act ρ g).obj x) → (act ρ g).obj x = x :=
  (isRegular_orbitGluing_nerveGluingAction_iff ρ).trans
    ⟨fun h _ _ ⟨f⟩ => h f, fun h g x f => h g x ⟨f⟩⟩

/-- **Proposition 14.4** (p. 247), an example for the finiteness. For the translations of the
integers, as a poset, the quotient of the order complex is not regular. -/
theorem proposition_14_4_integers : ∃ ρ : Multiplicative ℤ →* End (Cat.of ℤ),
    ¬ (orbitGluing (nerveGluingAction ρ)).IsRegular :=
  ⟨translationAction, fun h => not_isAcyclicCat_quotientCat_translationAction
    (isAcyclicCat_quotientCat_iff.2 ((isRegular_orbitGluing_nerveGluingAction_iff _).1 h))⟩

end Nerves

end CombinatorialAlgebraicTopology
