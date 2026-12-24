module

public import TopComb.AcyclicCat.QuotientTrisp
public import TopComb.Trisp.ChainOrbits

/-!
# Regular quotients of nerves

Let a group `G` act on an acyclic category `C`. The simplices of the quotient `Δ(C)/G` are the
orbits of the simplices of `Δ(C)`. The quotient is a regular trisp if and only if there is no arrow
between two different objects of an orbit
(`TopComb.AcyclicCat.nonsingular_orbitSSet_nerveAction_iff` for the simplicial set,
`TopComb.AcyclicCat.isRegular_orbitGluing_nerveGluingAction_iff` for the gluing data). This holds if
`C` has finitely many objects or if `G` is finite.

For an action on a regular trisp, the quotient is regular if and only if Condition
(S2) holds (`TopComb.GluingData.isRegular_orbitGluing_iff`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Propositions 14.3 and 14.4.
-/

@[expose] public section

open CategoryTheory Opposite SSet

open scoped Simplicial

universe w v u

namespace TopComb

namespace GluingData

variable {G : Type w} [Group G] {S : GluingData.{u}} (ρ : G →* End S)

/-- **The quotient of a regular trisp is regular if and only if the action satisfies
Condition (S2).** -/
theorem isRegular_orbitGluing_iff (hS : S.IsRegular) :
    (orbitGluing ρ).IsRegular ↔ FixesCommonVertices ρ := by
  refine ⟨fun h g n s i j hij => ?_, isRegular_orbits ρ hS⟩
  rw [app_vertex] at hij
  obtain rfl : j = i := h n ((orbitsπ ρ).app _ s) (by
    rw [vertex_orbitsπ, vertex_orbitsπ]
    exact (orbitsπ_eq_iff ρ).2 ⟨g, hij⟩)
  exact hij

end GluingData

namespace AcyclicCat

open GluingData

variable {C : Type u} [Category.{v} C] [IsAcyclicCat C] {G : Type w} [Group G]
  (ρ : G →* End (Cat.of C))

variable {ρ}

omit [IsAcyclicCat C] in
/-- If there is no arrow between two different objects of an orbit, then a group element that maps
an object of a chain to an object of the chain fixes this object. -/
theorem HasAntichainOrbits.act_eq_of_chain (h : HasAntichainOrbits ρ) {n : ℕ}
    (s : ComposableArrows C n) (g : G) {i j : Fin (n + 1)}
    (hij : (act ρ g).obj (s.obj i) = s.obj j) : s.obj i = s.obj j := by
  rcases le_total i j with hle | hle
  · exact h.eq ⟨g, hij⟩ (s.map (homOfLE hle))
  · exact (h.eq (SameObjOrbit.symm ⟨g, hij⟩) (s.map (homOfLE hle))).symm

variable (ρ)

/-- **The action on the nerve satisfies Condition (S2) if and only if there is no arrow between two
different objects of an orbit.** -/
theorem fixesCommonVertices_nerveGluingAction_iff :
    FixesCommonVertices (nerveGluingAction ρ) ↔ HasAntichainOrbits ρ := by
  constructor
  · intro h g x f
    by_contra hne
    have hinj : Function.Injective (ComposableArrows.mk₁ f).obj := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij.symm hne
      · exact absurd hij hne
      · rfl
    let s : (nerveGluing C).Simplex 1 := simplexOfFunctor (ComposableArrows.mk₁ f) hinj
    have h₁ := h g 1 s 0 1 (by rw [vertex_eq_nerveVertex, vertex_eq_nerveVertex]; rfl)
    rw [← app_vertex, vertex_eq_nerveVertex, vertex_eq_nerveVertex] at h₁
    exact hne (act_obj_injective ρ g (nerveVertex_injective h₁))
  · intro h g n s i j hij
    rw [vertex_eq_nerveVertex, vertex_eq_nerveVertex] at hij
    have h₁ : (act ρ g).obj ((simplexFunctorOf s).obj i) = (simplexFunctorOf s).obj j :=
      nerveVertex_injective hij
    have h₂ := h.act_eq_of_chain (simplexFunctorOf s) g h₁
    rw [← app_vertex, vertex_eq_nerveVertex, vertex_eq_nerveVertex]
    refine congrArg nerveVertex ?_
    change (act ρ g).obj ((simplexFunctorOf s).obj j) = _
    rw [← h₂]
    exact h₁.trans h₂.symm

/-- The trisp `Δ(C)` of an acyclic category is regular. -/
theorem isRegular_nerveGluing : (nerveGluing C).IsRegular :=
  fun _ s i j h => simplexFunctorOf_obj_injective s (nerveVertex_injective
    ((vertex_eq_nerveVertex s i).symm.trans (h.trans (vertex_eq_nerveVertex s j))))

/-- **The quotient `Δ(C)/G` is a regular trisp if and only if there is no arrow between two
different objects of an orbit.** -/
theorem isRegular_orbitGluing_nerveGluingAction_iff :
    (orbitGluing (nerveGluingAction ρ)).IsRegular ↔ HasAntichainOrbits ρ :=
  (isRegular_orbitGluing_iff _ isRegular_nerveGluing).trans
    (fixesCommonVertices_nerveGluingAction_iff ρ)

/-- The quotient of the nerve by a group action is a nonsingular simplicial set if and only if there
is no arrow between two different objects of an orbit. -/
theorem nonsingular_orbitSSet_nerveAction_iff :
    (orbitSSet (nerveAction ρ)).Nonsingular ↔ HasAntichainOrbits ρ := by
  have hv {n : ℕ} (s : (nerve C) _⦋n⦌) (i : Fin (n + 1)) :
      vertexAt s i = ComposableArrows.mk₀ (s.obj i) := ComposableArrows.ext₀ rfl
  constructor
  · intro h g x f
    by_contra hne
    let s : (nerve C) _⦋1⦌ := ComposableArrows.mk₁ f
    have hs : s ∈ (nerve C).nonDegenerate 1 := by
      refine (mem_nonDegenerate_iff_ne s).2 fun i => ?_
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact fun h' => hne (Eq.symm h')
    have h₁ := injective_vertexAt ((orbitsπ_mem_nonDegenerate_iff (nerveAction ρ) s).2 hs)
      (a₁ := 1) (a₂ := 0) ((orbitsπ_eq_iff (nerveAction ρ)).2 ⟨g, by
        refine (congrArg ((nerveAction ρ g).asHom.app (op ⦋0⦌)) (hv s 0)).trans
          (Eq.trans ?_ (hv s 1).symm)
        exact ComposableArrows.ext₀ rfl⟩)
    exact absurd h₁ (by decide)
  · intro h
    refine nonsingular_orbits _ fun g n s i j hij => ?_
    rw [hv, hv] at hij
    have h₁ : (act ρ g).obj (s.obj i) = s.obj j :=
      congrArg (fun F : ComposableArrows C 0 => F.obj 0) hij
    have h₂ := h.act_eq_of_chain s g h₁
    rw [hv]
    refine ComposableArrows.ext₀ ?_
    change (act ρ g).obj (s.obj j) = s.obj j
    rw [← h₂]
    exact h₁.trans h₂.symm

end AcyclicCat

end TopComb
