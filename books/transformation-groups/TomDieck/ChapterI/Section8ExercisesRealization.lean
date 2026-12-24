module

public import TopComb.ClassifyingSpaces.SimplicialRealization.Universal

/-!
# Chapter I, Section 8: `EG` as a geometric realization

Exercise 15 of (8.22) of Chapter I of T. tom Dieck, *Transformation Groups* (p. 66): for a compact
Lie group `G` the space `EG` is the geometric realization of the simplicial space with the space
`Gⁿ⁺¹` of `n`-simplices.

The geometric realization `TopComb.SimplicialRealization X` of a simplicial space `X` is the
quotient of the disjoint union of the spaces `X_n × Δⁿ` by the relation `(X(f) x, t) ~ (x, f_* t)`
for the morphisms `f` of the simplex category. The book gives the references Milgram, Steenrod and
May for the exercise.
-/

public section

noncomputable section

open CategoryTheory Convexity MulAction Opposite Topology TopComb TopComb.SimplicialRealization

universe u

namespace TomDieck

variable (G : Type u) [TopologicalSpace G]

/-- **Exercise I.(8.22) 15** (p. 66), the simplicial space. The space of `n`-simplices is `Gⁿ⁺¹`,
and a morphism `f : [m] → [n]` maps `(x_0, …, x_n)` to `(x_{f 0}, …, x_{f m})`. The realization is
the quotient of the disjoint union of the spaces `Gⁿ⁺¹ × Δⁿ`, and `[f^* x, t] = [x, f_* t]`. -/
theorem exercise_I_8_22_15_simplicial :
    (∀ n : SimplexCategory, (groupPowers G).obj (op n) = TopCat.of (Fin (n.len + 1) → G)) ∧
    (∀ {m n : SimplexCategory} (f : m ⟶ n) (x : Fin (n.len + 1) → G) (i : Fin (m.len + 1)),
      ((groupPowers G).map f.op).hom x i = x (f.toOrderHom i)) ∧
    IsQuotientMap (fun p : Σ n : SimplexCategory,
      (groupPowers G).obj (op n) × StdSimplex ℝ (Fin (n.len + 1)) =>
        SimplicialRealization.mk p.1 p.2) ∧
    ∀ {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (x : Fin (n + 1) → G)
      (t : StdSimplex ℝ (Fin (m + 1))), powerMk m (x ∘ f) t = powerMk n x (t.map f) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, isQuotientMap_mk, powerMk_comp⟩

variable {G} [Group G]

/-- **Exercise I.(8.22) 15** (p. 66). Let `G` be a compact Lie group. The geometric realization of
the simplicial space `[n] ↦ Gⁿ⁺¹`, with the action `g [x, t] = [g x, t]`, is a model for `EG`: the
action is continuous, the realization is a numerable principal `G`-space, it is contractible, and
it is universal: each numerable principal `G`-space has a `G`-map into it, and any two such maps
are `G`-homotopic. -/
theorem exercise_I_8_22_15 [IsTopologicalGroup G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    (∀ (g : G) (n : ℕ) (x : Fin (n + 1) → G) (t : StdSimplex ℝ (Fin (n + 1))),
      g • powerMk n x t = powerMk n (fun i => g * x i) t) ∧
    ContinuousSMul G (SimplicialRealization (groupPowers G)) ∧
    MilnorJoin.IsNumerablePrincipal G (SimplicialRealization (groupPowers G)) ∧
    ContractibleSpace (SimplicialRealization (groupPowers G)) ∧
    IsUniversalPrincipal G (SimplicialRealization (groupPowers G)) := by
  have : T2Space G := hG.1
  exact ⟨smul_powerMk, inferInstance, isNumerablePrincipal_groupPowers hG, inferInstance,
    isUniversalPrincipal_groupPowers hG⟩

end TomDieck
