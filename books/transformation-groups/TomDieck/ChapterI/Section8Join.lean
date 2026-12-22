module

public import TopComb.TransformationGroups.TwistedJoinBundle

/-!
# Chapter I, Section 8: the universal twisted bundle

T. tom Dieck, *Transformation Groups*, I(8.11)–(8.12), pp. 58–59.
The disjoint union `LocalFamily α` uses the homogeneous graph models for local objects.
The total space is its countable join in the Milnor topology, and the base its quotient
by the structure group. Right principal actions are written as left actions by inversion,
as in `Section8.lean`. A bundle map consists of an equivariant map of total spaces and the
equivariant map it covers on the bases. The homotopies in (8.12)(ii) run through such pairs.
-/

@[expose] public section

open TopComb TopComb.TwistedBundle MulAction

namespace TomDieck

variable {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  {α : Γ →* MulAut G}

/-- **Display I.(8.11)** (p. 58). For the countable join of the local objects the orbit
projection `E(Γ, α, G) → B(Γ, α, G) = E(Γ, α, G)/G` is a continuous `Γ`-map. -/
theorem display_I_8_11 (α : Γ →* MulAut G) :
    letI := leftAction α (JoinTotal α)
    letI := rightAction α (JoinTotal α)
    letI := joinBaseAction α
    JoinTotal α = MilnorJoin (LocalFamily α) ∧
      JoinBase α = orbitRel.Quotient G (JoinTotal α) ∧
      joinProj α = Quotient.mk (orbitRel G (JoinTotal α)) ∧
      Continuous (joinProj α) ∧
      ∀ (γ : Γ) x, joinProj α (γ • x) = γ • joinProj α x :=
  ⟨rfl, rfl, rfl, continuous_joinProj α, joinProj_smul α⟩

/-- **Theorem I.(8.12)(i)** (p. 58). The join projection is a numerable twisted bundle. -/
theorem theorem_I_8_12_i [IsTopologicalGroup Γ] [IsTopologicalGroup G]
    (hα : Continuous fun z : Γ × G => α z.1 z.2) :
    letI := leftAction α (JoinTotal α)
    letI := rightAction α (JoinTotal α)
    letI := joinBaseAction α
    ∃ h : IsTwistedBundle α (joinProj α), h.IsNumerable :=
  ⟨joinTwisted hα, joinNumerable hα⟩

/-- **Theorem I.(8.12)(ii)** (pp. 58–59). Every numerable twisted bundle admits a bundle
map to the join projection. Any two such maps are homotopic through twisted bundle maps. -/
theorem theorem_I_8_12_ii {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [MulAction G X] [MulAction Γ X] [MulAction Γ B] {p : X → B}
    (h : IsTwistedBundle α p) (hn : h.IsNumerable) :
    (∃ F f, IsJoinMap h F f) ∧
      ∀ (F₀ F₁ : C(X, JoinTotal α)) (f₀ f₁ : C(B, JoinBase α)),
        IsJoinMap h F₀ f₀ → IsJoinMap h F₁ f₁ →
        ∃ (H : F₀.Homotopy F₁) (k : f₀.Homotopy f₁), ∀ t, IsJoinMap h (H.curry t) (k.curry t) :=
  ⟨exists_join_bundle_map h hn, fun _ _ _ _ => join_homotopy h⟩

end TomDieck
