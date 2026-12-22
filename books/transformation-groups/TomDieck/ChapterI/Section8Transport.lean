module

public import TopComb.TransformationGroups.TwistedTransportFinite
public import TopComb.TransformationGroups.TwistedClassification

/-!
# Chapter I, Section 8: transport and the homotopy theorem

T. tom Dieck, *Transformation Groups*, (8.13) and (8.15), p. 59. The cylinder carries the
action of `Γ` on its first factor. A bundle map commutes with both the structure group `G`
and the acting group `Γ`. In (8.15) a homotopy is a `Γ`-map `Y × I → B`. An isomorphism
of the endpoint pullbacks is a homeomorphism over `Y` commuting with both actions.

For compact Lie groups the two statements hold for numerable twisted bundles over
arbitrary bases. For discrete structure groups the results hold without
numerability. For finite acting groups the results hold for locally trivial twisted bundles
when `Y` is T₁ and `Y/Γ` is paracompact Hausdorff.
-/

@[expose] public section

open TopComb TopComb.TwistedBundle unitInterval MulAction

namespace TomDieck

variable {Γ G X B Y : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace B] [MulAction G X] [MulAction Γ X] [MulAction Γ B]
  {α : Γ →* MulAut G} {p : X → B} [TopologicalSpace Y] [MulAction Γ Y] {r : X → Y × I}

local instance cylinderActionForTransport : MulAction Γ (Y × I) := cylinderAction Γ Y

section CompactLie

variable [IsTopologicalGroup Γ] [IsTopologicalGroup G] [CompactSpace Γ] [CompactSpace G]
  [ContinuousSMul Γ Y] (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hΓ hG

/-- **Proposition I.(8.13)** for compact Lie groups. A numerable twisted bundle over
`Y × I` admits a bundle map over `(y,t) ↦ (y,1)`. -/
theorem proposition_I_8_13 (hr : IsTwistedBundle α r) (hn : hr.IsNumerable) :
    HasTransport Γ G r :=
  hr.hasTransport_of_numerable hΓ hG hn

/-- **Theorem I.(8.15)** for compact Lie groups. The pullbacks of a numerable twisted
bundle along equivariantly homotopic maps are isomorphic as twisted bundles. -/
theorem theorem_I_8_15 (h : IsTwistedBundle α p) (hn : h.IsNumerable)
    (H : C(Y × I, B)) (hH : ∀ (γ : Γ) y t, H (γ • y, t) = γ • H (y, t)) :
    h.PullbacksIso (f₀ := fun y => H (y, 0)) (f₁ := fun y => H (y, 1))
      (fun γ y => hH γ y 0) (fun γ y => hH γ y 1) :=
  h.pullbacksIso_of_numerable hΓ hG hn H hH

/-- **Classification of numerable twisted bundles** (pp. 59–60), for compact Lie groups.
Two pullbacks of the join are isomorphic exactly when the classifying maps are equivariantly
homotopic. The representation of every numerable bundle as a pullback is
`TopComb.TwistedBundle.exists_iso_join_pullback`. -/
theorem classification_I_8 (hα : Continuous fun z : Γ × G => α z.1 z.2)
    (f₀ f₁ : C(Y, JoinBase α)) :
    letI := leftAction α (JoinTotal α)
    letI := rightAction α (JoinTotal α)
    letI := joinBaseAction α
    ∀ (h₀ : ∀ (γ : Γ) y, f₀ (γ • y) = γ • f₀ y)
      (h₁ : ∀ (γ : Γ) y, f₁ (γ • y) = γ • f₁ y),
      (joinTwisted hα).PullbacksIso (f₀ := f₀) (f₁ := f₁) h₀ h₁ ↔
        ∃ k : f₀.Homotopy f₁, ∀ t (γ : Γ) y, k (t, γ • y) = γ • k (t, y) :=
  fun h₀ h₁ => pullbacksIso_iff hα (f₀ := f₀) (f₁ := f₁) h₀ h₁ hΓ hG

end CompactLie

/-- **Proposition I.(8.13)** for discrete `G`. There is a bundle map over
`(y,t) ↦ (y,1)`. -/
theorem proposition_I_8_13_discrete [DiscreteTopology G] (hr : IsTwistedBundle α r) :
    HasTransport Γ G r :=
  hr.hasTransport_of_discrete

/-- **Theorem I.(8.15)** for discrete `G`. Equivariantly homotopic maps induce
isomorphic twisted bundles. -/
theorem theorem_I_8_15_discrete [DiscreteTopology G] [ContinuousSMul Γ Y]
    (h : IsTwistedBundle α p) (H : C(Y × I, B)) (hH : ∀ (γ : Γ) y t, H (γ • y, t) = γ • H (y, t)) :
    h.PullbacksIso (f₀ := fun y => H (y, 0)) (f₁ := fun y => H (y, 1))
      (fun γ y => hH γ y 0) (fun γ y => hH γ y 1) :=
  h.pullbacksIso_of_discrete H hH

variable [IsTopologicalGroup G] [Finite Γ] [DiscreteTopology Γ]
  [ContinuousSMul Γ Y] [T1Space Y] [T2Space (orbitRel.Quotient Γ Y)]
  [ParacompactSpace (orbitRel.Quotient Γ Y)]

/-- **Proposition I.(8.13)** for finite `Γ`, `Y` T₁ and `Y/Γ` paracompact Hausdorff.
A locally trivial twisted bundle over `Y × I` admits a bundle map over `(y,t) ↦ (y,1)`. -/
theorem proposition_I_8_13_finite (hr : IsTwistedBundle α r) (hl : hr.IsLocallyTrivial) :
    HasTransport Γ G r :=
  hr.hasTransport_of_finite hl

/-- **Theorem I.(8.15)** for finite `Γ`, `Y` T₁ and `Y/Γ` paracompact Hausdorff.
Pulling a locally trivial twisted bundle back along the endpoints of a `Γ`-homotopy
gives isomorphic bundles. -/
theorem theorem_I_8_15_finite (h : IsTwistedBundle α p) (hl : h.IsLocallyTrivial)
    (H : C(Y × I, B)) (hH : ∀ (γ : Γ) y t, H (γ • y, t) = γ • H (y, t)) :
    h.PullbacksIso (f₀ := fun y => H (y, 0)) (f₁ := fun y => H (y, 1))
      (fun γ y => hH γ y 0) (fun γ y => hH γ y 1) :=
  h.pullbacksIso_of_finite hl H hH

end TomDieck
