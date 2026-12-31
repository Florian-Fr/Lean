import RandomThresholds.TopologyInverse

/-! Deleting already redundant triangle relators preserves the actual
topological fundamental group, not just the word relation. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

variable {V E F : Type*} (X : TriComplex V E F)

/-- Restriction to a family of faces with already redundant omitted
relators gives an isomorphism of actual based loop groups. -/
def restrictFacesLoopEquiv (P : Set F)
    (hrem : ∀ f : F, f ∉ P →
      (X.restrictFaces P).PathRel (X.start (X.boundary f 0))
        (X.start (X.boundary f 0)) (X.faceWord f) []) (a : V) :
    X.EdgeLoopClass a ≃* (X.restrictFaces P).EdgeLoopClass a where
  toFun := Quotient.map
    (fun w => ⟨w.1, (X.restrict_walk_iff P).mpr w.2⟩)
    (fun _ _ h => (X.pathRel_restrict_iff P hrem).mpr h)
  invFun := Quotient.map
    (fun w => ⟨w.1, (X.restrict_walk_iff P).mp w.2⟩)
    (fun _ _ h => X.restrict_pathRel P h)
  left_inv u := Quotient.inductionOn u (fun _ => rfl)
  right_inv u := Quotient.inductionOn u (fun _ => rfl)
  map_mul' u v := by
    induction u using Quotient.inductionOn with
    | _ u =>
      induction v using Quotient.inductionOn with
      | _ v => rfl

/-- The actual barycentric realizations have isomorphic fundamental
groups after deletion of redundant facial relators. -/
noncomputable def restrictFacesRealizationEquiv [DecidableEq V] [DecidableEq E]
    [DecidableEq F] (P : Set F)
    (hrem : ∀ f : F, f ∉ P →
      (X.restrictFaces P).PathRel (X.start (X.boundary f 0))
        (X.start (X.boundary f 0)) (X.faceWord f) []) (a : V) :
    FundamentalGroup (AbstractSimplicialComplex.Realization X.barycentric)
      (AbstractSimplicialComplex.vertex X.barycentric (.vertex a)) ≃*
    FundamentalGroup (AbstractSimplicialComplex.Realization (X.restrictFaces P).barycentric)
      (AbstractSimplicialComplex.vertex (X.restrictFaces P).barycentric (.vertex a)) :=
  (X.realizationLoopEquiv a).symm.trans
    ((X.restrictFacesLoopEquiv P hrem a).trans ((X.restrictFaces P).realizationLoopEquiv a))

noncomputable def deleteRedundantFaceRealizationEquiv
    [DecidableEq V] [DecidableEq E] [DecidableEq F] (f : F)
    (h : (X.restrictFaces {g | g ≠ f}).PathRel
      (X.start (X.boundary f 0)) (X.start (X.boundary f 0)) (X.faceWord f) []) (a : V) :
    FundamentalGroup (AbstractSimplicialComplex.Realization X.barycentric)
      (AbstractSimplicialComplex.vertex X.barycentric (.vertex a)) ≃*
    FundamentalGroup (AbstractSimplicialComplex.Realization
      (X.restrictFaces {g | g ≠ f}).barycentric)
      (AbstractSimplicialComplex.vertex (X.restrictFaces {g | g ≠ f}).barycentric (.vertex a)) :=
  X.restrictFacesRealizationEquiv {g | g ≠ f}
    (fun g hg => by
      have he : g = f := not_ne_iff.mp hg
      subst g
      exact h) a

end TriComplex
end RandomThresholds
