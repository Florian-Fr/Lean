module

public import TopComb.TransformationGroups.DiscreteChangeFunctor

/-!
# Induction of the discrete fundamental category from a closed subgroup

Let `H` be a closed subgroup of a compact group `G` and `X` a `G`-space. A map `α : H/K → X` of
`H`-spaces has an adjoint `G ×_H H/K ≅ G/K → X`. As in (10.14), Exercise 8, of Chapter I of
T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), this defines the functor
`DiscreteFundamental.subgroupInduction X H` from the discrete fundamental category of the `H`-space
`X` to that of the `G`-space `X`. For subgroups of finite index see `DiscreteSubgroup.induced`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology MulAction

universe u

namespace TopComb.DiscreteFundamental

open DiscreteSubgroup

variable {G : Type u} (X : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (H : Subgroup G) [hH : IsClosed (H : Set G)] [CompactSpace H]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

omit [CompactSpace G] in
variable {X H} in
/-- Extension from `H/K` to `G/K` respects the relation of the discrete fundamental category. -/
theorem indArrow_rel_of_rel [CompactSpace G] {x y : DiscreteFundamental H X} {f g : Arrow x y}
    (h : f.Rel g) : (indArrow f).Rel (indArrow g) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.map (baseExpand x y).continuous, (indArrow_trans f p).symm.trans ?_⟩
  rw [hp]

/-- **Induction** from the discrete fundamental category of the `H`-space `X` to the discrete
fundamental category of the `G`-space `X`, for a closed subgroup `H`: an object `α : H/K → X` goes
to the adjoint map `G/K → X`. -/
def subgroupInduction : DiscreteFundamental H X ⥤ DiscreteFundamental G X where
  obj x := (indObj x).obj
  map {_ _} u := Quotient.map indArrow (fun _ _ h => indArrow_rel_of_rel h) u
  map_id x := congrArg arrow (indArrow_id x)
  map_comp u v := by
    obtain ⟨f, rfl⟩ := arrow_surjective u
    obtain ⟨g, rfl⟩ := arrow_surjective v
    exact congrArg arrow (indArrow_comp f g)

variable {X H}

theorem subgroupInduction_obj_sub (x : DiscreteFundamental H X) :
    ((subgroupInduction X H).obj x).sub = x.sub.map H.subtype := rfl

/-- The adjoint of `α : H/K → X` maps `g K` to `g α(eK)`. -/
theorem subgroupInduction_obj_map (x : DiscreteFundamental H X) (g : G) :
    ((subgroupInduction X H).obj x).map (g : G ⧸ x.sub.map H.subtype) =
      g • x.map ((1 : H) : H ⧸ x.sub) :=
  (apply_mk_eq_smul _ _ g).trans (congrArg (g • ·) (expand_one x.sub x.map))

/-- On a morphism represented by `σ : H/K → H/L` and a path, the functor extends `σ` to
`G/K → G/L` and each map in the path to its adjoint. -/
theorem subgroupInduction_map_arrow {x y : DiscreteFundamental H X} (f : Arrow x y) :
    (subgroupInduction X H).map (arrow f) = arrow (indArrow f) := rfl

end TopComb.DiscreteFundamental
