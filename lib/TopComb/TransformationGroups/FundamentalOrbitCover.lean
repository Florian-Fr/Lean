module

public import TopComb.TransformationGroups.FundamentalOrbitExact
public import TauCeti.AlgebraicTopology.UniversalCover.Covering

/-!
# The universal covering functor

T. tom Dieck, *Transformation Groups*, I.(10.13). The space over an equivariant
point is the space of endpoint-relative path classes starting there. The action
of a fundamental morphism first pulls back along the orbit map, then prepends
the path defining the morphism. The topology is the quotient of the compact-open
based-path topology.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TauCeti
open scoped unitInterval

universe u

namespace TopComb.FundamentalOrbit

open DiscreteFundamental

section Paths

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]

/-- Postcompose the paths defining a universal cover with a continuous map. -/
def coverPush (a : A) (f : C(A, B)) : C(UniversalCover a, UniversalCover (f a)) where
  toFun u := ⟨f u.proj, u.path.map f⟩
  continuous_toFun := by
    apply (UniversalCover.isQuotientMap_ofBasedPath a).continuous_iff.mpr
    have hc : Continuous (fun u : BasedPath a =>
        BasedPath.ofPath (u.toPath.map f.continuous)) := by
      apply Continuous.subtype_mk
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact f.continuous.comp (continuous_eval.comp (continuous_subtype_val.prodMap continuous_id))
    apply ((UniversalCover.continuous_ofBasedPath _).comp hc).congr
    intro u
    rw [Function.comp_apply, Function.comp_apply, UniversalCover.ofBasedPath_def (x₀ := a)]
    exact UniversalCover.ofBasedPath_ofPath (u.toPath.map f.continuous)

/-- Prepend a homotopy class to a based path class. -/
def prepend {a b : A} (p : Path.Homotopic.Quotient a b) :
    C(UniversalCover b, UniversalCover a) where
  toFun u := ⟨u.proj, p.trans u.path⟩
  continuous_toFun := by
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    exact UniversalCover.continuous_prepend q

end Paths

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X]
  {x y z : FundamentalOrbit G X}

/-- Endpoint and path class in the equivariant mapping space. -/
abbrev Cover (x : FundamentalOrbit G X) := UniversalCover x.point.map

/-- Pullback of the universal cover along a fundamental morphism. -/
def coverMap (f : x ⟶ y) : C(y.Cover, x.Cover) :=
  (prepend (data f).path).comp (coverPush y.point.map (eqPre (data f).base))

theorem coverMap_apply (f : x ⟶ y) (u : y.Cover) :
    coverMap f u = ⟨u.proj.comp (data f).base,
      (data f).path.trans (u.path.map (eqPre (data f).base))⟩ := rfl

theorem coverMap_id (u : x.Cover) : coverMap (𝟙 x) u = u := by
  obtain ⟨a, p⟩ := u
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  exact congrArg (UniversalCover.mk a) (Path.Homotopic.Quotient.refl_trans _)

theorem coverMap_comp (f : x ⟶ y) (g : y ⟶ z) (u : z.Cover) :
    coverMap (f ≫ g) u = coverMap f (coverMap g u) := by
  obtain ⟨a, p⟩ := u
  let w : DiscreteFundamental G X := ⟨z.point.sub, z.point.closed, a⟩
  let h : Arrow z.point w := ⟨EquivariantMap.id G _, p⟩
  have e := Arrow.comp_assoc (data f) (data g) h
  exact UniversalCover.ext rfl (Arrow.mk.inj e).2

variable (G X) in
/-- **I.(10.13)** The universal covering functor of a `G`-space. -/
def universalCover : (FundamentalOrbit G X)ᵒᵖ ⥤ TopCat.{u} where
  obj x := TopCat.of x.unop.Cover
  map f := TopCat.ofHom (coverMap f.unop)
  map_id _ := TopCat.hom_ext (ContinuousMap.ext coverMap_id)
  map_comp f g := TopCat.hom_ext (ContinuousMap.ext (coverMap_comp g.unop f.unop))

variable (G X) in
/-- The spaces of equivariant points with pullback by orbit maps. -/
def spaces : (FundamentalOrbit G X)ᵒᵖ ⥤ TopCat.{u} where
  obj x := TopCat.of x.unop.Space
  map f := TopCat.ofHom (eqPre (data f.unop).base)
  map_id _ := TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)
  map_comp _ _ := TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)

variable (G X) in
/-- The endpoint maps constitute a natural transformation of contravariant functors. -/
def projection : universalCover G X ⟶ spaces G X where
  app x := TopCat.ofHom ⟨UniversalCover.proj, UniversalCover.continuous_proj x.unop.point.map⟩
  naturality _ _ _ := TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)

variable (x) in
theorem projection_range :
    Set.range ((projection G X).app (op x)) = pathComponent x.point.map :=
  UniversalCover.range_proj _

variable (x) in
theorem projection_covering [LocallyPathConnectedSpace x.Space]
    [SemilocallySimplyConnectedSpace x.Space] :
    IsCoveringMap ((projection G X).app (op x)) :=
  UniversalCover.isCoveringMap x.point.map

variable (x) in
omit [IsTopologicalGroup G] [CompactSpace G] in
theorem cover_simply_connected [LocallyPathConnectedSpace x.Space]
    [SemilocallySimplyConnectedSpace x.Space] :
    SimplyConnectedSpace x.Cover := by infer_instance

end TopComb.FundamentalOrbit
