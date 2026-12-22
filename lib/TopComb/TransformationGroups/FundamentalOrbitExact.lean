module

public import TopComb.TransformationGroups.FundamentalOrbit

/-!
# Automorphisms in the equivariant fundamental category

T. tom Dieck, *Transformation Groups*, I.(10.8). The automorphisms covering the
identity are the loops in the space of equivariant points, and all component
automorphisms lift. The projection to discrete fundamental automorphisms is
also onto.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace TopComb.FundamentalOrbit

open DiscreteFundamental

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] (x : FundamentalOrbit G X)

/-- The equivariant mapping space containing the given point. -/
abbrev Space := EquivariantMap G x.point.Orb X

/-- The group of loops at the given point modulo homotopy relative to the ends. -/
abbrev Loops := FundamentalGroup x.Space x.point.map

/-- A loop defines an automorphism above the identity orbit map. -/
def loopHom : x.Loops →* Aut x where
  toFun p := Aut.of (asIso (overId x p.toPath))
  map_one' := Aut.ext (Iso.ext rfl)
  map_mul' p q := Aut.ext (Iso.ext (overId_mul q.toPath p.toPath).symm)

theorem loopHom_injective : Function.Injective x.loopHom := by
  intro p q e
  exact End.ext (overId_injective x (congrArg (fun g => g.asIso.hom) e))

/-- Quotienting the path data on automorphisms. -/
def discreteHom : Aut x →* Aut x.point := toDiscrete.mapAut x

/-- An endomorphism is automatically invertible in an EI-category. -/
def endAuto {C : Type u} [SmallCategory C] [IsEICategory C] {z : C}
    (f : z ⟶ z) : Aut z :=
  Aut.of (@asIso C _ z z f (IsEICategory.isIso_of_endo f))

/-- Automorphisms lift along full functors out of EI-categories. -/
theorem mapAut_surjective {C D : Type u} [SmallCategory C] [SmallCategory D]
    [IsEICategory C] (T : C ⥤ D) [T.Full] (z : C) :
    Function.Surjective (T.mapAut z) := by
  intro a
  obtain ⟨f, hf⟩ := T.map_surjective (X := z) (Y := z) a.asIso.hom
  exact ⟨endAuto f, Aut.ext (Iso.ext hf)⟩

theorem discreteHom_surjective : Function.Surjective x.discreteHom :=
  mapAut_surjective toDiscrete x

/-- Loops acting in the discrete fundamental category. -/
def discreteLoopHom : x.Loops →* Aut x.point := x.discreteHom.comp x.loopHom

variable [ContinuousSMul G X]

/-- The group of component automorphisms. -/
abbrev ComponentAut := Aut x.component

/-- The automorphism group homomorphism induced by projection to components. -/
def componentHom : Aut x →* x.ComponentAut := toComponent.mapAut x

theorem componentHom_surjective : Function.Surjective x.componentHom :=
  mapAut_surjective toComponent x

/-- **I.(10.8)** The group of fundamental automorphisms is an extension
of the component automorphism group by the fundamental group of the mapping space. -/
theorem exact :
    Function.Injective x.loopHom ∧ Function.MulExact x.loopHom x.componentHom ∧
      Function.Surjective x.componentHom := by
  refine ⟨loopHom_injective x, ?_, componentHom_surjective x⟩
  intro a
  constructor
  · intro e
    have h : (data a.asIso.hom).base = EquivariantMap.id G _ :=
      congrArg (fun b : x.ComponentAut => b.asIso.hom.val) e
    obtain ⟨p, hp⟩ := overId_range a.asIso.hom h
    exact ⟨FundamentalGroup.fromPath p, Aut.ext (Iso.ext hp)⟩
  · rintro ⟨p, rfl⟩
    exact Aut.ext (Iso.ext (Subtype.ext rfl))

end TopComb.FundamentalOrbit
