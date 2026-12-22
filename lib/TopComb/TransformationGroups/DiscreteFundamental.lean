module

public import TopComb.TransformationGroups.MappingSpaces
public import TopComb.Algebra.CategoryModules.EIRestriction
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The discrete equivariant fundamental category

T. tom Dieck, *Transformation Groups*, I.10, (10.7)–(10.9). Objects are equivariant maps
from homogeneous spaces. A morphism consists of an orbit map and an endpoint-relative
homotopy class of paths in the space of equivariant maps. Varying the orbit map along a
path changes the endpoint of the second path by concatenation. Taking the quotient by
this relation gives the discrete fundamental category.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology
open scoped unitInterval

universe u

namespace TopComb

section Mapping

variable {G A B D : Type u} [Group G]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
  [MulAction G A] [MulAction G B] [MulAction G D] [LocallyCompactSpace B]

/-- Composition is continuous for the compact-open topologies on equivariant maps. -/
theorem continuous_eqcomp : Continuous (fun p : EquivariantMap G A B × EquivariantMap G B D =>
    p.2.comp p.1) := by
  apply EquivariantMap.isInducing_toContinuousMap.continuous_iff.2
  exact (ContinuousMap.continuous_comp' (X := A) (Y := B) (Z := D)).comp
    ((EquivariantMap.isInducing_toContinuousMap.continuous.comp continuous_fst).prodMk
      (EquivariantMap.isInducing_toContinuousMap.continuous.comp continuous_snd))

/-- Precomposition on spaces of equivariant maps. -/
def eqPre (a : EquivariantMap G A B) : C(EquivariantMap G B D, EquivariantMap G A D) :=
  ⟨fun f => f.comp a, continuous_eqcomp.comp (continuous_const.prodMk continuous_id)⟩

/-- Postcomposition on spaces of equivariant maps. -/
def eqPost (b : EquivariantMap G B D) : C(EquivariantMap G A B, EquivariantMap G A D) :=
  ⟨fun f => b.comp f, continuous_eqcomp.comp (continuous_id.prodMk continuous_const)⟩

local notation "Q" => Path.Homotopic.Quotient

/-- Interchange for varying a path and the orbit map along which it is pulled back. -/
theorem eqcomp_interchange {a a' : EquivariantMap G A B} {b b' : EquivariantMap G B D}
    (p : Path a a') (q : Q b b') :
    (q.map (eqPre a)).trans (Path.Homotopic.Quotient.mk (p.map (eqPost b').continuous)) =
      (Path.Homotopic.Quotient.mk (p.map (eqPost b).continuous)).trans (q.map (eqPre a')) := by
  let H : ContinuousMap.Homotopy (eqPre (D := D) a) (eqPre a') :=
    { toFun := fun t => t.2.comp (p t.1)
      continuous_toFun := continuous_eqcomp.comp
        ((p.continuous.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun t => by simp [eqPre]
      map_one_left := fun t => by simp [eqPre] }
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  exact Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H q)

end Mapping

variable (G : Type u) [Group G] [TopologicalSpace G] (X : Type u)
  [TopologicalSpace X] [MulAction G X]

/-- A closed subgroup and an equivariant point on its homogeneous space. -/
structure DiscreteFundamental where
  sub : Subgroup G
  closed : IsClosed (sub : Set G)
  map : EquivariantMap G (G ⧸ sub) X

namespace DiscreteFundamental

variable {G X} [IsTopologicalGroup G] [CompactSpace G]

instance (x : DiscreteFundamental G X) : IsClosed (x.sub : Set G) := x.closed

/-- The orbit underlying an equivariant point. -/
abbrev Orb (x : DiscreteFundamental G X) := G ⧸ x.sub

local notation "Q" => Path.Homotopic.Quotient

/-- Before quotienting, the morphism data of (10.7). -/
structure Arrow (x y : DiscreteFundamental G X) where
  base : EquivariantMap G x.Orb y.Orb
  path : Q x.map (y.map.comp base)

variable {x y z w : DiscreteFundamental G X}

namespace Arrow

/-- Change of orbit map and endpoint by a path as in (10.9). -/
def Rel (f g : Arrow x y) : Prop :=
  ∃ p : Path f.base g.base, f.path.trans (Path.Homotopic.Quotient.mk (p.map (eqPost y.map).continuous)) = g.path

theorem rel_refl (f : Arrow x y) : Rel f f :=
  ⟨Path.refl _, Path.Homotopic.Quotient.trans_refl f.path⟩

theorem rel_symm {f g : Arrow x y} (h : Rel f g) : Rel g f := by
  obtain ⟨p, e⟩ := h
  refine ⟨p.symm, ?_⟩
  erw [← e, Path.Homotopic.Quotient.trans_assoc, ← Path.map_symm, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

theorem rel_trans {f g h : Arrow x y} (h₁ : Rel f g) (h₂ : Rel g h) : Rel f h := by
  obtain ⟨p, e⟩ := h₁
  obtain ⟨q, d⟩ := h₂
  refine ⟨p.trans q, ?_⟩
  erw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc, e, d]

instance setoid (x y : DiscreteFundamental G X) : Setoid (Arrow x y) :=
  ⟨Rel, rel_refl, fun h => rel_symm h, fun h k => rel_trans h k⟩

/-- The constant path at the given equivariant point. -/
def identity (x : DiscreteFundamental G X) : Arrow x x :=
  ⟨EquivariantMap.id G _, Path.Homotopic.Quotient.refl x.map⟩

/-- Composition concatenates the given path and the pullback of the next path. -/
def comp (f : Arrow x y) (g : Arrow y z) : Arrow x z :=
  ⟨g.base.comp f.base, f.path.trans (g.path.map (eqPre f.base))⟩

theorem rel_comp_left {f f' : Arrow x y} (h : Rel f f') (g : Arrow y z) :
    Rel (comp f g) (comp f' g) := by
  obtain ⟨p, he⟩ := h
  refine ⟨p.map (eqPost g.base).continuous, ?_⟩
  change (f.path.trans (g.path.map (eqPre f.base))).trans
      (Path.Homotopic.Quotient.mk (p.map (eqPost (z.map.comp g.base)).continuous)) =
    f'.path.trans (g.path.map (eqPre f'.base))
  erw [← he, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc, eqcomp_interchange]
  rfl

theorem rel_comp_right (f : Arrow x y) {g g' : Arrow y z} (h : Rel g g') :
    Rel (comp f g) (comp f g') := by
  obtain ⟨p, he⟩ := h
  refine ⟨p.map (eqPre f.base).continuous, ?_⟩
  change (f.path.trans (g.path.map (eqPre f.base))).trans
      ((Path.Homotopic.Quotient.mk (p.map (eqPost z.map).continuous)).map (eqPre f.base)) =
    f.path.trans (g'.path.map (eqPre f.base))
  erw [← he, Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective g.path
  erw [← hq, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans]
  rfl

end Arrow

namespace Arrow

theorem identity_comp (f : Arrow x y) : (identity x).comp f = f := by
  obtain ⟨sig, p⟩ := f
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  exact congrArg (Arrow.mk sig) (Path.Homotopic.Quotient.refl_trans _)

theorem comp_identity (f : Arrow x y) : f.comp (identity y) = f := by
  obtain ⟨sig, p⟩ := f
  exact congrArg (Arrow.mk sig) (Path.Homotopic.Quotient.trans_refl _)

theorem comp_assoc (f : Arrow x y) (g : Arrow y z) (h : Arrow z w) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  obtain ⟨sig, p⟩ := f
  obtain ⟨τ, q⟩ := g
  obtain ⟨υ, r⟩ := h
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective r
  change Arrow.mk ((υ.comp τ).comp sig)
    ((p.trans (Path.Homotopic.Quotient.mk (q.map (eqPre sig).continuous))).trans
      (Path.Homotopic.Quotient.mk (r.map (eqPre (τ.comp sig)).continuous))) =
    Arrow.mk ((υ.comp τ).comp sig) (p.trans (Path.Homotopic.Quotient.mk
      ((q.trans (r.map (eqPre τ).continuous)).map (eqPre sig).continuous)))
  erw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rfl

end Arrow

/-- The category of equivariant points with discrete fundamental morphisms, (10.9). -/
instance : SmallCategory (DiscreteFundamental G X) where
  Hom x y := Quotient (Arrow.setoid x y)
  id x := Quotient.mk _ (Arrow.identity x)
  comp := Quotient.map₂ Arrow.comp fun {_ _} hf {_ _} hg =>
    Arrow.rel_trans (Arrow.rel_comp_left hf _) (Arrow.rel_comp_right _ hg)
  id_comp f := Quotient.inductionOn f fun a => congrArg (Quotient.mk _) a.identity_comp
  comp_id f := Quotient.inductionOn f fun a => congrArg (Quotient.mk _) a.comp_identity
  assoc f g h := Quotient.inductionOn₃ f g h fun a b c =>
    congrArg (Quotient.mk _) (a.comp_assoc b c)

/-- A morphism represented by an orbit map and a path class. -/
def arrow (f : Arrow x y) : x ⟶ y := Quotient.mk _ f

theorem arrow_surjective (u : x ⟶ y) : ∃ f : Arrow x y, arrow f = u :=
  Quotient.mk_surjective u

theorem arrow_eq {f g : Arrow x y} : arrow f = arrow g ↔ f.Rel g :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := Arrow.setoid x y) h⟩

theorem arrow_comp (f : Arrow x y) (g : Arrow y z) : arrow f ≫ arrow g = arrow (f.comp g) := rfl

theorem isIso_of_base_id (f : Arrow x x) (h : f.base = EquivariantMap.id G _) :
    IsIso (arrow f) := by
  obtain ⟨sig, p⟩ := f
  change sig = _ at h
  subst sig
  let q : Q x.map x.map := p
  refine ⟨⟨arrow ⟨EquivariantMap.id G _, q.symm⟩, ?_, ?_⟩⟩
  · have he : q.symm.map (eqPre (EquivariantMap.id G x.Orb)) = q.symm := by
      obtain ⟨r, hr⟩ := Path.Homotopic.Quotient.mk_surjective q.symm
      rw [← hr]
      rfl
    change arrow ⟨EquivariantMap.id G _, q.trans (q.symm.map (eqPre (EquivariantMap.id G x.Orb)))⟩ =
      arrow (Arrow.identity x)
    erw [he, Path.Homotopic.Quotient.trans_symm]
    rfl
  · have he : q.map (eqPre (EquivariantMap.id G x.Orb)) = q := by
      obtain ⟨r, hr⟩ := Path.Homotopic.Quotient.mk_surjective q
      rw [← hr]
      rfl
    change arrow ⟨EquivariantMap.id G _, q.symm.trans (q.map (eqPre (EquivariantMap.id G x.Orb)))⟩ =
      arrow (Arrow.identity x)
    erw [he, Path.Homotopic.Quotient.symm_trans]
    rfl

/-- An inverse orbit map gives an inverse fundamental morphism, after adjusting by loops. -/
theorem isIso_of_base_inverse (f : Arrow x y) (τ : EquivariantMap G y.Orb x.Orb)
    (h₁ : τ.comp f.base = EquivariantMap.id G _) (h₂ : f.base.comp τ = EquivariantMap.id G _) :
    IsIso (arrow f) := by
  have he : y.map = (eqPre τ) (y.map.comp f.base) := by
    change y.map = y.map.comp (f.base.comp τ)
    rw [h₂]; rfl
  let g : Arrow y x := ⟨τ, (f.path.symm.map (eqPre τ)).cast he rfl⟩
  have : IsIso (arrow f ≫ arrow g) := isIso_of_base_id (f.comp g) h₁
  have : IsIso (arrow g ≫ arrow f) := isIso_of_base_id (g.comp f) h₂
  let t := arrow g ≫ inv (arrow f ≫ arrow g)
  have ht : arrow f ≫ t = 𝟙 _ := by unfold t; rw [← Category.assoc, IsIso.hom_inv_id]
  have : Epi (arrow f) := epi_of_epi (arrow g) _
  exact ⟨⟨t, ht, by rw [← cancel_epi (arrow f), ← Category.assoc, ht, Category.id_comp,
    Category.comp_id]⟩⟩

/-- In the compact case the discrete fundamental category is an EI-category. -/
instance : IsEICategory (DiscreteFundamental G X) where
  isIso_of_endo {x} u := by
    obtain ⟨f, rfl⟩ := arrow_surjective u
    obtain ⟨⟨e, he⟩, _⟩ := equivariantHomeomorph_of_equivariantMap_of_equivariantMap
      x.closed f.base f.base
    apply isIso_of_base_inverse f e.symm.toEquivariantMap
    · exact EquivariantMap.ext fun a => by
        change e.symm (f.base a) = a
        rw [← congrFun he a]
        exact e.symm_apply_apply _
    · exact EquivariantMap.ext fun a => by
        change f.base (e.symm a) = a
        rw [← congrFun he _]
        exact e.apply_symm_apply _

end DiscreteFundamental

end TopComb
