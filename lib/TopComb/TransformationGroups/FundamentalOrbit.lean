module

public import TopComb.TransformationGroups.DiscreteFundamental
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Algebra.Exact.Basic

/-!
# Equivariant fundamental category

T. tom Dieck, *Transformation Groups*, I.(10.7). A morphism records an orbit
map together with an endpoint-relative homotopy class of paths of equivariant
points. The category sits between the groupoids of the equivariant mapping
spaces and the orbit component category.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace TopComb

variable (G X : Type u) [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

/-- An equivariant point for the fundamental category before imposing (10.9). -/
structure FundamentalOrbit where
  /-- An equivariant map from an orbit by a closed subgroup. -/
  point : DiscreteFundamental G X

namespace FundamentalOrbit

open DiscreteFundamental

variable {G X} [IsTopologicalGroup G] [CompactSpace G]

instance : SmallCategory (FundamentalOrbit G X) where
  Hom x y := Arrow x.point y.point
  id x := Arrow.identity x.point
  comp := Arrow.comp
  id_comp := Arrow.identity_comp
  comp_id := Arrow.comp_identity
  assoc := Arrow.comp_assoc

variable {x y z : FundamentalOrbit G X}

/-- Write a fundamental morphism using an orbit map and a relative path class. -/
def mkHom (a : EquivariantMap G x.point.Orb y.point.Orb)
    (p : Path.Homotopic.Quotient x.point.map (y.point.map.comp a)) : x ⟶ y :=
  ⟨a, p⟩

/-- The underlying pair of a fundamental morphism. -/
abbrev data (f : x ⟶ y) : Arrow x.point y.point := f

theorem mkHom_comp (f : x ⟶ y) (g : y ⟶ z) :
    f ≫ g = mkHom ((data g).base.comp (data f).base)
      ((data f).path.trans ((data g).path.map (eqPre (data f).base))) := rfl

/-- Pass to the discrete fundamental category by dividing out by
the path relation on the orbit map. -/
def toDiscrete : FundamentalOrbit G X ⥤ DiscreteFundamental G X where
  obj x := x.point
  map f := arrow f

instance : (toDiscrete (G := G) (X := X)).Full where
  map_surjective := arrow_surjective

theorem toDiscrete_map_eq (f g : x ⟶ y) :
    toDiscrete.map f = toDiscrete.map g ↔ (data f).Rel (data g) := arrow_eq

/-- Forget the path, retaining the underlying homogeneous orbit. -/
def toOrbit : FundamentalOrbit G X ⥤ OrbitCat G where
  obj x := ⟨x.point.sub, x.point.closed⟩
  map f := (data f).base

local notation "Q" => Path.Homotopic.Quotient

/-- A loop at the equivariant point gives a morphism over the identity. -/
def overId (x : FundamentalOrbit G X) (p : Q x.point.map x.point.map) : x ⟶ x :=
  mkHom (EquivariantMap.id G _) p

theorem overId_mul (p q : Q x.point.map x.point.map) :
    overId x p ≫ overId x q = overId x (p.trans q) := by
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  rfl

theorem overId_injective (x : FundamentalOrbit G X) :
    Function.Injective (overId x) :=
  fun _ _ e => eq_of_heq (Arrow.mk.inj e).2

theorem overId_range (f : x ⟶ x) (hf : (data f).base = EquivariantMap.id G _) :
    ∃ p, overId x p = f := by
  obtain ⟨a, p⟩ := f
  change a = _ at hf
  subst a
  exact ⟨p, rfl⟩

instance (p : Q x.point.map x.point.map) : IsIso (overId x p) :=
  ⟨⟨overId x p.symm, by rw [overId_mul, Path.Homotopic.Quotient.trans_symm]; rfl,
    by rw [overId_mul, Path.Homotopic.Quotient.symm_trans]; rfl⟩⟩

/-- Invertibility of an orbit map suffices. In both composites with a
lift of its inverse the remaining discrepancy is an invertible loop. -/
theorem isIso_of_inverse (f : x ⟶ y) (b : EquivariantMap G y.point.Orb x.point.Orb)
    (h₁ : b.comp (data f).base = EquivariantMap.id G _)
    (h₂ : (data f).base.comp b = EquivariantMap.id G _) : IsIso f := by
  have he : y.point.map = (eqPre b) (y.point.map.comp (data f).base) := by
    change y.point.map = y.point.map.comp ((data f).base.comp b)
    rw [h₂]
    rfl
  let g : y ⟶ x := mkHom b (((data f).path.symm.map (eqPre b)).cast he rfl)
  have : IsIso (f ≫ g) := by
    obtain ⟨p, e⟩ := overId_range (f ≫ g) h₁
    rw [← e]
    infer_instance
  have : IsIso (g ≫ f) := by
    obtain ⟨p, e⟩ := overId_range (g ≫ f) h₂
    rw [← e]
    infer_instance
  let t := g ≫ inv (f ≫ g)
  have ht : f ≫ t = 𝟙 _ := by unfold t; rw [← Category.assoc, IsIso.hom_inv_id]
  have : Epi f := epi_of_epi g f
  exact ⟨⟨t, ht, by rw [← cancel_epi f, ← Category.assoc, ht, Category.id_comp,
    Category.comp_id]⟩⟩

/-- **(10.7)** An arrow is an isomorphism precisely when its orbit map is. -/
theorem isIso_iff (f : x ⟶ y) : IsIso f ↔ IsIso (toOrbit.map f) := by
  refine ⟨fun _ => inferInstance, fun h => ?_⟩
  exact isIso_of_inverse f (OrbitCat.toMap (inv (toOrbit.map f)))
    (IsIso.hom_inv_id (toOrbit.map f)) (IsIso.inv_hom_id (toOrbit.map f))

instance : IsEICategory (FundamentalOrbit G X) where
  isIso_of_endo {x} f := by
    obtain ⟨⟨e, he⟩, _⟩ := equivariantHomeomorph_of_equivariantMap_of_equivariantMap
      x.point.closed (data f).base (data f).base
    apply isIso_of_inverse f e.symm.toEquivariantMap
    · exact EquivariantMap.ext fun a => by
        change e.symm ((data f).base a) = a
        rw [← congrFun he a]
        exact e.toHomeomorph.symm_apply_apply _
    · exact EquivariantMap.ext fun a => by
        change (data f).base (e.symm a) = a
        rw [← congrFun he _]
        exact e.toHomeomorph.apply_symm_apply _

variable (G X) in
/-- Inclusion of the ordinary fundamental groupoid of the space of
equivariant maps with a fixed source orbit. -/
def ofGroupoid (K : OrbitCat G) :
    FundamentalGroupoid (EquivariantMap G (G ⧸ K.sub) X) ⥤ FundamentalOrbit G X where
  obj a := ⟨⟨K.sub, K.isClosed_sub, a.as⟩⟩
  map p := ⟨EquivariantMap.id G _, p⟩
  map_comp {a b c} p q := by
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    rfl

instance (K : OrbitCat G) : (ofGroupoid G X K).Faithful where
  map_injective h := eq_of_heq (Arrow.mk.inj h).2

/-- The arrows from the groupoid are exactly those lying over the identity. -/
theorem ofGroupoid_range (K : OrbitCat G)
    {a b : FundamentalGroupoid (EquivariantMap G (G ⧸ K.sub) X)}
    (f : (ofGroupoid G X K).obj a ⟶ (ofGroupoid G X K).obj b) :
    (∃ p, (ofGroupoid G X K).map p = f) ↔ (data f).base = EquivariantMap.id G _ := by
  constructor
  · rintro ⟨p, rfl⟩
    rfl
  · obtain ⟨s, p⟩ := f
    change s = EquivariantMap.id G _ → _
    rintro rfl
    exact ⟨p, rfl⟩

variable [ContinuousSMul G X]

omit [CompactSpace G] in
/-- A path in the compact-open mapping space gives exactly a homotopy
of equivariant points. -/
theorem homotopic_iff_joined (H : Subgroup G) (a b : EquivariantMap G (G ⧸ H) X) :
    EquivariantHomotopic a b ↔ Joined a b := by
  rw [equivariantHomotopic_iff_joined]
  let e := fixedPointHomeomorph (X := X) H
  change Joined (e a) (e b) ↔ _
  exact ⟨fun h => by simpa only [e.symm_apply_apply] using h.map e.symm.continuous,
    fun h => h.map e.continuous⟩

/-- The component of an equivariant point. -/
def component (x : FundamentalOrbit G X) : OrbitComponent G X :=
  ⟨x.point.sub, x.point.closed, EquivariantHomotopyClasses.mk x.point.map⟩

omit [CompactSpace G] in
theorem component_condition (a : EquivariantMap G x.point.Orb y.point.Orb) :
    EquivariantHomotopyClasses.precomp a y.component.cls = x.component.cls ↔
      Joined x.point.map (y.point.map.comp a) := by
  unfold component
  rw [EquivariantHomotopyClasses.precomp_mk, EquivariantHomotopyClasses.mk_eq_mk_iff,
    homotopic_iff_joined]
  exact ⟨Joined.symm, Joined.symm⟩

/-- The projection to the orbit component category. -/
def toComponent : FundamentalOrbit G X ⥤ OrbitComponent G X where
  obj x := x.component
  map f := ⟨(data f).base, (component_condition (x := _) (y := _) _).mpr (by
    obtain ⟨p, _⟩ := Path.Homotopic.Quotient.mk_surjective (data f).path
    exact ⟨p⟩)⟩

instance : (toComponent (G := G) (X := X)).Full where
  map_surjective {x y} f := by
    obtain ⟨p⟩ := (component_condition (x := x) (y := y) _).mp f.property
    exact ⟨mkHom f.val (Path.Homotopic.Quotient.mk p), Subtype.ext rfl⟩

omit [CompactSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] in
theorem component_surjective : Function.Surjective (component (G := G) (X := X)) := by
  rintro ⟨K, hK, u⟩
  induction u using EquivariantHomotopyClasses.ind with
  | h f => exact ⟨⟨⟨K, hK, f⟩⟩, rfl⟩

/-- The projection reflects as well as preserves isomorphisms. -/
theorem isIso_iff_component (f : x ⟶ y) : IsIso f ↔ IsIso (toComponent.map f) := by
  refine ⟨fun _ => inferInstance, fun h => ?_⟩
  let g := inv (toComponent.map f)
  exact isIso_of_inverse f g.val
    (congrArg Subtype.val (IsIso.hom_inv_id (toComponent.map f)))
    (congrArg Subtype.val (IsIso.inv_hom_id (toComponent.map f)))

/-- Endomorphisms in the orbit component category are invertible for compact groups. -/
instance : IsEICategory (OrbitComponent G X) where
  isIso_of_endo {z} f := by
    obtain ⟨x, rfl⟩ := component_surjective z
    obtain ⟨g, rfl⟩ := (toComponent (G := G) (X := X)).map_surjective (X := x) (Y := x) f
    exact (isIso_iff_component g).mp (IsEICategory.isIso_of_endo g)

end FundamentalOrbit

end TopComb
