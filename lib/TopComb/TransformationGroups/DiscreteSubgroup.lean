module

public import TopComb.TransformationGroups.DiscreteFundamental
public import TopComb.TransformationGroups.OrbitSpace

/-!
# Change of groups for a finite-index closed subgroup

Use homogeneous coordinates for the subgroup category. A closed subgroup of `H` is viewed as
a closed subgroup `K` of `G` contained in `H`. An orbit map is allowed when it takes the base
coset into the distinguished `H`-orbit. This is exactly the condition that the orbit map be
over `G/H`. The condition descends through paths of orbit maps because the set of `H`-orbits
is discrete.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology MulAction
open scoped unitInterval

universe u

namespace TopComb

variable {G X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  (H : Subgroup G)

namespace DiscreteFundamental

/-- The base coset of the source orbit. -/
def basePt (x : DiscreteFundamental G X) : x.Orb := QuotientGroup.mk (1 : G)

/-- The orbits appearing on restriction of a homogeneous space. -/
abbrev Pieces (y : DiscreteFundamental G X) := orbitRel.Quotient H y.Orb

/-- The orbit of a point under the subgroup action. -/
def piece {y : DiscreteFundamental G X} (a : y.Orb) : Pieces H y :=
  Quotient.mk (orbitRel H y.Orb) a

variable {x y z : DiscreteFundamental G X}

theorem piece_eq {a b : y.Orb} : piece H a = piece H b ↔ a ∈ orbit H b :=
  ⟨fun e => orbitRel_apply.mp (Quotient.exact e),
    fun h => Quotient.sound (s := orbitRel H y.Orb) (orbitRel_apply.mpr h)⟩

theorem piece_smul (a : y.Orb) (h : H) : piece H (h • a) = piece H a :=
  (piece_eq H).mpr ⟨h, rfl⟩

instance finite_pieces [Finite (G ⧸ H)] (y : DiscreteFundamental G X) : Finite (Pieces H y) := by
  let q : G ⧸ H → Pieces H y := Quotient.lift (fun g => piece H (y := y) (g⁻¹ : G)) (by
    intro a b hab
    have h : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.1 hab
    apply (piece_eq H).2
    refine ⟨⟨a⁻¹ * b, h⟩, ?_⟩
    change ((a⁻¹ * b) • ((b⁻¹ : G) : G ⧸ y.sub)) = _
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc, mul_inv_cancel, mul_one])
  apply Finite.of_surjective q
  intro c
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective c
  induction a using QuotientGroup.induction_on with
  | H g =>
    exact ⟨QuotientGroup.mk g⁻¹, congrArg (fun a : G => piece H (y := y) (a : G ⧸ y.sub))
      (inv_inv g)⟩

variable [IsTopologicalGroup G] [CompactSpace G]
  [hH : IsClosed (H : Set G)] [Finite (G ⧸ H)]

instance piecesT2 (y : DiscreteFundamental G X) : T2Space (Pieces H y) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  exact t2Space_orbitRel_quotient

/-- Along a path of orbit maps, the restricted orbit of the base coset stays fixed. -/
theorem piece_path {a b : EquivariantMap G x.Orb y.Orb} (p : Path a b) (t : I) :
    piece H (p t x.basePt) = piece H (a x.basePt) := by
  have hc : Continuous fun s => piece H (p s x.basePt) :=
    continuous_quot_mk.comp ((continuous_eval_const (F := C(x.Orb, y.Orb)) x.basePt).comp
      (EquivariantMap.isInducing_toContinuousMap.continuous.comp p.continuous))
  have e := isPreconnected_univ.constant hc.continuousOn (Set.mem_univ t) (Set.mem_univ (0 : I))
  simpa using e

/-- The restricted orbit selected by a morphism in the discrete fundamental category. -/
def component (f : x ⟶ y) : Pieces H y :=
  Quotient.lift (fun a : Arrow x y => piece H (a.base x.basePt)) (by
    rintro a b ⟨p, _⟩
    exact (by simpa using (piece_path H p 1).symm)) f

@[simp]
theorem component_arrow (a : Arrow x y) :
    component H (arrow a) = piece H (a.base x.basePt) := rfl

theorem component_comp {f : x ⟶ y} (hf : component H f = piece H y.basePt) (g : y ⟶ z) :
    component H (f ≫ g) = component H g := by
  obtain ⟨a, rfl⟩ := arrow_surjective f
  obtain ⟨b, rfl⟩ := arrow_surjective g
  obtain ⟨h, he⟩ := (piece_eq H).mp hf
  change piece H (b.base (a.base x.basePt)) = piece H (b.base y.basePt)
  rw [← he]
  change piece H (b.base ((h : G) • y.basePt)) = _
  rw [b.base.map_smul]
  exact piece_smul H _ h

end DiscreteFundamental

variable (X) in
/-- The subgroup category in induced homogeneous coordinates. -/
structure DiscreteSubgroup where
  obj : DiscreteFundamental G X
  le : obj.sub ≤ H

namespace DiscreteSubgroup

open DiscreteFundamental

variable [IsTopologicalGroup G] [CompactSpace G]
  [hH : IsClosed (H : Set G)] [Finite (G ⧸ H)]

instance : SmallCategory (DiscreteSubgroup X H) where
  Hom x y := {f : x.obj ⟶ y.obj // component H f = piece H y.obj.basePt}
  id _ := ⟨𝟙 _, rfl⟩
  comp f g := ⟨f.val ≫ g.val, (component_comp H f.property g.val).trans g.property⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

variable (X) in
/-- The inclusion functor forgets the condition that orbit maps are over `G/H`. -/
def inclusion : DiscreteSubgroup X H ⥤ DiscreteFundamental G X where
  obj x := x.obj
  map f := f.val

instance : (inclusion X H).Faithful where
  map_injective := Subtype.ext

variable {H}

/-- The underlying ambient isomorphism has a subgroup inverse. -/
theorem isIso_of_underlying {x y : DiscreteSubgroup X H} (f : x ⟶ y)
    (hf : IsIso f.val) : IsIso f := by
  have h : component H (inv f.val) = piece H x.obj.basePt := by
    rw [← component_comp H f.property, IsIso.hom_inv_id]
    rfl
  exact ⟨⟨⟨inv f.val, h⟩, Subtype.ext (IsIso.hom_inv_id _), Subtype.ext (IsIso.inv_hom_id _)⟩⟩

instance : IsEICategory (DiscreteSubgroup X H) where
  isIso_of_endo f := isIso_of_underlying f (IsEICategory.isIso_of_endo f.val)

end DiscreteSubgroup

end TopComb
