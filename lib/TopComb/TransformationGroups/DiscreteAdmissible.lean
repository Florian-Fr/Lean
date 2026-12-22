module

public import TopComb.TransformationGroups.DiscreteOrbitLift

/-!
# The restricted basis of the equivariant fundamental category

T. tom Dieck, *Transformation Groups*, Proposition I.(11.40). The arrows into one object
are partitioned by the subgroup orbits in its homogeneous space. Each part is represented
by the equivariant point obtained by restricting to that orbit. This proves admissibility
for closed finite-index subgroups of compact groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology MulAction

universe u

namespace TopComb.DiscreteSubgroup

open DiscreteFundamental

variable {G X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [IsTopologicalGroup G] [CompactSpace G] {H : Subgroup G} [IsClosed (H : Set G)]
  {y : DiscreteFundamental G X} (t : y.Orb) (x : DiscreteSubgroup X H)

local notation "Q" => Path.Homotopic.Quotient

/-- Postcomposing with the projection from a chart leaves the path unchanged. -/
theorem comp_chart (f : Arrow x.obj (chart H t).obj) :
    f.comp (chartArrow H t) = ⟨(project H t).comp f.base, f.path⟩ := by
  exact congrArg (Arrow.mk _) (Path.Homotopic.Quotient.trans_refl f.path)

omit [IsTopologicalGroup G] [CompactSpace G] [IsClosed (H : Set G)] in
private theorem change_base {a b : EquivariantMap G x.obj.Orb y.Orb} (e : a = b)
    (p : Q x.obj.map (y.map.comp b)) :
    (⟨a, p.cast rfl (congrArg y.map.comp e)⟩ : Arrow x.obj y) = ⟨b, p⟩ := by
  subst b
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

variable [Finite (G ⧸ H)]

theorem component_chart :
    component H (arrow (chartArrow H t)) = piece H t := by
  change piece H (project H t ((1 : G) : G ⧸ isotropy H t)) = _
  rw [project_one]

/-- Dividing out by paths of orbit maps does not identify two distinct subgroup arrows.
This uses path lifting, in addition to lifting the individual endpoints. -/
theorem chart_injective :
    Function.Injective (fun f : x ⟶ chart H t => f.val ≫ arrow (chartArrow H t)) := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ he
  change f ≫ arrow (chartArrow H t) = g ≫ arrow (chartArrow H t) at he
  apply Subtype.ext
  change f = g
  obtain ⟨a, rfl⟩ := arrow_surjective f
  obtain ⟨b, rfl⟩ := arrow_surjective g
  rw [arrow_comp, arrow_comp, comp_chart, comp_chart, arrow_eq] at he
  obtain ⟨p, hp⟩ := he
  obtain ⟨q, hq⟩ := liftPath t x ((piece_eq H).mp hf) ((piece_eq H).mp hg) p
  apply arrow_eq.mpr
  refine ⟨q, ?_⟩
  rw [← hq] at hp
  exact hp

/-- Existence of the factorization over a prescribed restricted orbit. -/
theorem chart_surjective (u : x.obj ⟶ y) (hu : component H u = piece H t) :
    ∃ f : x ⟶ chart H t, f.val ≫ arrow (chartArrow H t) = u := by
  obtain ⟨a, rfl⟩ := arrow_surjective u
  let b : Slice x t := ⟨a.base, (piece_eq H).mp hu⟩
  let c : Arrow x.obj (chart H t).obj :=
    ⟨liftBase x t b, a.path.cast rfl (congrArg y.map.comp (project_liftBase t x b))⟩
  have hc : component H (arrow c) = piece H (chart H t).obj.basePt :=
    (piece_eq H).mpr (liftBase_mem t x b)
  refine ⟨⟨arrow c, hc⟩, ?_⟩
  change arrow c ≫ arrow (chartArrow H t) = _
  rw [arrow_comp, comp_chart]
  exact congrArg arrow (change_base x (project_liftBase t x b) a.path)

variable (H y) in
/-- The source objects associated to the finitely many restricted orbits. -/
def basisObject (i : Pieces H y) : DiscreteSubgroup X H :=
  chart H (y := y) i.out

variable (H y) in
/-- The corresponding basis morphisms in the ambient discrete fundamental category. -/
def basisArrow (i : Pieces H y) : (inclusion X H).obj (basisObject H y i) ⟶ y :=
  arrow (chartArrow H (y := y) i.out)

variable (H y) in
theorem component_basis (i : Pieces H y) :
    component H (basisArrow H y i) = i :=
  (component_chart (H := H) (y := y) i.out).trans i.out_eq

variable (y) in
theorem component_factor (p : Σ i : Pieces H y, x ⟶ basisObject H y i) :
    component H (restrictionBasisMap (inclusion X H) y (basisObject H y) (basisArrow H y) x p) =
      p.1 :=
  (component_comp H p.2.property (basisArrow H y p.1)).trans (component_basis H y p.1)

variable (y) in
/-- Each incoming arrow has precisely one factorization through the restricted basis. -/
theorem basis_bijective :
    Function.Bijective
      (restrictionBasisMap (inclusion X H) y (basisObject H y) (basisArrow H y) x) := by
  constructor
  · rintro ⟨i, f⟩ ⟨j, g⟩ h
    have he : i = j := (component_factor y x ⟨i, f⟩).symm.trans
      ((congrArg (component H) h).trans (component_factor y x ⟨j, g⟩))
    subst j
    exact congrArg (Sigma.mk i) (chart_injective (y := y) i.out x h)
  · intro u
    let i := component H u
    obtain ⟨g, hg⟩ := chart_surjective (y := y) i.out x u i.out_eq.symm
    exact ⟨⟨i, g⟩, hg⟩

variable (H X) in
/-- **(11.40)** The inclusion in induced homogeneous coordinates is K-admissible. -/
theorem inclusion_admissible : KAdmissible (inclusion X H) := by
  rw [kAdmissible_iff_restrictionBasis]
  intro y
  exact ⟨Pieces H y, basisObject H y, basisArrow H y, inferInstance, fun x => basis_bijective y x⟩

end TopComb.DiscreteSubgroup
