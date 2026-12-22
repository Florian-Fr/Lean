module

public import TopComb.TransformationGroups.FundamentalOrbitComponents

/-!
# Exact sequence of discrete equivariant fundamental automorphisms

T. tom Dieck, *Transformation Groups*, I.(10.10). The kernel of the loop
homomorphism consists of loops traced by the orbit map. The component of
the underlying orbit map descends to the discrete automorphism group.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace TopComb.FundamentalOrbit

open DiscreteFundamental OrbitComponent

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (x : FundamentalOrbit G X)

/-- Evaluation along a loop of orbit maps. -/
def evaluateHom : FundamentalGroup x.ComponentAut 1 →* x.Loops :=
  FundamentalGroup.map x.evaluate 1

omit [ContinuousSMul G X] in
theorem discreteHom_eq (a b : Aut x) :
    x.discreteHom a = x.discreteHom b ↔
      (data a.asIso.hom).Rel (data b.asIso.hom) :=
  ⟨fun h => (toDiscrete_map_eq _ _).mp (congrArg (fun c => c.asIso.hom) h),
    fun h => Aut.ext (Iso.ext ((toDiscrete_map_eq _ _).mpr h))⟩

/-- A loop becomes trivial in the discrete group precisely when it is
the evaluation of a loop of component automorphisms. -/
theorem exact_evaluate : Function.MulExact x.evaluateHom x.discreteLoopHom := by
  intro p
  have h : x.discreteLoopHom p = 1 ↔
      (data ((1 : Aut x).asIso.hom)).Rel (data (overId x p.toPath)) := by
    erw [← discreteHom_eq x 1 (x.loopHom p), map_one, eq_comm]
    rfl
  rw [h]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨u, hu⟩ := lift_component_path x (a := 1) (b := 1) q
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk u), End.ext ?_⟩
    have he : u.map x.evaluate.continuous = q.map (eqPost x.point.map).continuous :=
      Path.ext (funext fun t => congrArg x.point.map.comp (hu t))
    change Path.Homotopic.Quotient.mk (u.map x.evaluate.continuous) = p.toPath
    rw [he]
    exact (Path.Homotopic.Quotient.refl_trans _).symm.trans hq
  · rintro ⟨r, rfl⟩
    obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective r.toPath
    have hr : r = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) :=
      End.ext hq.symm
    rw [hr]
    exact ⟨q.map (underlying_embedding x.component).continuous,
      Path.Homotopic.Quotient.refl_trans _⟩

theorem discreteHom_ker_le :
    x.discreteHom.ker ≤ (x.project.comp x.componentHom).ker := by
  intro a ha
  have he : x.discreteHom a = x.discreteHom 1 :=
    (show x.discreteHom a = 1 from ha).trans (map_one _).symm
  obtain ⟨p, _⟩ := (discreteHom_eq x _ _).mp he
  obtain ⟨q, _⟩ := lift_component_path x (a := x.componentHom a) (b := 1) p
  change x.project (x.componentHom a) = 1
  exact ((project_eq x _ _).mpr ⟨q⟩).trans (map_one _)

/-- Send a discrete automorphism to the component of its underlying orbit map. -/
def discreteProject : Aut x.point →* x.Components :=
  MonoidHom.liftOfRightInverseAux x.discreteHom (Function.surjInv x.discreteHom_surjective)
    (Function.rightInverse_surjInv x.discreteHom_surjective)
    (x.project.comp x.componentHom) x.discreteHom_ker_le

theorem discreteProject_apply (a : Aut x) :
    x.discreteProject (x.discreteHom a) = x.project (x.componentHom a) :=
  MonoidHom.liftOfRightInverseAux_comp_apply x.discreteHom _
    (Function.rightInverse_surjInv x.discreteHom_surjective)
    (x.project.comp x.componentHom) x.discreteHom_ker_le a

/-- The discrete automorphisms with orbit maps in the identity component
can be represented by loops. -/
theorem exact_discrete : Function.MulExact x.discreteLoopHom x.discreteProject := by
  intro u
  constructor
  · obtain ⟨a, rfl⟩ := discreteHom_surjective x u
    intro h
    rw [discreteProject_apply, ← map_one x.project, project_eq] at h
    obtain ⟨p⟩ := h
    let r := (data a.asIso.hom).path.trans
      (Path.Homotopic.Quotient.mk (p.map x.evaluate.continuous))
    refine ⟨FundamentalGroup.fromPath r, Eq.symm ?_⟩
    apply (discreteHom_eq x a (x.loopHom (FundamentalGroup.fromPath r))).mpr
    exact ⟨p.map (underlying_embedding x.component).continuous, rfl⟩
  · rintro ⟨p, rfl⟩
    change x.discreteProject (x.discreteHom (x.loopHom p)) = 1
    rw [discreteProject_apply, x.exact.2.1.apply_apply_eq_one, map_one]

theorem discreteProject_surjective : Function.Surjective x.discreteProject := by
  intro c
  obtain ⟨b, rfl⟩ := Quotient.mk_surjective c
  obtain ⟨a, rfl⟩ := componentHom_surjective x b
  exact ⟨x.discreteHom a, discreteProject_apply x a⟩

/-- **I.(10.10)** Exactness at all three terms after the evaluation homomorphism. -/
theorem discrete_exact :
    Function.MulExact x.evaluateHom x.discreteLoopHom ∧
      Function.MulExact x.discreteLoopHom x.discreteProject ∧
      Function.Surjective x.discreteProject :=
  ⟨x.exact_evaluate, x.exact_discrete, x.discreteProject_surjective⟩

end TopComb.FundamentalOrbit
