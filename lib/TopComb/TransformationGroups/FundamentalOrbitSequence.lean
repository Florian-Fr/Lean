module

public import TopComb.TransformationGroups.FundamentalOrbitFibration

/-!
# Comparison with the homotopy sequence of the Borel fibration

The loop construction identifies the two maps out of the fibre and
into the base in I.(10.10) with the homomorphisms induced by the actual
fibre inclusion and Borel projection. For the base we identify the
fundamental group with the components of the component automorphism group.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology
open scoped unitInterval

universe u

namespace TopComb

local notation "Q" => Path.Homotopic.Quotient

namespace OrbitLoops

variable {W Z : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [TopologicalSpace Z] [MulAction W Z] [ContinuousSMul W Z]

omit [IsTopologicalGroup W] [ContinuousSMul W Z] in
/-- Projection to the base forgets the path in the second coordinate. -/
theorem project_close (z : Z) (a : W) (p : Q z (a • z)) :
    FundamentalGroup.map (bundle W Z) (basepoint W z) (close z a p) =
      descend (proj_smul W a (vertex W)) (joinPath a) := by
  unfold close pair
  obtain ⟨r, hr⟩ := Path.Homotopic.Quotient.mk_surjective (joinPath a)
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  rw [← hr]
  rfl

omit [IsTopologicalGroup W] in
/-- Closing an ordinary loop is the homomorphism induced by inclusion of the fibre. -/
theorem include_close (W : Type u) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    [MulAction W Z] [ContinuousSMul W Z] (z : Z) (p : FundamentalGroup Z z) :
    FundamentalGroup.map (includeFibre W Z) z p =
      close z (1 : W) (p.toPath.cast rfl (one_smul W z)) := by
  have := contractible W
  let r : Path (vertex W) ((1 : W) • vertex W) :=
    (Path.refl (vertex W)).cast rfl (one_smul W _)
  have he : joinPath (1 : W) = Path.Homotopic.Quotient.mk r := Subsingleton.elim _ _
  obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective p.toPath
  have hp : p = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) := End.ext hq.symm
  rw [hp]
  unfold close pair
  rw [he]
  rfl

end OrbitLoops

namespace FundamentalOrbit

open OrbitLoops

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (x : FundamentalOrbit G X)

/-- The fundamental group of the base of the Borel fibration. -/
abbrev BaseLoops := FundamentalGroup _ (proj x.W (vertex x.W))

/-- A path from the join vertex to its translate represents a loop in the base. -/
def classLoop (a : x.ComponentAut) : x.BaseLoops :=
  descend (proj_smul x.W (MulOpposite.op a) _) (joinPath _)

omit [ContinuousSMul G X] in
theorem classLoop_eq (a b : x.ComponentAut) :
    x.classLoop a = x.classLoop b ↔ x.project a = x.project b := by
  rw [project_eq]
  let s := MulOpposite.op a
  let t := MulOpposite.op b
  constructor
  · intro h
    obtain ⟨r, _⟩ := descend_eq (ContinuousMap.id (MilnorJoin x.W))
      (fun _ _ => rfl) (joinPath s) (joinPath t) h
    exact ⟨r.map MulOpposite.continuous_unop⟩
  · rintro ⟨p⟩
    let q := p.map MulOpposite.continuous_op
    let r := q.map (continuous_id.smul (continuous_const (y := vertex x.W)))
    have := contractible x.W
    have he : joinPath t = (joinPath s).trans (Path.Homotopic.Quotient.mk r) :=
      Subsingleton.elim _ _
    change x.classLoop a = descend (proj_smul x.W t _) (joinPath t)
    rw [he]
    exact (descend_append _ (ha := proj_smul x.W s _) (joinPath s) r
      (fun i => proj_smul x.W (q i) _)).symm

omit [ContinuousSMul G X] in
theorem classLoop_mul (a b : x.ComponentAut) :
    x.classLoop (a*b) = x.classLoop a * x.classLoop b := by
  let s := MulOpposite.op b
  let t := MulOpposite.op a
  have := contractible x.W
  have he : joinPath (s*t) = (joinPath s).trans (translate _ s t (joinPath t)) :=
    Subsingleton.elim _ _
  change descend (proj_smul x.W (s*t) _) (joinPath (s*t)) = _
  rw [he]
  exact descend_mul _ s t (joinPath s) (joinPath t)

omit [ContinuousSMul G X] in
theorem classLoop_surjective : Function.Surjective x.classLoop := by
  intro p
  obtain ⟨u, hu, q, hq⟩ := lift_loop (W := x.W) (z := vertex x.W) (ContinuousMap.id _)
    (fun _ _ => rfl) p
  obtain ⟨a, rfl⟩ := (show u ∈ MulAction.orbit x.W (vertex x.W) from Quotient.exact hu)
  have := contractible x.W
  rw [Subsingleton.elim q (joinPath a)] at hq
  exact ⟨a.unop, hq⟩

/-- The loop homomorphism determined by a component automorphism. -/
def classLoopHom : x.ComponentAut →* x.BaseLoops where
  toFun := x.classLoop
  map_one' := mul_left_cancel ((x.classLoop_mul 1 1).symm.trans (by rw [one_mul, mul_one]))
  map_mul' := x.classLoop_mul

omit [ContinuousSMul G X] in
theorem project_surjective : Function.Surjective x.project := QuotientGroup.mk'_surjective _

omit [ContinuousSMul G X] in
theorem ker_classLoop : x.project.ker ≤ x.classLoopHom.ker := by
  intro a ha
  have he := (show x.project a = 1 from ha).trans (map_one x.project).symm
  exact ((classLoop_eq x _ _).mpr he).trans (map_one x.classLoopHom)

/-- Passing to components in the loop construction on the base. -/
def baseHom : x.Components →* x.BaseLoops :=
  MonoidHom.liftOfRightInverseAux x.project (Function.surjInv x.project_surjective)
    (Function.rightInverse_surjInv x.project_surjective) x.classLoopHom x.ker_classLoop

omit [ContinuousSMul G X] in
theorem baseHom_apply (a : x.ComponentAut) :
    x.baseHom (x.project a) = x.classLoop a :=
  MonoidHom.liftOfRightInverseAux_comp_apply x.project _
    (Function.rightInverse_surjInv x.project_surjective) x.classLoopHom x.ker_classLoop a

/-- Identification of the path components with the fundamental group of the base. -/
def baseEquiv : x.Components ≃* x.BaseLoops :=
  MulEquiv.ofBijective x.baseHom (by
    constructor
    · intro a b he
      obtain ⟨a, rfl⟩ := x.project_surjective a
      obtain ⟨b, rfl⟩ := x.project_surjective b
      rw [baseHom_apply, baseHom_apply] at he
      exact (x.classLoop_eq a b).mp he
    · intro p
      obtain ⟨a, rfl⟩ := x.classLoop_surjective p
      exact ⟨_, x.baseHom_apply a⟩)

theorem compare_projection (a : Aut x.point) :
    FundamentalGroup.map (bundle x.W x.Space) x.borelPoint (x.borelEquiv a) =
      x.baseEquiv (x.discreteProject a) := by
  obtain ⟨a, rfl⟩ := x.discreteHom_surjective a
  change FundamentalGroup.map (bundle x.W x.Space) x.borelPoint
      (x.borelHom (x.discreteHom a)) = x.baseHom (x.discreteProject (x.discreteHom a))
  rw [borelHom_apply, discreteProject_apply, baseHom_apply]
  exact project_close x.point.map (MulOpposite.op (x.componentHom a)) (data a.asIso.hom).path

theorem compare_inclusion (p : x.Loops) :
    FundamentalGroup.map (includeFibre x.W x.Space) x.point.map p =
      x.borelEquiv (x.discreteLoopHom p) := by
  change _ = x.borelHom (x.discreteHom (x.loopHom p))
  rw [borelHom_apply]
  have h := include_close x.W x.point.map p
  have h1 : MulOpposite.op (x.componentHom (x.loopHom p)) = (1 : x.W) :=
    congrArg MulOpposite.op (x.exact.2.1.apply_apply_eq_one p)
  have aux (a : x.W) (e : a = 1) (q : Q x.point.map (a • x.point.map))
      (hq : HEq q p.toPath) : close x.point.map a q =
        close x.point.map (1 : x.W) (p.toPath.cast rfl (one_smul x.W x.point.map)) := by
    subst a
    exact congrArg (close x.point.map (1 : x.W))
      (eq_of_heq (hq.trans (Path.Homotopic.Quotient.cast_heq _ _).symm))
  exact h.trans (aux _ h1 (data (x.loopHom p).asIso.hom).path HEq.rfl).symm

end FundamentalOrbit

end TopComb
