module

public import TopComb.TransformationGroups.FundamentalOrbitBorel

/-!
# Discrete fundamental automorphisms as Borel loops

T. tom Dieck, *Transformation Groups*, I.(10.12). Precomposition by a
component automorphism is a right action. We use the opposite group
to form the diagonal left-action quotient in Milnor's join model.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology TauCeti
open scoped unitInterval

universe u

namespace TopComb.FundamentalOrbit

open OrbitComponent DiscreteFundamental

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (x : FundamentalOrbit G X)

/-- The action group for the right action by precomposition. -/
abbrev W := x.ComponentAutᵐᵒᵖ

instance spaceAction : MulAction x.W x.Space where
  smul a p := p.comp (underlying x.component a.unop)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance continuous_spaceAction : ContinuousSMul x.W x.Space where
  continuous_smul := continuous_eqcomp.comp
    (((underlying_embedding x.component).continuous.comp
      (MulOpposite.continuous_unop.comp continuous_fst)).prodMk continuous_snd)

/-- The Borel space with the mapping space as fibre. -/
abbrev Borel := OrbitLoops.Borel x.W x.Space

/-- Basepoint given by the chosen equivariant point and the join vertex. -/
def borelPoint : x.Borel := OrbitLoops.basepoint x.W x.point.map

/-- The Borel loop obtained by closing the path of a fundamental automorphism. -/
def autLoop (a : Aut x) : FundamentalGroup x.Borel x.borelPoint :=
  OrbitLoops.close x.point.map (MulOpposite.op (x.componentHom a)) (data a.asIso.hom).path

/-- Two automorphisms give the same Borel loop exactly when they become
equal in the discrete fundamental category. -/
theorem autLoop_eq (a b : Aut x) :
    x.autLoop a = x.autLoop b ↔ x.discreteHom a = x.discreteHom b := by
  erw [autLoop, autLoop, OrbitLoops.close_eq, discreteHom_eq]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨(r.map MulOpposite.continuous_unop).map (underlying_embedding x.component).continuous, hr⟩
  · rintro ⟨r, hr⟩
    obtain ⟨q, hq⟩ := lift_component_path x (a := x.componentHom a) (b := x.componentHom b) r
    refine ⟨q.map MulOpposite.continuous_op, ?_⟩
    have e : q.map (underlying_embedding x.component).continuous = r := Path.ext (funext hq)
    rw [← e] at hr
    exact hr

/-- Every Borel loop comes from an automorphism. -/
theorem autLoop_surjective : Function.Surjective x.autLoop := by
  intro α
  obtain ⟨a, p, hp⟩ := OrbitLoops.close_surjective (W := x.W) x.point.map α
  let f : x ⟶ x := mkHom (underlying x.component a.unop) p
  let b := endAuto f
  have he : x.componentHom b = a.unop := Aut.ext (Iso.ext (Subtype.ext rfl))
  refine ⟨b, ?_⟩
  have h (c : x.W) (q : Path.Homotopic.Quotient x.point.map (c • x.point.map))
      (e : c = MulOpposite.op (x.componentHom b)) (hq : HEq q (data b.asIso.hom).path) :
      OrbitLoops.close x.point.map c q = x.autLoop b := by
    subst c
    rw [eq_of_heq hq]
    rfl
  exact (h a p (congrArg MulOpposite.op he.symm) HEq.rfl).symm.trans hp

theorem autLoop_mul (a b : Aut x) : x.autLoop (a * b) = x.autLoop a * x.autLoop b := by
  let s : x.W := MulOpposite.op (x.componentHom b)
  let t : x.W := MulOpposite.op (x.componentHom a)
  have e : OrbitLoops.translate x.point.map s t (data a.asIso.hom).path =
      (data a.asIso.hom).path.map (eqPre (data b.asIso.hom).base) := by
    unfold OrbitLoops.translate
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  change OrbitLoops.close x.point.map (s * t) ((data b.asIso.hom).path.trans
    ((data a.asIso.hom).path.map (eqPre (data b.asIso.hom).base))) = _
  rw [← e]
  exact OrbitLoops.close_mul x.point.map s t _ _

/-- Closing the paths of automorphisms is a homomorphism. -/
def autLoopHom : Aut x →* FundamentalGroup x.Borel x.borelPoint where
  toFun := x.autLoop
  map_one' := mul_left_cancel ((x.autLoop_mul 1 1).symm.trans (by rw [one_mul, mul_one]))
  map_mul' := x.autLoop_mul

theorem ker_autLoop : x.discreteHom.ker ≤ x.autLoopHom.ker := by
  intro a ha
  have he : x.discreteHom a = x.discreteHom 1 :=
    (show x.discreteHom a = 1 from ha).trans (map_one _).symm
  exact ((autLoop_eq x _ _).mpr he).trans (map_one x.autLoopHom)

/-- The induced homomorphism from the discrete automorphism group. -/
def borelHom : Aut x.point →* FundamentalGroup x.Borel x.borelPoint :=
  MonoidHom.liftOfRightInverseAux x.discreteHom (Function.surjInv x.discreteHom_surjective)
    (Function.rightInverse_surjInv x.discreteHom_surjective) x.autLoopHom x.ker_autLoop

theorem borelHom_apply (a : Aut x) :
    x.borelHom (x.discreteHom a) = x.autLoop a :=
  MonoidHom.liftOfRightInverseAux_comp_apply x.discreteHom _
    (Function.rightInverse_surjInv x.discreteHom_surjective) x.autLoopHom x.ker_autLoop a

/-- **I.(10.12)** The fundamental group of the Borel space is the group
of automorphisms in the discrete fundamental category. -/
def borelEquiv : Aut x.point ≃* FundamentalGroup x.Borel x.borelPoint :=
  MulEquiv.ofBijective x.borelHom (by
    constructor
    · intro a b he
      obtain ⟨a, rfl⟩ := x.discreteHom_surjective a
      obtain ⟨b, rfl⟩ := x.discreteHom_surjective b
      rw [borelHom_apply, borelHom_apply] at he
      exact (x.autLoop_eq a b).mp he
    · intro α
      obtain ⟨a, rfl⟩ := x.autLoop_surjective α
      exact ⟨_, x.borelHom_apply a⟩)

end TopComb.FundamentalOrbit
