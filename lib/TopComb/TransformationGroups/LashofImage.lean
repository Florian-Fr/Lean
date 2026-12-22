module

public import TopComb.TransformationGroups.LashofCorrection
public import TopComb.TransformationGroups.LashofUnderlying

/-!
# The image of the change of base

An ordinary bundle on `EG ×_G X` comes from an equivariant bundle if and only if its
pullback to `EG × X` is pulled back from `X` via the second projection. In the numerable
case this follows automatically from the contraction of the Milnor join. For arbitrary
bundles the equivalence gives an image criterion without a numerability hypothesis.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TopComb.Lashof

open AbelianBundle

variable {G A X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- Pulling a Borel bundle back to the product gives the pullback of the
underlying ordinary bundle. -/
theorem pull_orbit_alpha (d : Data G X A) :
    pullOrdinary A (orbitMap G X) (alpha G X A (classOf d)) =
      pullOrdinary A ContinuousMap.snd (classOf (underlying d)) := by
  have he := alpha_classOf G X A d
  obtain ⟨u, _, hu⟩ := (alpha_eq_iff d _).mp he
  rw [he, pullOrdinary_classOf, pullOrdinary_classOf]
  symm
  refine (classOf_eq_iff _ _).mpr ⟨u, fun a z => ?_, hu⟩
  rw [Subsingleton.elim a 1, Data.act_one, Data.act_one, one_smul, div_self', div_self']

/-- On `EG × X` this condition tests whether the ordinary class is constant in
the auxiliary parameter, up to isomorphism. -/
def ConstantAlongJoin (G : Type*) [Group G] [TopologicalSpace G] {X : Type*}
    [TopologicalSpace X] [MulAction G X] (b : Classes Unit (Borel G X) A) : Prop :=
  pullOrdinary A (orbitMap G X) b =
    pullOrdinary A ((inclusion G X).comp (ContinuousMap.snd : C(MilnorJoin G × X, X))) b

theorem constantAlongJoin_alpha (c : Classes G X A) :
    ConstantAlongJoin G (alpha G X A c) := by
  induction c using QuotientGroup.induction_on with
  | H d =>
    unfold ConstantAlongJoin
    rw [pullOrdinary_comp]
    exact (pull_orbit_alpha d).trans
      (congrArg (pullOrdinary A ContinuousMap.snd) (underlying_eq_pull d))

variable [CompactSpace A] (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)

include hA in
omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- Every numerable ordinary class satisfies the image criterion. -/
theorem constantAlongJoin_of_numerable (b : Classes Unit (Borel G X) A)
    (hb : b ∈ numerableClasses (Borel G X) unitLie hA) : ConstantAlongJoin G b := by
  obtain ⟨f, rfl⟩ := (mem_ordinary_iff hA _).mp hb
  let q := orbitMap G X
  let s := (inclusion G X).comp (ContinuousMap.snd : C(MilnorJoin G × X, X))
  have ht : s.Homotopic q := by
    obtain ⟨H⟩ := contraction G
    exact ⟨{
      toFun z := q (H (z.1, z.2.1), z.2.2)
      continuous_toFun := by fun_prop
      map_zero_left z := by
        change q (H (0, z.1), z.2) = q (origin G, z.2)
        exact congrArg (fun e => q (e, z.2)) (H.map_zero_left z.1)
      map_one_left z := by
        change q (H (1, z.1), z.2) = q z
        exact congrArg (fun e => q (e, z.2)) (H.map_one_left z.1) }⟩
  unfold ConstantAlongJoin
  rw [← pullOrdinary_comp, ← pullOrdinary_comp, pull_ordinary_eq_iff hA]
  exact (ContinuousMap.Homotopic.refl f).comp ht.symm

variable [CompactSpace G]

include hA in
/-- **Image criterion for arbitrary bundle classes.** Averaging produces the action
on the bundle over `X` without requiring the original comparison over `EG × X`
to respect group actions. -/
theorem mem_image_iff (c : Classes Unit (Borel G X) A) :
    (∃ a : Classes G X A, alpha G X A a = c) ↔ ConstantAlongJoin G c := by
  refine ⟨by rintro ⟨a, rfl⟩; exact constantAlongJoin_alpha a, ?_⟩
  induction c using QuotientGroup.induction_on with
  | H b =>
    intro hc
    let q := orbitMap G X
    let s := inclusion G X
    let r : C(MilnorJoin G × X, X) := ContinuousMap.snd
    have he : pullOrdinary A r (pullOrdinary A s (classOf b)) =
        pullOrdinary A q (classOf b) := (pullOrdinary_comp r s (classOf b)).symm.trans hc.symm
    rw [pullOrdinary_classOf, pullOrdinary_classOf, pullOrdinary_classOf, classOf_eq_iff] at he
    obtain ⟨u, _, hu⟩ := he
    let t := (pullCoordinates s b).frame
    have ht : InCharts t b u := hu
    obtain ⟨d, _, hd⟩ := ht.descend hA (pullCoordinates s b).overlap
    exact ⟨classOf d, hd⟩

include hA in
/-- For a compact acting group, every numerable ordinary bundle on the Borel
construction is the Borel bundle of a unique equivariant bundle up to isomorphism. -/
theorem unique_preimage (b : Classes Unit (Borel G X) A)
    (hb : b ∈ numerableClasses (Borel G X) unitLie hA) :
    ∃! c : Classes G X A, alpha G X A c = b := by
  obtain ⟨c, hc⟩ := (mem_image_iff hA b).mpr (constantAlongJoin_of_numerable hA b hb)
  exact ⟨c, hc, fun d hd => alpha_injective G X hA (hd.trans hc.symm)⟩

end TopComb.Lashof
