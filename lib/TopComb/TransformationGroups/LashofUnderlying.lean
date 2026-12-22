module

public import TopComb.TransformationGroups.LashofNumerable
public import TopComb.TransformationGroups.LashofInjective

/-!
# The underlying bundle and the Borel comparison

Restricting along `x ↦ [e₀,x]` recovers the underlying ordinary class.
For compact Lie groups this shows that the comparison detects numerability.
-/

@[expose] public section

noncomputable section

open Topology Filter

namespace TopComb.Lashof

open AbelianBundle

variable {A G X Y Z : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Composition of ordinary pullbacks. -/
theorem pullOrdinary_comp (f : C(X, Y)) (g : C(Y, Z)) (c : Classes Unit Z A) :
    pullOrdinary A (g.comp f) c = pullOrdinary A f (pullOrdinary A g c) := by
  induction c using QuotientGroup.induction_on with
  | H _ => rfl

/-- Identify the coordinate functions of an ordinary pullback. -/
def pullCoordinates (f : C(X, Y)) (b : Data Unit Y A) : Data Unit X A :=
  pullData A (⟨f, fun _ _ => rfl⟩ : EquivariantMap Unit X Y) b

theorem pullOrdinary_classOf (f : C(X, Y)) (b : Data Unit Y A) :
    pullOrdinary A f (classOf b) = classOf (pullCoordinates f b) := rfl

variable [Group G] [TopologicalSpace G] [MulAction G X]

/-- Forget the action cocycle while retaining the bundle charts. -/
def underlying (d : Data G X A) : Data Unit X A := ⟨(1, d.frame), by
  refine ⟨fun _ _ _ => by simp, d.overlap, fun p => ?_⟩
  refine (continuousAt_const (y := (1 : A))).congr (Eventually.of_forall fun z => ?_)
  change 1 = d.frame p.2 z.2 * 1 / d.frame p.2 z.2
  simp⟩

namespace Underlying

/-- The realization of the underlying ordinary bundle uses the same total space. -/
theorem ordinaryBundle (d : Data G X A) :
    IsTwistedBundle (1 : Unit →* MulAut A) (Data.Total.base : d.Total → X) where
  continuous_aut := continuous_snd
  principal := Data.Total.principal d
  continuous_fiber := inferInstance
  continuous_total := ⟨continuous_snd⟩
  continuous_base := ⟨continuous_snd⟩
  proj_smul _ _ := rfl
  twist _ _ _ := rfl

theorem bundleClass_eq (d : Data G X A) :
    bundleClass (ordinaryBundle d) = classOf (underlying d) := by
  let := Data.Total.action d
  have he : Presents (underlying d) (Data.Total.base : d.Total → X) (fun x => ⟨x, 1⟩) :=
    ⟨fun _ => rfl, fun _ _ => Data.Total.ext rfl (one_mul _), (Data.Total.presents d).smooth⟩
  exact he.bundleClass_eq _

/-- A numerable ordinary class admits an ordinary classifying map on total spaces. -/
theorem principal [CompactSpace A] (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)
    (d : Data G X A) (hc : classOf (underlying d) ∈ numerableClasses X unitLie hA) :
    MilnorJoin.IsNumerablePrincipal A d.Total := by
  obtain ⟨f, hf⟩ := (mem_ordinary_iff hA _).mp hc
  let u : EquivariantMap Unit X (MilnorJoin.Base A) := ⟨f, fun _ _ => rfl⟩
  let h := milnorBundle A
  let : ContinuousSMul Unit X := ⟨continuous_snd⟩
  let := InducedBundle.mulAction (f := u) h.principal.proj_smul
  let := h.pullAction (f := u) u.map_smul
  let k := h.pullback (f := u) u.map_smul u.continuous
  have he : bundleClass (ordinaryBundle d) = bundleClass k :=
    (bundleClass_eq d).trans (hf.trans (bundleClass_pullback h u).symm)
  obtain ⟨e, _, ha, _⟩ := (bundleClass_eq_iff_iso (ordinaryBundle d) k).mp he
  refine ⟨⟨fun z => (e z).toTotal, InducedBundle.continuous_toTotal.comp e.continuous⟩,
    fun a z => ?_⟩
  exact congrArg InducedBundle.toTotal (ha a z)

end Underlying

/-- The map `x ↦ [e₀,x]` using the first vertex of the join. -/
def inclusion (G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] : C(X, Borel G X) :=
  ⟨fun x => orbitMap G X (origin G, x),
    (orbitMap G X).continuous.comp (continuous_const.prodMk continuous_id)⟩

variable [IsTopologicalGroup G] [ContinuousSMul G X]

/-- Restrict the Borel construction to the fibre over the chosen vertex. -/
theorem underlying_eq_pull (d : Data G X A) :
    classOf (underlying d) = pullOrdinary A (inclusion G X) (alpha G X A (classOf d)) := by
  let b := changeOfBase G X A d
  have he : alpha G X A (classOf d) = classOf b := alpha_classOf _ _ _ d
  obtain ⟨u, _, hu⟩ := (alpha_eq_iff d b).mp he
  rw [he, pullOrdinary_classOf, classOf_eq_iff]
  refine ⟨fun x => u (origin G, x), fun a x => ?_, fun x => ?_⟩
  · rw [Subsingleton.elim a 1, Data.act_one, Data.act_one, one_smul, div_self', div_self']
  · exact (hu (origin G, x)).comp (f := fun z => (origin G, z))
      (continuous_const.prodMk continuous_id).continuousAt

variable [CompactSpace G] [CompactSpace A]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)

/-- Numerability of the equivariant class is equivalent to ordinary numerability.
The base is arbitrary. -/
theorem numerable_iff_underlying (d : Data G X A) :
    classOf d ∈ numerableClasses X hG hA ↔
      classOf (underlying d) ∈ numerableClasses X unitLie hA := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := (mem_ordinary_iff hA _).mp (alpha_mem hG hA h)
    rw [underlying_eq_pull, hf, ← pullOrdinary_comp]
    exact (mem_ordinary_iff hA _).mpr ⟨_, rfl⟩
  · intro h
    let := Data.Total.action d
    have hn := numerable_of_principal hG hA (Data.Total.bundle d) (Underlying.principal hA d h)
    rw [← (Data.Total.presents d).bundleClass_eq (Data.Total.bundle d)]
    exact exists_classifying_map _ hn

/-- **Detection of numerability** by the Borel construction. -/
theorem numerable_iff_borel (a : Classes G X A) :
    a ∈ numerableClasses X hG hA ↔
      alpha G X A a ∈ numerableClasses (Borel G X) unitLie hA := by
  refine ⟨alpha_mem hG hA, ?_⟩
  induction a using QuotientGroup.induction_on with
  | H d =>
    intro h
    obtain ⟨f, hf⟩ := (mem_ordinary_iff hA _).mp h
    apply (numerable_iff_underlying hG hA d).mpr
    rw [underlying_eq_pull]
    change alpha G X A (classOf d) = _ at hf
    rw [hf, ← pullOrdinary_comp]
    exact (mem_ordinary_iff hA _).mpr ⟨_, rfl⟩

end TopComb.Lashof
