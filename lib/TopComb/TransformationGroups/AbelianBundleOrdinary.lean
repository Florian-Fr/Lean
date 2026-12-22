module

public import TopComb.TransformationGroups.AbelianBundleGroup

/-!
# The ordinary group of bundle classes

The trivial acting group gives the ordinary classification. We identify the
resulting subgroup with ordinary homotopy classes of maps to the Milnor model
`BA`, using I (8.15.1) to compare the two universal spaces.
-/

@[expose] public section

noncomputable section

open ContinuousMap

namespace TopComb.AbelianBundle

open TwistedBundle MilnorJoin

variable (A : Type*) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- The trivial group is a compact Lie group. -/
theorem unitLie : TopologicalGroup.IsFiniteDimRealLieGroup Unit :=
  TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology Unit

/-- The ordinary universal principal bundle, with trivial acting group. -/
theorem milnorBundle :
    IsTwistedBundle (1 : Unit →* MulAut A) (MilnorJoin.proj A) where
  continuous_aut := continuous_snd
  principal := principal (ContinuousMap.id (MilnorJoin A)) (fun _ _ => rfl)
  continuous_fiber := inferInstance
  continuous_total := ⟨continuous_snd⟩
  continuous_base := ⟨continuous_snd⟩
  proj_smul _ _ := rfl
  twist _ _ _ := rfl

/-- Class of `EA → BA`. -/
def ordinaryUniversal : Classes Unit (Base A) A := bundleClass (milnorBundle A)

variable {A} {Y : Type*} [TopologicalSpace Y] [CompactSpace A]
  (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)

local notation "B" => ClassifyingSpace Unit A
local notation "α₀" => (1 : Unit →* MulAut A)
local instance unitActsBase : MulAction Unit B := joinBaseAction α₀
local instance unitSmulBase : SMul Unit B := (joinBaseAction α₀).toSMul
local instance unitActsTotal : MulAction Unit (JoinTotal α₀) := rightAction α₀ _
local instance unitSmulTotal : SMul Unit (JoinTotal α₀) := (rightAction α₀ _).toSMul

omit [IsTopologicalGroup A] [CompactSpace A] in
private theorem unit_map (f : C(Y, B)) : ∀ (g : Unit) y, f (g • y) = g • f y := by
  intro g y
  rw [Subsingleton.elim g 1, one_smul, one_smul]

private def asMap (f : C(Y, B)) : EquivariantMap Unit Y B := ⟨f, unit_map f⟩

include hA in
omit [CompactSpace A] in
private theorem compare :
    ∃ j : Base A ≃ₕ B, ordinaryUniversal A = pull A (asMap j.toFun) (universal Unit A) := by
  have : T2Space A := hA.1
  let := leftAction α₀ (JoinTotal α₀)
  obtain ⟨F, j, he, hi, hc, _⟩ := exists_comparison Unit A
  refine ⟨j, bundleClass_eq_pull (milnorBundle A) (joinTwisted (α := α₀) continuous_snd)
    (asMap j.toFun) F (fun x => (hc x).symm) he (fun g x => ?_)⟩
  exact (hi g x).symm

include hA in
private theorem compare_eq (f g : C(Y, B)) :
    pull A (asMap f) (universal Unit A) = pull A (asMap g) (universal Unit A) ↔
      f.Homotopic g := by
  let : ContinuousSMul Unit Y := ⟨continuous_snd⟩
  rw [pull_universal_eq_iff unitLie hA]
  constructor
  · rintro ⟨H⟩
    exact ⟨H.toHomotopy⟩
  · rintro ⟨H⟩
    refine ⟨⟨H, fun t g y => ?_⟩⟩
    rw [Subsingleton.elim g 1, one_smul, one_smul]

include hA in
/-- The Milnor class detects ordinary homotopy of classifying maps. -/
theorem pull_ordinary_eq_iff (f g : C(Y, Base A)) :
    pullOrdinary A f (ordinaryUniversal A) = pullOrdinary A g (ordinaryUniversal A) ↔
      f.Homotopic g := by
  obtain ⟨j, hj⟩ := compare hA
  unfold pullOrdinary
  rw [hj, ← pull_comp, ← pull_comp]
  change pull A (asMap (j.toFun.comp f)) (universal Unit A) =
    pull A (asMap (j.toFun.comp g)) (universal Unit A) ↔ _
  rw [compare_eq hA]
  refine ⟨fun h => ?_, fun h => (Homotopic.refl _).comp h⟩
  exact ((j.left_inv.comp (Homotopic.refl f)).symm.trans
    ((Homotopic.refl j.invFun).comp h)).trans (j.left_inv.comp (Homotopic.refl g))

/-- An ordinary numerable class is exactly a pullback of the Milnor class. -/
theorem mem_ordinary_iff (c : Classes Unit Y A) :
    c ∈ numerableClasses Y unitLie hA ↔
      ∃ f : C(Y, Base A), c = pullOrdinary A f (ordinaryUniversal A) := by
  obtain ⟨j, hj⟩ := compare hA
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨j.invFun.comp f.toContinuousMap, ?_⟩
    unfold pullOrdinary
    rw [hj, ← pull_comp]
    exact (compare_eq hA f.toContinuousMap
      (j.toFun.comp (j.invFun.comp f.toContinuousMap))).mpr
      (j.right_inv.comp (Homotopic.refl _)).symm
  · rintro ⟨f, rfl⟩
    unfold pullOrdinary
    rw [hj, ← pull_comp]
    exact ⟨_, rfl⟩

variable (Y) in
/-- Classification by the ordinary homotopy set `[Y,BA]`. -/
def ordinaryEquiv : BorelComparison.Classes Y (Base A) ≃
    ↥(numerableClasses Y unitLie hA) := by
  let Φ : BorelComparison.Classes Y (Base A) → Classes Unit Y A :=
    Quotient.lift (fun f => pullOrdinary A f (ordinaryUniversal A))
      (fun f g => (pull_ordinary_eq_iff hA f g).mpr)
  let Ψ : BorelComparison.Classes Y (Base A) → ↥(numerableClasses Y unitLie hA) :=
    fun c => ⟨Φ c, by
      induction c using BorelComparison.Classes.ind with
      | _ f => exact (mem_ordinary_iff hA _).mpr ⟨f, rfl⟩⟩
  refine Equiv.ofBijective Ψ ⟨?_, ?_⟩
  · intro c d
    induction c using BorelComparison.Classes.ind with
    | _ f =>
      induction d using BorelComparison.Classes.ind with
      | _ g =>
        exact fun he => BorelComparison.Classes.mk_eq_iff.mpr
          ((pull_ordinary_eq_iff hA f g).mp (congrArg Subtype.val he))
  · rintro ⟨c, hc⟩
    obtain ⟨f, hf⟩ := (mem_ordinary_iff hA c).mp hc
    exact ⟨BorelComparison.Classes.mk f, Subtype.ext hf.symm⟩

@[simp]
theorem ordinaryEquiv_mk (f : C(Y, Base A)) :
    (ordinaryEquiv Y hA (BorelComparison.Classes.mk f)).val =
      pullOrdinary A f (ordinaryUniversal A) := rfl

variable (Y) in
/-- Tensor product gives the ordinary homotopy classes of maps to `BA` their group law. -/
abbrev ordinaryGroup : CommGroup (BorelComparison.Classes Y (Base A)) :=
  (ordinaryEquiv Y hA).commGroup

end TopComb.AbelianBundle
