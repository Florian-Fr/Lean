module

public import TopComb.Cohomology.QuaternionFinitistic

/-!
# Generalized quaternion actions and localization

For every quaternion two-group the singular set is exactly the fixed space
of its central subgroup of order two. The localization theorem applies to
restriction to this space at any degree-four class. Divisibility uses only
the cyclic fixed-space hypotheses and the order-eight subgroup.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti Subgroup

namespace TopComb.QuaternionAction

open Volovikov.Periodicity BorelCyclicDegrees BorelEuler

variable {G : Type} [Group G] [Finite G] {k : ℕ} (e : G ≃* QuaternionGroup (2^(k+1)))
    (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- The central fixed space with the residual action retained. -/
def fixedSpace : SubMulAction G X := by
  let := centralAction e X
  refine ⟨MulAction.fixedPoints (Cg 2) X, ?_⟩
  intro g x hx a
  change centralHom e a • g • x = g • x
  rcases (show ∀ a : Cg 2, a = 1 ∨ a = generator by decide) a with rfl | rfl
  · rw [map_one,one_smul]
  have he : centralElement e • x = x := by
    rw [← centralHom_generator]
    exact hx generator
  rw [centralHom_generator,←mul_smul,←mem_center_iff.mp (centralElement_spec e).1 g,mul_smul,he]

omit [TopologicalSpace X] [ContinuousConstSMul G X] in
theorem mem_fixedSpace (x : X) : x ∈ fixedSpace e X ↔ centralElement e • x = x := by
  let := centralAction e X
  constructor
  · intro h
    rw [←centralHom_generator]
    exact h generator
  intro h a
  change centralHom e a • x = x
  rcases (show ∀ a : Cg 2, a = 1 ∨ a = generator by decide) a with rfl | rfl
  · rw [map_one,one_smul]
  rwa [centralHom_generator]

omit [TopologicalSpace X] [ContinuousConstSMul G X] in
/-- The central fixed space is the singular set. -/
theorem singular_set (x : X) :
    x ∈ fixedSpace e X ↔ MulAction.stabilizer G x ≠ ⊥ := by
  rw [mem_fixedSpace]
  constructor
  · intro h he
    have hz := mem_bot.mp (show centralElement e ∈ (⊥ : Subgroup G) by
      rw [← he]; exact h)
    have ho := (centralElement_spec e).2
    rw [hz,orderOf_one] at ho
    contradiction
  · intro h
    have := (nontrivial_iff_ne_bot _).mpr h
    obtain ⟨g,hg,hne⟩ := (MulAction.stabilizer G x).exists_ne_one_of_nontrivial
    exact MulAction.mem_stabilizer_iff.mp (zpowers_le.mpr hg
      (involution_mem e (centralElement_spec e).1 (centralElement_spec e).2 hne))

/-- Tautness for the cyclic action of the central subgroup. -/
def CentralTaut : Prop :=
  letI := centralAction e X
  IsBorelTaut (Fp 2) (fixedSetSubMulAction (Cg 2) X)

variable {X} [T2Space X] [ParacompactSpace X] {n r : ℕ}

/-- Tom Dieck III(4.32) for a nonempty central fixed sphere. -/
theorem quaternion_gap (hX : IsSphere 2 X n) (hF : IsSphere 2 (fixedSpace e X) r)
    (hfin : Cech.Finitistic X) (htaut : CentralTaut e X) : r ≤ n ∧ 4 ∣ n - r := by
  obtain ⟨f,_,hf⟩ := order_eight_subgroup e (centralElement_spec e).1 (centralElement_spec e).2
  let : MulAction Q X := MulAction.compHom X f
  have : ContinuousConstSMul Q X := ⟨fun g => continuous_const_smul (f g)⟩
  let := centralAction e X
  have := continuous_central e X
  have hz (x : X) : generator • x = qz • x := by
    change centralHom e generator • x = f qz • x
    rw [centralHom_generator,hf]
  exact fixed_dimension hz hX hF hfin htaut

/-- Tom Dieck III(4.32) for the empty central fixed sphere. -/
theorem quaternion_empty (hX : IsSphere 2 X n) (hF : IsEmpty (fixedSpace e X))
    (hfin : Cech.Finitistic X) : 4 ∣ n+1 := by
  obtain ⟨f,_,hf⟩ := order_eight_subgroup e (centralElement_spec e).1 (centralElement_spec e).2
  let : MulAction Q X := MulAction.compHom X f
  have : ContinuousConstSMul Q X := ⟨fun g => continuous_const_smul (f g)⟩
  let := centralAction e X
  have := continuous_central e X
  have hz (x : X) : generator • x = qz • x := by
    change centralHom e generator • x = f qz • x
    rw [centralHom_generator,hf]
  exact empty_dimension hz hX hF hfin

/-- A degree-four class on the classifying space. -/
abbrev DegreeFour (G : Type) [Group G] :=
  (TopCat.of (classifyingSpace G)).singularCohomology (Fp 2) (ZMod 2) (Fp 2) 4

def powers (u : DegreeFour G) : Set (BorelClass G (ZMod 2)) := {a | BorelClass.Powers ⟨4,u⟩ a}

omit [Finite G] in
theorem bot_mem (u : DegreeFour G) : (⊥ : Subgroup G) ∈ borelFamily (ZMod 2) (powers u) := by
  refine ⟨⟨4,u⟩, BorelClass.Powers.self, ?_⟩
  have hB : Subsingleton ((TopCat.of (Quotient (MulAction.orbitRel G
      (DiscreteOrbit (⊥ : Subgroup G))))).singularCohomology (Fp 2) (ZMod 2) (Fp 2) 4) :=
    ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_point (Fp 2) (ZMod 2) (Fp 2) _ (n := 4) (by decide))
  exact Volovikov.singularCohomologyMap_borelBaseProj_eq_zero_of_isQuotientCoveringMap
    isQuotientCoveringMap_discreteOrbit_bot hB u

/-- Tom Dieck III(4.33), for a single space, with arbitrary mod-two
coefficient module and powers of any degree-four class. -/
theorem localization (u : DegreeFour G) (M : ModuleCat.{0} (ZMod 2))
    (hfin : Cech.Finitistic X) (htaut : IsBorelTaut M (fixedSpace e X)) :
    IsBorelLocalIso M (powers u) (Volovikov.subMulActionIncl (fixedSpace e X)) := by
  have hclosed : IsClosed (fixedSpace e X : Set X) := by
    rw [show (fixedSpace e X : Set X) = {x | centralElement e • x = x} from
      Set.ext (mem_fixedSpace e X)]
    exact isClosed_eq (continuous_const_smul _) continuous_id
  refine borelLocalization_of_finitistic hfin (BorelClass.isMultiplicative_powers _) M
    hclosed htaut ?_
  intro x hx
  rw [of_not_not (mt (singular_set e X x).mpr hx)]
  exact bot_mem u

end TopComb.QuaternionAction
