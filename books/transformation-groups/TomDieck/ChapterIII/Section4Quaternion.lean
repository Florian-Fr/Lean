module

public import TopComb.Cohomology.QuaternionCoefficients
public import TopComb.Cohomology.QuaternionPairs

/-!
# Chapter III, Section 4. Quaternion actions

T. tom Dieck, *Transformation Groups*, pp. 204–205 and Exercise (4.45).2.
The subgroup C is the central subgroup of order two. Here we use singular
cohomology over the field of two elements on finitistic paracompact Hausdorff
spaces. Localization covers pairs, and specialization is given for single spaces.
The mod-four divisibility proof uses a comparison of cochain operators and
does not require the coefficient-ring input of the specialization theorem.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open AlgebraicTopology TopComb TopComb.QuaternionAction TopComb.BorelEuler
open TopComb.Volovikov.Periodicity (Fp)
open TopComb.BorelCyclicDegrees (TotalOrdinary)
open TopComb.QuaternionAction.Specialization

variable {G : Type} [Group G] [Finite G] {k : ℕ} (e : G ≃* QuaternionGroup (2^(k+1)))
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [T2Space X] [ParacompactSpace X] {n r : ℕ}

omit [TopologicalSpace X] [ContinuousConstSMul G X] [T2Space X] [ParacompactSpace X] in
/-- **Page 204**. The central fixed space is the singular set of the action. -/
theorem singular_set_III_4_32 (x : X) :
    x ∈ fixedSpace e X ↔ MulAction.stabilizer G x ≠ ⊥ :=
  singular_set e X x

/-- **Proposition (4.32)**. The codimension of the fixed sphere of the central
involution is divisible by four. Tautness refers to the cyclic action of C. -/
theorem proposition_III_4_32 (hX : IsSphere 2 X n) (hF : IsSphere 2 (fixedSpace e X) r)
    (hfin : Cech.Finitistic X) (htaut : CentralTaut e X) : r ≤ n ∧ 4 ∣ n - r :=
  quaternion_gap e hX hF hfin htaut

/-- **Proposition (4.32)** with empty fixed sphere, of dimension minus one. -/
theorem proposition_III_4_32_empty (hX : IsSphere 2 X n) (hF : IsEmpty (fixedSpace e X))
    (hfin : Cech.Finitistic X) : 4 ∣ n + 1 :=
  quaternion_empty e hX hF hfin

/-- **Display (4.33)**, single spaces. Restriction to the central fixed space
is a local isomorphism for the powers of a degree-four class. -/
theorem display_III_4_33 (u : DegreeFour G) (M : ModuleCat.{0} (ZMod 2))
    (hfin : Cech.Finitistic X) (htaut : IsBorelTaut M (fixedSpace e X)) :
    IsBorelLocalIso M (powers u) (Volovikov.subMulActionIncl (fixedSpace e X)) :=
  localization e u M hfin htaut

/-- **Display (4.33)** for the pair (X,A) with A closed and invariant. -/
theorem display_III_4_33_pair (A : SubMulAction G X) (u : DegreeFour G)
    (M : ModuleCat.{0} (ZMod 2)) (hfin : Cech.Finitistic X) (hA : IsClosed (A : Set X))
    (hx : IsBorelTaut M (fixedSpace e X)) (ha : IsBorelTaut M (fixedSpace e A)) :
    PairLocalization.Relative M (powers u)
      (TopCat.ofHom (borelBaseProj G X)) (fixedPairIncl e A) :=
  relative_localization e A u M hfin hA hx ha

/-- **Display (4.34)**, single spaces. Given a homogeneous multiplicative
evaluation sending u to one and vanishing outside multiples of four, and
cohomology extensions of the fiber on the central fixed space, restriction
and evaluation identify the specialized tensor product with ordinary
cohomology. The action of G on the central fixed space is retained. -/
def display_III_4_34 {u : DegreeFour G} (η : Evaluation G u) (hfin : Cech.Finitistic X)
    (htaut : IsBorelTaut (Fp 2) (fixedSpace e X)) (L : FiberLift G (fixedSpace e X)) :
    Specialized G η X ≃ₗ[ZMod 2] TotalOrdinary 2 (fixedSpace e X) :=
  fixedEquiv G η X e hfin htaut L

/-- **Display (4.34)** in each of its four graded components. -/
def display_III_4_34_graded {u : DegreeFour G} (η : Evaluation G u) (hfin : Cech.Finitistic X)
    (htaut : IsBorelTaut (Fp 2) (fixedSpace e X)) (L : FiberLift G (fixedSpace e X))
    (d : ZMod 4) :
    LinearMap.range (specializedGrade G η X d) ≃ₗ[ZMod 2]
      LinearMap.range (ordinaryGrade (fixedSpace e X) d) :=
  gradedFixedEquiv G η X e hfin htaut L d

/-- **Display (4.34)** for a trivial residual action, using the periodicity
and nilpotence properties of the coefficient ring to construct η. -/
def display_III_4_34_trivial {u : DegreeFour G} (h : PeriodicRing G u)
    (hfin : Cech.Finitistic X) (htaut : IsBorelTaut (Fp 2) (fixedSpace e X))
    (htriv : ∀ (g : G) (x : fixedSpace e X), g • x = x)
    (hfd : ∀ i, Module.Finite (ZMod 2) (BorelCyclicDegrees.H 2 (TopCat.of (fixedSpace e X)) i))
    (d : ZMod 4) :
    LinearMap.range (specializedGrade G (evaluation G h) X d) ≃ₗ[ZMod 2]
      LinearMap.range (ordinaryGrade (fixedSpace e X) d) :=
  display_III_4_34_graded e (evaluation G h) hfin htaut (trivialLift G htriv hfd) d

end TomDieck
