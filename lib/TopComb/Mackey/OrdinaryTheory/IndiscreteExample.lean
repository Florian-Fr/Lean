module

public import TopComb.Mackey.OrdinaryTheory.OrbitHomology
public import Mathlib.Algebra.Field.ZMod

/-!
# A `G`-space for which Bredon homology is not the homology of the orbit space

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, Exercise II (9.16.4), asks whether the
isomorphism `H_*(X, A; M) ≅ H_*(X/G, A/G; K)` of (9.9) for `G`-complexes holds for general
`G`-spaces. It does not: for the group `G = ℤ/2` exchanging the two points of the indiscrete space
`X` with two points the orbit space is a point, but `H_1(X; M) ≠ 0` for `K = ℤ/2`
(`isEmpty_equiv_swapPair`). A path in `X` between the two points is a cycle modulo `G` which is
detected by the cocycle `σ ↦ σ(1) - σ(0)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction TopPair

open Convexity (StdSimplex)

namespace TopComb

open GSpacePair

/-- The two points of `ℤ/2` with the indiscrete topology. -/
def IndiscretePoints : Type :=
  ZMod 2

instance : TopologicalSpace IndiscretePoints :=
  ⊤

/-- The group with two elements. -/
abbrev SwapGroup : Type :=
  Multiplicative (ZMod 2)

/-- The group with two elements exchanges the two points. -/
instance : MulAction SwapGroup IndiscretePoints where
  smul g x := (g.toAdd + (show ZMod 2 from x) : ZMod 2)
  one_smul x := zero_add (show ZMod 2 from x)
  mul_smul g h x := add_assoc g.toAdd h.toAdd (show ZMod 2 from x)

/-- The two indiscrete points, exchanged by the group with two elements. -/
def swapPair : GSpacePair SwapGroup where
  carrier := IndiscretePoints
  continuousAction := ⟨fun _ => continuous_top⟩
  sub := ∅
  smul_mem _ _ h := h.elim

/-- The value of a singular simplex at a vertex. -/
def swapValue {n : ℕ} (i : Fin (n + 1)) (σ : swapPair.Simplex n) : ZMod 2 :=
  σ (StdSimplex.single i)

theorem swapValue_smul {n : ℕ} (i : Fin (n + 1)) (g : SwapGroup) (σ : swapPair.Simplex n) :
    swapValue i (g • σ) = g.toAdd + swapValue i σ :=
  rfl

theorem swapValue_face {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (σ : swapPair.Simplex (n + 1)) :
    swapValue j (swapPair.face n i σ) = swapValue (i.succAbove j) σ :=
  congrArg σ (StdSimplex.map_single j i.succAbove)

/-- The difference `σ(1) - σ(0)` of the end points of a path, a function on the orbits of paths. -/
def endDifference : orbitRel.Quotient SwapGroup (swapPair.Simplex 1) → ZMod 2 :=
  Quotient.lift (fun σ => swapValue 1 σ - swapValue 0 σ) fun σ τ h => by
    obtain ⟨g, rfl⟩ := h
    change swapValue 1 (g • τ) - swapValue 0 (g • τ) = _
    rw [swapValue_smul, swapValue_smul, add_sub_add_left_eq_sub]

/-- The Mackey functor `S ↦ Abb(S/G, ℤ/2)`. -/
local notation "𝐌" => MackeyFunctor.orbitFunctions SwapGroup (ZMod 2)

/-- The cocycle `σ ↦ σ(1) - σ(0)`. -/
def endCocycle : ((𝐌).bredonChains.obj swapPair).X 1 →+ ZMod 2 :=
  orbitClassLift (fun C => AddMonoidHom.mulRight (endDifference C))
    fun _ hσ => (hσ (StdSimplex.single 0)).elim

theorem endCocycle_class (C : orbitRel.Quotient SwapGroup (swapPair.Simplex 1)) (k : ZMod 2) :
    endCocycle (orbitClass (ZMod 2) swapPair 1 C k) = k * endDifference C :=
  orbitClassLift_class _ _ C k

theorem endCocycle_d (x : ((𝐌).bredonChains.obj swapPair).X 2) :
    endCocycle (((𝐌).bredonChains.obj swapPair).d 2 1 x) = 0 := by
  refine DFunLike.congr_fun (orbitClass_hom_ext
    (φ := endCocycle.comp (((𝐌).bredonChains.obj swapPair).d 2 1).hom.toAddMonoidHom)
    (ψ := 0) fun C k => ?_) x
  refine (congrArg endCocycle (orbitClass_d C k)).trans ?_
  rw [map_sum]
  simp only [map_zsmul, endCocycle_class]
  induction C using Quotient.inductionOn with
  | h σ =>
    have h (i : Fin 3) : endDifference (OrbitFunction.map (swapPair.face 1 i) (Quotient.mk _ σ)) =
        swapValue (i.succAbove 1) σ - swapValue (i.succAbove 0) σ :=
      congrArg₂ (· - ·) (swapValue_face i 1 σ) (swapValue_face i 0 σ)
    refine (Fin.sum_univ_three fun i : Fin 3 => (-1 : ℤ) ^ (i : ℕ) •
      (k * endDifference (OrbitFunction.map (swapPair.face 1 i) (Quotient.mk _ σ)))).trans ?_
    rw [h, h, h]
    change (-1 : ℤ) ^ 0 • (k * (swapValue 2 σ - swapValue 1 σ)) +
      (-1 : ℤ) ^ 1 • (k * (swapValue 2 σ - swapValue 0 σ)) +
      (-1 : ℤ) ^ 2 • (k * (swapValue 1 σ - swapValue 0 σ)) = 0
    simp only [pow_zero, pow_one, one_smul, neg_smul, even_two, Even.neg_pow, one_pow]
    ring

/-- A path between the two points. -/
def swapPath : swapPair.Simplex 1 :=
  letI := Classical.dec
  ⟨fun z => (if z = StdSimplex.single 1 then (1 : ZMod 2) else 0 : ZMod 2), continuous_top⟩

theorem endDifference_swapPath : endDifference (Quotient.mk _ swapPath) = 1 := by
  have h1 : swapValue 1 swapPath = 1 := ite_eq_left rfl
  have h0 : swapValue 0 swapPath = 0 :=
    ite_eq_right fun h => zero_ne_one (StdSimplex.single_injective h)
  refine (congrArg₂ (· - ·) h1 h0).trans (sub_zero _)

/-- All singular `0`-simplices lie in one orbit. -/
theorem subsingleton_orbits_swapPair :
    Subsingleton (orbitRel.Quotient SwapGroup (swapPair.Simplex 0)) := by
  refine ⟨fun C D => ?_⟩
  induction C using Quotient.inductionOn with
  | h σ =>
  induction D using Quotient.inductionOn with
  | h τ =>
    refine Quotient.sound ⟨Multiplicative.ofAdd (swapValue 0 σ - swapValue 0 τ), ?_⟩
    refine ContinuousMap.ext fun z => ?_
    obtain rfl : z = StdSimplex.single 0 := Subsingleton.elim (α := StdSimplex ℝ (Fin 1)) _ _
    exact sub_add_cancel (swapValue 0 σ) (swapValue 0 τ)

/-- The path between the two points is a cycle modulo the group. -/
theorem d_swapPath : ((𝐌).bredonChains.obj swapPair).d 1 0
    (orbitClass (ZMod 2) swapPair 1 (Quotient.mk _ swapPath) 1) = 0 := by
  have h := subsingleton_orbits_swapPair
  refine (orbitClass_d _ _).trans ?_
  refine (Fin.sum_univ_two fun i : Fin 2 => (-1 : ℤ) ^ (i : ℕ) • orbitClass (ZMod 2) swapPair 0
    (OrbitFunction.map (swapPair.face 0 i) (Quotient.mk _ swapPath)) 1).trans ?_
  rw [h.elim (OrbitFunction.map (swapPair.face 0 1) (Quotient.mk _ swapPath))
    (OrbitFunction.map (swapPair.face 0 0) (Quotient.mk _ swapPath))]
  generalize orbitClass (ZMod 2) swapPair 0 _ 1 = c
  have h1 : (-1 : ℤ) ^ 0 • c + (-1 : ℤ) ^ 1 • c = 0 := by
    rw [pow_zero, pow_one, one_zsmul, neg_one_zsmul, add_neg_cancel]
  exact h1

/-- The class of the path between the two points in `H_1(X; M)`. -/
def swapClass : ((𝐌).bredonHomology 1).obj swapPair :=
  ((𝐌).bredonChains.obj swapPair).homologyπ 1
    (((𝐌).bredonChains.obj swapPair).moduleCatCyclesMk _ 0 (by simp) d_swapPath)

theorem swapClass_ne_zero : swapClass ≠ 0 := by
  intro h
  obtain ⟨y, hy⟩ := (((𝐌).bredonChains.obj swapPair).moduleCat_homologyπ_eq_zero_iff
    (m := 2) (by simp) _).1 h
  have h1 := congrArg (((𝐌).bredonChains.obj swapPair).iCycles 1) hy
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk] at h1
  have h2 := (endCocycle_d y).symm.trans (congrArg endCocycle h1)
  rw [endCocycle_class, endDifference_swapPath] at h2
  exact zero_ne_one (h2.trans (mul_one 1))

/-- The orbit space of the two exchanged points is a point. -/
theorem subsingleton_orbits_indiscretePoints :
    Subsingleton (orbitRel.Quotient SwapGroup swapPair.carrier) := by
  refine ⟨fun C D => ?_⟩
  induction C using Quotient.inductionOn with
  | h x =>
  induction D using Quotient.inductionOn with
  | h y =>
    exact Quotient.sound ⟨Multiplicative.ofAdd ((show ZMod 2 from x) - (show ZMod 2 from y)),
      sub_add_cancel (show ZMod 2 from x) (show ZMod 2 from y)⟩

/-- **`H_1(X; M)` and `H_1(X/G; K)` are not isomorphic** for the two points of the indiscrete space
`X`, exchanged by the group `G` with two elements, and `K = ℤ/2`, `M(S) = Abb(S/G, K)` (tom Dieck,
*Transformation Groups*, Exercise II (9.16.4)). -/
theorem isEmpty_equiv_swapPair : IsEmpty (((𝐌).bredonHomology 1).obj swapPair ≃+
    orbitHomology (ZMod 2) 1 swapPair) := by
  refine ⟨fun e => swapClass_ne_zero (e.injective ?_)⟩
  have : Subsingleton (TopPair.fst (X := (orbitPair SwapGroup).obj swapPair)) :=
    subsingleton_orbits_indiscretePoints
  have h : IsZero (orbitHomology (ZMod 2) 1 swapPair) :=
    TopPair.isZero_singularHomology_of_totallyDisconnectedSpace _ _ one_ne_zero
  exact (ModuleCat.subsingleton_of_isZero h).elim _ _

end TopComb
