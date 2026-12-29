module

public import TopComb.AlgebraicHelly.ShatterCechIntegerBridge

/-! # Integer Čech cube totals of nonnegative restriction cochains

This is the positive Čech grading of the complementary cube
on a squarefree support, and the unrestricted integer vertical
grading of the zero-extended coefficient diagram. Reindexing to
natural vertical degree is an equivalence of total cochains.
-/

@[expose] public section
noncomputable section

open CategoryTheory TopologicalSpace TopComb.Leray.ShatterKoszul

namespace TopComb.AlgebraicHelly
universe u v w

variable {ι : Type u} [DecidableEq ι] {F : Type v} [Field F]

/-- Total Čech grading with integer vertical degree. -/
abbrev IntCechCubeTotal (C : ShatterRestrictionCochains.{u,v,w} ι F) (T : Finset ι) (n : ℤ) :=
  ∀ (p : ℕ) (q : ℤ), (p : ℤ)+q=n → (C.D q).cechGrade T p

/-- The complementary cube differential with integer vertical degree. -/
def intCechCubeD (C : ShatterRestrictionCochains.{u,v,w} ι F) (T : Finset ι)
    (n : ℤ) (x : IntCechCubeTotal C T n) : IntCechCubeTotal C T (n+1) :=
  fun p q h => match p with
  | 0 => ⟨(C.d q).mapCube ∅ (x 0 (q-1) (by omega)).val,
      (C.d q).mapCube_mem_grade (x 0 (q-1) (by omega)).property⟩
  | p+1 => ⟨(C.D q).cechDifferential T (x p q (by omega)).val +
      (C.d q).mapCube ∅ (x (p+1) (q-1) (by omega)).val,
      ((C.D q).cechGrade T (p+1)).add_mem
        ((C.D q).strandD_mem_cubeGrade (x p q (by omega)).property)
        ((C.d q).mapCube_mem_grade (x (p+1) (q-1) (by omega)).property)⟩

variable (C : ShatterNatRestrictionCochains.{u,v,w} ι F) (T : Finset ι)

/-- Evaluate the integer total of a nonnegative restriction cochain
diagram in natural vertical degrees. -/
def intCechToNat (n : ℕ) (x : IntCechCubeTotal C.toInteger T n) :
    NatCechCubeTotal C T n :=
  fun p q h => C.integerCubeGradeEquiv q rfl T ∅ (p+1) (x p q (by omega))

/-- Restore integer vertical coordinates, which are zero for negative
degree and are canonically the original natural degree for q≥0. -/
def natCechToInt (n : ℕ) (x : NatCechCubeTotal C T n) :
    IntCechCubeTotal C.toInteger T n :=
  fun p q h => if hq : 0 ≤ q then
    (C.integerCubeGradeEquiv q.toNat (by omega) T ∅ (p+1)).symm (x p q.toNat (by omega))
  else 0

@[simp] theorem intCechToNat_natCechToInt (n : ℕ) (x : NatCechCubeTotal C T n) :
    intCechToNat C T n (natCechToInt C T n x) = x := by
  funext p q h
  change C.integerCubeGradeEquiv q rfl T ∅ (p+1)
    (if hq : 0 ≤ (q:ℤ) then
      (C.integerCubeGradeEquiv (Int.toNat (q:ℤ)) (by omega) T ∅ (p+1)).symm
        (x p (Int.toNat (q:ℤ)) (by omega)) else 0) = _
  simp

@[simp] theorem natCechToInt_intCechToNat (n : ℕ) (x : IntCechCubeTotal C.toInteger T n) :
    natCechToInt C T n (intCechToNat C T n x) = x := by
  funext p q h
  by_cases hq : 0 ≤ q
  · have he : (q.toNat : ℤ)=q := Int.toNat_of_nonneg hq
    obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le hq
    subst q
    change (if hq : 0 ≤ (k:ℤ) then
      (C.integerCubeGradeEquiv k rfl T ∅ (p+1)).symm
        (C.integerCubeGradeEquiv k rfl T ∅ (p+1) (x p k (by omega))) else 0) = _
    rw [dite_eq_left (Int.natCast_nonneg k)]
    exact LinearEquiv.symm_apply_apply _ _
  · exact (C.integerCubeGrade_negative q (by omega) T ∅ (p+1)).elim _ _


/-- Equality of reindexed integer cochains after extracting the natural
coordinate. The underlying degree array does not depend on its degree
support condition. -/
theorem intCech_coordinate_congr (n : ℕ) (x : IntCechCubeTotal C.toInteger T n)
    (p : ℕ) {r t : ℤ} (he : r=t) (hr : (p:ℤ)+r=n) (ht : (p:ℤ)+t=n)
    (s : Finset ι) (q : ℕ) :
    (((x p r hr).val s : C.integerDegree r (s∪∅)).val q) =
      (((x p t ht).val s : C.integerDegree t (s∪∅)).val q) := by
  subst t
  rfl

/-- Reindexing the total of the integer extension commutes with the
complementary-cube differential. -/
theorem intCechToNat_D (n : ℕ) (x : IntCechCubeTotal C.toInteger T n) :
    intCechToNat C T (n+1) (intCechCubeD C.toInteger T n x) =
      natCechCubeD C T n (intCechToNat C T n x) := by
  funext p q h
  apply Subtype.ext
  funext s
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      change (C.dNat q).app (s∪∅)
        (((x 0 (((q+1:ℕ):ℤ)-1) (by omega)).val s : C.integerDegree _ _).val q) =
        (C.dNat q).app (s∪∅)
        (((x 0 q (by omega)).val s : C.integerDegree _ _).val q)
      exact congrArg ((C.dNat q).app (s∪∅))
        (intCech_coordinate_congr C T n x 0 (by omega) (by omega) (by omega) s q)
  | succ p =>
    cases q with
    | zero =>
      have hh := C.integerCubeGradeEquiv_horizontal 0 (q := 0) rfl T ∅ (p+1) (x p 0 (by omega))
      have hs := congrFun (congrArg Subtype.val hh) s
      change (((C.integerDiagram 0).strandD T ∅ (x p 0 (by omega)).val s :
        C.integerDegree 0 (s∪∅)).val 0) =
        (C.Dnat 0).strandD T ∅ (intCechToNat C T n x p 0 (by omega)).val s at hs
      change (((C.integerDiagram 0).strandD T ∅ (x p 0 (by omega)).val s :
        C.integerDegree 0 (s∪∅)).val 0) + 0 =
        (C.Dnat 0).strandD T ∅ (intCechToNat C T n x p 0 (by omega)).val s
      rw [add_zero]
      exact hs
    | succ q =>
      have hh := C.integerCubeGradeEquiv_horizontal (q+1) (q := (q+1:ℕ)) rfl T ∅ (p+1)
        (x p (q+1:ℕ) (by omega))
      have hs := congrFun (congrArg Subtype.val hh) s
      change (((C.integerDiagram (q+1:ℕ)).strandD T ∅ (x p (q+1:ℕ) (by omega)).val s :
        C.integerDegree (q+1:ℕ) (s∪∅)).val (q+1)) =
        (C.Dnat (q+1)).strandD T ∅ (intCechToNat C T n x p (q+1) (by omega)).val s at hs
      change (((C.integerDiagram (q+1:ℕ)).strandD T ∅ (x p (q+1:ℕ) (by omega)).val s :
        C.integerDegree (q+1:ℕ) (s∪∅)).val (q+1)) +
        (C.dNat q).app (s∪∅)
          (((x (p+1) (((q+1:ℕ):ℤ)-1) (by omega)).val s : C.integerDegree _ _).val q) =
        (C.Dnat (q+1)).strandD T ∅ (intCechToNat C T n x p (q+1) (by omega)).val s +
        (C.dNat q).app (s∪∅)
          (((x (p+1) q (by omega)).val s : C.integerDegree _ _).val q)
      rw [hs]
      exact congrArg (fun y => _ + (C.dNat q).app (s∪∅) y)
        (intCech_coordinate_congr C T n x (p+1) (by omega) (by omega) (by omega) s q)


section Euclidean

variable {J : Type u} [LinearOrder J] {K : Type u} [Field K] [CharP K 2]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Complementary-cube integer total exactness, using the
nonnegative singular restriction cochains of an open Euclidean family. -/
theorem intCechCube_exact_euclidean (A : J → Opens (TopCat.of E)) (S : Finset J)
    {d : ℕ} (hd : Module.finrank ℝ E = d) (q : ℕ) (hq : d ≤ q+1)
    (x : IntCechCubeTotal (singularOpenCochains (F := K) (TopCat.of E) A).toInteger S ((q+1:ℕ):ℤ))
    (hx : intCechCubeD _ S ((q+1:ℕ):ℤ) x = fun _ _ _ => 0) :
    ∃ y : IntCechCubeTotal (singularOpenCochains (F := K) (TopCat.of E) A).toInteger S (q:ℤ),
      intCechCubeD _ S (q:ℤ) y = x := by
  let D := singularOpenCochains (F := K) (TopCat.of E) A
  have hx' := congrArg (intCechToNat D S (q+2)) hx
  rw [intCechToNat_D] at hx'
  have h0 : intCechToNat D S (q+2) (fun _ _ _ => 0) = fun _ _ _ => 0 := by
    funext p r h
    change D.integerCubeGradeEquiv r rfl S ∅ (p+1) 0 = 0
    exact map_zero _
  have hx'' := hx'.trans h0
  obtain ⟨y,hy⟩ := natCechCube_exact_euclidean S A hd q hq _ hx''
  refine ⟨natCechToInt D S q y, ?_⟩
  apply_fun intCechToNat D S (q+1) using
    (fun a b h => by
      have hh := congrArg (natCechToInt D S (q+1)) h
      simpa only [natCechToInt_intCechToNat] using hh)
  rw [intCechToNat_D, intCechToNat_natCechToInt,hy]

end Euclidean

end TopComb.AlgebraicHelly
