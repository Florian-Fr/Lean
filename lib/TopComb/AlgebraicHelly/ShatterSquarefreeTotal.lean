module

public import TopComb.AlgebraicHelly.ShatterCechIntegerTotal
public import TopComb.AlgebraicHelly.ShatterCoordinateStrandTotal

/-! # Exterior strand total in complementary Čech coordinates

Complementing the exterior index shifts the total cochain degree by
|supp(a)|-1. In squarefree degree the missing cardinality-zero term is
zero because the diagram suppresses the empty support.
-/

@[expose] public section
noncomputable section

open CategoryTheory Module TopologicalSpace
open TopComb.Leray.ShatterKoszul

namespace TopComb.AlgebraicHelly

universe u v

variable {ι : Type u} [DecidableEq ι] {F : Type v} [Field F]
variable (C : ShatterRestrictionCochains.{u,v,u} ι F)

/-- Complementary cube total with an arbitrary fixed repeated support.
For empty repeated support this is exactly IntCechCubeTotal. -/
abbrev ShiftedIntCubeTotal (T R : Finset ι) (n : ℤ) :=
  ∀ (p : ℕ) (q : ℤ), (p:ℤ)+q=n → (C.D q).cubeGrade T R (p+1)

/-- The same horizontal and vertical cube maps. -/
def shiftedIntCubeD (T R : Finset ι) (n : ℤ) (x : ShiftedIntCubeTotal C T R n) :
    ShiftedIntCubeTotal C T R (n+1) :=
  fun p q h => match p with
  | 0 => ⟨(C.d q).mapCube R (x 0 (q-1) (by omega)).val,
      (C.d q).mapCube_mem_grade (x 0 (q-1) (by omega)).property⟩
  | p+1 => ⟨(C.D q).strandD T R (x p q (by omega)).val +
      (C.d q).mapCube R (x (p+1) (q-1) (by omega)).val,
      ((C.D q).cubeGrade T R (p+2)).add_mem
        ((C.D q).strandD_mem_cubeGrade (x p q (by omega)).property)
        ((C.d q).mapCube_mem_grade (x (p+1) (q-1) (by omega)).property)⟩

/-- Grades with no possible cardinality are zero. -/
theorem cubeGrade_zero_of_card_lt (V : RestrictionDiagram.{u,v,u} ι F)
    (T R : Finset ι) (k : ℕ) (hk : T.card<k) (x : V.cubeGrade T R k) : x=0 := by
  apply Subtype.ext
  funext s
  exact x.property s (fun h => by
    have := Finset.card_mono h.1
    omega)

/-- For squarefree a the exterior grade N is zero when the empty
coefficient is zero; higher exterior grades are also zero. -/
theorem squarefreeExterior_zero (a : ι →₀ ℕ) (ha : RestrictionDiagram.repeatedSupport a = ∅)
    (h0 : ∀ q : ℤ, Subsingleton ((C.D q).V ∅))
    (q : ℤ) (e : ℕ) (he : a.support.card ≤ e) (x : (C.D q).koszulGrade a e) : x=0 := by
  by_cases hh : a.support.card < e
  · apply Subtype.ext
    exact (C.D q).koszulGrade_zero_of_card_lt hh x.property
  · have hN : e+0=a.support.card := by omega
    let f := (C.D q).koszulGradeEquivCubeGrade hN
    apply f.injective
    rw [map_zero]
    apply Subtype.ext
    funext s
    by_cases hs : s ⊆ a.support ∧ s.card=0
    · have hs0 : s=∅ := Finset.card_eq_zero.mp hs.2
      subst s
      have hzero : Subsingleton ((C.D q).V (∅ ∪ RestrictionDiagram.repeatedSupport a)) := by
        simpa [ha] using h0 q
      exact hzero.elim _ _
    · exact (f x).property s hs

/-- Complement the exterior grade in each total component; the total
degree shifts from h to h+|supp(a)|−1. -/
def strandToShiftedCube (a : ι →₀ ℕ) (n : ℤ) (x : C.StrandDiag a n) :
    ShiftedIntCubeTotal C a.support (RestrictionDiagram.repeatedSupport a)
      (n+(a.support.card:ℤ)-1) :=
  fun p q h => if hp : p+1 ≤ a.support.card then
    (C.D q).koszulGradeEquivCubeGrade
      (a := a) (p := a.support.card-(p+1)) (k := p+1) (by omega)
      (x.val (a.support.card-(p+1)) q) else 0

/-- Restore the exterior array and impose the original total diagonal. -/
def shiftedCubeToStrand (a : ι →₀ ℕ) (n : ℤ)
    (x : ShiftedIntCubeTotal C a.support (RestrictionDiagram.repeatedSupport a)
      (n+(a.support.card:ℤ)-1)) : C.StrandDiag a n :=
  ⟨fun e q => if he : e < a.support.card ∧ q-(e:ℤ)=n then
    ((C.D q).koszulGradeEquivCubeGrade
      (a := a) (p := e) (k := a.support.card-e-1+1) (by omega)).symm
      (x (a.support.card-e-1) q (by omega)) else 0, by
      intro e q h
      exact dite_eq_right (fun he => h he.2)⟩

/-- Valid complementary index evaluation. -/
theorem strandToShiftedCube_valid (a : ι →₀ ℕ) (n : ℤ) (x : C.StrandDiag a n)
    (p e : ℕ) (q : ℤ) (he : e+(p+1)=a.support.card)
    (h : (p:ℤ)+q=n+(a.support.card:ℤ)-1) :
    strandToShiftedCube C a n x p q h =
      (C.D q).koszulGradeEquivCubeGrade (a := a) he (x.val e q) := by
  have he' : e=a.support.card-(p+1) := by omega
  subst e
  exact dite_eq_left (by omega)

/-- Valid exterior index evaluation of the reverse map. -/
theorem shiftedCubeToStrand_valid (a : ι →₀ ℕ) (n : ℤ)
    (x : ShiftedIntCubeTotal C a.support (RestrictionDiagram.repeatedSupport a)
      (n+(a.support.card:ℤ)-1)) (p e : ℕ) (q : ℤ)
    (he : e+(p+1)=a.support.card) (h : q-(e:ℤ)=n) :
    (shiftedCubeToStrand C a n x).val e q =
      ((C.D q).koszulGradeEquivCubeGrade (a := a) he).symm (x p q (by omega)) := by
  have hp : p=a.support.card-e-1 := by omega
  subst p
  exact dite_eq_left ⟨by omega,h⟩

@[simp] theorem strandToShiftedCube_shiftedCubeToStrand (a : ι →₀ ℕ) (n : ℤ)
    (x : ShiftedIntCubeTotal C a.support (RestrictionDiagram.repeatedSupport a)
      (n+(a.support.card:ℤ)-1)) :
    strandToShiftedCube C a n (shiftedCubeToStrand C a n x) = x := by
  funext p q h
  by_cases hp : p+1≤a.support.card
  · let e := a.support.card-(p+1)
    have he : e+(p+1)=a.support.card := by dsimp [e]; omega
    rw [strandToShiftedCube_valid C a n _ p e q he h,
      shiftedCubeToStrand_valid C a n x p e q he (by omega),
      LinearEquiv.apply_symm_apply]
  · rw [cubeGrade_zero_of_card_lt _ _ _ _ (by omega) (x p q h)]
    exact dite_eq_right hp

@[simp] theorem shiftedCubeToStrand_strandToShiftedCube (a : ι →₀ ℕ)
    (ha : RestrictionDiagram.repeatedSupport a = ∅)
    (h0 : ∀ q : ℤ, Subsingleton ((C.D q).V ∅)) (n : ℤ) (x : C.StrandDiag a n) :
    shiftedCubeToStrand C a n (strandToShiftedCube C a n x) = x := by
  apply Subtype.ext
  funext e q
  by_cases he : e < a.support.card
  · by_cases hq : q-(e:ℤ)=n
    · let p := a.support.card-e-1
      have hp : e+(p+1)=a.support.card := by dsimp [p]; omega
      rw [shiftedCubeToStrand_valid C a n _ p e q hp hq,
        strandToShiftedCube_valid C a n x p e q hp (by omega),
        LinearEquiv.symm_apply_apply]
    · rw [x.property e q hq]
      exact dite_eq_right (fun hh => hq hh.2)
  · rw [squarefreeExterior_zero C a ha h0 q e (by omega) (x.val e q)]
    exact dite_eq_right (fun hh => he hh.1)


/-- Complementing the exterior grading commutes with both maps
of the strand total. Its first Čech column has no incoming horizontal
term because the cardinality-zero coefficient vanishes. -/
theorem strandToShiftedCube_D (a : ι →₀ ℕ) (ha : RestrictionDiagram.repeatedSupport a = ∅)
    (h0 : ∀ q : ℤ, Subsingleton ((C.D q).V ∅)) (n : ℤ) (x : C.StrandDiag a n)
    (p : ℕ) (q : ℤ) (h : (p:ℤ)+q=(n+1)+(a.support.card:ℤ)-1) :
    strandToShiftedCube C a (n+1) ⟨C.strandD a x.val,C.strandD_diag a n x.property⟩ p q h =
      shiftedIntCubeD C a.support (RestrictionDiagram.repeatedSupport a)
        (n+(a.support.card:ℤ)-1) (strandToShiftedCube C a n x) p q (by omega) := by
  by_cases hp : p+1 ≤ a.support.card
  · let e := a.support.card-(p+1)
    have he : e+(p+1)=a.support.card := by dsimp [e]; omega
    rw [strandToShiftedCube_valid C a _ _ p e q he h]
    cases p with
    | zero =>
      have hz := squarefreeExterior_zero C a ha h0 q (e+1) (by omega) (x.val (e+1) q)
      apply Subtype.ext
      change (C.D q).koszulToCube a
        ((C.d q).mapKoszulArray a (x.val e (q-1)).val +
          (C.D q).koszulBoundary a (x.val (e+1) q).val) =
        (C.d q).mapCube (RestrictionDiagram.repeatedSupport a)
          (strandToShiftedCube C a n x 0 (q-1) (by omega)).val
      rw [hz]
      change (C.D q).koszulToCube a
        ((C.d q).mapKoszulArray a (x.val e (q-1)).val + (C.D q).koszulBoundary a 0) = _
      rw [map_zero,add_zero,(C.d q).koszulToCube_natural,
        strandToShiftedCube_valid C a n x 0 e (q-1) he (by omega)]
      rfl
    | succ p =>
      apply Subtype.ext
      change (C.D q).koszulToCube a
        ((C.d q).mapKoszulArray a (x.val e (q-1)).val +
          (C.D q).koszulBoundary a (x.val (e+1) q).val) =
        (C.D q).strandD a.support (RestrictionDiagram.repeatedSupport a)
          (strandToShiftedCube C a n x p q (by omega)).val +
        (C.d q).mapCube (RestrictionDiagram.repeatedSupport a)
          (strandToShiftedCube C a n x (p+1) (q-1) (by omega)).val
      rw [map_add,(C.d q).koszulToCube_natural,(C.D q).koszulToCube_boundary,
        strandToShiftedCube_valid C a n x p (e+1) q (by omega) (by omega),
        strandToShiftedCube_valid C a n x (p+1) e (q-1) he (by omega)]
      exact add_comm _ _
  · rw [cubeGrade_zero_of_card_lt _ _ _ _ (by omega) (shiftedIntCubeD C a.support
      (RestrictionDiagram.repeatedSupport a) _ (strandToShiftedCube C a n x) p q (by omega))]
    exact dite_eq_right hp


section Euclidean

variable {J : Type u} [LinearOrder J] {K : Type u} [Field K] [CharP K 2]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exactness of shifted cube coordinates for an Euclidean open
family when the repeated support is empty. Total degrees are stated
with their arithmetic equalities rather than chosen casts. -/
theorem shiftedIntCube_exact_euclidean (A : J → Opens (TopCat.of E))
    (T R : Finset J) (hR : R=∅) {d : ℕ} (hd : Module.finrank ℝ E = d)
    (n : ℤ) (hn : (d:ℤ) ≤ n) (hn0 : 0 < n)
    (x : ShiftedIntCubeTotal (singularOpenCochains (F := K) (TopCat.of E) A).toInteger T R n)
    (hx : ∀ p q h, shiftedIntCubeD _ T R n x p q h = 0) :
    ∃ y : ShiftedIntCubeTotal (singularOpenCochains (F := K) (TopCat.of E) A).toInteger T R (n-1),
      ∀ (p : ℕ) (q : ℤ) (h : (p:ℤ)+q=n),
        shiftedIntCubeD _ T R (n-1) y p q (by omega) = x p q h := by
  subst R
  have hk : ∃ k : ℕ, ((k+1:ℕ):ℤ)=n := by
    refine ⟨n.toNat-1, ?_⟩
    omega
  obtain ⟨k,rfl⟩ := hk
  have hx' : intCechCubeD _ T ((k+1:ℕ):ℤ) x = fun _ _ _ => 0 := by
    funext p q h
    exact hx p q h
  obtain ⟨y,hy⟩ := intCechCube_exact_euclidean A T hd k (by omega) x hx'
  refine ⟨fun p q h => y p q (by omega), ?_⟩
  intro p q h
  have hh := congrFun (congrFun (congrFun hy p) q) (by omega)
  cases p <;> exact hh

omit [CharP K 2] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The zero-extended singular coefficient diagram has no
coefficient of the empty support, in every integer degree. -/
theorem singularOpenCochains_empty (A : J → Opens (TopCat.of E)) (q : ℤ) :
    Subsingleton (((singularOpenCochains (F := K) (TopCat.of E) A).toInteger.D q).V ∅) := by
  refine ⟨fun x y => Subtype.ext ?_⟩
  funext k
  exact ((openIntersectionDiagram (TopCat.of E) K A).dualRestrictionDiagram_empty k).elim _ _

/-- The squarefree exterior-strand total differential is exact
above the Čech weight bound, including the explicit filling cochain. -/
theorem squarefreeStrand_exact_euclidean (A : J → Opens (TopCat.of E))
    {d : ℕ} (hd : Module.finrank ℝ E = d) (hd0 : 0<d)
    (a : J →₀ ℕ) (ha : RestrictionDiagram.repeatedSupport a=∅) (n : ℤ)
    (hn : (d:ℤ)<n+(a.support.card:ℤ))
    (x : (singularOpenCochains (F := K) (TopCat.of E) A).toInteger.StrandDiag a n)
    (hx : (singularOpenCochains (F := K) (TopCat.of E) A).toInteger.strandD a x.val=0) :
    ∃ y : (singularOpenCochains (F := K) (TopCat.of E) A).toInteger.StrandDiag a (n-1),
      (singularOpenCochains (F := K) (TopCat.of E) A).toInteger.strandD a y.val=x.val := by
  let D := (singularOpenCochains (F := K) (TopCat.of E) A).toInteger
  have h0 := singularOpenCochains_empty (K := K) A
  let m := n+(a.support.card:ℤ)-1
  let z : ShiftedIntCubeTotal D a.support (RestrictionDiagram.repeatedSupport a) m :=
    strandToShiftedCube D a n x
  have hz : ∀ p q h, shiftedIntCubeD D a.support (RestrictionDiagram.repeatedSupport a) m z p q h = 0 := by
    intro p q h
    have hh := strandToShiftedCube_D D a ha h0 n x p q (by dsimp [m] at h; omega)
    have hzero : (⟨D.strandD a x.val,D.strandD_diag a n x.property⟩ : D.StrandDiag a (n+1))=0 :=
      Subtype.ext hx
    rw [hzero] at hh
    have hz0 : strandToShiftedCube D a (n+1) 0 p q (by dsimp [m] at h; omega) = 0 := by
      unfold strandToShiftedCube
      split_ifs <;> simp
    exact hh.symm.trans hz0
  obtain ⟨y,hy⟩ := shiftedIntCube_exact_euclidean A a.support
    (RestrictionDiagram.repeatedSupport a) ha hd m (by dsimp [m]; omega) (by dsimp [m]; omega) z hz
  let y' : ShiftedIntCubeTotal D a.support (RestrictionDiagram.repeatedSupport a)
      ((n-1)+(a.support.card:ℤ)-1) := fun p q h => y p q (by dsimp [m]; omega)
  let y0 := shiftedCubeToStrand D a (n-1) y'
  refine ⟨y0, ?_⟩
  let z0 : D.StrandDiag a n := ⟨D.strandD a y0.val, by
    have h := D.strandD_diag a (n-1) y0.property
    intro e q hneq
    exact h e q (by omega)⟩
  have hh : strandToShiftedCube D a n z0 = strandToShiftedCube D a n x := by
    funext p q h
    have hh' := strandToShiftedCube_D D a ha h0 (n-1) y0 p q (by omega)
    have hy' : strandToShiftedCube D a (n-1) y0 = y' :=
      strandToShiftedCube_shiftedCubeToStrand D a (n-1) y'
    rw [hy'] at hh'
    have hy'' := hy p q (by dsimp [m]; omega)
    cases p
    · exact hh'.trans hy''
    · exact hh'.trans hy''
  have hh' := congrArg (shiftedCubeToStrand D a n) hh
  rw [shiftedCubeToStrand_strandToShiftedCube D a ha h0,
    shiftedCubeToStrand_strandToShiftedCube D a ha h0] at hh'
  exact congrArg Subtype.val hh'

/-- The squarefree multidegree total has zero cohomology above the
Euclidean weight bound. -/
theorem strandTotal_squarefree_acyclic (A : J → Opens (TopCat.of E))
    {d : ℕ} (hd : Module.finrank ℝ E = d) (hd0 : 0<d)
    (a : J →₀ ℕ) (ha : RestrictionDiagram.repeatedSupport a=∅) (n : ℤ)
    (hn : (d:ℤ)<n+(a.support.card:ℤ)) :
    Subsingleton (((singularOpenCochains (F := K) (TopCat.of E) A).toInteger.strandTotal a).homology n) := by
  let D := (singularOpenCochains (F := K) (TopCat.of E) A).toInteger
  let L := D.strandTotal a
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨z,rfl⟩ := L.moduleCat_homologyπ_surjective n x
  apply (L.moduleCat_homologyπ_eq_zero_iff (show (ComplexShape.up ℤ).prev n=n-1 by simp) _).mpr
  let x0 : L.X n := L.iCycles n z
  have hx := L.moduleCat_d_iCycles_apply n (n+1) z
  have hx' : D.strandD a x0.val=0 := (D.strandTotal_d_apply a rfl x0).symm.trans
    (congrArg (fun x : L.X (n+1) => x.val) hx)
  obtain ⟨y,hy⟩ := squarefreeStrand_exact_euclidean A hd hd0 a ha n hn x0 hx'
  let y' : L.X (n-1) := y
  refine ⟨y',?_⟩
  apply L.moduleCat_iCycles_injective n
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply]
  apply Subtype.ext
  change ((D.strandTotal a).d (n-1) n y).val = x0.val
  rw [D.strandTotal_d_apply a (by omega)]
  exact hy


/-- **Full coordinate Koszul weight bound for open Euclidean
families.** The total cohomology in internal degree N and cochain degree
n vanishes if N+n>d. Repeated multidegrees contract; squarefree
multidegrees are ordered Čech cochains of the corresponding
open union. No finite-dimensionality assumption on the singular
cochain spaces is needed. -/
theorem coordinateTotal_open_weight_acyclic [Fintype J] (A : J → Opens (TopCat.of E))
    {d : ℕ} (hd : Module.finrank ℝ E = d) (hd0 : 0<d) (N : ℕ) (n : ℤ)
    (hn : (d:ℤ)<n+(N:ℤ)) :
    Subsingleton (((singularOpenCochains (F := K) (TopCat.of E) A).toInteger.linearKoszulBicomplex
      RestrictionDiagram.coordinateForms N).total.homology n) := by
  let D := (singularOpenCochains (F := K) (TopCat.of E) A).toInteger
  let : ∀ a : RestrictionDiagram.DegreeExponent (ι := J) N, Subsingleton ((D.strandTotal a.val).homology n) := fun a => by
    by_cases ha : RestrictionDiagram.repeatedSupport a.val = ∅
    · have hcard := RestrictionDiagram.degree_eq_card_support_of_squarefree ha
      exact strandTotal_squarefree_acyclic A hd hd0 a.val ha n (by have := a.property; omega)
    · exact D.strandTotal_repeated_acyclic a.val (Finset.nonempty_iff_ne_empty.mpr ha) n
  exact (D.coordinateTotalHomologyEquiv N n).injective.subsingleton

end Euclidean

end TopComb.AlgebraicHelly
