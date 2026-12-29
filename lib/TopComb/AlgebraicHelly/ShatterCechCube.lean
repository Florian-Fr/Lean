module

public import TopComb.AlgebraicHelly.ShatterCechStrand
public import TopComb.Leray.ShatterCoordinateKoszul

/-! # Natural Čech totals in squarefree complementary-cube coordinates

The groups and maps here are the cube groups of the coordinate
Koszul construction of the restriction-cochain diagram.
-/

@[expose] public section
noncomputable section

open CategoryTheory TopologicalSpace TopComb.Leray.ShatterKoszul

namespace TopComb.AlgebraicHelly

universe u v w

section Generic

variable {ι : Type u} [DecidableEq ι] {K : Type v} [Field K]

/-- The complementary cube grades of the natural restriction
cochains on a selected label support. -/
abbrev NatCechCubeTotal (C : ShatterNatRestrictionCochains.{u,v,w} ι K)
    (T : Finset ι) (n : ℕ) :=
  ∀ p q : ℕ, p+q=n → (C.Dnat q).cechGrade T p

/-- Total degree increases by the sum of the two cube maps,
with the absent terms on the first row and first column equal to zero. -/
def natCechCubeD (C : ShatterNatRestrictionCochains.{u,v,w} ι K)
    (T : Finset ι) (n : ℕ) (x : NatCechCubeTotal C T n) :
    NatCechCubeTotal C T (n+1) :=
  fun p q h => match p,q with
  | 0,0 => False.elim (by omega)
  | 0,q+1 => ⟨(C.dNat q).mapCube ∅ (x 0 q (by omega)).val,
      (C.dNat q).mapCube_mem_grade (x 0 q (by omega)).property⟩
  | p+1,0 => ⟨(C.Dnat 0).cechDifferential T (x p 0 (by omega)).val,
      (C.Dnat 0).strandD_mem_cubeGrade (x p 0 (by omega)).property⟩
  | p+1,q+1 => ⟨(C.Dnat (q+1)).cechDifferential T (x p (q+1) (by omega)).val +
      (C.dNat q).mapCube ∅ (x (p+1) q (by omega)).val,
      ((C.Dnat (q+1)).cechGrade T (p+1)).add_mem
        ((C.Dnat (q+1)).strandD_mem_cubeGrade (x p (q+1) (by omega)).property)
        ((C.dNat q).mapCube_mem_grade (x (p+1) q (by omega)).property)⟩

/-- Evaluation in the original coefficient commutes with a natural
map of restriction diagrams. -/
theorem cechValue_mapCube {V W : RestrictionDiagram.{u,v,w} ι K}
    (f : RestrictionDiagram.Hom V W) (x : V.Cube ∅) (s : Finset ι) :
    W.cechValue (f.mapCube ∅ x) s = f.app s (V.cechValue x s) := by
  unfold RestrictionDiagram.cechValue
  rw [RestrictionDiagram.Hom.mapCube_apply, f.naturality]


/-- Valid original coefficient entries of a complementary-cube grade. -/
abbrev CechCubeValues (V : RestrictionDiagram.{u,v,w} ι K) (T : Finset ι) (p : ℕ) :=
  ∀ s : {s : Finset ι // s.card=p+1 ∧ s ⊆ T}, V.V s.val

/-- The values of a Čech cochain on the subsets of `T` with `p + 1` elements. -/
def cechCubeGradeToValues (V : RestrictionDiagram.{u,v,w} ι K) (T : Finset ι) (p : ℕ)
    (x : V.cechGrade T p) : CechCubeValues V T p :=
  fun s => V.cechValue x.val s.val

/-- The Čech cochain with prescribed values on the subsets of `T` with `p + 1` elements. -/
def cechCubeGradeFromValues (V : RestrictionDiagram.{u,v,w} ι K) (T : Finset ι) (p : ℕ)
    (x : CechCubeValues V T p) : V.cechGrade T p :=
  ⟨V.cechValuesEquiv.symm (fun s => if hs : s ⊆ T ∧ s.card=p+1 then x ⟨s,hs.2,hs.1⟩ else 0), by
    intro s hs
    change V.res (show s ⊆ s ∪ ∅ by simp)
      (if h : s ⊆ T ∧ s.card=p+1 then x ⟨s,h.2,h.1⟩ else 0) = 0
    rw [dite_eq_right hs,map_zero]⟩

@[simp] theorem cechCubeGradeToValues_fromValues (V : RestrictionDiagram.{u,v,w} ι K)
    (T : Finset ι) (p : ℕ) (x : CechCubeValues V T p) :
    cechCubeGradeToValues V T p (cechCubeGradeFromValues V T p x) = x := by
  funext s
  change V.cechValuesEquiv (V.cechValuesEquiv.symm (fun t =>
    if ht : t ⊆ T ∧ t.card=p+1 then x ⟨t,ht.2,ht.1⟩ else 0)) s.val = _
  rw [LinearEquiv.apply_symm_apply,dite_eq_left ⟨s.property.2,s.property.1⟩]

@[simp] theorem cechCubeGradeFromValues_toValues (V : RestrictionDiagram.{u,v,w} ι K)
    (T : Finset ι) (p : ℕ) (x : V.cechGrade T p) :
    cechCubeGradeFromValues V T p (cechCubeGradeToValues V T p x) = x := by
  apply Subtype.ext
  apply V.cechValuesEquiv.injective
  change V.cechValuesEquiv (V.cechValuesEquiv.symm (fun s =>
    if hs : s ⊆ T ∧ s.card=p+1 then cechCubeGradeToValues V T p x ⟨s,hs.2,hs.1⟩ else 0)) = _
  rw [LinearEquiv.apply_symm_apply]
  funext s
  by_cases hs : s ⊆ T ∧ s.card=p+1
  · rw [dite_eq_left hs]
    rfl
  · rw [dite_eq_right hs]
    change 0 = V.res _ (x.val s)
    rw [x.property s hs,map_zero]


theorem cechValue_add (V : RestrictionDiagram.{u,v,w} ι K) (x y : V.Cube ∅)
    (s : Finset ι) : V.cechValue (x+y) s = V.cechValue x s + V.cechValue y s :=
  map_add _ _ _

/-- The generic cube total differential on a mixed bidegree in individual
coefficient coordinates. -/
theorem natCechCubeD_values_succ_succ (C : ShatterNatRestrictionCochains.{u,v,w} ι K)
    (T : Finset ι) (p q : ℕ) (x : NatCechCubeTotal C T (p+q+1))
    (s : {s : Finset ι // s.card=p+2 ∧ s ⊆ T}) :
    cechCubeGradeToValues (C.Dnat (q+1)) T (p+1)
      (natCechCubeD C T (p+q+1) x (p+1) (q+1) (by omega)) s =
      (∑ i : s.val, (C.Dnat (q+1)).res (s.val.erase_subset i.val)
        (cechCubeGradeToValues (C.Dnat (q+1)) T p (x p (q+1) (by omega))
        ⟨s.val.erase i, by rw [Finset.card_erase_of_mem i.property, s.property.1]; omega,
        (s.val.erase_subset i.val).trans s.property.2⟩)) +
      (C.dNat q).app s.val
        (cechCubeGradeToValues (C.Dnat q) T (p+1) (x (p+1) q (by omega)) s) := by
  change (C.Dnat (q+1)).cechValue
    ((C.Dnat (q+1)).cechDifferential T (x p (q+1) (by omega)).val +
      (C.dNat q).mapCube ∅ (x (p+1) q (by omega)).val) s.val = _
  rw [cechValue_add, RestrictionDiagram.cechValue_differential _ _ _ s.property.2,
    cechValue_mapCube]
  congr 1
  rw [← Finset.sum_attach]
  rfl

theorem natCechCubeD_values_zero_succ (C : ShatterNatRestrictionCochains.{u,v,w} ι K)
    (T : Finset ι) (q : ℕ) (x : NatCechCubeTotal C T q)
    (s : {s : Finset ι // s.card=1 ∧ s ⊆ T}) :
    cechCubeGradeToValues (C.Dnat (q+1)) T 0
      (natCechCubeD C T q x 0 (q+1) (by omega)) s =
      (C.dNat q).app s.val (cechCubeGradeToValues (C.Dnat q) T 0 (x 0 q (by omega)) s) :=
  cechValue_mapCube _ _ _

theorem natCechCubeD_values_succ_zero (C : ShatterNatRestrictionCochains.{u,v,w} ι K)
    (T : Finset ι) (p : ℕ) (x : NatCechCubeTotal C T p)
    (s : {s : Finset ι // s.card=p+2 ∧ s ⊆ T}) :
    cechCubeGradeToValues (C.Dnat 0) T (p+1)
      (natCechCubeD C T p x (p+1) 0 (by omega)) s =
      ∑ i : s.val, (C.Dnat 0).res (s.val.erase_subset i.val)
        (cechCubeGradeToValues (C.Dnat 0) T p (x p 0 (by omega))
        ⟨s.val.erase i, by rw [Finset.card_erase_of_mem i.property, s.property.1]; omega,
        (s.val.erase_subset i.val).trans s.property.2⟩) := by
  change (C.Dnat 0).cechValue ((C.Dnat 0).cechDifferential T (x p 0 (by omega)).val) s.val = _
  rw [RestrictionDiagram.cechValue_differential _ _ _ s.property.2, ← Finset.sum_attach]
  rfl

end Generic

variable {ι : Type u} [LinearOrder ι] {F : Type u} [Field F] (X : TopCat.{u})
    (A : ι → Opens X) (T : Finset ι)

/-- The restriction diagram of singular cochains of the intersections of an open family. -/
abbrev singularOpenCochains :=
  singularRestrictionCochains X F (fun i => (A i : Set X))


/-- Evaluate the cube cochains on the admissible subsets of T. -/
def cechCubeToSupported {n : ℕ}
    (x : NatCechCubeTotal (singularOpenCochains (F := F) X A) T n) :
    SupportedCechStrand X F A T n :=
  fun p q h => cechCubeGradeToValues ((singularOpenCochains (F := F) X A).Dnat q) T p (x p q h)

/-- Extend ordinary supported Čech components by zero on invalid subsets. -/
def supportedToCechCube {n : ℕ} (x : SupportedCechStrand X F A T n) :
    NatCechCubeTotal (singularOpenCochains (F := F) X A) T n :=
  fun p q h => cechCubeGradeFromValues ((singularOpenCochains (F := F) X A).Dnat q) T p (x p q h)

@[simp] theorem cechCubeToSupported_supportedToCechCube {n : ℕ}
    (x : SupportedCechStrand X F A T n) :
    cechCubeToSupported X A T (supportedToCechCube X A T x) = x := by
  funext p q h
  exact cechCubeGradeToValues_fromValues _ _ _ _

@[simp] theorem supportedToCechCube_cechCubeToSupported {n : ℕ}
    (x : NatCechCubeTotal (singularOpenCochains (F := F) X A) T n) :
    supportedToCechCube X A T (cechCubeToSupported X A T x) = x := by
  funext p q h
  exact cechCubeGradeFromValues_toValues _ _ _ _


set_option maxHeartbeats 600000 in
/-- The cube total differential is precisely the supported singular Čech
total differential, not merely an Euler-characteristic identification. -/
theorem cechCubeToSupported_D [CharP F 2] (W : Opens X)
    (hAW : ∀ i, maskedCechOpen X A T i ≤ W) {n : ℕ}
    (x : NatCechCubeTotal (singularOpenCochains (F := F) X A) T n) :
    cechCubeToSupported X A T (natCechCubeD _ T n x) =
      supportedCechStrandD X F A T W hAW n (cechCubeToSupported X A T x) := by
  funext p q h s
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      have hn : n=q := by omega
      subst n
      change cechCubeGradeToValues ((singularOpenCochains (F := F) X A).Dnat (q+1)) T 0
        (natCechCubeD (singularOpenCochains (F := F) X A) T q x 0 (q+1) (by omega)) s = _
      rw [natCechCubeD_values_zero_succ, supportedCechStrandD_zero_succ]
      rfl
  | succ p =>
    cases q with
    | zero =>
      have hn : n=p := by omega
      subst n
      change cechCubeGradeToValues ((singularOpenCochains (F := F) X A).Dnat 0) T (p+1)
        (natCechCubeD (singularOpenCochains (F := F) X A) T p x (p+1) 0 (by omega)) s = _
      rw [natCechCubeD_values_succ_zero, supportedCechStrandD_succ_zero]
      rfl
    | succ q =>
      have hn : n=p+q+1 := by omega
      subst n
      change cechCubeGradeToValues ((singularOpenCochains (F := F) X A).Dnat (q+1)) T (p+1)
        (natCechCubeD (singularOpenCochains (F := F) X A) T (p+q+1) x (p+1) (q+1) (by omega)) s = _
      rw [natCechCubeD_values_succ_succ, supportedCechStrandD_succ_succ]
      rfl

/-- Squarefree complementary-cube totals of singular open
restriction cochains are exact in positive total Čech degree ≥ d. -/
theorem natCechCube_exact_euclidean [CharP F 2] {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A' : ι → Opens (TopCat.of E)) {d : ℕ} (hd : Module.finrank ℝ E = d)
    (q : ℕ) (hq : d ≤ q+1)
    (x : NatCechCubeTotal (singularOpenCochains (F := F) (TopCat.of E) A') T (q+1))
    (hx : natCechCubeD _ T (q+1) x = fun _ _ _ => 0) :
    ∃ y : NatCechCubeTotal (singularOpenCochains (F := F) (TopCat.of E) A') T q,
      natCechCubeD _ T q y = x := by
  let W := cechUnion (maskedCechOpen (TopCat.of E) A' T)
  have hx' := congrArg (cechCubeToSupported (TopCat.of E) A' T) hx
  rw [cechCubeToSupported_D _ _ _ W (le_cechUnion _)] at hx'
  have h0 : cechCubeToSupported (F := F) (TopCat.of E) A' T
      (fun _ _ _ => 0 : NatCechCubeTotal
      (singularOpenCochains (F := F) (TopCat.of E) A') T (q+2)) = fun _ _ _ _ => 0 := by
    funext p r h s
    change ((singularOpenCochains (F := F) (TopCat.of E) A').Dnat r).res _ 0 = 0
    exact map_zero _
  rw [h0] at hx'
  obtain ⟨y,hy⟩ := supportedCechStrand_exact_euclidean F T A' hd q hq _ hx'
  refine ⟨supportedToCechCube (TopCat.of E) A' T y, ?_⟩
  apply_fun cechCubeToSupported (TopCat.of E) A' T using
    (fun a b h => by
      have hh := congrArg (supportedToCechCube (TopCat.of E) A' T) h
      simpa only [supportedToCechCube_cechCubeToSupported] using hh)
  rw [cechCubeToSupported_D _ _ _ W (le_cechUnion _),
    cechCubeToSupported_supportedToCechCube,hy]

end TopComb.AlgebraicHelly
