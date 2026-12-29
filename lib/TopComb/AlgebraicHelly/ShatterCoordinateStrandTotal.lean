module

public import TopComb.AlgebraicHelly.ShatterIteratedKoszul
public import TopComb.Leray.ShatterCoordinateKoszul

/-! # Multidegree strand totals -/

@[expose] public section
noncomputable section
open CategoryTheory Module HomologicalComplex
open TopComb.Leray.ShatterKoszul
open Finset

universe u v

namespace TopComb.AlgebraicHelly.ShatterRestrictionCochains

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {F : Type v} [Field F] [CharP F 2]
    (C : ShatterRestrictionCochains.{u,v,u} ι F)

/-- The strand of a fixed polynomial multidegree, grading the
exterior index by its nonnegative size. -/
abbrev StrandArray (a : ι →₀ ℕ) := ∀ (e : ℕ) (q : ℤ), (C.D q).koszulGrade a e

/-- Total cochain degree q−e in a single multidegree strand. -/
def StrandDiag (a : ι →₀ ℕ) (n : ℤ) : Submodule F (C.StrandArray a) where
  carrier := {x | ∀ (e : ℕ) (q : ℤ), q-(e:ℤ)≠n → x e q=0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by intro x y hx hy e q h; change x e q+y e q=0; rw [hx e q h,hy e q h,zero_add]
  smul_mem' := by intro c x hx e q h; change c • x e q=0; rw [hx e q h,smul_zero]

/-- Vertical cochain differential in the multidegree. -/
def strandV (a : ι →₀ ℕ) : C.StrandArray a →ₗ[F] C.StrandArray a where
  toFun x e q := (C.d q).mapKoszulGrade a e (x e (q-1))
  map_add' x y := by funext e q; exact map_add _ _ _
  map_smul' c x := by funext e q; exact map_smul ((C.d q).mapKoszulGrade a e) c _

/-- Horizontal restriction differential in the multidegree. -/
def strandH (a : ι →₀ ℕ) : C.StrandArray a →ₗ[F] C.StrandArray a where
  toFun x e q := ⟨(C.D q).koszulBoundary a (x (e+1) q).1,
    (C.D q).koszulBoundary_mem_koszulGrade (x (e+1) q).2⟩
  map_add' x y := by funext e q; apply Subtype.ext; exact map_add _ _ _
  map_smul' c x := by funext e q; apply Subtype.ext; exact map_smul ((C.D q).koszulBoundary a) c _

omit [Fintype ι] [DecidableEq ι] [CharP F 2] in
@[simp] theorem strandV_apply (a : ι →₀ ℕ) (x : C.StrandArray a) (e : ℕ) (q : ℤ) :
    (C.strandV a x e q).1=(C.d q).mapKoszulArray a (x e (q-1)).1 := rfl

omit [Fintype ι] [CharP F 2] in
@[simp] theorem strandH_apply (a : ι →₀ ℕ) (x : C.StrandArray a) (e : ℕ) (q : ℤ) :
    (C.strandH a x e q).1=(C.D q).koszulBoundary a (x (e+1) q).1 := rfl

/-- Total differential on the multidegree arrays. -/
def strandD (a : ι →₀ ℕ) : C.StrandArray a →ₗ[F] C.StrandArray a := C.strandV a+C.strandH a

omit [Fintype ι] [DecidableEq ι] [CharP F 2] in
theorem strandV_sq (a : ι →₀ ℕ) (x : C.StrandArray a) : C.strandV a (C.strandV a x)=0 := by
  funext e q
  apply Subtype.ext
  funext I
  have h := congrArg (fun g : RestrictionDiagram.Hom (C.D (q-1-1)) (C.D q) =>
    g.app (RestrictionDiagram.exteriorDegree a I).support) (C.dsq q)
  exact LinearMap.congr_fun h ((x e (q-1-1)).1 I)

omit [Fintype ι] in
theorem strandH_sq (a : ι →₀ ℕ) (x : C.StrandArray a) : C.strandH a (C.strandH a x)=0 := by
  funext e q
  apply Subtype.ext
  exact (C.D q).koszulBoundary_koszulBoundary (x (e+1+1) q).2

omit [Fintype ι] [CharP F 2] in
theorem strandVH_commute (a : ι →₀ ℕ) (x : C.StrandArray a) :
    C.strandV a (C.strandH a x)=C.strandH a (C.strandV a x) := by
  funext e q
  apply Subtype.ext
  exact (C.d q).mapKoszulArray_boundary a (x (e+1) (q-1)).1

omit [Fintype ι] in
theorem strandD_sq (a : ι →₀ ℕ) (x : C.StrandArray a) : C.strandD a (C.strandD a x)=0 := by
  change C.strandV a (C.strandV a x+C.strandH a x)+C.strandH a (C.strandV a x+C.strandH a x)=0
  rw [map_add,map_add,C.strandV_sq,C.strandH_sq,C.strandVH_commute,zero_add,add_zero,← two_smul F,
    show (2:F)=0 by exact CharP.cast_eq_zero F 2,zero_smul]

omit [Fintype ι] [CharP F 2] in
theorem strandD_diag (a : ι →₀ ℕ) (n : ℤ) {x : C.StrandArray a} (hx : x∈C.StrandDiag a n) :
    C.strandD a x∈C.StrandDiag a (n+1) := by
  intro e q h
  change C.strandV a x e q+C.strandH a x e q=0
  apply Subtype.ext
  change (C.d q).mapKoszulArray a (x e (q-1)).1+(C.D q).koszulBoundary a (x (e+1) q).1=0
  rw [hx e (q-1) (by omega),hx (e+1) q (by omega)]
  simp

/-- The cochain complex of a fixed multidegree strand. -/
def strandTotal (a : ι →₀ ℕ) : CochainComplex (ModuleCat.{u} F) ℤ where
  X n := ModuleCat.of F (C.StrandDiag a n)
  d n m := if h : n+1=m then ModuleCat.ofHom ((C.strandD a).restrict
    (fun _ hx => h ▸ C.strandD_diag a n hx)) else 0
  shape n m h := dite_eq_right h
  d_comp_d' n m l hnm hml := by
    change n+1=m at hnm
    change m+1=l at hml
    rw [dite_eq_left hnm,dite_eq_left hml]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact C.strandD_sq a x.1

omit [Fintype ι] in
/-- Differential formula for the strand total. -/
theorem strandTotal_d_apply (a : ι →₀ ℕ) {n m : ℤ} (hn : n+1=m) (x : C.StrandDiag a n) :
    ((C.strandTotal a).d n m x).1=C.strandD a x.1 := by
  simp only [strandTotal,dite_eq_left hn]
  rfl

/-- The explicit repeated-coordinate contraction on an exterior grade,
obtained by complementary-slot reindexing. -/
def koszulGradeContract (a : ι →₀ ℕ) {r : ι} (hr : r∈RestrictionDiagram.repeatedSupport a)
    (e : ℕ) (q : ℤ) : (C.D q).koszulGrade a e →ₗ[F] (C.D q).koszulGrade a (e+1) :=
  (((C.D q).cubeToKoszul a).comp (((C.D q).strandH a.support (RestrictionDiagram.repeatedSupport a) hr).comp
    (((C.D q).koszulToCube a).comp ((C.D q).koszulGrade a e).subtype))).codRestrict _ (by
      intro x
      let V := C.D q
      change V.cubeToKoszul a (V.strandH a.support (RestrictionDiagram.repeatedSupport a) hr
        (V.koszulToCube a x.1)) ∈ V.koszulGrade a (e+1)
      by_cases h : a.support.card ≤ e
      · by_cases he : a.support.card=e
        · have hx := V.koszulToCube_mem_cubeGrade (p:=e) (k:=0) (by omega) x.2
          rw [V.strandH_grade_zero hr hx,map_zero]
          exact zero_mem _
        · rw [V.koszulGrade_zero_of_card_lt (by omega) x.2,map_zero,map_zero,map_zero]
          exact zero_mem _
      · let k := a.support.card-e-1
        have hx := V.koszulToCube_mem_cubeGrade (p:=e) (k:=k+1) (by dsimp [k]; omega) x.2
        exact V.cubeToKoszul_mem_koszulGrade (by dsimp [k]; omega) (V.strandH_mem_cubeGrade hr hx))

/-- The contraction on the strand array, increasing exterior degree
by one and leaving coefficient degree unchanged. -/
def strandContract (a : ι →₀ ℕ) {r : ι} (hr : r∈RestrictionDiagram.repeatedSupport a) :
    C.StrandArray a →ₗ[F] C.StrandArray a where
  toFun x e q := match e with
    | 0 => 0
    | e+1 => C.koszulGradeContract a hr e q (x e q)
  map_add' x y := by
    funext e q
    cases e with
    | zero => exact (zero_add 0).symm
    | succ e => exact map_add _ _ _
  map_smul' b x := by
    funext e q
    cases e with
    | zero => exact (smul_zero b).symm
    | succ e => exact map_smul (C.koszulGradeContract a hr e q) b _

omit [Fintype ι] [CharP F 2] in
theorem strandContract_diag (a : ι →₀ ℕ) {r : ι} (hr : r∈RestrictionDiagram.repeatedSupport a)
    (n : ℤ) {x : C.StrandArray a} (hx : x∈C.StrandDiag a n) :
    C.strandContract a hr x∈C.StrandDiag a (n-1) := by
  intro e q h
  cases e with
  | zero => rfl
  | succ e =>
    change C.koszulGradeContract a hr e q (x e q)=0
    rw [hx e q (by omega),map_zero]

omit [Fintype ι] [CharP F 2] in
/-- The complement-to-Koszul map commutes with vertical maps. -/
theorem cubeToKoszul_natural (a : ι →₀ ℕ) (q : ℤ)
    (x : (C.D (q-1)).Cube (RestrictionDiagram.repeatedSupport a)) :
    (C.d q).mapKoszulArray a ((C.D (q-1)).cubeToKoszul a x) =
      (C.D q).cubeToKoszul a ((C.d q).mapCube (RestrictionDiagram.repeatedSupport a) x) := by
  funext I
  rw [RestrictionDiagram.Hom.mapKoszulArray_apply,RestrictionDiagram.cubeToKoszul_apply,
    RestrictionDiagram.cubeToKoszul_apply]
  split_ifs
  · rw [(C.d q).naturality,RestrictionDiagram.Hom.mapCube_apply]
  · exact map_zero _

omit [Fintype ι] [CharP F 2] in
/-- The vertical differential commutes with the explicit contraction. -/
theorem strandV_contract (a : ι →₀ ℕ) {r : ι} (hr : r∈RestrictionDiagram.repeatedSupport a)
    (x : C.StrandArray a) : C.strandV a (C.strandContract a hr x)=C.strandContract a hr (C.strandV a x) := by
  funext e q
  cases e with
  | zero =>
    apply Subtype.ext
    exact map_zero _
  | succ e =>
    apply Subtype.ext
    change (C.d q).mapKoszulArray a ((C.D (q-1)).cubeToKoszul a
      ((C.D (q-1)).strandH a.support (RestrictionDiagram.repeatedSupport a) hr
        ((C.D (q-1)).koszulToCube a (x e (q-1)).1))) =
      (C.D q).cubeToKoszul a ((C.D q).strandH a.support (RestrictionDiagram.repeatedSupport a) hr
        ((C.D q).koszulToCube a ((C.d q).mapKoszulArray a (x e (q-1)).1)))
    rw [C.cubeToKoszul_natural,(C.d q).mapCube_strandH hr,(C.d q).koszulToCube_natural]

omit [Fintype ι] [CharP F 2] in
/-- Grade zero has zero exterior differential as an ungraded Koszul array. -/
theorem koszulBoundary_grade_zero (a : ι →₀ ℕ) (q : ℤ) (x : (C.D q).koszulGrade a 0) :
    (C.D q).koszulBoundary a x.1=0 := by
  funext I
  rw [RestrictionDiagram.koszulBoundary_apply]
  split_ifs with hI
  · apply sum_eq_zero
    intro i hi
    rw [x.2 _ (by intro h; rw [card_insert_of_notMem (mem_sdiff.mp hi).2] at h; omega),map_zero]
  · rfl

omit [Fintype ι] [CharP F 2] in
/-- The explicit contraction reindexes back to the cube contraction. -/
theorem koszulGradeContract_toCube (a : ι →₀ ℕ) {r : ι} (hr : r∈RestrictionDiagram.repeatedSupport a)
    (e : ℕ) (q : ℤ) (x : (C.D q).koszulGrade a e) :
    (C.D q).koszulToCube a (C.koszulGradeContract a hr e q x).1 =
      (C.D q).strandH a.support (RestrictionDiagram.repeatedSupport a) hr ((C.D q).koszulToCube a x.1) := by
  let V := C.D q
  change V.koszulToCube a (V.cubeToKoszul a (V.strandH a.support (RestrictionDiagram.repeatedSupport a) hr
    (V.koszulToCube a x.1))) = _
  by_cases h : a.support.card ≤ e
  · by_cases he : a.support.card=e
    · have hx := V.koszulToCube_mem_cubeGrade (p:=e) (k:=0) (by omega) x.2
      rw [V.strandH_grade_zero hr hx,map_zero,map_zero]
    · rw [V.koszulGrade_zero_of_card_lt (by omega) x.2,map_zero,map_zero,map_zero,map_zero]
  · let k := a.support.card-e-1
    have hx := V.koszulToCube_mem_cubeGrade (p:=e) (k:=k+1) (by dsimp [k]; omega) x.2
    exact V.koszulToCube_cubeToKoszul (V.strandH_mem_cubeGrade hr hx)

omit [Fintype ι] in
/-- Horizontal homotopy identity on the exterior strand arrays. -/
theorem strandH_contract (a : ι →₀ ℕ) {r : ι} (hr : r∈RestrictionDiagram.repeatedSupport a)
    (x : C.StrandArray a) : C.strandH a (C.strandContract a hr x)+C.strandContract a hr (C.strandH a x)=x := by
  funext e q
  let V := C.D q
  have hrs := RestrictionDiagram.repeatedSupport_subset a hr
  have hsum : ((C.strandH a (C.strandContract a hr x)+C.strandContract a hr (C.strandH a x)) e q).1
      ∈ V.koszulGrade a e := Subtype.property _
  by_cases he : a.support.card < e
  · apply Subtype.ext
    rw [V.koszulGrade_zero_of_card_lt he hsum,V.koszulGrade_zero_of_card_lt he (x e q).2]
  · let k := a.support.card-e
    have hx := V.koszulToCube_mem_cubeGrade (p:=e) (k:=k) (by dsimp [k]; omega) (x e q).2
    have hc := V.strandD_strandH_add_strandH_strandD hr hrs hx
    apply Subtype.ext
    have hh : V.koszulToCube a
        ((C.strandH a (C.strandContract a hr x)+C.strandContract a hr (C.strandH a x)) e q).1 =
        V.koszulToCube a (x e q).1 := by
      cases e with
      | zero =>
        change V.koszulToCube a (V.koszulBoundary a (C.koszulGradeContract a hr 0 q (x 0 q)).1+0) = _
        rw [add_zero,V.koszulToCube_boundary,C.koszulGradeContract_toCube]
        rw [← V.koszulToCube_boundary,C.koszulBoundary_grade_zero,map_zero,map_zero,add_zero] at hc
        exact hc
      | succ e =>
        change V.koszulToCube a (V.koszulBoundary a (C.koszulGradeContract a hr (e+1) q (x (e+1) q)).1+
          (C.koszulGradeContract a hr e q (C.strandH a x e q)).1) = _
        rw [map_add,V.koszulToCube_boundary,C.koszulGradeContract_toCube,C.koszulGradeContract_toCube]
        change _ + V.strandH a.support (RestrictionDiagram.repeatedSupport a) hr
          (V.koszulToCube a (V.koszulBoundary a (x (e+1) q).1)) = _
        rw [V.koszulToCube_boundary]
        exact hc
    have hz := congrArg (V.cubeToKoszul a) hh
    rw [V.cubeToKoszul_koszulToCube hsum,V.cubeToKoszul_koszulToCube (x e q).2] at hz
    exact hz

omit [Fintype ι] in
/-- The total homotopy identity: the commuting vertical contributions
cancel in characteristic two. -/
theorem strandD_contract (a : ι →₀ ℕ) {r : ι} (hr : r∈RestrictionDiagram.repeatedSupport a)
    (x : C.StrandArray a) : C.strandD a (C.strandContract a hr x)+C.strandContract a hr (C.strandD a x)=x := by
  change (C.strandV a (C.strandContract a hr x)+C.strandH a (C.strandContract a hr x))+
    C.strandContract a hr (C.strandV a x+C.strandH a x)=x
  rw [map_add,C.strandV_contract,add_add_add_comm,← two_smul F,
    show (2:F)=0 by exact CharP.cast_eq_zero F 2,zero_smul,zero_add]
  exact C.strandH_contract a hr x

omit [Fintype ι] in
/-- All total cohomology of a repeated multidegree strand vanishes. -/
theorem strandTotal_repeated_acyclic (a : ι →₀ ℕ) (hrep : (RestrictionDiagram.repeatedSupport a).Nonempty)
    (n : ℤ) : Subsingleton ((C.strandTotal a).homology n) := by
  obtain ⟨r,hr⟩ := hrep
  let K := C.strandTotal a
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨z,rfl⟩ := K.moduleCat_homologyπ_surjective n x
  apply (K.moduleCat_homologyπ_eq_zero_iff (show (ComplexShape.up ℤ).prev n=n-1 by simp) _).mpr
  let x₀ : K.X n := K.iCycles n z
  let y : K.X (n-1) := ⟨C.strandContract a hr x₀.1,C.strandContract_diag a hr n x₀.2⟩
  refine ⟨y,?_⟩
  apply K.moduleCat_iCycles_injective n
  rw [moduleCat_iCycles_toCycles_apply]
  apply Subtype.ext
  have hx := K.moduleCat_d_iCycles_apply n (n+1) z
  have hx' : C.strandD a x₀.1=0 := (C.strandTotal_d_apply a rfl x₀).symm.trans
    (congrArg (fun x : K.X (n+1) => x.1) hx)
  have h := C.strandD_contract a hr x₀.1
  rw [hx',map_zero,add_zero] at h
  change ((C.strandTotal a).d (n-1) n y).1=x₀.1
  rw [C.strandTotal_d_apply a (by omega)]
  exact h

open RestrictionDiagram

/-- Extract one multidegree strand from the homogeneous coordinate
Koszul bicomplex. -/
def extractStrand (N : ℕ) (a : DegreeExponent (ι:=ι) N) :
    (C.linearKoszulBicomplex coordinateForms N).Array →ₗ[F] C.StrandArray a.val where
  toFun x e q := if h : e≤N then (C.D q).groupToStrands (show e+(N-e)=N by omega)
    ((x (-(e:ℤ)) q).1 e (N-e)) a else 0
  map_add' x y := by
    funext e q
    simp only [Pi.add_apply]
    split_ifs
    · exact congrFun (map_add ((C.D q).groupToStrands _) _ _) a
    · exact (zero_add 0).symm
  map_smul' b x := by
    funext e q
    simp only [Pi.smul_apply,RingHom.id_apply]
    split_ifs
    · exact congrFun (map_smul ((C.D q).groupToStrands _) b _) a
    · exact (smul_zero b).symm

theorem extractStrand_apply (N : ℕ) (a : DegreeExponent (ι:=ι) N)
    (x : (C.linearKoszulBicomplex coordinateForms N).Array) (e k : ℕ) (q : ℤ) (h : e+k=N) :
    C.extractStrand N a x e q = (C.D q).groupToStrands h ((x (-(e:ℤ)) q).1 e k) a := by
  have hk : k=N-e := by omega
  subst k
  simp [extractStrand,show e≤N by omega]

theorem extractStrand_zero (N : ℕ) (a : DegreeExponent (ι:=ι) N)
    (x : (C.linearKoszulBicomplex coordinateForms N).Array) (e : ℕ) (q : ℤ) (h : N<e) :
    C.extractStrand N a x e q=0 := by simp [extractStrand,show ¬ e≤N by omega]

/-- Reassemble every fixed-degree coordinate from its unique
multidegree and exterior slot. -/
def assembleStrands (N : ℕ) (x : ∀ a : DegreeExponent (ι:=ι) N, C.StrandArray a.val) :
    (C.linearKoszulBicomplex coordinateForms N).Array := fun p q =>
  ⟨fun e k => if h : p=-(e:ℤ) ∧ e+k=N then (C.D q).strandsToGroup h.2 (fun a => x a e q) else 0,
    fun e k h => by
      change (if h' : p=-(e:ℤ) ∧ e+k=N then (C.D q).strandsToGroup h'.2 (fun a => x a e q) else 0)=0
      rw [dite_eq_right h]⟩

/-- Reassembly inverts the joint extraction of the arrays. -/
theorem assemble_extract (N : ℕ) (x : (C.linearKoszulBicomplex coordinateForms N).Array) :
    C.assembleStrands N (fun a => C.extractStrand N a x)=x := by
  funext p q
  apply Subtype.ext
  funext e k
  change (if h : p=-(e:ℤ) ∧ e+k=N then (C.D q).strandsToGroup h.2
    (fun a => C.extractStrand N a x e q) else 0) = (x p q).1 e k
  split_ifs with h
  · obtain ⟨rfl,h⟩ := h
    simp_rw [C.extractStrand_apply N _ x e k q h]
    exact (C.D q).strandsToGroup_groupToStrands h _
  · exact ((x p q).2 e k h).symm

/-- Joint extraction inverts reassembly (grades outside the multidegree
range are necessarily zero). -/
theorem extract_assemble (N : ℕ) (x : ∀ a : DegreeExponent (ι:=ι) N, C.StrandArray a.val)
    (a : DegreeExponent (ι:=ι) N) : C.extractStrand N a (C.assembleStrands N x)=x a := by
  funext e q
  by_cases h : e≤N
  · let k := N-e
    have hk : e+k=N := by dsimp [k]; omega
    rw [C.extractStrand_apply N a _ e k q hk]
    change (C.D q).groupToStrands hk (if hh : -(e:ℤ)=-(e:ℤ) ∧ e+k=N then
      (C.D q).strandsToGroup hh.2 (fun a => x a e q) else 0) a=x a e q
    rw [dite_eq_left ⟨rfl,hk⟩,(C.D q).groupToStrands_strandsToGroup]
  · rw [C.extractStrand_zero N a _ e q (by omega)]
    apply Subtype.ext
    have hs : a.val.support.card ≤ a.val.degree := by
      rw [Finsupp.degree_apply]
      calc
        _ = ∑ i ∈ a.val.support, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    exact ((C.D q).koszulGrade_zero_of_card_lt (by have := a.2; omega) (x a e q).2).symm

theorem extractStrand_diag (N : ℕ) (a : DegreeExponent (ι:=ι) N) (n : ℤ)
    {x : (C.linearKoszulBicomplex coordinateForms N).Array}
    (hx : x∈(C.linearKoszulBicomplex coordinateForms N).Diag n) : C.extractStrand N a x∈C.StrandDiag a.val n := by
  intro e q h
  by_cases he : e≤N
  · rw [C.extractStrand_apply N a x e (N-e) q (by omega),hx (-(e:ℤ)) q (by omega)]
    change (C.D q).groupToStrands _ 0 a=0
    rw [map_zero]
    rfl
  · exact C.extractStrand_zero N a x e q (by omega)

theorem assembleStrands_diag (N : ℕ) (n : ℤ)
    (x : ∀ a : DegreeExponent (ι:=ι) N, C.StrandArray a.val)
    (hx : ∀ a, x a∈C.StrandDiag a.val n) :
    C.assembleStrands N x∈(C.linearKoszulBicomplex coordinateForms N).Diag n := by
  intro p q h
  apply Subtype.ext
  funext e k
  change (if hh : p=-(e:ℤ) ∧ e+k=N then (C.D q).strandsToGroup hh.2 (fun a => x a e q) else 0)=0
  split_ifs with hh
  · have hz : (fun a => x a e q) = 0 := by funext a; exact hx a e q (by obtain ⟨hp,_⟩ := hh; omega)
    rw [hz,map_zero]
  · rfl

/-- Extraction commutes with the vertical differential. -/
theorem extractStrand_v (N : ℕ) (a : DegreeExponent (ι:=ι) N)
    (x : (C.linearKoszulBicomplex coordinateForms N).Array) :
    C.extractStrand N a ((C.linearKoszulBicomplex coordinateForms N).v x)=C.strandV a.val (C.extractStrand N a x) := by
  funext e q
  by_cases he : e≤N
  · have hN : e+(N-e)=N := by omega
    rw [C.extractStrand_apply N a _ e (N-e) q hN]
    change (C.D q).groupToStrands hN ((C.d q).mapLinearKoszulGroup e (N-e)
      ((x (-(e:ℤ)) (q-1)).1 e (N-e))) a = (C.d q).mapKoszulGrade a.val e (C.extractStrand N a x e (q-1))
    rw [C.extractStrand_apply N a x e (N-e) (q-1) hN]
    exact congrFun ((C.d q).groupToStrands_natural hN ((x (-(e:ℤ)) (q-1)).1 e (N-e))) a
  · rw [C.extractStrand_zero N a _ e q (by omega)]
    change 0=(C.d q).mapKoszulGrade a.val e (C.extractStrand N a x e (q-1))
    rw [C.extractStrand_zero N a x e (q-1) (by omega),map_zero]

/-- Extraction commutes with the coordinate Koszul differential. -/
theorem extractStrand_h (N : ℕ) (a : DegreeExponent (ι:=ι) N)
    (x : (C.linearKoszulBicomplex coordinateForms N).Array) :
    C.extractStrand N a ((C.linearKoszulBicomplex coordinateForms N).h x)=C.strandH a.val (C.extractStrand N a x) := by
  funext e q
  by_cases he : e<N
  · let k := N-e-1
    have hN : e+(k+1)=N := by dsimp [k]; omega
    have hN' : (e+1)+k=N := by dsimp [k]; omega
    rw [C.extractStrand_apply N a _ e (k+1) q hN]
    apply Subtype.ext
    rw [C.strandH_apply,C.extractStrand_apply N a x (e+1) k q hN']
    change ((C.D q).groupToStrands hN ((C.D q).linearKoszulD coordinateForms e k
      ((x (-(e:ℤ)-1) q).1 (e+1) k)) a).1 = _
    have h := congrArg (fun z : (C.D q).StrandFamily N e => (z a).1)
      ((C.D q).groupToStrands_coordinateD hN hN' ((x (-(e:ℤ)-1) q).1 (e+1) k))
    change _ = (C.D q).koszulBoundary a.val
      ((C.D q).groupToStrands hN' ((x (-(e:ℤ)-1) q).1 (e+1) k) a).1 at h
    have hp : -(e:ℤ)-1 = -((e+1:ℕ):ℤ) := by push_cast; omega
    have hh : ((x (-(e:ℤ)-1) q).1 (e+1) k)=((x (-((e+1:ℕ):ℤ)) q).1 (e+1) k) := by rw [hp]
    exact h.trans (congrArg (fun z => (C.D q).koszulBoundary a.val ((C.D q).groupToStrands hN' z a).1) hh)
  · by_cases hh : e=N
    · subst e
      rw [C.extractStrand_apply N a _ N 0 q (by omega)]
      apply Subtype.ext
      rw [C.strandH_apply,C.extractStrand_zero N a x (N+1) q (by omega)]
      change ((C.D q).groupToStrands _ 0 a).1=(C.D q).koszulBoundary a.val 0
      rw [map_zero,map_zero]
      rfl
    · rw [C.extractStrand_zero N a _ e q (by omega)]
      apply Subtype.ext
      rw [C.strandH_apply,C.extractStrand_zero N a x (e+1) q (by omega)]
      exact (map_zero _).symm

/-- The filtered total differential is carried to the
strand differential under extraction. -/
theorem extractStrand_D (N : ℕ) (a : DegreeExponent (ι:=ι) N)
    (x : (C.linearKoszulBicomplex coordinateForms N).Array) :
    C.extractStrand N a ((C.linearKoszulBicomplex coordinateForms N).D x)=C.strandD a.val (C.extractStrand N a x) := by
  change C.extractStrand N a ((C.linearKoszulBicomplex coordinateForms N).v x+
    (C.linearKoszulBicomplex coordinateForms N).h x)=_
  rw [map_add,C.extractStrand_v,C.extractStrand_h]
  rfl

/-- Cochain projection of the full coordinate Koszul total onto
one of its multidegree strands. -/
def strandProjection (N : ℕ) (a : DegreeExponent (ι:=ι) N) :
    (C.linearKoszulBicomplex coordinateForms N).total ⟶ C.strandTotal a.val where
  f n := ModuleCat.ofHom ((C.extractStrand N a).restrict fun _ hx => C.extractStrand_diag N a n hx)
  comm' n m h := by
    have hn : n+1=m := h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (C.linearKoszulBicomplex coordinateForms N).Diag n at x
    apply Subtype.ext
    change ((C.strandTotal a.val).d n m ⟨C.extractStrand N a x.1,C.extractStrand_diag N a n x.2⟩).1 =
      C.extractStrand N a (((C.linearKoszulBicomplex coordinateForms N).total.d n m x).1)
    rw [C.strandTotal_d_apply a.val hn,(C.linearKoszulBicomplex coordinateForms N).total_d_apply hn]
    exact (C.extractStrand_D N a x.1).symm

/-- Joint projection is bijective on the total cochain groups. -/
theorem strandProjection_bijective (N : ℕ) (n : ℤ) :
    Function.Bijective (fun x : (C.linearKoszulBicomplex coordinateForms N).total.X n =>
      fun a : DegreeExponent (ι:=ι) N => (C.strandProjection N a).f n x) := by
  constructor
  · intro x y h
    apply Subtype.ext
    rw [← C.assemble_extract N x.1,← C.assemble_extract N y.1]
    congr 1
    funext a
    exact congrArg (fun z : (C.strandTotal a.val).X n => z.1) (congrFun h a)
  · intro y
    let x := C.assembleStrands N (fun a => (y a).1)
    refine ⟨⟨x,C.assembleStrands_diag N n _ (fun a => (y a).2)⟩,?_⟩
    funext a
    apply Subtype.ext
    exact C.extract_assemble N (fun a => (y a).1) a

/-- Exact full-coordinate total cohomology decomposition over all
multidegrees of the given internal degree. -/
def coordinateTotalHomologyEquiv (N : ℕ) (n : ℤ) :
    ((C.linearKoszulBicomplex coordinateForms N).total).homology n ≃ₗ[F]
      (∀ a : DegreeExponent (ι:=ι) N, (C.strandTotal a.val).homology n) :=
  shatterHomologyProductEquiv (C.strandProjection N) (C.strandProjection_bijective N) n

/-- A coordinate total has no cohomology in internal degrees greater than
the number of variables, for every coefficient restriction diagram. -/
theorem coordinateTotal_high_degree_acyclic (N : ℕ) (hN : Fintype.card ι < N) (n : ℤ) :
    Subsingleton ((C.linearKoszulBicomplex coordinateForms N).total.homology n) := by
  let : ∀ a : DegreeExponent (ι:=ι) N, Subsingleton ((C.strandTotal a.val).homology n) := fun a => by
    apply C.strandTotal_repeated_acyclic
    by_contra! h
    have hc := RestrictionDiagram.degree_eq_card_support_of_squarefree h
    have hs := a.val.support.card_le_univ
    have := a.2
    omega
  exact (C.coordinateTotalHomologyEquiv N n).injective.subsingleton

end TopComb.AlgebraicHelly.ShatterRestrictionCochains
