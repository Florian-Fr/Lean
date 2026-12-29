module

public import TopComb.Leray.ShatterLinearKoszul

/-!
# Multidegree decomposition of the coordinate-form Koszul differential

The exterior slot I and coefficient exponent b of the total-degree model correspond to
the multidegree a = b + 1_I. This separates the coordinate-form Koszul complex into the
squarefree and repeated-coordinate strands of ShatterSquarefreeKoszul.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Leray.ShatterKoszul.RestrictionDiagram

universe u v w

variable {ι : Type u} [DecidableEq ι] {K : Type v} [Field K]
  (V : RestrictionDiagram.{u,v,w} ι K)

/-- The indicator exponent vector of a finite set of variables. -/
def indicatorExponent (I : Finset ι) : ι →₀ ℕ := Finsupp.indicator I (fun _ _ => 1)

theorem indicatorExponent_support (I : Finset ι) : (indicatorExponent I).support = I := by
  ext i
  by_cases hi : i ∈ I <;> simp [indicatorExponent, Finsupp.mem_support_iff, Finsupp.indicator, hi]

theorem indicatorExponent_degree (I : Finset ι) : (indicatorExponent I).degree = I.card := by
  rw [Finsupp.degree_apply, indicatorExponent_support]
  calc
    ∑ i ∈ I, indicatorExponent I i = ∑ i ∈ I, 1 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [indicatorExponent, Finsupp.indicator, hi]
    _ = I.card := by simp

theorem indicatorExponent_le_of_subset {a : ι →₀ ℕ} {I : Finset ι}
    (hI : I ⊆ a.support) : indicatorExponent I ≤ a := by
  intro i
  by_cases hi : i ∈ I
  · have h := Finsupp.mem_support_iff.mp (hI hi)
    simp [indicatorExponent, Finsupp.indicator, hi]
    omega
  · simp [indicatorExponent, Finsupp.indicator, hi]

theorem exteriorDegree_add_indicator {a : ι →₀ ℕ} {I : Finset ι} (hI : I ⊆ a.support) :
    exteriorDegree a I + indicatorExponent I = a :=
  tsub_add_cancel_of_le (indicatorExponent_le_of_subset hI)

theorem exteriorDegree_degree_add_card {a : ι →₀ ℕ} {I : Finset ι}
    (hI : I ⊆ a.support) : (exteriorDegree a I).degree + I.card = a.degree := by
  have he := congrArg Finsupp.degree (exteriorDegree_add_indicator hI)
  simpa only [map_add, indicatorExponent_degree] using he

/-- Coefficient exponent in a valid exterior slot at fixed total degree N. -/
def slotExponent {N p k : ℕ} (hN : p+k=N) (a : DegreeExponent (ι := ι) N)
    (I : Finset ι) (hI : I ⊆ a.val.support ∧ I.card = p) : DegreeExponent (ι := ι) k :=
  ⟨exteriorDegree a.val I, by
    have := exteriorDegree_degree_add_card hI.1
    have := a.property
    omega⟩

/-- Recover the total multidegree from a coefficient exponent and its exterior slot. -/
def addSlotExponent {N p k : ℕ} (hN : p+k=N) (a : DegreeExponent (ι := ι) k)
    (I : Finset ι) (hI : I.card = p) : DegreeExponent (ι := ι) N :=
  ⟨a.val + indicatorExponent I, by
    rw [map_add, a.property, indicatorExponent_degree, hI]
    omega⟩

theorem addSlotExponent_support {N p k : ℕ} (hN : p+k=N) (a : DegreeExponent (ι := ι) k)
    (I : Finset ι) (hI : I.card = p) : I ⊆ (addSlotExponent hN a I hI).val.support := by
  change I ⊆ (a.val + indicatorExponent I).support
  rw [Finsupp.support_add_eq_union, indicatorExponent_support]
  exact Finset.subset_union_right

theorem exteriorDegree_addSlotExponent {N p k : ℕ} (hN : p+k=N)
    (a : DegreeExponent (ι := ι) k) (I : Finset ι) (hI : I.card = p) :
    exteriorDegree (addSlotExponent hN a I hI).val I = a.val := by
  change a.val + indicatorExponent I - indicatorExponent I = a.val
  exact add_tsub_cancel_right _ _

theorem addSlotExponent_slotExponent {N p k : ℕ} (hN : p+k=N)
    (a : DegreeExponent (ι := ι) N) (I : Finset ι) (hI : I ⊆ a.val.support ∧ I.card=p) :
    addSlotExponent hN (slotExponent hN a I hI) I hI.2 = a := by
  apply Subtype.ext
  exact exteriorDegree_add_indicator hI.1

theorem slotExponent_addSlotExponent {N p k : ℕ} (hN : p+k=N)
    (a : DegreeExponent (ι := ι) k) (I : Finset ι) (hI : I.card = p) :
    slotExponent hN (addSlotExponent hN a I hI) I
      ⟨addSlotExponent_support hN a I hI, hI⟩ = a := by
  apply Subtype.ext
  exact exteriorDegree_addSlotExponent hN a I hI

variable [Fintype ι]

/-- The product over all multidegrees of total degree N of the Koszul exterior grade. -/
abbrev StrandFamily (N p : ℕ) :=
  ∀ a : DegreeExponent (ι := ι) N, V.koszulGrade a.val p


/-- A single extraction coordinate is evaluation of a linear map at a uniquely determined
coefficient exponent, or zero if the slot is invalid. -/
def extractSlot {N p k : ℕ} (hN : p+k=N) (a : DegreeExponent (ι := ι) N)
    (I : Finset ι) : V.LinearKoszulGroup ι p k →ₗ[K] V.V (exteriorDegree a.val I).support :=
  if hI : I ⊆ a.val.support ∧ I.card=p then
    { toFun x := x.val I (slotExponent hN a I hI)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  else 0


omit [Fintype ι] in
theorem extractSlot_apply_of_valid {N p k : ℕ} (hN : p+k=N)
    (a : DegreeExponent (ι := ι) N) (I : Finset ι) (x : V.LinearKoszulGroup ι p k)
    (hI : I ⊆ a.val.support ∧ I.card=p) :
    V.extractSlot hN a I x = x.val I (slotExponent hN a I hI) := by
  unfold extractSlot
  rw [dite_eq_left hI]
  rfl

omit [Fintype ι] in
theorem extractSlot_apply_of_invalid {N p k : ℕ} (hN : p+k=N)
    (a : DegreeExponent (ι := ι) N) (I : Finset ι) (x : V.LinearKoszulGroup ι p k)
    (hI : ¬ (I ⊆ a.val.support ∧ I.card=p)) :
    V.extractSlot hN a I x = 0 := by
  unfold extractSlot
  rw [dite_eq_right hI]
  rfl

/-- Extract the multidegree strands from the total-degree coordinate group. -/
def groupToStrands {N p k : ℕ} (hN : p+k=N) :
    V.LinearKoszulGroup ι p k →ₗ[K] V.StrandFamily N p where
  toFun x a := ⟨fun I => V.extractSlot hN a I x,
    by
      intro I hI
      change V.extractSlot hN a I x = 0
      unfold extractSlot
      rw [dite_eq_right hI]
      rfl⟩
  map_add' x y := by
    funext a
    apply Subtype.ext
    funext I
    exact map_add (V.extractSlot hN a I) x y
  map_smul' c x := by
    funext a
    apply Subtype.ext
    funext I
    exact map_smul (V.extractSlot hN a I) c x


omit [Fintype ι] in
theorem groupToStrands_apply_of_valid {N p k : ℕ} (hN : p+k=N)
    (x : V.LinearKoszulGroup ι p k) (a : DegreeExponent (ι := ι) N) (I : Finset ι)
    (hI : I ⊆ a.val.support ∧ I.card=p) :
    (V.groupToStrands hN x a).val I = x.val I (slotExponent hN a I hI) :=
  V.extractSlot_apply_of_valid hN a I x hI

omit [Fintype ι] in
theorem groupToStrands_apply_of_invalid {N p k : ℕ} (hN : p+k=N)
    (x : V.LinearKoszulGroup ι p k) (a : DegreeExponent (ι := ι) N) (I : Finset ι)
    (hI : ¬ (I ⊆ a.val.support ∧ I.card=p)) :
    (V.groupToStrands hN x a).val I = 0 :=
  V.extractSlot_apply_of_invalid hN a I x hI

/-- Reassemble a family of strands using the unique multidegree for each coefficient and
exterior slot. The restriction along the support equality is an identification. -/
def strandsToGroup {N p k : ℕ} (hN : p+k=N) :
    V.StrandFamily N p →ₗ[K] V.LinearKoszulGroup ι p k where
  toFun x := ⟨fun I a => if hI : I.card=p then
    V.res (show (exteriorDegree (addSlotExponent hN a I hI).val I).support ⊆ a.val.support by
      rw [exteriorDegree_addSlotExponent hN a I hI])
      ((x (addSlotExponent hN a I hI)).val I) else 0,
    by
      intro I hI
      funext a
      change (if h : I.card=p then V.res _ ((x (addSlotExponent hN a I h)).val I) else 0) = 0
      exact dite_eq_right hI⟩
  map_add' x y := by
    apply Subtype.ext
    funext I a
    change (if hI : I.card=p then V.res _ ((x (addSlotExponent hN a I hI)).val I +
        (y (addSlotExponent hN a I hI)).val I) else 0) =
      (if hI : I.card=p then V.res _ ((x (addSlotExponent hN a I hI)).val I) else 0) +
        (if hI : I.card=p then V.res _ ((y (addSlotExponent hN a I hI)).val I) else 0)
    split <;> simp [*]
  map_smul' c x := by
    apply Subtype.ext
    funext I a
    change (if hI : I.card=p then V.res _ (c • (x (addSlotExponent hN a I hI)).val I) else 0) =
      c • (if hI : I.card=p then V.res _ ((x (addSlotExponent hN a I hI)).val I) else 0)
    split <;> simp [*]

omit [Fintype ι] in
theorem strandsToGroup_apply {N p k : ℕ} (hN : p+k=N) (x : V.StrandFamily N p)
    (I : Finset ι) (a : DegreeExponent (ι := ι) k) :
    (V.strandsToGroup hN x).val I a = if hI : I.card=p then
      V.res (show (exteriorDegree (addSlotExponent hN a I hI).val I).support ⊆ a.val.support by
      rw [exteriorDegree_addSlotExponent hN a I hI])
        ((x (addSlotExponent hN a I hI)).val I) else 0 := rfl


omit [Fintype ι] in
/-- The reassembly really recovers the original coefficient in every slot. -/
theorem strandsToGroup_groupToStrands {N p k : ℕ} (hN : p+k=N)
    (x : V.LinearKoszulGroup ι p k) : V.strandsToGroup hN (V.groupToStrands hN x) = x := by
  apply Subtype.ext
  funext I b
  rw [V.strandsToGroup_apply]
  by_cases hI : I.card=p
  · rw [dite_eq_left hI, V.groupToStrands_apply_of_valid hN _ _ _
      ⟨addSlotExponent_support hN b I hI, hI⟩]
    exact (V.degreeCoeff_res_congr (x.val I) _ (Subset.refl _)
      (slotExponent_addSlotExponent hN b I hI)).trans (V.res_refl_apply _ _)
  · rw [dite_eq_right hI, x.property I hI]
    rfl

omit [Fintype ι] [DecidableEq ι] in
theorem strandFamily_res_congr {N p : ℕ} (x : V.StrandFamily N p)
    {a b : DegreeExponent (ι := ι) N} (I U : Finset ι)
    (ha : (exteriorDegree a.val I).support ⊆ U)
    (hb : (exteriorDegree b.val I).support ⊆ U) (e : a=b) :
    V.res ha ((x a).val I) = V.res hb ((x b).val I) := by subst b; rfl

omit [Fintype ι] in
/-- The extraction recovers the original strand coefficients. -/
theorem groupToStrands_strandsToGroup {N p k : ℕ} (hN : p+k=N) (x : V.StrandFamily N p) :
    V.groupToStrands hN (V.strandsToGroup hN x) = x := by
  funext a
  apply Subtype.ext
  funext I
  by_cases hI : I ⊆ a.val.support ∧ I.card=p
  · rw [V.groupToStrands_apply_of_valid hN _ _ _ hI, V.strandsToGroup_apply, dite_eq_left hI.2]
    exact (V.strandFamily_res_congr x I _ _ (Subset.refl _)
      (addSlotExponent_slotExponent hN a I hI)).trans (V.res_refl_apply _ _)
  · rw [V.groupToStrands_apply_of_invalid hN _ _ _ hI, (x a).property I hI]

/-- Linear isomorphism of the total-degree chain group with the multidegree product. -/
def groupEquivStrands {N p k : ℕ} (hN : p+k=N) :
    V.LinearKoszulGroup ι p k ≃ₗ[K] V.StrandFamily N p where
  toLinearMap := V.groupToStrands hN
  invFun := V.strandsToGroup hN
  left_inv := V.strandsToGroup_groupToStrands hN
  right_inv := V.groupToStrands_strandsToGroup hN


/-- Coordinate linear forms, i.e. the individual variables. -/
def coordinateForms (i j : ι) : K := if j = i then 1 else 0

theorem linearMul_coordinateForms (i : ι) (k : ℕ) :
    V.linearMul (coordinateForms (K := K) i) k = V.variableMul i k := by
  rw [linearMul, Finset.sum_eq_single i]
  · simp [coordinateForms]
  · intro j _ hji; simp [coordinateForms, hji]
  · simp

/-- The direct product of the multidegree differentials. -/
def strandFamilyD (N p : ℕ) : V.StrandFamily N (p+1) →ₗ[K] V.StrandFamily N p where
  toFun x a := ⟨V.koszulBoundary a.val (x a).val, V.koszulBoundary_mem_koszulGrade (x a).property⟩
  map_add' x y := by funext a; apply Subtype.ext; exact map_add _ _ _
  map_smul' c x := by funext a; apply Subtype.ext; exact map_smul _ _ _

omit [Fintype ι] in
theorem strandFamilyD_apply (N p : ℕ) (x : V.StrandFamily N (p+1))
    (a : DegreeExponent (ι := ι) N) :
    (V.strandFamilyD N p x a).val = V.koszulBoundary a.val (x a).val := rfl

omit [Fintype ι] in
/-- Exterior insertion at a new support variable exactly matches predecessor of the
coefficient exponent. -/
theorem slotExponent_apply_of_notMem {N p k : ℕ} (hN : p+k=N)
    (a : DegreeExponent (ι := ι) N) (I : Finset ι) (hI : I ⊆ a.val.support ∧ I.card=p)
    {i : ι} (hi : i ∉ I) : (slotExponent hN a I hI).val i = a.val i := by
  simp [slotExponent, exteriorDegree, Finsupp.tsub_apply, Finsupp.indicator, hi]

omit [Fintype ι] in
theorem predecessor_slotExponent {N p k : ℕ} (hN : p+(k+1)=N) (hN' : (p+1)+k=N)
    (a : DegreeExponent (ι := ι) N) (I : Finset ι) (hI : I ⊆ a.val.support ∧ I.card=p)
    {i : ι} (hi : i ∈ a.val.support \ I) :
    predecessor (slotExponent hN a I hI) i
        (by rw [slotExponent_apply_of_notMem hN a I hI (mem_sdiff.mp hi).2]
            exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (mem_sdiff.mp hi).1)) =
      slotExponent hN' a (insert i I)
        ⟨insert_subset (mem_sdiff.mp hi).1 hI.1, by rw [card_insert_of_notMem (mem_sdiff.mp hi).2,hI.2]⟩ := by
  apply Subtype.ext
  ext j
  have hi' := (mem_sdiff.mp hi).2
  by_cases hji : j=i
  · subst j
    simp [predecessor, slotExponent, exteriorDegree, Finsupp.tsub_apply, Finsupp.indicator, hi']
  · by_cases hj : j ∈ I <;>
      simp [predecessor, slotExponent, exteriorDegree, Finsupp.tsub_apply,
        Finsupp.indicator, Finsupp.single_eq_of_ne hji, mem_insert, hji, hj]


omit [DecidableEq ι] [Fintype ι] in
theorem degreeCoefficients_sum_apply {k : ℕ} (s : Finset ι) (f : ι → V.DegreeCoefficients k)
    (a : DegreeExponent (ι := ι) k) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  let e : V.DegreeCoefficients k →ₗ[K] V.V a.val.support :=
    { toFun x := x a, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  exact map_sum e f s

/-- Under the product decomposition, the linear Koszul differential for the coordinate
forms is exactly the product of the multidegree Koszul differentials. -/
theorem groupToStrands_coordinateD {N p k : ℕ} (hN : p+(k+1)=N) (hN' : (p+1)+k=N)
    (x : V.LinearKoszulGroup ι (p+1) k) :
    V.groupToStrands hN (V.linearKoszulD (coordinateForms (K:=K)) p k x) =
      V.strandFamilyD N p (V.groupToStrands hN' x) := by
  funext a
  apply Subtype.ext
  funext I
  by_cases hI : I ⊆ a.val.support ∧ I.card=p
  · rw [V.groupToStrands_apply_of_valid hN _ _ _ hI, V.strandFamilyD_apply,
      V.koszulBoundary_apply, ite_eq_left hI.1]
    change V.linearKoszulBoundary (coordinateForms (K:=K)) k x.val I
      (slotExponent hN a I hI) = _
    rw [V.linearKoszulBoundary_apply]
    simp only [V.linearMul_coordinateForms, V.degreeCoefficients_sum_apply]
    rw [← Finset.sum_subset (show a.val.support \ I ⊆ univ \ I by
      intro i hi
      exact mem_sdiff.mpr ⟨mem_univ i, (mem_sdiff.mp hi).2⟩)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := mem_sdiff.mp hi
      have hp : 0 < (slotExponent hN a I hI).val i := by
        rw [slotExponent_apply_of_notMem hN a I hI hi'.2]
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi'.1)
      rw [V.variableMul_apply, dite_eq_left hp,
        V.groupToStrands_apply_of_valid hN' _ _ _ ⟨insert_subset hi'.1 hI.1,
          by rw [card_insert_of_notMem hi'.2, hI.2]⟩]
      exact V.degreeCoeff_res_congr (x.val (insert i I)) _ _
        (predecessor_slotExponent hN hN' a I hI hi)
    · intro i hi hnot
      have hi' := (mem_sdiff.mp hi).2
      have hin : i ∉ a.val.support := fun h => hnot (mem_sdiff.mpr ⟨h,hi'⟩)
      have hz : a.val i = 0 := Finsupp.notMem_support_iff.mp hin
      have hn : ¬ 0 < (slotExponent hN a I hI).val i := by
        rw [slotExponent_apply_of_notMem hN a I hI hi', hz]
        omega
      rw [V.variableMul_apply, dite_eq_right hn]
  · rw [V.groupToStrands_apply_of_invalid hN _ _ _ hI,
      ((V.strandFamilyD N p (V.groupToStrands hN' x)) a).property I hI]


/-! ### Naturality for vertical cochain maps -/

namespace Hom

variable {V W : RestrictionDiagram.{u,v,w} ι K}

/-- A coefficient diagram morphism acts on each coordinate of the Koszul strand. -/
def mapKoszulArray (f : Hom V W) (a : ι →₀ ℕ) : V.KoszulArray a →ₗ[K] W.KoszulArray a where
  toFun x I := f.app (exteriorDegree a I).support (x I)
  map_add' x y := by
    funext I
    exact map_add (f.app (exteriorDegree a I).support) (x I) (y I)
  map_smul' c x := by
    funext I
    exact map_smul (f.app (exteriorDegree a I).support) c (x I)

omit [DecidableEq ι] [Fintype ι] in
theorem mapKoszulArray_apply (f : Hom V W) (a : ι →₀ ℕ) (x : V.KoszulArray a) (I : Finset ι) :
    f.mapKoszulArray a x I = f.app (exteriorDegree a I).support (x I) := rfl

omit [DecidableEq ι] [Fintype ι] in
theorem mapKoszulArray_mem_grade (f : Hom V W) {a : ι →₀ ℕ} {p : ℕ}
    {x : V.KoszulArray a} (hx : x ∈ V.koszulGrade a p) :
    f.mapKoszulArray a x ∈ W.koszulGrade a p := by
  intro I hI
  rw [f.mapKoszulArray_apply, hx _ hI, map_zero]

/-- The map on the exterior degree `p` of the Koszul strand of multidegree `a`. -/
def mapKoszulGrade (f : Hom V W) (a : ι →₀ ℕ) (p : ℕ) :
    V.koszulGrade a p →ₗ[K] W.koszulGrade a p :=
  (f.mapKoszulArray a).restrict (fun _ hx => f.mapKoszulArray_mem_grade hx)

omit [Fintype ι] in
theorem mapKoszulArray_boundary (f : Hom V W) (a : ι →₀ ℕ) (x : V.KoszulArray a) :
    f.mapKoszulArray a (V.koszulBoundary a x) = W.koszulBoundary a (f.mapKoszulArray a x) := by
  funext I
  rw [f.mapKoszulArray_apply, V.koszulBoundary_apply, W.koszulBoundary_apply]
  split_ifs
  · simp only [map_sum, f.naturality, f.mapKoszulArray_apply]
  · simp

/-- The maps on all strands of total degree `N`. -/
def mapStrandFamily (f : Hom V W) (N p : ℕ) : V.StrandFamily N p →ₗ[K] W.StrandFamily N p where
  toFun x a := f.mapKoszulGrade a.val p (x a)
  map_add' x y := by
    funext a
    exact map_add (f.mapKoszulGrade a.val p) (x a) (y a)
  map_smul' c x := by
    funext a
    exact map_smul (f.mapKoszulGrade a.val p) c (x a)

omit [DecidableEq ι] [Fintype ι] in
theorem mapStrandFamily_apply (f : Hom V W) (N p : ℕ) (x : V.StrandFamily N p)
    (a : DegreeExponent (ι := ι) N) : (f.mapStrandFamily N p x a).val =
      f.mapKoszulArray a.val (x a).val := rfl

omit [Fintype ι] in
/-- Decomposition commutes with the vertical maps of a cochain diagram. -/
theorem groupToStrands_natural (f : Hom V W) {N p k : ℕ} (hN : p+k=N)
    (x : V.LinearKoszulGroup ι p k) :
    W.groupToStrands hN (f.mapLinearKoszulGroup p k x) =
      f.mapStrandFamily N p (V.groupToStrands hN x) := by
  funext a
  apply Subtype.ext
  funext I
  by_cases hI : I ⊆ a.val.support ∧ I.card=p
  · rw [W.groupToStrands_apply_of_valid hN _ _ _ hI, f.mapStrandFamily_apply,
      f.mapKoszulArray_apply, V.groupToStrands_apply_of_valid hN _ _ _ hI]
    rfl
  · rw [W.groupToStrands_apply_of_invalid hN _ _ _ hI, f.mapStrandFamily_apply,
      f.mapKoszulArray_apply, V.groupToStrands_apply_of_invalid hN _ _ _ hI, map_zero]

/-- The same vertical map in complementary Čech or shifted-cube coordinates. -/
def mapCube (f : Hom V W) (R : Finset ι) : V.Cube R →ₗ[K] W.Cube R where
  toFun x T := f.app (T ∪ R) (x T)
  map_add' x y := by funext T; exact map_add (f.app (T ∪ R)) (x T) (y T)
  map_smul' c x := by funext T; exact map_smul (f.app (T ∪ R)) c (x T)

omit [Fintype ι] in
theorem mapCube_apply (f : Hom V W) (R : Finset ι) (x : V.Cube R) (T : Finset ι) :
    f.mapCube R x T = f.app (T ∪ R) (x T) := rfl

omit [Fintype ι] in
theorem mapCube_mem_grade (f : Hom V W) {S R : Finset ι} {k : ℕ}
    {x : V.Cube R} (hx : x ∈ V.cubeGrade S R k) :
    f.mapCube R x ∈ W.cubeGrade S R k := by
  intro T hT
  rw [f.mapCube_apply, hx _ hT, map_zero]

omit [Fintype ι] in
theorem mapCube_strandD (f : Hom V W) (S R : Finset ι) (x : V.Cube R) :
    f.mapCube R (V.strandD S R x) = W.strandD S R (f.mapCube R x) := by
  funext T
  rw [f.mapCube_apply, V.strandD_apply, W.strandD_apply]
  split_ifs
  · simp only [V.cubeD_apply, W.cubeD_apply, map_sum, f.naturality, f.mapCube_apply]
  · simp

omit [Fintype ι] in
/-- Most importantly, the repeated-coordinate contraction commutes with every
vertical restriction-diagram morphism. -/
theorem mapCube_strandH (f : Hom V W) {S R : Finset ι} {r : ι} (hr : r ∈ R) (x : V.Cube R) :
    f.mapCube R (V.strandH S R hr x) = W.strandH S R hr (f.mapCube R x) := by
  funext T
  rw [f.mapCube_apply, V.strandH_apply, W.strandH_apply]
  split_ifs
  · rw [V.cubeH_apply, W.cubeH_apply]
    split_ifs
    · simp
    · rw [f.naturality, f.mapCube_apply]
  · simp

omit [Fintype ι] in
/-- Complementary reindexing of the exponent strand is natural in the coefficient
diagram. -/
theorem koszulToCube_natural (f : Hom V W) (a : ι →₀ ℕ) (x : V.KoszulArray a) :
    W.koszulToCube a (f.mapKoszulArray a x) = f.mapCube (repeatedSupport a) (V.koszulToCube a x) := by
  funext T
  rw [W.koszulToCube_apply, f.mapCube_apply, V.koszulToCube_apply]
  split_ifs
  · rw [f.naturality, f.mapKoszulArray_apply]
  · simp

end Hom

end TopComb.Leray.ShatterKoszul.RestrictionDiagram
