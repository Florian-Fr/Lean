module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic

/-!
# Ambient lifts of decomposed forms

Tuples in `(Fin m)^I` embed in `(Fin (m+1))^I` by the successor map, and the matrix `tensorT`
of the tensor power of the inclusion of the augmentation ideal has full rank.

* `TopComb.Heawood.AmbientLift.restrict_ambientLift`: every form assembled from diagonal forms is
  the restriction of an ambient form assembled from the ambient diagonal forms.
* `TopComb.Heawood.AmbientLift.weighted_blockDiagonal`: multiplying an ambient form entrywise by
  the differences of generic values in all coordinates but `j` gives a block diagonal matrix.
* `TopComb.Heawood.AmbientLift.restrict_supported_decomposition`: the restriction of an ambient
  form supported on pairs of tuples that agree in some coordinate is assembled from diagonal
  forms.
-/

@[expose] public section

open scoped BigOperators
open Matrix

namespace TopComb.Heawood.AmbientLift
variable {I : Type*} [DecidableEq I]
variable {F : Type*} [Field F]
variable {m : ℕ}

/-- The elements of `I` other than `j`. -/
abbrev Rest (I : Type*) (j : I) := {i : I // i ≠ j}
/-- Tuples of labels in `Fin m` indexed by `I`. -/
abbrev Ix (I : Type*) (m : ℕ) := I → Fin m

/-- Forget the coordinate `j` of a tuple. -/
def deleteAt {A : Type*} (j : I) (x : I → A) : Rest I j → A :=
  fun i => x i.val

/-- Insert the value `v` at the coordinate `j` of a tuple. -/
def insertAt {A : Type*} (j : I) (v : A) (x : Rest I j → A) : I → A :=
  fun i => if h : i = j then v else x ⟨i, h⟩

@[simp] lemma insertAt_same {A : Type*} (j : I) (v : A) (x : Rest I j → A) :
    insertAt j v x j = v := by simp [insertAt]

@[simp] lemma insertAt_other {A : Type*} (j : I) (v : A) (x : Rest I j → A)
    (i : Rest I j) : insertAt j v x i.val = x i := by
  simp [insertAt, i.property]

@[simp] lemma deleteAt_insertAt {A : Type*} (j : I) (v : A) (x : Rest I j → A) :
    deleteAt j (insertAt j v x) = x := by
  funext i
  simp [deleteAt]

@[simp] lemma insertAt_deleteAt {A : Type*} (j : I) (x : I → A) :
    insertAt j (x j) (deleteAt j x) = x := by
  funext i
  by_cases h : i = j
  · subst i
    simp
  · simp [insertAt, deleteAt, h]

/-- Separate a selected coordinate from the remaining tuple. -/
def splitEquiv {A : Type*} (j : I) : (I → A) ≃ A × (Rest I j → A) where
  toFun x := (x j, deleteAt j x)
  invFun p := insertAt j p.1 p.2
  left_inv := insertAt_deleteAt j
  right_inv p := by simp

lemma eq_insertAt_iff {A : Type*} (j : I) (v : A) (x : I → A)
    (a : Rest I j → A) : x = insertAt j v a ↔ x j = v ∧ deleteAt j x = a := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hv, ha⟩
    rw [← ha, ← hv, insertAt_deleteAt]

variable [Fintype I]

/-- Entrywise tensor power of the augmentation-ideal basis inclusion. -/
def localU (m : ℕ) (x : Fin (m+1)) (a : Fin m) : F :=
  Fin.cases 1 (fun i => if i = a then 1 else 0) x

/-- The matrix of the tensor power of the inclusion of the augmentation ideal. -/
def tensorT (I : Type*) [Fintype I] (m : ℕ) : Matrix (Ix I (m+1)) (Ix I m) F :=
  fun x a => ∏ i, localU m (x i) (a i)

/-- The tuple of successors of a tuple of labels. -/
def succTuple {J : Type*} (a : Ix J m) : Ix J (m+1) :=
  fun i => (a i).succ

@[simp] lemma localU_succ (i a : Fin m) :
    (localU m i.succ a : F) = if i = a then 1 else 0 := rfl

lemma tensorT_succ {J : Type*} [Fintype J] (a b : Ix J m) :
    (tensorT (F:=F) J m : Matrix _ _ F) (succTuple a) b = if a = b then 1 else 0 := by
  classical
  by_cases hab : a = b
  · subst b
    simp [tensorT, succTuple]
  · rw [ite_eq_right hab]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! h
      exact hab (funext h)
    unfold tensorT
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [succTuple, hi])

/-- The tensor power of the inclusion of the augmentation ideal has full rank. -/
theorem tensorT_full_rank : (tensorT I m : Matrix _ _ F).rank = Fintype.card (Ix I m) := by
  classical
  have hid : (tensorT I m : Matrix _ _ F).submatrix succTuple id = 1 := by
    ext a b
    simp [tensorT_succ, Matrix.one_apply]
  apply le_antisymm
  · exact Matrix.rank_le_card_width _
  · simpa only [hid, Matrix.rank_one] using
      Matrix.rank_submatrix_le (tensorT I m : Matrix _ _ F) succTuple id

/-- Selector matrix for a map of finite index sets (injectivity not needed). -/
noncomputable def selector {A B : Type*} (f : A → B) : Matrix B A F := by
  classical
  exact fun x a => if x = f a then 1 else 0

lemma selector_transpose_mul {A B C : Type*} [Fintype B]
    (f : A → B) (T : Matrix B C F) :
    (selector f).transpose * T = T.submatrix f id := by
  classical
  ext a c
  rw [Matrix.mul_apply]
  simp [selector, Matrix.transpose_apply, Matrix.submatrix_apply, ite_mul]

lemma selector_embed_apply {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B)
    (X : Matrix A A F) (x y : B) :
    (selector (F:=F) f * X * (selector (F:=F) f).transpose) x y =
      ∑ b, ∑ a, (if x = f a then 1 else 0) * X a b * (if y = f b then 1 else 0) := by
  classical
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply, selector]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> rfl

lemma selector_embed_at {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B)
    (hf : Function.Injective f) (X : Matrix A A F) (a b : A) :
    (selector (F:=F) f * X * (selector (F:=F) f).transpose) (f a) (f b) = X a b := by
  classical
  rw [selector_embed_apply]
  simp [hf.eq_iff, ite_mul, mul_ite]

/-- Lower-dimensional ambient lift, zero unless both tuples are all-successor. -/
noncomputable def liftLower {J : Type*} [Fintype J] [DecidableEq J]
    (X : Matrix (Ix J m) (Ix J m) F) : Matrix (Ix J (m+1)) (Ix J (m+1)) F :=
  selector (F:=F) (succTuple (J:=J) (m:=m)) * X *
    (selector (F:=F) (succTuple (J:=J) (m:=m))).transpose

/-- The restriction of the lift of a form is the form. -/
lemma restrict_liftLower {J : Type*} [Fintype J] [DecidableEq J]
    (X : Matrix (Ix J m) (Ix J m) F) :
    (tensorT (F:=F) J m : Matrix (Ix J (m+1)) (Ix J m) F).transpose * liftLower X *
      tensorT (F:=F) J m = X := by
  classical
  have hE : (selector succTuple : Matrix (Ix J (m+1)) (Ix J m) F).transpose *
      tensorT (F:=F) J m = 1 := by
    rw [selector_transpose_mul]
    ext a b
    simp [tensorT_succ, Matrix.one_apply]
  have hET : (tensorT (F:=F) J m : Matrix _ _ F).transpose *
      selector (F:=F) (succTuple (J:=J) (m:=m)) = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one]
      using congrArg Matrix.transpose hE
  unfold liftLower
  calc
    _ = ((tensorT (F:=F) J m : Matrix (Ix J (m+1)) (Ix J m) F).transpose *
          selector (F:=F) (succTuple (J:=J) (m:=m))) * X *
        ((selector (F:=F) (succTuple (J:=J) (m:=m))).transpose * tensorT (F:=F) J m) := by
      simp only [Matrix.mul_assoc]
    _ = X := by rw [hE, hET, Matrix.one_mul, Matrix.mul_one]

/-- Local restriction of the ambient label's elementary diagonal. -/
def diagForm (v : Fin (m+1)) (a b : Fin m) : F :=
  Fin.cases 1 (fun i => if a = i ∧ b = i then 1 else 0) v

lemma diagForm_eq_mul (v : Fin (m+1)) (a b : Fin m) :
    (diagForm v a b : F) = localU m v a * localU m v b := by
  refine Fin.cases ?_ (fun i => ?_) v
  · simp [diagForm, localU]
  · simp only [diagForm, Fin.cases_succ, localU_succ]
    by_cases ha : a = i <;> by_cases hb : b = i <;>
      simp [ha, hb, eq_comm]

/-- Families of forms `X_{j,v}` on the tuples without the coordinate `j`. -/
abbrev Family (I : Type*) (m : ℕ) (F : Type*) :=
  (j : I) → Fin (m+1) → Matrix (Ix (Rest I j) m) (Ix (Rest I j) m) F

/-- Families of ambient forms `Y_{j,v}` on the tuples without the coordinate `j`. -/
abbrev AmbientFamily (I : Type*) (m : ℕ) (F : Type*) :=
  (j : I) → Fin (m+1) → Matrix (Ix (Rest I j) (m+1)) (Ix (Rest I j) (m+1)) F

/-- The form `D_v(x j, y j) X(x', y')`, where `x', y'` are the tuples without the coordinate `j`. -/
def insertForm (j : I) (v : Fin (m+1))
    (X : Matrix (Ix (Rest I j) m) (Ix (Rest I j) m) F) :
    Matrix (Ix I m) (Ix I m) F :=
  fun x y => diagForm v (x j) (y j) * X (deleteAt j x) (deleteAt j y)

/-- The form `∑ j, ∑ v, D_v(x j, y j) X_{j,v}(x', y')` assembled from a family. -/
def assemble (X : Family I m F) : Matrix (Ix I m) (Ix I m) F :=
  fun x y => ∑ j, ∑ v, insertForm j v (X j v) x y

/-- The ambient form that is `Y(x', y')` if `x j = y j = v`, and zero otherwise. -/
def ambientInsert (j : I) (v : Fin (m+1))
    (Y : Matrix (Ix (Rest I j) (m+1)) (Ix (Rest I j) (m+1)) F) :
    Matrix (Ix I (m+1)) (Ix I (m+1)) F :=
  fun x y => if x j = v ∧ y j = v then Y (deleteAt j x) (deleteAt j y) else 0

/-- The ambient form assembled from a family of ambient forms. -/
def ambientAssemble (Y : AmbientFamily I m F) :
    Matrix (Ix I (m+1)) (Ix I (m+1)) F :=
  fun x y => ∑ j, ∑ v, ambientInsert j v (Y j v) x y

lemma selector_embed_insertAt (j : I) (v : Fin (m+1))
    (Y : Matrix (Ix (Rest I j) (m+1)) (Ix (Rest I j) (m+1)) F) :
    selector (F:=F) (insertAt j v) * Y * (selector (F:=F) (insertAt j v)).transpose =
      ambientInsert j v Y := by
  classical
  ext x y
  rw [selector_embed_apply]
  change (∑ b, ∑ a, (if x = insertAt j v a then 1 else 0) * Y a b *
    (if y = insertAt j v b then 1 else 0)) =
    if x j = v ∧ y j = v then Y (deleteAt j x) (deleteAt j y) else 0
  simp only [eq_insertAt_iff]
  by_cases hx : x j = v <;> by_cases hy : y j = v <;>
    simp [hx, hy, ite_mul, mul_ite]

lemma tensorT_insertAt (j : I) (v : Fin (m+1)) (a : Ix (Rest I j) (m+1))
    (x : Ix I m) :
    (tensorT (F:=F) I m) (insertAt j v a) x =
      localU m v (x j) * (tensorT (F:=F) (Rest I j) m) a (deleteAt j x) := by
  classical
  change (∏ i, localU m (insertAt j v a i) (x i)) =
    localU m v (x j) * ∏ i : Rest I j, localU m (a i) (x i.val)
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i => localU m (insertAt j v a i) (x i)) (Finset.mem_univ j)]
  simp only [insertAt_same]
  congr 1
  rw [Finset.prod_subtype (p := fun i : I => i ≠ j) (Finset.univ.erase j) (by simp)
    (fun i => localU m (insertAt j v a i) (x i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [insertAt_other]

lemma restrict_ambientInsert (j : I) (v : Fin (m+1))
    (Y : Matrix (Ix (Rest I j) (m+1)) (Ix (Rest I j) (m+1)) F) :
    (tensorT (F:=F) I m).transpose * ambientInsert j v Y * tensorT (F:=F) I m =
      insertForm j v ((tensorT (F:=F) (Rest I j) m).transpose * Y *
        tensorT (F:=F) (Rest I j) m) := by
  classical
  let R := (selector (F:=F) (insertAt j v)).transpose * tensorT (F:=F) I m
  have hR (a : Ix (Rest I j) (m+1)) (x : Ix I m) :
      R a x = localU m v (x j) * tensorT (F:=F) (Rest I j) m a (deleteAt j x) := by
    change ((selector (F:=F) (insertAt j v)).transpose * tensorT (F:=F) I m) a x = _
    rw [selector_transpose_mul]
    exact tensorT_insertAt j v a x
  rw [← selector_embed_insertAt]
  calc
    _ = R.transpose * (Y * R) := by
      simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = _ := by
      ext x y
      change (R.transpose * (Y * R)) x y =
        diagForm v (x j) (y j) *
          ((tensorT (F:=F) (Rest I j) m).transpose * Y *
            tensorT (F:=F) (Rest I j) m) (deleteAt j x) (deleteAt j y)
      rw [Matrix.mul_assoc]
      simp only [diagForm_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
        hR, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring

/-- Restrict an arbitrary family of ambient diagonal-coordinate forms. -/
theorem restrict_ambientAssemble (Y : AmbientFamily I m F) :
    (tensorT (F:=F) I m).transpose * ambientAssemble Y * tensorT (F:=F) I m =
      assemble (fun j v => (tensorT (F:=F) (Rest I j) m).transpose * Y j v *
        tensorT (F:=F) (Rest I j) m) := by
  classical
  have hA : ambientAssemble Y = ∑ j, ∑ v, ambientInsert j v (Y j v) := by
    ext x y
    simp [ambientAssemble, Matrix.sum_apply]
  rw [hA, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.sum_mul, restrict_ambientInsert]
  ext x y
  simp [assemble, Matrix.sum_apply]

/-- An explicit ambient lift of any decomposed form. -/
noncomputable def ambientLift (X : Family I m F) :
    Matrix (Ix I (m+1)) (Ix I (m+1)) F :=
  ambientAssemble (fun j v => liftLower (X j v))

/-- Every form assembled from diagonal forms is the restriction of its ambient lift. -/
theorem restrict_ambientLift (X : Family I m F) :
    (tensorT (F:=F) I m).transpose * ambientLift X * tensorT (F:=F) I m =
      assemble X := by
  rw [ambientLift, restrict_ambientAssemble]
  simp only [restrict_liftLower]

section Weighted
variable {K : Type*} [Field K]

/-- The product of the differences `t i (x i) - t i (y i)` over the coordinates `i ≠ j`. -/
def weightOther (j : I) (t : Rest I j → Fin (m+1) → K)
    (x y : Ix I (m+1)) : K :=
  ∏ i, (t i (x i.val) - t i (y i.val))

lemma weightOther_eq_erase (j : I) (t : Rest I j → Fin (m+1) → K)
    (T : I → Fin (m+1) → K)
    (ht : ∀ i, t i = T i.val) (x y : Ix I (m+1)) :
    weightOther j t x y = ∏ i ∈ Finset.univ.erase j, (T i (x i) - T i (y i)) := by
  classical
  unfold weightOther
  rw [Finset.prod_subtype (p := fun i : I => i ≠ j) (F := inferInstanceAs (Fintype (Rest I j)))
    (Finset.univ.erase j) (by simp) (fun i => T i (x i) - T i (y i))]
  simp only [ht]

/-- Applying all coordinate differences except j annihilates every other
diagonal-coordinate summand and keeps exactly the j-th diagonal blocks. -/
theorem weighted_isolation (f : F →+* K) (Y : AmbientFamily I m F)
    (j : I) (t : Rest I j → Fin (m+1) → K) (x y : Ix I (m+1)) :
    f (ambientAssemble Y x y) * weightOther j t x y =
      if x j = y j then f (Y j (x j) (deleteAt j x) (deleteAt j y)) * weightOther j t x y
      else 0 := by
  classical
  let w := weightOther j t x y
  have hterm (i : I) (hij : i ≠ j) :
      (∑ v, f (ambientInsert i v (Y i v) x y)) * w = 0 := by
    by_cases he : x i = y i
    · have hw : w = 0 := by
        unfold w weightOther
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨i, hij⟩ : Rest I j))
          (by simp [he])
      simp [hw]
    · have hz (v : Fin (m+1)) : ambientInsert i v (Y i v) x y = 0 := by
        have hn : ¬(x i = v ∧ y i = v) := fun h => he (h.1.trans h.2.symm)
        simp [ambientInsert, hn]
      simp [hz]
  change f (∑ i, ∑ v, ambientInsert i v (Y i v) x y) * w =
      if x j = y j then f (Y j (x j) (deleteAt j x) (deleteAt j y)) * w else 0
  rw [map_sum, Finset.sum_mul]
  simp only [map_sum]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun i _ hij => hterm i hij)]
  by_cases he : x j = y j
  · rw [ite_eq_left he]
    rw [Finset.sum_eq_single_of_mem (x j) (Finset.mem_univ _) (by
      intro v _ hv
      simp [ambientInsert, hv.symm])]
    simp [ambientInsert, he]
  · rw [ite_eq_right he]
    have hz (v : Fin (m+1)) : ambientInsert j v (Y j v) x y = 0 := by
      have hn : ¬(x j = v ∧ y j = v) := fun h => he (h.1.trans h.2.symm)
      simp [ambientInsert, hn]
    simp [hz]

/-- Tuple split, with the label second as in Mathlib's blockDiagonal. -/
def blockEquiv (j : I) : Ix I (m+1) ≃ Ix (Rest I j) (m+1) × Fin (m+1) :=
  (splitEquiv j).trans (Equiv.prodComm _ _)

/-- The blocks of the weighted ambient form, one for every label `v` at the coordinate `j`. -/
def weightedBlocks (f : F →+* K) (Y : AmbientFamily I m F)
    (j : I) (t : Rest I j → Fin (m+1) → K) (v : Fin (m+1)) :
    Matrix (Ix (Rest I j) (m+1)) (Ix (Rest I j) (m+1)) K :=
  fun x y => f (Y j v x y) * ∏ i, (t i (x i) - t i (y i))

/-- The ambient form multiplied by the differences in all coordinates but `j` is block diagonal,
with one block for every label at `j`. -/
theorem weighted_blockDiagonal (f : F →+* K) (Y : AmbientFamily I m F)
    (j : I) (t : Rest I j → Fin (m+1) → K) :
    (fun x y => f (ambientAssemble Y x y) * weightOther j t x y :
      Matrix (Ix I (m+1)) (Ix I (m+1)) K) =
    (Matrix.blockDiagonal (weightedBlocks f Y j t)).submatrix (blockEquiv j) (blockEquiv j) := by
  classical
  ext x y
  rw [weighted_isolation]
  simp [Matrix.blockDiagonal_apply, blockEquiv, splitEquiv, weightedBlocks, weightOther,
    deleteAt]

end Weighted

section Support

/-- Select a coordinate of equality, if any. -/
noncomputable def equalCoordinate (x y : Ix I (m+1)) : Option I :=
  if h : ∃ i, x i = y i then some (Classical.choose h) else none

omit [DecidableEq I] in
lemma equalCoordinate_spec (x y : Ix I (m+1)) (j : I)
    (h : equalCoordinate x y = some j) : x j = y j := by
  classical
  unfold equalCoordinate at h
  split at h
  · rename_i he
    have hh : Classical.choose he = j := Option.some.inj h
    rw [← hh]
    exact Classical.choose_spec he
  · simp at h

/-- Every ambient form supported on pairs of tuples agreeing in at least
one coordinate is a sum of ambient diagonal-coordinate forms. -/
theorem ambient_supported_decomposition
    (D : Matrix (Ix I (m+1)) (Ix I (m+1)) F)
    (hD : ∀ x y, (∀ i, x i ≠ y i) → D x y = 0) :
    ∃ Y : AmbientFamily I m F, ambientAssemble Y = D := by
  classical
  let Y : AmbientFamily I m F := fun j v a b =>
    if equalCoordinate (insertAt j v a) (insertAt j v b) = some j
    then D (insertAt j v a) (insertAt j v b) else 0
  refine ⟨Y, ?_⟩
  ext x y
  have hsum (j : I) :
      (∑ v, ambientInsert j v (Y j v) x y) =
        if equalCoordinate x y = some j then D x y else 0 := by
    by_cases he : x j = y j
    · rw [Finset.sum_eq_single_of_mem (x j) (Finset.mem_univ _) (by
        intro v _ hv
        simp [ambientInsert, hv.symm])]
      have h1 : insertAt j (x j) (deleteAt j x) = x := insertAt_deleteAt j x
      have h2 : insertAt j (x j) (deleteAt j y) = y := by rw [he, insertAt_deleteAt]
      unfold ambientInsert
      rw [ite_eq_left (show x j = x j ∧ y j = x j from ⟨rfl, he.symm⟩)]
      dsimp only [Y]
      rw [h1, h2]
    · have hn : equalCoordinate x y ≠ some j :=
        fun hh => he (equalCoordinate_spec x y j hh)
      rw [ite_eq_right hn]
      have hz (v : Fin (m+1)) : ambientInsert j v (Y j v) x y = 0 := by
        have hn' : ¬(x j = v ∧ y j = v) := fun h => he (h.1.trans h.2.symm)
        simp [ambientInsert, hn']
      simp [hz]
  change (∑ j, ∑ v, ambientInsert j v (Y j v) x y) = D x y
  simp only [hsum]
  by_cases he : ∃ i, x i = y i
  · have hc : equalCoordinate x y = some (Classical.choose he) := by
      simp [equalCoordinate, he]
    simp [hc]
  · have hc : equalCoordinate x y = none := by simp [equalCoordinate, he]
    rw [hD x y (fun i hh => he ⟨i, hh⟩)]
    simp [hc]

/-- Restriction of a supported ambient form has a diagonal-coordinate
decomposition, even after extending the coefficient field. -/
theorem restrict_supported_decomposition
    (D : Matrix (Ix I (m+1)) (Ix I (m+1)) F)
    (hD : ∀ x y, (∀ i, x i ≠ y i) → D x y = 0) :
    ∃ X : Family I m F,
      (tensorT (F:=F) I m).transpose * D * tensorT (F:=F) I m = assemble X := by
  obtain ⟨Y, hY⟩ := ambient_supported_decomposition D hD
  rw [← hY, restrict_ambientAssemble]
  exact ⟨_, rfl⟩

end Support

section Scalar
variable {K : Type*} [Field K]

lemma localU_map (f : F →+* K) (v : Fin (m+1)) (a : Fin m) :
    f (localU m v a : F) = (localU m v a : K) := by
  refine Fin.cases ?_ (fun i => ?_) v
  · simp [localU]
  · simp [localU_succ, apply_ite]

/-- Field homomorphisms map `tensorT` to `tensorT`. -/
theorem tensorT_map {J : Type*} [Fintype J] (f : F →+* K) :
    (tensorT (F:=F) J m).map f = tensorT (F:=K) J m := by
  ext x y
  simp [tensorT, map_prod, localU_map f]

lemma selector_map {A B : Type*} (f : F →+* K) (g : A → B) :
    (selector (F:=F) g).map f = selector (F:=K) g := by
  classical
  ext x a
  by_cases h : x = g a <;> simp [selector, h]

/-- The lift commutes with field homomorphisms. -/
theorem liftLower_map {J : Type*} [Fintype J] [DecidableEq J]
    (f : F →+* K) (X : Matrix (Ix J m) (Ix J m) F) :
    (liftLower X).map f = liftLower (X.map f) := by
  simp only [liftLower, Matrix.map_mul, selector_map]
  have hh : ((selector (F:=F) (succTuple (J:=J) (m:=m))).transpose).map f =
      (selector (F:=K) (succTuple (J:=J) (m:=m))).transpose := by
    ext y x
    change f ((selector (F:=F) succTuple) x y) = (selector (F:=K) succTuple) x y
    exact congrFun (congrFun (selector_map f (succTuple (J:=J) (m:=m))) x) y
  rw [hh]

end Scalar
end TopComb.Heawood.AmbientLift
