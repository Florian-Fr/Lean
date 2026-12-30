module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic

/-!
# Octahedra of labels and the decomposition of independent forms

Let `m` be a natural number. A label pair is an ordered pair of elements of `Fin (m+1)`, and an
octahedron of dimension `d` is a `d`-tuple of label pairs. A bilinear form `B` on the tensor power
`(F^m)^{⊗d}`, given by its matrix indexed by `Fin d → Fin m`, is evaluated on pairs of
octahedra through the vectors `e_a - e_b` (with `e_0 = 0`) of the label pairs. Here `F` is a
field of characteristic two.

* `TopComb.Heawood.Geometric.independent`: `B` vanishes on all pairs of octahedra that are
  disjoint in every coordinate.
* `TopComb.Heawood.Geometric.independent_hasDecomp`,
  `TopComb.Heawood.Geometric.independent_deletedDecomp`: for `m ≥ 3` such a form is a sum
  `∑ j, ∑ v, D_v(x j, y j) X_{j,v}(x, y)` of the diagonal forms `D_v` in one coordinate times
  forms that do not depend on this coordinate.
* `TopComb.Heawood.Geometric.local_decomposition`: the case `d = 1`.
-/

@[expose] public section

namespace TopComb.Heawood.Geometric

open scoped BigOperators
open Matrix

variable {F : Type*} [Field F] [CharP F 2]

/-- An ordered pair of labels in `Fin (m+1)`. -/
abbrev LabelPair (m : ℕ) := Fin (m+1) × Fin (m+1)
/-- A tuple of basic labels `1, ..., m`, written as elements of `Fin m`. -/
abbrev Idx (d m : ℕ) := Fin d → Fin m
/-- An octahedron of dimension `d`: a `d`-tuple of label pairs. -/
abbrev Oct (d m : ℕ) := Fin d → LabelPair m
/-- A bilinear form on the tensor power `(F^m)^{⊗d}`, given by its matrix. -/
abbrev Sq (d m : ℕ) (F : Type*) := Matrix (Idx d m) (Idx d m) F

/-- Two label pairs are disjoint if no label of the first one is a label of the second one. -/
def disjoint {m : ℕ} (p q : LabelPair m) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- The vector of a label: `e_a` for `a ≥ 1`, and zero for `a = 0`. -/
def labelVec {m : ℕ} (a : Fin (m+1)) (i : Fin m) : F :=
  if a = i.succ then 1 else 0

/-- The vector `e_a + e_b` of a label pair `(a, b)`, which is `e_a - e_b` in characteristic two. -/
def pairVec {m : ℕ} (p : LabelPair m) (i : Fin m) : F :=
  labelVec p.1 i + labelVec p.2 i

/-- The basic label pair `(0, i + 1)`. -/
def basisPair {m : ℕ} (i : Fin m) : LabelPair m := (0,i.succ)

omit [CharP F 2] in
@[simp] theorem pairVec_basis {m : ℕ} (i j : Fin m) :
    pairVec (F:=F) (basisPair i) j = if i = j then 1 else 0 := by
  simp [pairVec, basisPair, labelVec, Fin.succ_inj, Ne.symm (Fin.succ_ne_zero j)]

omit [CharP F 2] in
@[simp] theorem pairVec_succ_succ {m : ℕ} (a b j : Fin m) :
    pairVec (F:=F) (a.succ,b.succ) j =
      (if a = j then 1 else 0) + (if b = j then 1 else 0) := by
  simp [pairVec, labelVec, Fin.succ_inj]

/-- The vectors of label pairs are additive: `(a, b) + (b, c) = (a, c)`. -/
theorem pairVec_additive {m : ℕ} (a b c : Fin (m+1)) (i : Fin m) :
    pairVec (F:=F) (a,b) i + pairVec (b,c) i = pairVec (a,c) i := by
  unfold pairVec
  calc
    labelVec a i + labelVec b i + (labelVec b i + labelVec c i)
      = labelVec a i + (labelVec b i + labelVec b i) + labelVec c i := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- The coordinates of the tensor product of the vectors of the label pairs of an octahedron. -/
def octVec {d m : ℕ} (P : Oct d m) (x : Idx d m) : F :=
  ∏ j, pairVec (P j) (x j)

/-- The octahedron of basic label pairs of a tuple of labels. -/
def basisOct {d m : ℕ} (x : Idx d m) : Oct d m :=
  fun j => basisPair (x j)

omit [CharP F 2] in
@[simp] theorem octVec_basis {d m : ℕ} (x y : Idx d m) :
    octVec (F:=F) (basisOct x) y = if x = y then 1 else 0 := by
  classical
  by_cases h : x = y
  · subst y
    simp [octVec, basisOct]
  · have he : ∃ j, x j ≠ y j := by
      by_contra! h'
      exact h (funext h')
    obtain ⟨j,hj⟩ := he
    unfold octVec basisOct
    rw [show (if x = y then (1:F) else 0) = 0 by simp [h], Finset.prod_eq_zero (Finset.mem_univ j)]
    simp [hj]

/-- The value of a bilinear form on `F^m` on the vectors of two label pairs. -/
def localEval {m : ℕ} (A : Matrix (Fin m) (Fin m) F)
    (p q : LabelPair m) : F :=
  ∑ i, ∑ j, pairVec p i * A i j * pairVec q j

/-- The value of a form on the tensor products of the vectors of two octahedra. -/
def eval {d m : ℕ} (B : Sq d m F) (P Q : Oct d m) : F :=
  ∑ x, ∑ y, octVec P x * B x y * octVec Q y

/-- A form is independent if it vanishes on all pairs of octahedra that are disjoint in every
coordinate. -/
def independent {d m : ℕ} (B : Sq d m F) : Prop :=
  ∀ P Q, (∀ j, disjoint (P j) (Q j)) → eval B P Q = 0

/-- A bilinear form on `F^m` is independent if it vanishes on all pairs of disjoint label pairs. -/
def localInd {m : ℕ} (A : Matrix (Fin m) (Fin m) F) : Prop :=
  ∀ p q, disjoint p q → localEval A p q = 0

omit [CharP F 2] in
@[simp] theorem localEval_basis_basis {m : ℕ} (A : Matrix (Fin m) (Fin m) F)
    (i j : Fin m) : localEval A (basisPair i) (basisPair j) = A i j := by
  simp [localEval, mul_ite, ite_mul,  Finset.sum_ite_eq]

omit [CharP F 2] in
theorem localEval_basis_succ {m : ℕ} (A : Matrix (Fin m) (Fin m) F)
    (i j k : Fin m) :
    localEval A (basisPair i) (j.succ,k.succ) = A i j + A i k := by
  simp [localEval, mul_add, mul_ite, ite_mul,
    Finset.sum_add_distrib,  Finset.sum_ite_eq]

omit [CharP F 2] in
theorem localEval_succ_basis {m : ℕ} (A : Matrix (Fin m) (Fin m) F)
    (i j k : Fin m) :
    localEval A (i.succ,j.succ) (basisPair k) = A i k + A j k := by
  simp [localEval, add_mul, mul_ite, ite_mul,
    Finset.sum_add_distrib,  Finset.sum_ite_eq]

theorem row_constant {m : ℕ} {A : Matrix (Fin m) (Fin m) F}
    (h : localInd A) {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) :
    A i j = A i k := by
  have hd : disjoint (basisPair i) (j.succ,k.succ) := by
    simp [disjoint,basisPair,hij,hik, Fin.succ_inj, Ne.symm (Fin.succ_ne_zero j),
      Ne.symm (Fin.succ_ne_zero k)]
  have hz := h _ _ hd
  rw [localEval_basis_succ, CharTwo.add_eq_zero] at hz
  exact hz

theorem col_constant {m : ℕ} {A : Matrix (Fin m) (Fin m) F}
    (h : localInd A) {i j k : Fin m} (hik : i ≠ k) (hjk : j ≠ k) :
    A i k = A j k := by
  have hd : disjoint (i.succ,j.succ) (basisPair k) := by
    simp [disjoint,basisPair,hik,hjk,Fin.succ_inj]
  have hz := h _ _ hd
  rw [localEval_succ_basis, CharTwo.add_eq_zero] at hz
  exact hz

theorem third_index {m : ℕ} (hm : 3 ≤ m) (a b : Fin m) :
    ∃ c : Fin m, c ≠ a ∧ c ≠ b := by
  classical
  by_contra! h
  have hs : (Finset.univ : Finset (Fin m)) ⊆ {a,b} := by
    intro c _
    by_cases hc : c = a
    · simp [hc]
    · simp [h c hc]
  have hc := Finset.card_le_card hs
  rw [Finset.card_univ,Fintype.card_fin] at hc
  have hb : ({a,b} : Finset (Fin m)).card ≤ 2 := by
    calc
      _ ≤ ({b} : Finset (Fin m)).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  omega

theorem offdiag_constant {m : ℕ} (hm : 3 ≤ m)
    {A : Matrix (Fin m) (Fin m) F} (h : localInd A)
    {i j p q : Fin m} (hij : i ≠ j) (hpq : p ≠ q) :
    A i j = A p q := by
  by_cases hip : i = p
  · subst p
    exact row_constant h hij hpq
  by_cases hpj : p = j
  · obtain ⟨k,hki,hkp⟩ := third_index hm i p
    exact (row_constant h hij hki.symm).trans
      ((col_constant h hki.symm hkp.symm).trans (row_constant h hkp.symm hpq))
  · exact (col_constant h hij hpj).trans (row_constant h hpj hpq)

/-- The diagonal forms on `F^m`: the all-ones form for `v = 0`, and `e_k ⊗ e_k` for `v = k + 1`. -/
def diagForm {m : ℕ} (v : Fin (m+1)) (i j : Fin m) : F :=
  Fin.cases 1 (fun k => if i = k ∧ j = k then 1 else 0) v

/-- The coefficients of a local form in the diagonal forms, relative to the labels `a` and `b`. -/
def coeff {m : ℕ} (a b : Fin m) (A : Matrix (Fin m) (Fin m) F)
    (v : Fin (m+1)) : F :=
  Fin.cases (A a b) (fun k => A k k + A a b) v

theorem sum_diagForm_coeff {m : ℕ} (a b i j : Fin m)
    (A : Matrix (Fin m) (Fin m) F) :
    ∑ v : Fin (m+1), diagForm (F:=F) v i j * coeff a b A v =
      if i = j then A i j else A a b := by
  rw [Fin.sum_univ_succ]
  by_cases hij : i = j
  · subst j
    simp [diagForm,coeff,CharTwo.add_cancel_left,add_comm]
  · have hh : ∀ k : Fin m, ¬ (i = k ∧ j = k) := by
      intro k ⟨h1,h2⟩
      exact hij (h1.trans h2.symm)
    simp [diagForm,coeff,hij,hh]

/-- For `m ≥ 3`, an independent bilinear form on `F^m` is a combination of the diagonal forms. -/
theorem local_decomposition {m : ℕ} (hm : 3 ≤ m)
    {A : Matrix (Fin m) (Fin m) F} (h : localInd A)
    (a b : Fin m) (hab : a ≠ b) (i j : Fin m) :
    A i j = ∑ v : Fin (m+1), diagForm v i j * coeff a b A v := by
  rw [sum_diagForm_coeff]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij,offdiag_constant hm h hij hab]

omit [CharP F 2] in
@[simp] theorem eval_basis_basis {d m : ℕ} (B : Sq d m F) (x y : Idx d m) :
    eval B (basisOct x) (basisOct y) = B x y := by
  simp [eval,ite_mul,mul_ite,Finset.sum_ite_eq]

/-- The form in the last `d` coordinates obtained by fixing the labels `i` and `j` in the first one.
-/
def slice {d m : ℕ} (B : Sq (d+1) m F) (i j : Fin m) : Sq d m F :=
  fun x y => B (Fin.cons i x) (Fin.cons j y)

/-- The matrix of values of the slices of a form on a fixed pair of octahedra. -/
def tailMat {d m : ℕ} (B : Sq (d+1) m F) (P Q : Oct d m) :
    Matrix (Fin m) (Fin m) F :=
  fun i j => eval (slice B i j) P Q

omit [CharP F 2] in
@[simp] theorem octVec_cons {d m : ℕ} (p : LabelPair m) (P : Oct d m)
    (i : Fin m) (x : Idx d m) :
    octVec (F:=F) (Fin.cons p P) (Fin.cons i x) =
      pairVec p i * octVec P x := by
  simp [octVec,Fin.prod_univ_succ]

theorem sum_pi_succ {d m : ℕ} {G : Type*} [AddCommMonoid G]
    (f : Idx (d+1) m → G) :
    ∑ x, f x = ∑ i : Fin m, ∑ y : Idx d m, f (Fin.cons i y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Fin m)).sum_comp f]
  rw [Fintype.sum_prod_type]
  rfl

omit [CharP F 2] in
theorem eval_cons {d m : ℕ} (B : Sq (d+1) m F)
    (p q : LabelPair m) (P Q : Oct d m) :
    eval B (Fin.cons p P) (Fin.cons q Q) =
      localEval (tailMat B P Q) p q := by
  unfold eval localEval tailMat slice
  rw [sum_pi_succ]
  simp_rw [show ∀ (i : Fin m) (x : Idx d m),
      (∑ y : Idx (d+1) m, octVec (Fin.cons p P) (Fin.cons i x) *
        B (Fin.cons i x) y * octVec (Fin.cons q Q) y) =
      ∑ j : Fin m, ∑ y : Idx d m,
        octVec (Fin.cons p P) (Fin.cons i x) *
          B (Fin.cons i x) (Fin.cons j y) * octVec (Fin.cons q Q) (Fin.cons j y)
    from fun i x => sum_pi_succ _]
  simp only [octVec_cons]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  unfold eval
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

omit [CharP F 2] in
theorem tailMat_localInd {d m : ℕ} {B : Sq (d+1) m F}
    (h : independent B) (P Q : Oct d m)
    (hd : ∀ k, disjoint (P k) (Q k)) : localInd (tailMat B P Q) := by
  intro p q hpq
  rw [← eval_cons]
  apply h
  intro k
  refine Fin.cases ?_ (fun l => ?_) k
  · simpa using hpq
  · simpa using hd l

omit [CharP F 2] in
theorem eval_add {d m : ℕ} (B C : Sq d m F) (P Q : Oct d m) :
    eval (B+C) P Q = eval B P Q + eval C P Q := by
  simp [eval,Matrix.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

omit [CharP F 2] in
@[simp] theorem eval_zero {d m : ℕ} (P Q : Oct d m) :
    eval (0 : Sq d m F) P Q = 0 := by
  simp [eval]

/-- Replace the first labels by `a` and `b` in all entries whose first labels differ. -/
def proj {d m : ℕ} (a b : Fin m) (B : Sq (d+1) m F) :
    Sq (d+1) m F :=
  fun x y => if x 0 = y 0 then B x y
    else B (Fin.cons a (fun k => x k.succ)) (Fin.cons b (fun k => y k.succ))

omit [Field F] [CharP F 2] in
theorem slice_proj {d m : ℕ} (a b i j : Fin m) (B : Sq (d+1) m F) :
    slice (proj a b B) i j = if i = j then slice B i j else slice B a b := by
  ext x y
  by_cases hij : i = j <;> simp [slice,proj,hij]

omit [CharP F 2] in
theorem slice_add {d m : ℕ} (B C : Sq (d+1) m F) (i j : Fin m) :
    slice (B+C) i j = slice B i j + slice C i j := by
  rfl

theorem residual_slice_ind {d m : ℕ} (hm : 3 ≤ m)
    {B : Sq (d+1) m F} (h : independent B)
    (a b : Fin m) (hab : a ≠ b) (i j : Fin m) :
    independent (slice (B+proj a b B) i j) := by
  intro P Q hd
  rw [slice_add,slice_proj,eval_add]
  by_cases hij : i = j
  · simp [hij,CharTwo.add_self_eq_zero]
  · rw [show (if i = j then slice B i j else slice B a b) = slice B a b by simp [hij]]
    exact (CharTwo.add_eq_zero).2
      (offdiag_constant hm (tailMat_localInd h P Q hd) hij hab)

theorem eta_fin_succ {d m : ℕ} (x : Idx (d+1) m) :
    Fin.cons (x 0) (fun k => x k.succ) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- A decomposition whose coefficient at position j ignores the j-th
row and column labels. This is exactly the sum of factor ideals I_d. -/
def HasDecomp {d m : ℕ} (B : Sq d m F) : Prop :=
  ∃ X : Fin d → Fin (m+1) → Sq d m F,
    (∀ j v x y x' y',
      (∀ i, i ≠ j → x i = x' i) →
      (∀ i, i ≠ j → y i = y' i) →
      X j v x y = X j v x' y') ∧
    ∀ x y, B x y = ∑ j, ∑ v, diagForm v (x j) (y j) * X j v x y

/-- For `m ≥ 3`, every independent form has a decomposition into diagonal forms. -/
theorem independent_hasDecomp {m : ℕ} (hm : 3 ≤ m)
    (a b : Fin m) (hab : a ≠ b) :
    ∀ {d : ℕ} (B : Sq d m F), independent B → HasDecomp B := by
  intro d
  induction d with
  | zero =>
    intro B h
    refine ⟨fun j => Fin.elim0 j, ?_, ?_⟩
    · intro j
      exact Fin.elim0 j
    · intro x y
      have hz := h (basisOct x) (basisOct y) (fun j => Fin.elim0 j)
      simpa using hz
  | succ d ih =>
    intro B h
    let R := B + proj a b B
    have hR : ∀ i j : Fin m, independent (slice R i j) :=
      residual_slice_ind hm h a b hab
    have hdec : ∀ i j : Fin m, HasDecomp (slice R i j) :=
      fun i j => ih _ (hR i j)
    choose X hX using hdec
    let Y : Fin (d+1) → Fin (m+1) → Sq (d+1) m F :=
      Fin.cases
        (fun v x y =>
          coeff a b (fun i j => B (Fin.cons i (fun k => x k.succ))
            (Fin.cons j (fun k => y k.succ))) v)
        (fun k v x y => X (x 0) (y 0) k v
          (fun l => x l.succ) (fun l => y l.succ))
    refine ⟨Y, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · intro v x y x' y' hx hy
        have ex : (fun l : Fin d => x l.succ) = fun l => x' l.succ := by
          funext l
          exact hx _ (Fin.succ_ne_zero l)
        have ey : (fun l : Fin d => y l.succ) = fun l => y' l.succ := by
          funext l
          exact hy _ (Fin.succ_ne_zero l)
        change coeff a b (fun i j => B (Fin.cons i (fun l => x l.succ))
            (Fin.cons j (fun l => y l.succ))) v =
          coeff a b (fun i j => B (Fin.cons i (fun l => x' l.succ))
            (Fin.cons j (fun l => y' l.succ))) v
        rw [ex,ey]
      · intro v x y x' y' hx hy
        have ex0 := hx 0 (Ne.symm (Fin.succ_ne_zero k))
        have ey0 := hy 0 (Ne.symm (Fin.succ_ne_zero k))
        change X (x 0) (y 0) k v (fun l => x l.succ) (fun l => y l.succ) =
          X (x' 0) (y' 0) k v (fun l => x' l.succ) (fun l => y' l.succ)
        rw [← ex0,← ey0]
        exact (hX (x 0) (y 0)).1 k v _ _ _ _
          (fun l hl => hx _ (fun he => hl (Fin.succ_inj.mp he)))
          (fun l hl => hy _ (fun he => hl (Fin.succ_inj.mp he)))
    · intro x y
      rw [Fin.sum_univ_succ]
      let A : Matrix (Fin m) (Fin m) F :=
        fun i j => B (Fin.cons i (fun k => x k.succ)) (Fin.cons j (fun k => y k.succ))
      change B x y = (∑ v, diagForm v (x 0) (y 0) * coeff a b A v) +
        ∑ k : Fin d, ∑ v, diagForm v (x k.succ) (y k.succ) *
          X (x 0) (y 0) k v (fun l => x l.succ) (fun l => y l.succ)
      have hp :
          (∑ v : Fin (m+1), diagForm v (x 0) (y 0) *
            coeff a b A v) = proj a b B x y := by
        rw [sum_diagForm_coeff]
        simp [A,proj,eta_fin_succ]
      rw [hp]
      have hr := (hX (x 0) (y 0)).2 (fun k => x k.succ) (fun k => y k.succ)
      simp only [slice,eta_fin_succ] at hr
      rw [← hr]
      change B x y = proj a b B x y + (B x y + proj a b B x y)
      rw [add_comm (B x y) (proj a b B x y),← add_assoc,
        CharTwo.add_self_eq_zero,zero_add]

/-- Coefficients expressed on the actual deleted-coordinate type. -/
abbrev Without {d : ℕ} (j : Fin d) := {i : Fin d // i ≠ j}
/-- The tuples of labels indexed by the coordinates other than `j`. -/
abbrev DeletedIdx {d : ℕ} (j : Fin d) (m : ℕ) := Without j → Fin m

/-- Forget the coordinate `j` of a tuple. -/
def restrictAt {d m : ℕ} (j : Fin d) (x : Idx d m) : DeletedIdx j m :=
  fun i => x i.val

/-- Insert the label `a` at the coordinate `j` of a tuple. -/
def extendAt {d m : ℕ} (j : Fin d) (a : Fin m) (x : DeletedIdx j m) : Idx d m :=
  fun i => if h : i = j then a else x ⟨i,h⟩

@[simp] theorem extendAt_self {d m : ℕ} (j : Fin d) (a : Fin m)
    (x : DeletedIdx j m) : extendAt j a x j = a := by simp [extendAt]

@[simp] theorem extendAt_ne {d m : ℕ} (j : Fin d) (a : Fin m)
    (x : DeletedIdx j m) (i : Fin d) (h : i ≠ j) :
    extendAt j a x i = x ⟨i,h⟩ := by simp [extendAt,h]

/-- A decomposition `B x y = ∑ j, ∑ v, D_v(x j, y j) X_{j,v}(x', y')` into diagonal forms with
coefficients on the tuples `x', y'` without the coordinate `j`. -/
def HasDeletedDecomp {d m : ℕ} (B : Sq d m F) : Prop :=
  ∃ X : (j : Fin d) → Fin (m+1) → Matrix (DeletedIdx j m) (DeletedIdx j m) F,
  ∀ x y, B x y = ∑ j, ∑ v, diagForm v (x j) (y j) *
    X j v (restrictAt j x) (restrictAt j y)

omit [CharP F 2] in
theorem hasDecomp_to_deleted {d m : ℕ} {B : Sq d m F} (h : HasDecomp B)
    (a : Fin m) : HasDeletedDecomp B := by
  obtain ⟨X,hXi,hX⟩ := h
  refine ⟨fun j v x y => X j v (extendAt j a x) (extendAt j a y), ?_⟩
  intro x y
  rw [hX x y]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  exact hXi j v _ _ _ _ (fun i hi => by simp [restrictAt,hi])
    (fun i hi => by simp [restrictAt,hi])

/-- For `m ≥ 3`, every independent form has a decomposition into diagonal forms with coefficients on
the tuples without the coordinate of the diagonal form. -/
theorem independent_deletedDecomp {d m : ℕ} (hm : 3 ≤ m)
    {B : Sq d m F} (h : independent B) :
    HasDeletedDecomp B := by
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h'
    have := congrArg Fin.val h'
    simp [a,b] at this
  exact hasDecomp_to_deleted (independent_hasDecomp hm a b hab B h) a

end TopComb.Heawood.Geometric
