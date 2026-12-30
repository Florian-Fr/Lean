module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic

/-!
# Extraction of lower-dimensional admissible forms

Let `I` be a finite set and `X` a family of forms `X_{j,v}` on `(Fin m)^I`, indexed by
`j ∈ I` and `v ∈ Fin (m+1)`, such that `X_{j,v}` does not depend on the coordinate `j`. The
form `B = ∑ j, ∑ v, D_v(x j, y j) X_{j,v}(x, y)` is assembled from the diagonal forms `D_v`.
Over a field of characteristic two:

* `TopComb.Heawood.LowerExtraction.lower_completed`: if `B` is symmetric and every partial
  symmetrization over all coordinates but one is the product form, then for every `j` and `v`
  and every completion `Z = X_{j,v} + (assembled form)` on the coordinates other than `j`, the
  symmetrization of `Z` is independent and its partial symmetrizations are product forms.
* `TopComb.Heawood.LowerExtraction.local_independence`,
  `TopComb.Heawood.LowerExtraction.symSum_kill`,
  `TopComb.Heawood.LowerExtraction.lower_independent`: the steps of the proof.
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace TopComb.Heawood.LowerExtraction
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {m : ℕ}

/-- Tuples of labels in `Fin m` indexed by `I`. -/
abbrev Ix (I : Type*) (m : ℕ) := I → Fin m
/-- The elements of `I` other than `j`. -/
abbrev Rest (I : Type*) (j : I) := {i : I // i ≠ j}

/-- The diagonal forms on `K^m`: the all-ones form for `v = 0`, and `e_k ⊗ e_k` for `v = k + 1`. -/
def diagForm (v : Fin (m+1)) (a b : Fin m) : K :=
  Fin.cases 1 (fun i => if a=i ∧ b=i then 1 else 0) v

/-- The form with zeros on the diagonal and ones elsewhere. -/
def offdiag (a b : Fin m) : K := if a=b then 0 else 1

@[simp] theorem diagForm_zero (a b : Fin m) :
    diagForm (K:=K) (0 : Fin (m+1)) a b=1 := rfl

@[simp] theorem diagForm_succ (v a b : Fin m) :
    diagForm (K:=K) v.succ a b=(if a=v ∧ b=v then 1 else 0) := rfl

theorem charTwoAdd [CharP K 2] (x : K) : x+x=0 := by
  have h : (2:K)=0 := by exact CharP.cast_eq_zero K 2
  calc
    x+x = 2*x := (two_mul x).symm
    _ = 0 := by rw [h,zero_mul]

theorem local_sum [CharP K 2] (a b : Fin m) :
    (∑ v : Fin (m+1), diagForm (K:=K) v a b)=offdiag (K:=K) a b := by
  classical
  rw [Fin.sum_univ_succ]
  simp only [diagForm_zero,diagForm_succ,offdiag]
  by_cases h : a=b
  · subst b
    simp only [and_self,ite_true]
    have hh : (∑ v : Fin m, if a=v then (1:K) else 0)=1 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [hh,charTwoAdd]
  · have hh : ∀ v : Fin m, ¬(a=v ∧ b=v) := fun v hv => h (hv.1.trans hv.2.symm)
    simp [h,hh]

/-- For `m ≥ 2` the diagonal forms on `K^m` are linearly independent. -/
theorem local_independence (hm : 2≤m) (a : Fin (m+1) → K)
    (h : ∀ x y : Fin m, ∑ v : Fin (m+1), diagForm (K:=K) v x y * a v = 0) :
    ∀ v,a v=0 := by
  classical
  let x : Fin m := ⟨0,by omega⟩
  let y : Fin m := ⟨1,by omega⟩
  have hxy : x≠y := by intro he; have := congrArg Fin.val he; simp [x,y] at this
  have ha0 := h x y
  rw [Fin.sum_univ_succ] at ha0
  simp only [diagForm_zero,one_mul,diagForm_succ] at ha0
  have hnone : ∀ v : Fin m, ¬(x=v ∧ y=v) := fun v h => hxy (h.1.trans h.2.symm)
  simp [hnone] at ha0
  intro v
  refine Fin.cases ha0 (fun u => ?_) v
  have hu := h u u
  rw [Fin.sum_univ_succ] at hu
  simp only [diagForm_zero,one_mul,diagForm_succ,and_self] at hu
  have hs : (∑ i : Fin m, (if u=i then (1:K) else 0)*a i.succ)=a u.succ := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  rw [ha0,hs,zero_add] at hu
  exact hu

/-- Forget the coordinate `j` of a tuple. -/
def deleteAt (j : I) (x : Ix I m) : Ix (Rest I j) m := fun i => x i.val

/-- Insert the label `a` at the coordinate `j` of a tuple. -/
def insertAt (j : I) (a : Fin m) (x : Ix (Rest I j) m) : Ix I m :=
  fun i => if hi:i=j then a else x ⟨i,hi⟩

omit [Fintype I] in
@[simp] theorem insertAt_same (j : I) (a : Fin m) (x : Ix (Rest I j) m) :
    insertAt j a x j=a := by simp [insertAt]

omit [Fintype I] in
@[simp] theorem delete_insert (j : I) (a : Fin m) (x : Ix (Rest I j) m) :
    deleteAt j (insertAt j a x)=x := by
  funext i
  simp [deleteAt,insertAt,i.property]

/-- The tuple that agrees with `y` on `s` and with `x` outside `s`. -/
def swapRow (s : Finset I) (x y : Ix I m) : Ix I m :=
    fun i => if i∈s then y i else x i

/-- The partial symmetrization of `B` over the subsets of `S`. -/
def symSum (S : Finset I) (B : Matrix (Ix I m) (Ix I m) K) (x y : Ix I m) : K :=
    ∑ s∈S.powerset, B (swapRow s x y) (swapRow s y x)

/-- The form `D_v(x j, y j) X(x', y')`, where `x', y'` are the tuples without the coordinate `j`. -/
def insertForm (j : I) (v : Fin (m+1))
    (X : Matrix (Ix (Rest I j) m) (Ix (Rest I j) m) K) :
    Matrix (Ix I m) (Ix I m) K :=
  fun x y => diagForm (K:=K) v (x j) (y j) * X (deleteAt j x) (deleteAt j y)

theorem diagForm_symm (v : Fin (m+1)) (a b : Fin m) :
    diagForm (K:=K) v a b = diagForm (K:=K) v b a := by
  refine Fin.cases rfl (fun i => ?_) v
  simp only [diagForm_succ]
  simp [and_comm]

omit [Fintype I] in
/-- In characteristic two, a partial symmetrization over a set containing `j` annihilates every form
inserted at `j`. -/
theorem symSum_kill [CharP K 2] (S : Finset I) (j : I) (hj:j∈S) (v : Fin (m+1))
    (X : Matrix (Ix (Rest I j) m) (Ix (Rest I j) m) K) (x y : Ix I m) :
    symSum S (insertForm j v X) x y = 0 := by
  classical
  let T := S.erase j
  have he : insert j T=S := Finset.insert_erase hj
  have hT : j∉T := by simp [T]
  unfold symSum
  rw [←he,Finset.sum_powerset_insert hT]
  have hterms : ∀ s∈T.powerset,
      insertForm j v X (swapRow s x y) (swapRow s y x) =
      insertForm j v X (swapRow (insert j s) x y) (swapRow (insert j s) y x) := by
    intro s hs
    have hjs : j∉s := fun h => hT ((Finset.mem_powerset.mp hs) h)
    have hd (a b : Ix I m) :
        deleteAt j (swapRow (insert j s) a b)=deleteAt j (swapRow s a b) := by
      funext i
      simp [deleteAt,swapRow,i.property]
    simp only [insertForm,hd,swapRow,hjs,ite_false,Finset.mem_insert_self,ite_true]
    rw [diagForm_symm v (x j) (y j)]
  rw [← Finset.sum_congr rfl hterms,charTwoAdd]

theorem symSum_keep (j : I) (v : Fin (m+1))
    (X : Matrix (Ix (Rest I j) m) (Ix (Rest I j) m) K) (x y : Ix I m) :
    symSum (Finset.univ.erase j) (insertForm j v X) x y =
    diagForm v (x j) (y j) *
      symSum (Finset.univ : Finset (Rest I j)) X (deleteAt j x) (deleteAt j y) := by
  classical
  unfold symSum
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun s _ => s.subtype (fun i:I => i≠j))
    (fun t _ => t.map (Function.Embedding.subtype (fun i:I=>i≠j))) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    exact Finset.mem_powerset.mpr (Finset.subset_univ (s.subtype (fun i:I=>i≠j)))
  · intro t ht
    apply Finset.mem_powerset.mpr
    intro i hi
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hi
    exact Finset.mem_erase.mpr ⟨ha ▸ a.property,Finset.mem_univ _⟩
  · intro s hs
    rw [Finset.subtype_map]
    apply Finset.filter_eq_self.mpr
    intro a ha
    exact (Finset.mem_erase.mp ((Finset.mem_powerset.mp hs) ha)).1
  · intro t ht
    ext a
    simp [Finset.mem_map,a.property]
  · intro s hs
    have hjs : j∉s := fun hj => Finset.notMem_erase j _ ((Finset.mem_powerset.mp hs) hj)
    have hd (a b : Ix I m) :
      deleteAt j (swapRow s a b) =
        swapRow (s.subtype (fun i:I=>i≠j)) (deleteAt j a) (deleteAt j b) := by
      funext i
      simp [deleteAt,swapRow]
    simp only [insertForm,hd,swapRow,hjs,ite_false]

/-- Families of forms `X_{j,v}` on the tuples without the coordinate `j`. -/
abbrev Family (I : Type*) (m : ℕ) (K : Type*) :=
    (j : I) → Fin (m+1) → Matrix (Ix (Rest I j) m) (Ix (Rest I j) m) K

/-- The form `∑ j, ∑ v, D_v(x j, y j) X_{j,v}(x', y')` assembled from a family. -/
def assemble (X : Family I m K) : Matrix (Ix I m) (Ix I m) K :=
    fun x y => ∑ j : I, ∑ v : Fin (m+1), insertForm j v (X j v) x y

theorem symSum_assemble (S : Finset I) (X : Family I m K) (x y : Ix I m) :
    symSum S (assemble X) x y =
       ∑ j : I, ∑ v : Fin (m+1), symSum S (insertForm j v (X j v)) x y := by
  classical
  unfold symSum assemble
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

theorem symSum_assemble_half [CharP K 2] (j : I) (X : Family I m K) (x y : Ix I m) :
    symSum (Finset.univ.erase j) (assemble X) x y =
      ∑ v : Fin (m+1), diagForm v (x j) (y j) *
           symSum (Finset.univ : Finset (Rest I j)) (X j v) (deleteAt j x) (deleteAt j y) := by
  classical
  rw [symSum_assemble,Finset.sum_eq_single j]
  · apply Finset.sum_congr rfl
    intro v _
    exact symSum_keep j v (X j v) x y
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro v _
    exact symSum_kill _ i (by simp [hi]) v (X i v) x y
  · simp

/-- The product form: one if the tuples differ in every coordinate, and zero otherwise. -/
def productC (x y : Ix I m) : K := ∏ i : I, offdiag (K:=K) (x i) (y i)

theorem productC_insertAt (j : I) (a b : Fin m)
    (x y : Ix (Rest I j) m) :
    productC (K:=K) (insertAt j a x) (insertAt j b y) =
       offdiag a b * productC (K:=K) x y := by
  classical
  unfold productC
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [insertAt_same]
  congr 1
  rw [Finset.prod_subtype (p:=fun i:I=>i≠j)
    (F:= (inferInstance : Fintype (Rest I j))) (Finset.univ.erase j)
    (by intro i; simp)]
  apply Finset.prod_congr rfl
  intro i _
  simp [insertAt,i.property]

/-- If all partial symmetrizations of an assembled form over all coordinates but one are product
forms, then the full symmetrizations of its coefficients are product forms. -/
theorem lower_full_sym [CharP K 2] (hm : 2≤m) (X : Family I m K)
    (h : ∀ (j : I) (x y : Ix I m),
      symSum (Finset.univ.erase j) (assemble X) x y=productC x y) :
    ∀ (j : I) (v : Fin (m+1)) (x y : Ix (Rest I j) m),
      symSum Finset.univ (X j v) x y=productC x y := by
  classical
  intro j v x y
  let c (v : Fin (m+1)) :=
     symSum Finset.univ (X j v) x y - productC (K:=K) x y
  have hc : ∀ a b : Fin m, ∑ v : Fin (m+1), diagForm v a b * c v = 0 := by
    intro a b
    have hh := h j (insertAt j a x) (insertAt j b y)
    rw [symSum_assemble_half,productC_insertAt] at hh
    simp only [insertAt_same,delete_insert] at hh
    unfold c
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    rw [←Finset.sum_mul,local_sum,hh,sub_self]
  exact sub_eq_zero.mp (local_independence hm c hc v)

/-- The symmetrization `B x y + B y x`. -/
def symmetrize (B : Matrix (Ix I m) (Ix I m) K) :
    Matrix (Ix I m) (Ix I m) K := fun x y => B x y+B y x

theorem symSum_symmetrize (j : I) (B : Matrix (Ix I m) (Ix I m) K) (x y : Ix I m) :
    symSum (Finset.univ.erase j) (symmetrize B) x y = symSum Finset.univ B x y := by
  classical
  let S := (Finset.univ : Finset I).erase j
  have hj : j∉S := by simp [S]
  have hS : insert j S=Finset.univ := Finset.insert_erase (Finset.mem_univ j)
  unfold symSum symmetrize
  change (∑ s ∈ S.powerset, (B (swapRow s x y) (swapRow s y x) +
               B (swapRow s y x) (swapRow s x y))) =
       ∑ s ∈ (Finset.univ : Finset I).powerset, B (swapRow s x y) (swapRow s y x)
  rw [←hS,Finset.sum_powerset_insert hj,Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_bij' (fun s _ => S \ s) (fun s _ => S \ s) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro s hs
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro s hs
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hs)
  · intro s hs
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hs)
  · intro s hs
    have hcomp (a b : Ix I m) :
        swapRow (insert j (S\s)) a b=swapRow s b a := by
      funext i
      by_cases hi:i=j
      · subst i
        have hn : j∉s := fun h => hj ((Finset.mem_powerset.mp hs) h)
        simp [swapRow,hn]
      · by_cases hsi:i∈s
        · simp [swapRow,hi,hsi]
        · have hiS : i∈S := by simp [S,hi]
          simp [swapRow,hi,hsi,hiS]
    rw [hcomp,hcomp]

/-- If all partial symmetrizations of an assembled form over all coordinates but one are product
forms, then so are those of the symmetrizations of its coefficients. -/
theorem lower_half_sym [CharP K 2] (hm : 2≤m) (X : Family I m K)
    (h : ∀ (j : I) (x y : Ix I m),
      symSum (Finset.univ.erase j) (assemble X) x y=productC x y) :
    ∀ (j : I) (v : Fin (m+1)) (i : Rest I j) (x y : Ix (Rest I j) m),
      symSum (Finset.univ.erase i) (symmetrize (X j v)) x y=productC x y := by
  intro j v i x y
  rw [symSum_symmetrize]
  exact lower_full_sym hm X h j v x y

/-- A local weight: a function of two labels. -/
abbrev LocalWeight (m : ℕ) (K : Type*) := Fin m → Fin m → K

/-- The product of local weights in all coordinates. -/
def weightProduct (w : I → LocalWeight m K) (x y : Ix I m) : K :=
    ∏ i : I, w i (x i) (y i)

/-- The contraction of a form with a product of local weights. -/
def contract (B : Matrix (Ix I m) (Ix I m) K) (w : I→LocalWeight m K) : K :=
    ∑ x : Ix I m, ∑ y : Ix I m, B x y * weightProduct w x y

/-- A local weight is a test if it is orthogonal to all diagonal forms. -/
def isLocalTest (w : LocalWeight m K) : Prop :=
    ∀ v : Fin (m+1), ∑ a : Fin m, ∑ b : Fin m, diagForm v a b * w a b = 0

/-- A form is independent if it vanishes on all products of local tests. -/
def isIndependent (B : Matrix (Ix I m) (Ix I m) K) : Prop :=
    ∀ w : I → LocalWeight m K, (∀ i, isLocalTest (w i)) → contract B w=0

/-- A tuple is the same as its label at `j` and the tuple without the coordinate `j`. -/
def splitAtEquiv (j : I) : Ix I m ≃ Fin m × Ix (Rest I j) m where
  toFun x := (x j,deleteAt j x)
  invFun p := insertAt j p.1 p.2
  left_inv x := by
    funext i
    by_cases hi:i=j
    · subst i; simp
    · simp [insertAt,hi,deleteAt]
  right_inv p := by
    ext
    · simp
    · simp

theorem weightProduct_insertAt (j : I) (a b : Fin m)
    (x y : Ix (Rest I j) m) (w : I → LocalWeight m K) :
    weightProduct w (insertAt j a x) (insertAt j b y) =
       w j a b * weightProduct (fun i:Rest I j => w i.val) x y := by
  classical
  unfold weightProduct
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [insertAt_same]
  congr 1
  rw [Finset.prod_subtype (p:=fun i:I=>i≠j)
    (F:= (inferInstance : Fintype (Rest I j))) (Finset.univ.erase j)
    (by intro i; simp)]
  apply Finset.prod_congr rfl
  intro i _
  simp [insertAt,i.property]

theorem sum_split (j : I) (f : Ix I m → K) :
    (∑ x, f x) = ∑ a : Fin m, ∑ x : Ix (Rest I j) m, f (insertAt j a x) := by
  classical
  rw [Fintype.sum_equiv (splitAtEquiv j) f
       (fun p=>f ((splitAtEquiv j).symm p)) (by intro x; rw [Equiv.symm_apply_apply])]
  rw [Fintype.sum_prod_type]
  rfl

theorem contract_insertForm (j : I) (v : Fin (m+1))
    (X : Matrix (Ix (Rest I j) m) (Ix (Rest I j) m) K) (w : I → LocalWeight m K) :
    contract (insertForm j v X) w =
     (∑ a : Fin m,∑ b : Fin m, diagForm v a b * w j a b) *
               contract X (fun i:Rest I j=>w i.val) := by
  classical
  unfold contract
  simp_rw [sum_split j,insertForm,insertAt_same,delete_insert,weightProduct_insertAt]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm (s:=(Finset.univ : Finset (Ix (Rest I j) m)))
    (t:=(Finset.univ : Finset (Fin m)))]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

omit [DecidableEq I] in
theorem symmetrize_assemble (X : Family I m K) :
    symmetrize (assemble X) = assemble (fun j v=>symmetrize (X j v)) := by
  classical
  ext x y
  unfold symmetrize assemble
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  simp only [insertForm]
  rw [diagForm_symm v (y j) (x j),mul_add]

theorem contract_assemble (X : Family I m K) (w : I→LocalWeight m K) :
    contract (assemble X) w =
      ∑ j : I, ∑ v : Fin (m+1), contract (insertForm j v (X j v)) w := by
  classical
  unfold contract assemble
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset (Ix I m))) (t:=(Finset.univ : Finset I))]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset (Ix I m)))
    (t:=(Finset.univ : Finset (Fin (m+1))))]

/-- Extend local weights on the coordinates other than `j` by the indicator of `(a, b)` at `j`. -/
def extendWeight (j : I) (a b : Fin m) (w : Rest I j → LocalWeight m K) :
    I → LocalWeight m K :=
   fun i => if hi:i=j then (fun p q=>if p=a ∧ q=b then 1 else 0) else w ⟨i,hi⟩

omit [Fintype I] in
@[simp] theorem extendWeight_same (j : I) (a b p q : Fin m) (w : Rest I j→LocalWeight m K) :
    extendWeight j a b w j p q = (if p=a ∧ q=b then 1 else 0) := by
  simp [extendWeight]

omit [Fintype I] in
@[simp] theorem extendWeight_other (j i : I) (hi:i≠j) (a b : Fin m)
    (w : Rest I j→LocalWeight m K) :
    extendWeight j a b w i=w ⟨i,hi⟩ := by simp [extendWeight,hi]

theorem local_eval (v : Fin (m+1)) (a b : Fin m) :
    (∑ p : Fin m, ∑ q : Fin m, diagForm (K:=K) v p q *
        (if p=a ∧ q=b then 1 else 0)) = diagForm (K:=K) v a b := by
  classical
  rw [Finset.sum_eq_single a]
  · simp only [true_and]
    rw [Finset.sum_eq_single b]
    · simp
    · intro q _ hq
      simp [hq]
    · simp
  · intro p _ hp
    simp [hp]
  · simp

/-- If an assembled form is symmetric, the symmetrizations of its coefficients are independent. -/
theorem lower_independent [CharP K 2] (hm : 2≤m) (X : Family I m K)
    (hsymm : ∀ x y, assemble X x y=assemble X y x) :
    ∀ j v, isIndependent (symmetrize (X j v)) := by
  classical
  intro j v w hw
  let c (v : Fin (m+1)) := contract (symmetrize (X j v)) w
  have hc : ∀ a b : Fin m,∑ v : Fin (m+1), diagForm (K:=K) v a b * c v=0 := by
    intro a b
    let W := extendWeight j a b w
    have hzero : contract (symmetrize (assemble X)) W=0 := by
      unfold contract symmetrize
      simp_rw [←hsymm, charTwoAdd, zero_mul,Finset.sum_const_zero]
    rw [symmetrize_assemble,contract_assemble,Finset.sum_eq_single j] at hzero
    · have hterm : ∀ u : Fin (m+1),
          contract (insertForm j u (symmetrize (X j u))) W = diagForm u a b * c u := by
        intro u
        rw [contract_insertForm]
        have hr : (fun i:Rest I j=>W i.val)=w := by
          funext i
          exact extendWeight_other j i.val i.property a b w
        rw [hr]
        simp only [W,extendWeight_same,local_eval,c]
      simp_rw [hterm] at hzero
      exact hzero
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro u _
      rw [contract_insertForm]
      have ht : isLocalTest (W i) := by
        change isLocalTest (extendWeight j a b w i)
        rw [extendWeight_other j i hi a b w]
        exact hw ⟨i,hi⟩
      rw [ht u,zero_mul]
    · simp
  exact local_independence hm c hc v

theorem assemble_independent (X : Family I m K) : isIndependent (assemble X) := by
  classical
  intro w hw
  rw [contract_assemble]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro v _
  rw [contract_insertForm,hw j v,zero_mul]

theorem symSum_assemble_full [CharP K 2] (X : Family I m K) (x y : Ix I m) :
    symSum Finset.univ (assemble X) x y=0 := by
  classical
  rw [symSum_assemble]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro v _
  exact symSum_kill Finset.univ j (Finset.mem_univ j) v (X j v) x y

omit [Fintype I] in
theorem symSum_add (S : Finset I) (A B : Matrix (Ix I m) (Ix I m) K) (x y : Ix I m) :
    symSum S (A+B) x y = symSum S A x y + symSum S B x y := by
  classical
  simp [symSum,Matrix.add_apply,Finset.sum_add_distrib]

theorem contract_add (A B : Matrix (Ix I m) (Ix I m) K) (w : I→LocalWeight m K) :
    contract (A+B) w = contract A w + contract B w := by
  classical
  simp [contract,Matrix.add_apply,add_mul,Finset.sum_add_distrib]

theorem isIndependent_add (A B : Matrix (Ix I m) (Ix I m) K)
    (hA : isIndependent A) (hB : isIndependent B) : isIndependent (A+B) := by
  intro w hw
  rw [contract_add,hA w hw,hB w hw,add_zero]

omit [DecidableEq I] [Fintype I] in
theorem symmetrize_add (A B : Matrix (Ix I m) (Ix I m) K) :
    symmetrize (A+B) = symmetrize A + symmetrize B := by
  ext x y
  simp [symmetrize,Matrix.add_apply]
  ring

/-- A coefficient of an admissible assembled form, completed by an assembled form in the remaining
coordinates, has an admissible symmetrization. -/
theorem lower_completed [CharP K 2] (hm : 2≤m) (X : Family I m K)
    (hsymm : ∀ x y, assemble X x y=assemble X y x)
    (hhalf : ∀ (j : I) (x y : Ix I m),
      symSum (Finset.univ.erase j) (assemble X) x y=productC x y)
    (j : I) (v : Fin (m+1))
    (Y : Family (Rest I j) m K)
    (Z : Matrix (Ix (Rest I j) m) (Ix (Rest I j) m) K)
    (hZ : Z=X j v+assemble Y) :
      isIndependent (symmetrize Z) ∧
        (∀ (i : Rest I j) (x y : Ix (Rest I j) m),
          symSum (Finset.univ.erase i) (symmetrize Z) x y=productC x y) := by
  subst Z
  constructor
  · rw [symmetrize_add,symmetrize_assemble]
    exact isIndependent_add _ _ (lower_independent hm X hsymm j v) (assemble_independent _)
  · intro i x y
    rw [symSum_symmetrize,symSum_add,symSum_assemble_full,add_zero]
    exact lower_full_sym hm X hhalf j v x y

omit [Fintype I] [DecidableEq I] in
theorem symmetrize_symmetric (B : Matrix (Ix I m) (Ix I m) K) :
    ∀ x y, symmetrize B x y=symmetrize B y x := by
  intro x y
  exact add_comm _ _

section ScalarExtension
variable {F : Type*} [Field F]

theorem map_diagForm (f : F→+*K) (v : Fin (m+1)) (a b : Fin m) :
    f (diagForm (K:=F) v a b)=diagForm (K:=K) v a b := by
  refine Fin.cases (by simp) (fun i=> ?_) v
  simp only [diagForm_succ]
  split <;> simp

theorem map_offdiag (f : F→+*K) (a b : Fin m) :
    f (offdiag (K:=F) a b)=offdiag (K:=K) a b := by
  unfold offdiag
  split <;> simp

/-- Apply a field homomorphism to all forms of a family. -/
def mapFamily (f : F→+*K) (X : Family I m F) : Family I m K :=
  fun j v => (X j v).map f

omit [DecidableEq I] in
theorem map_assemble_apply (f : F→+*K) (X : Family I m F) (x y : Ix I m) :
    assemble (mapFamily f X) x y = f (assemble X x y) := by
  classical
  unfold assemble mapFamily insertForm
  simp [map_sum,map_mul,map_diagForm,Matrix.map_apply]

omit [Fintype I] in
theorem map_symSum (f : F→+*K) (B : Matrix (Ix I m) (Ix I m) F)
    (S : Finset I) (x y : Ix I m) :
    symSum S (B.map f) x y=f (symSum S B x y) := by
  simp [symSum,map_sum,Matrix.map_apply]

omit [DecidableEq I] in
theorem map_productC (f : F→+*K) (x y : Ix I m) :
    productC (K:=K) x y=f (productC (K:=F) x y) := by
  simp [productC,map_prod,map_offdiag]

theorem map_half (f:F→+*K) (X:Family I m F)
    (h : ∀ (j:I) (x y:Ix I m),
      symSum (Finset.univ.erase j) (assemble X) x y=productC x y) :
    ∀ (j:I) (x y:Ix I m),
      symSum (Finset.univ.erase j) (assemble (mapFamily f X)) x y=productC x y := by
  intro j x y
  have he : assemble (mapFamily f X)=(assemble X).map f := by
    ext a b
    exact map_assemble_apply f X a b
  rw [he,map_symSum,h,map_productC f]

omit [DecidableEq I] in
theorem map_symmetric (f:F→+*K) (X:Family I m F)
    (h:∀x y,assemble X x y=assemble X y x) :
    ∀x y,assemble (mapFamily f X) x y=assemble (mapFamily f X) y x := by
  intro x y
  rw [map_assemble_apply,map_assemble_apply,h]

end ScalarExtension

end TopComb.Heawood.LowerExtraction
