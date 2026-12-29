module

public import TopComb.AlgebraicHelly.ShatterIteratedKoszul
public import Mathlib.Data.Finset.Sum

/-!
# Comparing concatenated and iterated Koszul totals

The coordinates of either total are two exterior subsets, one
coefficient polynomial degree, and one vertical degree. The constraints are
exactly that the two exterior cardinalities plus the polynomial degree sum to
the fixed internal degree, and that the vertical degree minus the two exterior
cardinalities is the total cohomological degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module HomologicalComplex Finset
open TopComb.Leray.ShatterKoszul

namespace TopComb.AlgebraicHelly.ShatterRestrictionCochains

universe u

variable {ι F J L : Type u} [Fintype ι] [DecidableEq ι] [Field F] [CharP F 2]
  [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  (C : ShatterRestrictionCochains.{u,u,u} ι F)
  (b : J → ι → F) (c : L → ι → F)

/-- The common coordinates of the concatenated and iterated totals. -/
structure SplitIndex (J L : Type u) (N : ℕ) (n : ℤ) where
  /-- The exterior subset for the first list of forms. -/
  left : Finset J
  /-- The exterior subset for the second list of forms. -/
  right : Finset L
  /-- The polynomial degree of the coefficient. -/
  k : ℕ
  /-- The cochain degree of the coefficient. -/
  q : ℤ
  internal : left.card + right.card + k = N
  total : q - (left.card : ℤ) - (right.card : ℤ) = n

/-- The unrestricted family on the supported coordinates. -/
abbrev SplitArray (J L : Type u) (N : ℕ) (n : ℤ) :=
  ∀ a : SplitIndex J L N n, (C.D a.q).DegreeCoefficients a.k

/-- Evaluation of the concatenated total at the common coordinates. -/
def concatEval (N : ℕ) (n : ℤ) :
    (C.linearKoszulBicomplex (Sum.elim b c) N).total.X n →ₗ[F] C.SplitArray J L N n where
  toFun x a := ((x.val (-(a.left.card : ℤ) - (a.right.card : ℤ)) a.q).val
    (a.left.card + a.right.card) a.k).val (a.left.disjSum a.right)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of the iterated total at the common coordinates. -/
def iterEval (N : ℕ) (n : ℤ) :
    ((C.partialKoszulGraded b c).bicomplex N).total.X n →ₗ[F] C.SplitArray J L N n where
  toFun x a := ((((x.val (-(a.right.card : ℤ)) (a.q - (a.left.card : ℤ))).val
    a.right.card (a.left.card + a.k) a.right).val (-(a.left.card : ℤ)) a.q).val
      a.left.card a.k).val a.left
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Reassemble the coefficient of one concatenated slot, checking all three gradings. -/
def concatAssembleRaw {N : ℕ} {n : ℤ} (y : C.SplitArray J L N n)
    (p q : ℤ) (e k : ℕ) (I : Finset (J ⊕ L)) : (C.D q).DegreeCoefficients k :=
  if h : p = -(e : ℤ) ∧ e+k=N ∧ I.card=e ∧ p+q=n then
    y ⟨I.toLeft,I.toRight,k,q,by rw [card_toLeft_add_card_toRight,h.2.2.1,h.2.1],
      by have hc := card_toLeft_add_card_toRight (u:=I); omega⟩
  else 0

omit [Fintype ι] [DecidableEq ι] [CharP F 2] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] in
theorem concatAssembleRaw_zero {N : ℕ} {n : ℤ} (y : C.SplitArray J L N n)
    (p q : ℤ) (e k : ℕ) (I : Finset (J⊕L))
    (h : ¬ (p=-(e:ℤ) ∧ e+k=N ∧ I.card=e ∧ p+q=n)) :
    C.concatAssembleRaw y p q e k I = 0 := by
  unfold concatAssembleRaw
  rw [dite_eq_right h]

/-- Reassembly into the nested support submodules of the concatenated total. -/
def concatAssemble {N : ℕ} {n : ℤ} (y : C.SplitArray J L N n) :
    (C.linearKoszulBicomplex (Sum.elim b c) N).total.X n :=
  ⟨fun p q => ⟨fun e k => ⟨fun I => C.concatAssembleRaw y p q e k I, by
    intro I hI
    exact C.concatAssembleRaw_zero y p q e k I (fun h => hI h.2.2.1)⟩, by
    intro e k h
    apply Subtype.ext
    funext I
    exact C.concatAssembleRaw_zero y p q e k I (fun hh => h ⟨hh.1,hh.2.1⟩)⟩, by
    intro p q h
    apply Subtype.ext
    funext e k
    apply Subtype.ext
    funext I
    exact C.concatAssembleRaw_zero y p q e k I (fun hh => h hh.2.2.2)⟩

/-- Every concatenated-total coordinate is uniquely determined by the common
coordinates. -/
theorem concatEval_injective (N : ℕ) (n : ℤ) :
    Function.Injective (C.concatEval b c N n) := by
  intro x y hxy
  apply Subtype.ext
  funext p q
  apply Subtype.ext
  funext e k
  apply Subtype.ext
  funext I
  by_cases h₁ : p+q=n
  · by_cases h₂ : p=-(e:ℤ) ∧ e+k=N
    · by_cases h₃ : I.card=e
      · let a : SplitIndex J L N n := ⟨I.toLeft,I.toRight,k,q,
          by rw [card_toLeft_add_card_toRight,h₃,h₂.2],
          by have hc := card_toLeft_add_card_toRight (u:=I); omega⟩
        have he := congrFun hxy a
        change ((x.val (-(I.toLeft.card:ℤ)-(I.toRight.card:ℤ)) q).val
            (I.toLeft.card+I.toRight.card) k).val (I.toLeft.disjSum I.toRight) =
            ((y.val (-(I.toLeft.card:ℤ)-(I.toRight.card:ℤ)) q).val
            (I.toLeft.card+I.toRight.card) k).val (I.toLeft.disjSum I.toRight) at he
        rw [toLeft_disjSum_toRight, card_toLeft_add_card_toRight, h₃] at he
        have hp : -(I.toLeft.card:ℤ)-(I.toRight.card:ℤ)=p := by
          have hc := card_toLeft_add_card_toRight (u:=I)
          omega
        rw [hp] at he
        exact he
      · rw [((x.val p q).val e k).property I h₃,((y.val p q).val e k).property I h₃]
    · rw [(x.val p q).property e k h₂,(y.val p q).property e k h₂]
  · rw [x.property p q h₁,y.property p q h₁]

theorem concatEval_surjective (N : ℕ) (n : ℤ) :
    Function.Surjective (C.concatEval b c N n) := by
  intro y
  refine ⟨C.concatAssemble b c y, ?_⟩
  funext a
  change C.concatAssembleRaw y (-(a.left.card:ℤ)-(a.right.card:ℤ)) a.q
    (a.left.card+a.right.card) a.k (a.left.disjSum a.right)=y a
  unfold concatAssembleRaw
  have ha : -(a.left.card:ℤ)-(a.right.card:ℤ)= -((a.left.card+a.right.card:ℕ):ℤ) ∧
      a.left.card+a.right.card+a.k=N ∧ (a.left.disjSum a.right).card=a.left.card+a.right.card ∧
      -(a.left.card:ℤ)-(a.right.card:ℤ)+a.q=n :=
    ⟨by omega,a.internal,card_disjSum _ _,by have := a.total; omega⟩
  rw [dite_eq_left ha]
  congr 1
  cases a
  simp [toLeft_disjSum,toRight_disjSum]

/-- The common coordinate array is linearly equivalent to the concatenated total. -/
def concatEvalEquiv (N : ℕ) (n : ℤ) :
    (C.linearKoszulBicomplex (Sum.elim b c) N).total.X n ≃ₗ[F] C.SplitArray J L N n :=
  LinearEquiv.ofBijective (C.concatEval b c N n)
    ⟨C.concatEval_injective b c N n,C.concatEval_surjective b c N n⟩


/-- A raw nested coordinate; its eight support conditions are exactly those of the
two Koszul total constructions. -/
def iterAssembleRaw {N : ℕ} {n : ℤ} (y : C.SplitArray J L N n)
    (p₂ q₂ : ℤ) (e₂ k₂ : ℕ) (I₂ : Finset L)
    (p₁ q₁ : ℤ) (e₁ k₁ : ℕ) (I₁ : Finset J) : (C.D q₁).DegreeCoefficients k₁ :=
  if h : p₂+q₂=n ∧ (p₂=-(e₂:ℤ) ∧ e₂+k₂=N ∧ I₂.card=e₂) ∧
      p₁+q₁=q₂ ∧ (p₁=-(e₁:ℤ) ∧ e₁+k₁=k₂) ∧ I₁.card=e₁ then
    y ⟨I₁,I₂,k₁,q₁,by
      obtain ⟨_,⟨_,hN,hI₂⟩,_,⟨_,hk⟩,hI₁⟩ := h
      omega,by
      obtain ⟨h₂,⟨he₂,_,hI₂⟩,h₁,⟨he₁,_⟩,hI₁⟩ := h
      omega⟩
  else 0

omit [Fintype ι] [DecidableEq ι] [CharP F 2] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] in
theorem iterAssembleRaw_zero {N : ℕ} {n : ℤ} (y : C.SplitArray J L N n)
    (p₂ q₂ : ℤ) (e₂ k₂ : ℕ) (I₂ : Finset L) (p₁ q₁ : ℤ) (e₁ k₁ : ℕ) (I₁ : Finset J)
    (h : ¬ (p₂+q₂=n ∧ (p₂=-(e₂:ℤ) ∧ e₂+k₂=N ∧ I₂.card=e₂) ∧
        p₁+q₁=q₂ ∧ (p₁=-(e₁:ℤ) ∧ e₁+k₁=k₂) ∧ I₁.card=e₁)) :
    C.iterAssembleRaw y p₂ q₂ e₂ k₂ I₂ p₁ q₁ e₁ k₁ I₁ = 0 := by
  unfold iterAssembleRaw
  rw [dite_eq_right h]

/-- The reassembly into the iterated total, with the two successive
families of support submodules. -/
def iterAssemble {N : ℕ} {n : ℤ} (y : C.SplitArray J L N n) :
    ((C.partialKoszulGraded b c).bicomplex N).total.X n :=
  ⟨fun p₂ q₂ => ⟨fun e₂ k₂ I₂ =>
    ⟨fun p₁ q₁ => ⟨fun e₁ k₁ => ⟨fun I₁ =>
      C.iterAssembleRaw y p₂ q₂ e₂ k₂ I₂ p₁ q₁ e₁ k₁ I₁, by
        intro I₁ hI
        exact C.iterAssembleRaw_zero y p₂ q₂ e₂ k₂ I₂ p₁ q₁ e₁ k₁ I₁
          (fun h => hI h.2.2.2.2)⟩, by
      intro e₁ k₁ h
      apply Subtype.ext
      funext I₁
      exact C.iterAssembleRaw_zero y p₂ q₂ e₂ k₂ I₂ p₁ q₁ e₁ k₁ I₁
        (fun hh => h hh.2.2.2.1)⟩, by
    intro p₁ q₁ h
    apply Subtype.ext
    funext e₁ k₁
    apply Subtype.ext
    funext I₁
    exact C.iterAssembleRaw_zero y p₂ q₂ e₂ k₂ I₂ p₁ q₁ e₁ k₁ I₁
      (fun hh => h hh.2.2.1)⟩, by
    intro e₂ k₂ I₂ h
    apply Subtype.ext
    funext p₁ q₁
    apply Subtype.ext
    funext e₁ k₁
    apply Subtype.ext
    funext I₁
    exact C.iterAssembleRaw_zero y p₂ q₂ e₂ k₂ I₂ p₁ q₁ e₁ k₁ I₁
      (fun hh => h hh.2.1)⟩, by
    intro p₂ q₂ h
    apply Subtype.ext
    funext e₂ k₂ I₂
    apply Subtype.ext
    funext p₁ q₁
    apply Subtype.ext
    funext e₁ k₁
    apply Subtype.ext
    funext I₁
    exact C.iterAssembleRaw_zero y p₂ q₂ e₂ k₂ I₂ p₁ q₁ e₁ k₁ I₁
      (fun hh => h hh.1)⟩

/-- Evaluation at the common coordinates uniquely determines the iterated-total
cochain. -/
theorem iterEval_injective (N : ℕ) (n : ℤ) :
    Function.Injective (C.iterEval b c N n) := by
  intro x y hxy
  apply Subtype.ext
  funext p₂ q₂
  apply Subtype.ext
  funext e₂ k₂ I₂
  apply Subtype.ext
  funext p₁ q₁
  apply Subtype.ext
  funext e₁ k₁
  apply Subtype.ext
  funext I₁
  by_cases h₁ : p₂+q₂=n
  · by_cases h₂ : p₂=-(e₂:ℤ) ∧ e₂+k₂=N ∧ I₂.card=e₂
    · by_cases h₃ : p₁+q₁=q₂
      · by_cases h₄ : p₁=-(e₁:ℤ) ∧ e₁+k₁=k₂
        · by_cases h₅ : I₁.card=e₁
          · let a : SplitIndex J L N n := ⟨I₁,I₂,k₁,q₁,by omega,by omega⟩
            have he := congrFun hxy a
            change ((((x.val (-(I₂.card:ℤ)) (q₁-(I₁.card:ℤ))).val I₂.card
                (I₁.card+k₁) I₂).val (-(I₁.card:ℤ)) q₁).val I₁.card k₁).val I₁ =
              ((((y.val (-(I₂.card:ℤ)) (q₁-(I₁.card:ℤ))).val I₂.card
                (I₁.card+k₁) I₂).val (-(I₁.card:ℤ)) q₁).val I₁.card k₁).val I₁ at he
            have hq₂ : q₁-(I₁.card:ℤ)=q₂ := by omega
            rw [hq₂,h₂.2.2,h₅,← h₂.1,h₄.2,← h₄.1] at he
            exact he
          · rw [((((x.val p₂ q₂).val e₂ k₂ I₂).val p₁ q₁).val e₁ k₁).property I₁ h₅,
              ((((y.val p₂ q₂).val e₂ k₂ I₂).val p₁ q₁).val e₁ k₁).property I₁ h₅]
        · rw [(((x.val p₂ q₂).val e₂ k₂ I₂).val p₁ q₁).property e₁ k₁ h₄,
            (((y.val p₂ q₂).val e₂ k₂ I₂).val p₁ q₁).property e₁ k₁ h₄]
      · rw [((x.val p₂ q₂).val e₂ k₂ I₂).property p₁ q₁ h₃,
          ((y.val p₂ q₂).val e₂ k₂ I₂).property p₁ q₁ h₃]
    · rw [(x.val p₂ q₂).property e₂ k₂ I₂ h₂,(y.val p₂ q₂).property e₂ k₂ I₂ h₂]
  · rw [x.property p₂ q₂ h₁,y.property p₂ q₂ h₁]

theorem iterEval_surjective (N : ℕ) (n : ℤ) :
    Function.Surjective (C.iterEval b c N n) := by
  intro y
  refine ⟨C.iterAssemble b c y, ?_⟩
  funext a
  change C.iterAssembleRaw y (-(a.right.card:ℤ)) (a.q-(a.left.card:ℤ)) a.right.card
    (a.left.card+a.k) a.right (-(a.left.card:ℤ)) a.q a.left.card a.k a.left = y a
  unfold iterAssembleRaw
  have ha : -(a.right.card:ℤ)+(a.q-(a.left.card:ℤ))=n ∧
      (-(a.right.card:ℤ)=-(a.right.card:ℤ) ∧ a.right.card+(a.left.card+a.k)=N ∧
      a.right.card=a.right.card) ∧ -(a.left.card:ℤ)+a.q=a.q-(a.left.card:ℤ) ∧
      (-(a.left.card:ℤ)=-(a.left.card:ℤ) ∧ a.left.card+a.k=a.left.card+a.k) ∧
      a.left.card=a.left.card :=
    ⟨by have := a.total; omega,⟨rfl,by have := a.internal; omega,rfl⟩,
      by omega,⟨rfl,rfl⟩,rfl⟩
  rw [dite_eq_left ha]

/-- The common coordinate array is linearly equivalent to the iterated total. -/
def iterEvalEquiv (N : ℕ) (n : ℤ) :
    ((C.partialKoszulGraded b c).bicomplex N).total.X n ≃ₗ[F] C.SplitArray J L N n :=
  LinearEquiv.ofBijective (C.iterEval b c N n)
    ⟨C.iterEval_injective b c N n,C.iterEval_surjective b c N n⟩

/-- The total cochain groups are linearly equivalent under the shared finite
coordinate indexing. -/
def concatIterTermEquiv (N : ℕ) (n : ℤ) :
    (C.linearKoszulBicomplex (Sum.elim b c) N).total.X n ≃ₗ[F]
      ((C.partialKoszulGraded b c).bicomplex N).total.X n :=
  (C.concatEvalEquiv b c N n).trans (C.iterEvalEquiv b c N n).symm


/-! ### The differential on the common coordinates -/

theorem concatEval_apply (N n : _) (x : (C.linearKoszulBicomplex (Sum.elim b c) N).total.X n)
    (a : SplitIndex J L N n) :
    C.concatEval b c N n x a = ((x.val (-(a.left.card:ℤ)-(a.right.card:ℤ)) a.q).val
      (a.left.card+a.right.card) a.k).val (a.left.disjSum a.right) := rfl

theorem iterEval_apply (N n : _) (x : ((C.partialKoszulGraded b c).bicomplex N).total.X n)
    (a : SplitIndex J L N n) :
    C.iterEval b c N n x a = ((((x.val (-(a.right.card:ℤ)) (a.q-(a.left.card:ℤ))).val
      a.right.card (a.left.card+a.k) a.right).val (-(a.left.card:ℤ)) a.q).val
      a.left.card a.k).val a.left := rfl

/-- Vertical predecessor in total degree n-1. -/
def verticalIndex {N : ℕ} {n : ℤ} (a : SplitIndex J L N (n+1)) : SplitIndex J L N n :=
  ⟨a.left,a.right,a.k,a.q-1,a.internal,by have := a.total; omega⟩

/-- Inserting a left exterior variable decreases polynomial degree by one. -/
def leftIndex {N : ℕ} {n : ℤ} (a : SplitIndex J L N (n+1))
    (i : J) (hi : i ∉ a.left) (hk : 0 < a.k) : SplitIndex J L N n :=
  ⟨insert i a.left,a.right,a.k-1,a.q,
    by rw [card_insert_of_notMem hi]; have := a.internal; omega,
    by rw [card_insert_of_notMem hi]; have := a.total; omega⟩

/-- Inserting a right exterior variable decreases polynomial degree by one. -/
def rightIndex {N : ℕ} {n : ℤ} (a : SplitIndex J L N (n+1))
    (i : L) (hi : i ∉ a.right) (hk : 0 < a.k) : SplitIndex J L N n :=
  ⟨a.left,insert i a.right,a.k-1,a.q,
    by rw [card_insert_of_notMem hi]; have := a.internal; omega,
    by rw [card_insert_of_notMem hi]; have := a.total; omega⟩

omit [Fintype J] [Fintype L] in
/-- Adding a single left slot in the disjoint sum is insertion. -/
theorem insert_inl_disjSum (I : Finset J) (T : Finset L) (i : J) :
    insert (Sum.inl i) (I.disjSum T) = (insert i I).disjSum T := by
  ext (j|j) <;> simp

omit [Fintype J] [Fintype L] in
theorem insert_inr_disjSum (I : Finset J) (T : Finset L) (i : L) :
    insert (Sum.inr i) (I.disjSum T) = I.disjSum (insert i T) := by
  ext (j|j) <;> simp

/-- The two types of unoccupied exterior slot in the concatenated sequence. -/
theorem complement_disjSum (I : Finset J) (T : Finset L) :
    univ \ (I.disjSum T) = (univ \ I).disjSum (univ \ T) := by
  ext (j|j) <;> simp

/-- In coefficient degree zero, the concatenated differential is just the
vertical coefficient differential. -/
theorem concatEval_d_zero {N : ℕ} {n : ℤ} (I : Finset J) (T : Finset L) (q : ℤ)
    (hN : I.card+T.card+0=N) (hn : q-(I.card:ℤ)-(T.card:ℤ)=n+1)
    (x : (C.linearKoszulBicomplex (Sum.elim b c) N).total.X n) :
    C.concatEval b c N (n+1)
      ((C.linearKoszulBicomplex (Sum.elim b c) N).total.d n (n+1) x) ⟨I,T,0,q,hN,hn⟩ =
    (C.d q).mapDegree 0
      (C.concatEval b c N n x ⟨I,T,0,q-1,hN,by omega⟩) := by
  let B := C.linearKoszulBicomplex (Sum.elim b c) N
  have hd := B.total_d_apply (n:=n) (m:=n+1) rfl x
  refine (congrArg (fun z : B.Array =>
    ((z (-(I.card:ℤ)-(T.card:ℤ)) q).val (I.card+T.card) 0).val (I.disjSum T)) hd).trans ?_
  change (C.d q).mapDegree 0
    (((x.val (-(I.card:ℤ)-(T.card:ℤ)) (q-1)).val (I.card+T.card) 0).val (I.disjSum T)) + 0 = _
  rw [add_zero]
  rfl

/-- The positive coefficient-degree differential is the sum of the vertical map and
the two honest exterior-slot deletion sums. -/
theorem concatEval_d_succ {N : ℕ} {n : ℤ} (I : Finset J) (T : Finset L) (q : ℤ)
    (k : ℕ) (hN : I.card+T.card+(k+1)=N)
    (hn : q-(I.card:ℤ)-(T.card:ℤ)=n+1)
    (x : (C.linearKoszulBicomplex (Sum.elim b c) N).total.X n) :
    C.concatEval b c N (n+1)
      ((C.linearKoszulBicomplex (Sum.elim b c) N).total.d n (n+1) x) ⟨I,T,k+1,q,hN,hn⟩ =
    (C.d q).mapDegree (k+1)
      (C.concatEval b c N n x ⟨I,T,k+1,q-1,hN,by omega⟩) +
    (∑ i : (univ \ I : Finset J), (C.D q).linearMul (b i) k
      (C.concatEval b c N n x ⟨insert i.val I,T,k,q,
        by rw [card_insert_of_notMem (mem_sdiff.mp i.property).2]; omega,
        by rw [card_insert_of_notMem (mem_sdiff.mp i.property).2]; omega⟩)) +
    ∑ j : (univ \ T : Finset L), (C.D q).linearMul (c j) k
      (C.concatEval b c N n x ⟨I,insert j.val T,k,q,
        by rw [card_insert_of_notMem (mem_sdiff.mp j.property).2]; omega,
        by rw [card_insert_of_notMem (mem_sdiff.mp j.property).2]; omega⟩) := by
  let B := C.linearKoszulBicomplex (Sum.elim b c) N
  have hd := B.total_d_apply (n:=n) (m:=n+1) rfl x
  refine (congrArg (fun z : B.Array =>
    ((z (-(I.card:ℤ)-(T.card:ℤ)) q).val (I.card+T.card) (k+1)).val (I.disjSum T)) hd).trans ?_
  change (C.d q).mapDegree (k+1)
    (((x.val (-(I.card:ℤ)-(T.card:ℤ)) (q-1)).val (I.card+T.card) (k+1)).val (I.disjSum T)) +
    (C.D q).linearKoszulBoundary (Sum.elim b c) k
      ((x.val (-(I.card:ℤ)-(T.card:ℤ)-1) q).val (I.card+T.card+1) k).val (I.disjSum T) = _
  rw [RestrictionDiagram.linearKoszulBoundary_apply, complement_disjSum, Finset.sum_disjSum, ← add_assoc]

  congr 1
  · congr 1
    rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun i hi => ?_
    change (C.D q).linearMul (b i.val) k
      (((x.val (-(I.card:ℤ)-(T.card:ℤ)-1) q).val (I.card+T.card+1) k).val
        (insert (Sum.inl i.val) (I.disjSum T))) = _
    rw [concatEval_apply]
    dsimp only
    rw [insert_inl_disjSum, card_insert_of_notMem (mem_sdiff.mp i.property).2]
    have hp : -((I.card+1:ℕ):ℤ)-(T.card:ℤ)=-(I.card:ℤ)-(T.card:ℤ)-1 := by omega
    have hc : I.card+1+T.card=I.card+T.card+1 := by omega
    rw [hp,hc]
  · rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun j hj => ?_
    change (C.D q).linearMul (c j.val) k
      (((x.val (-(I.card:ℤ)-(T.card:ℤ)-1) q).val (I.card+T.card+1) k).val
        (insert (Sum.inr j.val) (I.disjSum T))) = _
    rw [concatEval_apply]
    dsimp only
    rw [insert_inr_disjSum, card_insert_of_notMem (mem_sdiff.mp j.property).2]
    have hp : -(I.card:ℤ)-((T.card+1:ℕ):ℤ)=-(I.card:ℤ)-(T.card:ℤ)-1 := by omega
    have hc : I.card+(T.card+1)=I.card+T.card+1 := by omega
    rw [hp,hc]


/-- Evaluation of any inner total coefficient, as a linear map. -/
def innerEvalLinear (b : J → ι → F) (N : ℕ) (n p q : ℤ) (e k : ℕ) (I : Finset J) :
    (C.linearKoszulBicomplex b N).total.X n →ₗ[F] (C.D q).DegreeCoefficients k where
  toFun x := ((x.val p q).val e k).val I
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem innerEvalLinear_apply (N : ℕ) (n p q : ℤ) (e k : ℕ) (I : Finset J)
    (x : (C.linearKoszulBicomplex b N).total.X n) :
    C.innerEvalLinear b N n p q e k I x = ((x.val p q).val e k).val I := rfl

theorem innerEvalLinear_d_zero (N : ℕ) (n p q : ℤ) (e : ℕ) (I : Finset J)
    (x : (C.linearKoszulBicomplex b N).total.X n) :
    C.innerEvalLinear b N (n+1) p q e 0 I
      ((C.linearKoszulBicomplex b N).total.d n (n+1) x) =
    (C.d q).mapDegree 0 (C.innerEvalLinear b N n p (q-1) e 0 I x) := by
  let B := C.linearKoszulBicomplex b N
  have hd := B.total_d_apply (n:=n) (m:=n+1) rfl x
  refine (congrArg (fun z : B.Array => ((z p q).val e 0).val I) hd).trans ?_
  change (C.d q).mapDegree 0 (C.innerEvalLinear b N n p (q-1) e 0 I x) + 0 = _
  rw [add_zero]

theorem innerEvalLinear_d_succ (N : ℕ) (n p q : ℤ) (e k : ℕ) (I : Finset J)
    (x : (C.linearKoszulBicomplex b N).total.X n) :
    C.innerEvalLinear b N (n+1) p q e (k+1) I
      ((C.linearKoszulBicomplex b N).total.d n (n+1) x) =
    (C.d q).mapDegree (k+1) (C.innerEvalLinear b N n p (q-1) e (k+1) I x) +
      ∑ i ∈ univ \ I, (C.D q).linearMul (b i) k
        (C.innerEvalLinear b N n (p-1) q (e+1) k (insert i I) x) := by
  let B := C.linearKoszulBicomplex b N
  have hd := B.total_d_apply (n:=n) (m:=n+1) rfl x
  exact congrArg (fun z : B.Array => ((z p q).val e (k+1)).val I) hd

/-- Multiplication on the inner total maps polynomial degree zero to zero. -/
theorem innerEvalLinear_mul_zero (form : ι → F) (N : ℕ) (n p q : ℤ) (e : ℕ)
    (I : Finset J) (x : (C.linearKoszulBicomplex b N).total.X n) :
    C.innerEvalLinear b (N+1) n p q e 0 I ((C.linearKoszulMul b form N).totalMap.f n x) =
      0 := rfl

/-- Multiplication acts on the polynomial coefficient and leaves both exterior
slots and the vertical position fixed. -/
theorem innerEvalLinear_mul_succ (form : ι → F) (N : ℕ) (n p q : ℤ) (e k : ℕ)
    (I : Finset J) (x : (C.linearKoszulBicomplex b N).total.X n) :
    C.innerEvalLinear b (N+1) n p q e (k+1) I ((C.linearKoszulMul b form N).totalMap.f n x) =
      (C.D q).linearMul form k (C.innerEvalLinear b N n p q e k I x) := rfl


/-- In polynomial degree zero, both horizontal differentials of the iterated
construction vanish on the common coordinate. -/
theorem iterEval_d_zero {N : ℕ} {n : ℤ} (I : Finset J) (T : Finset L) (q : ℤ)
    (hN : I.card+T.card+0=N) (hn : q-(I.card:ℤ)-(T.card:ℤ)=n+1)
    (x : ((C.partialKoszulGraded b c).bicomplex N).total.X n) :
    C.iterEval b c N (n+1) (((C.partialKoszulGraded b c).bicomplex N).total.d n (n+1) x)
      ⟨I,T,0,q,hN,hn⟩ =
    (C.d q).mapDegree 0 (C.iterEval b c N n x ⟨I,T,0,q-1,hN,by omega⟩) := by
  let P := C.partialKoszulGraded b c
  let B := P.bicomplex N
  let p₂ := -(T.card:ℤ)
  let q₂ := q-(I.card:ℤ)
  let p₁ := -(I.card:ℤ)
  have hd := B.total_d_apply (n:=n) (m:=n+1) rfl x
  refine (congrArg (fun z : B.Array => ((((z p₂ q₂).val T.card I.card T).val p₁ q).val
    I.card 0).val I) hd).trans ?_
  change C.innerEvalLinear b I.card q₂ p₁ q I.card 0 I
      (P.V q₂ (x.val p₂ (q₂-1)).val T.card I.card T) +
    C.innerEvalLinear b I.card q₂ p₁ q I.card 0 I
      (P.H q₂ (x.val (p₂-1) q₂).val T.card I.card T) = _
  have hv := C.innerEvalLinear_d_zero b I.card (q₂-1) p₁ q I.card I
    ((x.val p₂ (q₂-1)).val T.card I.card T)
  rw [show q₂-1+1=q₂ by omega] at hv
  rw [ShatterGradedCochains.V_apply]
  change C.innerEvalLinear b I.card q₂ p₁ q I.card 0 I
      ((C.linearKoszulBicomplex b I.card).total.d (q₂-1) q₂
        ((x.val p₂ (q₂-1)).val T.card I.card T)) +
    C.innerEvalLinear b I.card q₂ p₁ q I.card 0 I
      (P.H q₂ (x.val (p₂-1) q₂).val T.card I.card T) = _
  rw [hv]
  have hz : C.innerEvalLinear b I.card q₂ p₁ q I.card 0 I
      (P.H q₂ (x.val (p₂-1) q₂).val T.card I.card T) = 0 := by
    by_cases he : I.card=0
    · rw [he, ShatterGradedCochains.H_zero]
      exact (C.innerEvalLinear b 0 q₂ p₁ q 0 0 I).map_zero
    · obtain ⟨m,hm⟩ : ∃ m : ℕ, I.card=m+1 := ⟨I.card-1,by omega⟩
      rw [hm, ShatterGradedCochains.H_succ]
      refine (map_sum (C.innerEvalLinear b (m+1) q₂ p₁ q (m+1) 0 I)
        (fun j => (P.mul j m).f q₂ ((x.val (p₂-1) q₂).val (T.card+1) m (insert j T)))
        (univ \ T)).trans ?_
      refine Finset.sum_eq_zero fun j hj => ?_
      exact C.innerEvalLinear_mul_zero b (c j) m q₂ p₁ q (m+1) I
        ((x.val (p₂-1) q₂).val (T.card+1) m (insert j T))
  rw [hz,add_zero]
  congr 1
  change ((((x.val p₂ (q₂-1)).val T.card I.card T).val p₁ (q-1)).val I.card 0).val I =
    ((((x.val (-(T.card:ℤ)) (q-1-(I.card:ℤ))).val T.card (I.card+0) T).val
      (-(I.card:ℤ)) (q-1)).val I.card 0).val I
  dsimp only [p₂,q₂,p₁]
  have hq : q-(I.card:ℤ)-1=q-1-(I.card:ℤ) := by omega
  rw [hq,Nat.add_zero]

/-- The positive-grade iterated differential is also the vertical coefficient differential
plus the two exterior deletion sums. -/
theorem iterEval_d_succ {N : ℕ} {n : ℤ} (I : Finset J) (T : Finset L) (q : ℤ)
    (k : ℕ) (hN : I.card+T.card+(k+1)=N)
    (hn : q-(I.card:ℤ)-(T.card:ℤ)=n+1)
    (x : ((C.partialKoszulGraded b c).bicomplex N).total.X n) :
    C.iterEval b c N (n+1) (((C.partialKoszulGraded b c).bicomplex N).total.d n (n+1) x)
      ⟨I,T,k+1,q,hN,hn⟩ =
    (C.d q).mapDegree (k+1)
      (C.iterEval b c N n x ⟨I,T,k+1,q-1,hN,by omega⟩) +
    (∑ i : (univ \ I : Finset J), (C.D q).linearMul (b i) k
      (C.iterEval b c N n x ⟨insert i.val I,T,k,q,
        by rw [card_insert_of_notMem (mem_sdiff.mp i.property).2]; omega,
        by rw [card_insert_of_notMem (mem_sdiff.mp i.property).2]; omega⟩)) +
    ∑ j : (univ \ T : Finset L), (C.D q).linearMul (c j) k
      (C.iterEval b c N n x ⟨I,insert j.val T,k,q,
        by rw [card_insert_of_notMem (mem_sdiff.mp j.property).2]; omega,
        by rw [card_insert_of_notMem (mem_sdiff.mp j.property).2]; omega⟩) := by
  let P := C.partialKoszulGraded b c
  let B := P.bicomplex N
  let p₂ := -(T.card:ℤ)
  let q₂ := q-(I.card:ℤ)
  let p₁ := -(I.card:ℤ)
  let k₂ := I.card+k
  have hd := B.total_d_apply (n:=n) (m:=n+1) rfl x
  refine (congrArg (fun z : B.Array => ((((z p₂ q₂).val T.card (k₂+1) T).val p₁ q).val
    I.card (k+1)).val I) hd).trans ?_
  change C.innerEvalLinear b (k₂+1) q₂ p₁ q I.card (k+1) I
      (P.V q₂ (x.val p₂ (q₂-1)).val T.card (k₂+1) T) +
    C.innerEvalLinear b (k₂+1) q₂ p₁ q I.card (k+1) I
      (P.H q₂ (x.val (p₂-1) q₂).val T.card (k₂+1) T) = _
  have hv := C.innerEvalLinear_d_succ b (k₂+1) (q₂-1) p₁ q I.card k I
    ((x.val p₂ (q₂-1)).val T.card (k₂+1) T)
  rw [show q₂-1+1=q₂ by omega] at hv
  rw [ShatterGradedCochains.V_apply]
  change C.innerEvalLinear b (k₂+1) q₂ p₁ q I.card (k+1) I
      ((C.linearKoszulBicomplex b (k₂+1)).total.d (q₂-1) q₂
        ((x.val p₂ (q₂-1)).val T.card (k₂+1) T)) +
    C.innerEvalLinear b (k₂+1) q₂ p₁ q I.card (k+1) I
      (P.H q₂ (x.val (p₂-1) q₂).val T.card (k₂+1) T) = _
  rw [hv, ShatterGradedCochains.H_succ]
  have hsum := map_sum (C.innerEvalLinear b (k₂+1) q₂ p₁ q I.card (k+1) I)
    (fun j => (P.mul j k₂).f q₂ ((x.val (p₂-1) q₂).val (T.card+1) k₂ (insert j T)))
    (univ \ T)
  let A := (C.d q).mapDegree (k+1) (C.innerEvalLinear b (k₂+1) (q₂-1) p₁ (q-1)
    I.card (k+1) I ((x.val p₂ (q₂-1)).val T.card (k₂+1) T))
  let H₁ := ∑ i ∈ univ \ I, (C.D q).linearMul (b i) k
    (C.innerEvalLinear b (k₂+1) (q₂-1) (p₁-1) q (I.card+1) k (insert i I)
      ((x.val p₂ (q₂-1)).val T.card (k₂+1) T))
  refine (congrArg (fun z => A + H₁ + z) hsum).trans ?_
  dsimp only [A,H₁]
  have hh (j : L) : C.innerEvalLinear b (k₂+1) q₂ p₁ q I.card (k+1) I
      ((P.mul j k₂).f q₂ ((x.val (p₂-1) q₂).val (T.card+1) k₂ (insert j T))) =
    (C.D q).linearMul (c j) k
      (C.innerEvalLinear b k₂ q₂ p₁ q I.card k I
        ((x.val (p₂-1) q₂).val (T.card+1) k₂ (insert j T))) :=
    C.innerEvalLinear_mul_succ b (c j) k₂ q₂ p₁ q I.card k I _
  congr 1
  · congr 1
    · congr 1
      change ((((x.val p₂ (q₂-1)).val T.card (k₂+1) T).val p₁ (q-1)).val I.card (k+1)).val I =
        ((((x.val (-(T.card:ℤ)) (q-1-(I.card:ℤ))).val T.card (I.card+(k+1)) T).val
          (-(I.card:ℤ)) (q-1)).val I.card (k+1)).val I
      dsimp only [p₂,q₂,p₁,k₂]
      have hq : q-(I.card:ℤ)-1=q-1-(I.card:ℤ) := by omega
      rw [hq,Nat.add_assoc]
    · rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun i hi => ?_
      congr 1
      change ((((x.val p₂ (q₂-1)).val T.card (k₂+1) T).val (p₁-1) q).val
          (I.card+1) k).val (insert i.val I) =
        ((((x.val (-(T.card:ℤ)) (q-((insert i.val I).card:ℤ))).val T.card
          ((insert i.val I).card+k) T).val (-((insert i.val I).card:ℤ)) q).val
          (insert i.val I).card k).val (insert i.val I)
      dsimp only [p₂,q₂,p₁,k₂]
      rw [card_insert_of_notMem (mem_sdiff.mp i.property).2]
      have hq : q-(I.card:ℤ)-1=q-((I.card+1:ℕ):ℤ) := by omega
      have hp : -(I.card:ℤ)-1= -((I.card+1:ℕ):ℤ) := by omega
      have hk : I.card+k+1=I.card+1+k := by omega
      rw [hq,hp,hk]
  · rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun j hj => ?_
    refine (hh j.val).trans ?_
    congr 1
    change ((((x.val (p₂-1) q₂).val (T.card+1) k₂ (insert j.val T)).val p₁ q).val
        I.card k).val I =
      ((((x.val (-((insert j.val T).card:ℤ)) (q-(I.card:ℤ))).val
        (insert j.val T).card (I.card+k) (insert j.val T)).val (-(I.card:ℤ)) q).val I.card k).val I
    dsimp only [p₂,q₂,p₁,k₂]
    rw [card_insert_of_notMem (mem_sdiff.mp j.property).2]
    have hp : -(T.card:ℤ)-1= -((T.card+1:ℕ):ℤ) := by omega
    rw [hp]


/-- The two evaluations agree after the term equivalence. -/
theorem concatIterEval (N : ℕ) (n : ℤ)
    (x : (C.linearKoszulBicomplex (Sum.elim b c) N).total.X n) :
    C.iterEval b c N n (C.concatIterTermEquiv b c N n x) = C.concatEval b c N n x :=
  LinearEquiv.apply_symm_apply (C.iterEvalEquiv b c N n) (C.concatEvalEquiv b c N n x)

/-- The term equivalence intertwines the differentials. -/
theorem concatIterTermEquiv_d (N : ℕ) (n : ℤ)
    (x : (C.linearKoszulBicomplex (Sum.elim b c) N).total.X n) :
    C.concatIterTermEquiv b c N (n+1)
        ((C.linearKoszulBicomplex (Sum.elim b c) N).total.d n (n+1) x) =
      ((C.partialKoszulGraded b c).bicomplex N).total.d n (n+1)
        (C.concatIterTermEquiv b c N n x) := by
  apply (C.iterEvalEquiv b c N (n+1)).injective
  change C.iterEval b c N (n+1) (C.concatIterTermEquiv b c N (n+1) _) =
    C.iterEval b c N (n+1) _
  rw [C.concatIterEval]
  funext a
  rcases a with ⟨I,T,k,q,hN,hn⟩
  cases k with
  | zero =>
    rw [C.concatEval_d_zero,C.iterEval_d_zero,C.concatIterEval]
  | succ k =>
    rw [C.concatEval_d_succ,C.iterEval_d_succ,C.concatIterEval]

/-- The concatenated and iterated fixed-internal-degree Koszul total cochain
complexes are isomorphic. The comparison preserves internal degree and total cochain
degree, not just their dimensions or Euler characteristics. -/
def concatIterTotalIso (N : ℕ) :
    (C.linearKoszulBicomplex (Sum.elim b c) N).total ≅
      ((C.partialKoszulGraded b c).bicomplex N).total :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (C.concatIterTermEquiv b c N n).toModuleIso)
    (by
      intro n m h
      have he : n+1=m := h
      subst m
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (C.concatIterTermEquiv_d b c N n x).symm)

/-- Consequently their cohomology objects are isomorphic in every degree. -/
def concatIterTotalHomologyIso (N : ℕ) (n : ℤ) :
    (C.linearKoszulBicomplex (Sum.elim b c) N).total.homology n ≅
      ((C.partialKoszulGraded b c).bicomplex N).total.homology n :=
  (homologyFunctor _ _ n).mapIso (C.concatIterTotalIso b c N)

end TopComb.AlgebraicHelly.ShatterRestrictionCochains
