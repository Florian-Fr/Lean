module

public import TopComb.Heawood.Rank.Decomposition

/-!
# Additive octahedral matrices

A matrix `A` indexed by octahedra (tuples of label pairs) over a field of characteristic two is
additive if it is additive in every label pair of both arguments. It is then determined by the
form `based A` on the tuples of basic label pairs `(0, a)`, which has the same rank.

* `TopComb.Heawood.Geometric.based_rank`, `TopComb.Heawood.Geometric.gram_rank`: rank identities.
* `TopComb.Heawood.Geometric.octahedron_translation`: if `A` is symmetric, additive, vanishes on
  pairs of octahedra that are disjoint in every coordinate, and satisfies the anchored
  nontriviality condition, then `based A` has a decomposition into diagonal forms, is symmetric,
  every partial symmetrization of it is the product form, and its rank is the rank of `A`.
* `TopComb.Heawood.Geometric.octahedron_gram_translation`: the same for a Gram matrix
  `Y^T G Y`, with the rank bounded by the size of `G`.
* `TopComb.Heawood.Geometric.ds_ordered_pair_parity`: a parity identity for pairs of
  octahedra with three labels in every coordinate and a common vertex.
-/

@[expose] public section

namespace TopComb.Heawood.Geometric

open scoped BigOperators
open Matrix

variable {F : Type*} [Field F] [CharP F 2]

/-! The octahedron basis and additivity. -/
/-- A function on label pairs is additive if `g (a, b) + g (b, c) = g (a, c)` for all labels. -/
def addOne {m : ℕ} (g : LabelPair m → F) : Prop :=
  ∀ a b c, g (a,b) + g (b,c) = g (a,c)

theorem addOne_zero {m : ℕ} {g : LabelPair m → F} (h : addOne g)
    (a : Fin (m+1)) : g (a,a) = 0 := by
  have hh := h a a a
  rw [CharTwo.add_self_eq_zero] at hh
  exact hh.symm

theorem addOne_basis {m : ℕ} {g : LabelPair m → F} (h : addOne g)
    (p : LabelPair m) :
    g p = ∑ i : Fin m, pairVec p i * g (basisPair i) := by
  obtain ⟨a,b⟩ := p
  have hs : ∀ c : Fin (m+1),
      (∑ i : Fin m, labelVec c i * g (basisPair i)) = g (0,c) := by
    intro c
    refine Fin.cases ?_ (fun j => ?_) c
    · have hz : g (0,0) = 0 := addOne_zero h 0
      simp [labelVec,Ne.symm (Fin.succ_ne_zero _),hz]
    · simp [labelVec,basisPair,Fin.succ_inj,ite_mul,Finset.sum_ite_eq]
  simp only [pairVec,add_mul,Finset.sum_add_distrib,hs]
  calc
    g (a,b) = g (0,a) + (g (0,a) + g (a,b)) := by rw [CharTwo.add_cancel_left]
    _ = _ := by rw [h 0 a b]

/-- A function on octahedra is additive if it is additive in the label pair of every coordinate. -/
def Additive {d m : ℕ} (f : Oct d m → F) : Prop :=
  ∀ P j, addOne (fun p => f (Function.update P j p))

theorem update_cons_zero {d m : ℕ} (P : Oct (d+1) m) (p : LabelPair m) :
    Function.update P 0 p = Fin.cons p (fun j => P j.succ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.update]

theorem update_cons_succ {d m : ℕ} (p q : LabelPair m)
    (P : Oct d m) (j : Fin d) :
    Function.update (Fin.cons p P : Oct (d+1) m) j.succ q =
      (Fin.cons p (Function.update P j q : Oct d m) : Oct (d+1) m) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [Function.update,Ne.symm (Fin.succ_ne_zero j)]
  · by_cases h : k = j <;> simp [Function.update,h,Fin.succ_inj]

/-- An additive function on octahedra is determined by its values on the octahedra of basic label
pairs. -/
theorem additive_basis {m : ℕ} :
    ∀ {d : ℕ} (f : Oct d m → F), Additive f →
      ∀ P, f P = ∑ x : Idx d m, octVec P x * f (basisOct x) := by
  intro d
  induction d with
  | zero =>
    intro f _ P
    classical
    have h : ∀ x : Idx 0 m, basisOct x = P := fun x => Subsingleton.elim _ _
    simp [octVec,h]
  | succ d ih =>
    intro f hf P
    let T : Oct d m := fun j => P j.succ
    have hp : P = Fin.cons (P 0) T := by
      funext j
      refine Fin.cases ?_ (fun l => ?_) j <;> simp [T]
    let g : LabelPair m → F := fun p => f (Fin.cons p T)
    have hg : addOne g := by
      have h := hf P 0
      unfold addOne at h ⊢
      intro a b c
      simpa only [g,update_cons_zero] using h a b c
    have hhead := addOne_basis hg (P 0)
    change f (Fin.cons (P 0) T) = _ at hhead
    rw [← hp] at hhead
    rw [hhead,sum_pi_succ]
    apply Finset.sum_congr rfl
    intro i _
    let f' : Oct d m → F := fun Q => f (Fin.cons (basisPair i) Q)
    have hf' : Additive f' := by
      intro Q j
      unfold addOne
      intro a b c
      have hh := hf (Fin.cons (basisPair i) Q) j.succ a b c
      simpa only [update_cons_succ,f'] using hh
    have hs := ih f' hf' T
    change pairVec (P 0) i * f' T =
      ∑ y : Idx d m, octVec P (Fin.cons i y) * f (basisOct (Fin.cons i y))
    rw [hs,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    have hbo : basisOct (Fin.cons i y) = Fin.cons (basisPair i) (basisOct y) := by
      funext j
      refine Fin.cases ?_ (fun l => ?_) j <;> simp [basisOct]
    unfold f'
    rw [hbo,show octVec (F:=F) P (Fin.cons i y) =
          pairVec (P 0) i * octVec T y by
      simp [octVec,Fin.prod_univ_succ,T]]
    ring

/-- A matrix indexed by octahedra is additive if it is additive in both arguments. -/
def OctAdditive {d m : ℕ} (A : Matrix (Oct d m) (Oct d m) F) : Prop :=
  (∀ Q, Additive (fun P => A P Q)) ∧
  (∀ P, Additive (fun Q => A P Q))

/-- The form on tuples of basic labels given by the values on the octahedra of basic label pairs. -/
def based {d m : ℕ} (A : Matrix (Oct d m) (Oct d m) F) : Sq d m F :=
  fun x y => A (basisOct x) (basisOct y)

/-- An additive octahedral matrix is the evaluation of its form on basic label pairs. -/
theorem based_eval {d m : ℕ} (A : Matrix (Oct d m) (Oct d m) F)
    (h : OctAdditive A) (P Q : Oct d m) : eval (based A) P Q = A P Q := by
  rw [additive_basis (fun R => A R Q) (h.1 Q) P]
  unfold eval based
  apply Finset.sum_congr rfl
  intro x _
  rw [additive_basis (fun R => A (basisOct x) R) (h.2 (basisOct x)) Q]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

omit [CharP F 2] in
/-- The form on basic label pairs is the only form whose evaluation is the given matrix. -/
theorem based_unique {d m : ℕ} (A : Matrix (Oct d m) (Oct d m) F)
    (B : Sq d m F) (h : ∀ P Q, eval B P Q = A P Q) : B = based A := by
  ext x y
  simpa [based] using h (basisOct x) (basisOct y)

/-- The matrix of the coordinates `octVec P` of the octahedra `P`. -/
def coords {d m : ℕ} : Matrix (Oct d m) (Idx d m) F := fun P x => octVec P x

omit [CharP F 2] in
theorem eval_coords {d m : ℕ} (B : Sq d m F) (P Q : Oct d m) :
    ((coords (d:=d) (m:=m) (F:=F)) * B * (coords (d:=d) (m:=m) (F:=F)).transpose) P Q =
      eval B P Q := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,coords,eval]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

/-- An additive octahedral matrix and its form on basic label pairs have the same rank. -/
theorem based_rank {d m : ℕ} (A : Matrix (Oct d m) (Oct d m) F)
    (h : OctAdditive A) : (based A).rank = A.rank := by
  apply le_antisymm
  · exact Matrix.rank_submatrix_le A basisOct basisOct
  · have he : A = coords * based A * coords.transpose := by
      ext P Q
      rw [eval_coords,based_eval A h]
    calc
      A.rank = (coords * based A * coords.transpose).rank := congrArg Matrix.rank he
      _ ≤ (coords * based A).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (based A).rank := Matrix.rank_mul_le_right _ _

omit [CharP F 2] in
/-- A Gram matrix `Y^T G Y` has rank at most the size of `G`. -/
theorem gram_rank {d m r : ℕ}
    (Y : Matrix (Fin r) (Oct d m) F) (G : Matrix (Fin r) (Fin r) F) :
    (Y.transpose * G * Y).rank ≤ r := by
  calc
    _ ≤ Y.rank := Matrix.rank_mul_le_right _ _
    _ ≤ r := by simpa using Matrix.rank_le_card_height Y

/-! Local diagonal restrictions annihilate disjoint label pairs. -/
omit [CharP F 2] in
theorem labelVec_sum {m : ℕ} (a : Fin (m+1)) :
    ∑ i : Fin m, labelVec (F:=F) a i = if a = 0 then 0 else 1 := by
  refine Fin.cases ?_ (fun j => ?_) a
  · simp [labelVec,Ne.symm (Fin.succ_ne_zero _)]
  · simp [labelVec,Fin.succ_inj]

theorem pairVec_sum {m : ℕ} (p : LabelPair m) :
    ∑ i : Fin m, pairVec (F:=F) p i =
      (if p.1 = 0 then 1 else 0) + (if p.2 = 0 then 1 else 0) := by
  simp only [pairVec,Finset.sum_add_distrib,labelVec_sum]
  by_cases h1 : p.1 = 0 <;> by_cases h2 : p.2 = 0 <;>
    simp [h1,h2,CharTwo.add_self_eq_zero]

omit [CharP F 2] in
theorem pairVec_mul_disjoint {m : ℕ} {p q : LabelPair m} (h : disjoint p q)
    (i : Fin m) : pairVec (F:=F) p i * pairVec q i = 0 := by
  rcases h with ⟨h11,h12,h21,h22⟩
  by_cases hp : p.1 = i.succ
  · have hq1 : q.1 ≠ i.succ := fun h => h11 (hp.trans h.symm)
    have hq2 : q.2 ≠ i.succ := fun h => h12 (hp.trans h.symm)
    simp [pairVec,labelVec,hq1,hq2]
  by_cases hp2 : p.2 = i.succ
  · have hq1 : q.1 ≠ i.succ := fun h => h21 (hp2.trans h.symm)
    have hq2 : q.2 ≠ i.succ := fun h => h22 (hp2.trans h.symm)
    simp [pairVec,labelVec,hq1,hq2]
  · simp [pairVec,labelVec,hp,hp2]

/-- The diagonal forms are independent. -/
theorem diagForm_localInd {m : ℕ} (v : Fin (m+1)) :
    localInd (fun i j : Fin m => diagForm (F:=F) v i j) := by
  intro p q h
  refine Fin.cases ?_ (fun k => ?_) v
  · unfold localEval
    simp only [diagForm,Fin.cases_zero,mul_one]
    rw [← Finset.sum_mul_sum]
    rw [pairVec_sum,pairVec_sum]
    rcases h with ⟨h11,h12,h21,h22⟩
    by_cases hp1 : p.1 = 0
    · have hq1 : q.1 ≠ 0 := fun hz => h11 (hp1.trans hz.symm)
      have hq2 : q.2 ≠ 0 := fun hz => h12 (hp1.trans hz.symm)
      simp [hq1,hq2]
    by_cases hp2 : p.2 = 0
    · have hq1 : q.1 ≠ 0 := fun hz => h21 (hp2.trans hz.symm)
      have hq2 : q.2 ≠ 0 := fun hz => h22 (hp2.trans hz.symm)
      simp [hq1,hq2]
    · simp [hp1,hp2]
  · have hg : ∀ i j : Fin m, diagForm (F:=F) k.succ i j =
          (if i = k then 1 else 0) * (if j = k then 1 else 0) := by
      intro i j
      by_cases hi : i = k <;> by_cases hj : j = k <;>
        simp [diagForm,hi,hj]
    unfold localEval
    simp_rw [hg]
    simp [mul_ite,ite_mul,pairVec_mul_disjoint (F:=F) h k]

/-- The weights in the proof's local disjoint-pair tests annihilate ALL
diagonal restrictions, in the exact entrywise test form used by the
rank induction. -/
theorem disjoint_test_annihilates_diag {m : ℕ} {p q : LabelPair m}
    (h : disjoint p q) (v : Fin (m+1)) :
    ∑ i : Fin m, ∑ j : Fin m,
      diagForm (F:=F) v i j * (pairVec p i * pairVec q j) = 0 := by
  have hh := diagForm_localInd (F:=F) v p q h
  unfold localEval at hh
  calc
    _ = ∑ i : Fin m, ∑ j : Fin m, pairVec p i * diagForm v i j * pairVec q j := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    _ = 0 := hh

/-! Non-triviality and half-symmetrization. -/
/-- The tuple that agrees with `y` on `s` and with `x` outside `s`. -/
def swapRow {d m : ℕ} (s : Finset (Fin d)) (x y : Idx d m) : Idx d m :=
  fun k => if k ∈ s then y k else x k

/-- The partial symmetrization of `B` over the subsets of `S`. -/
def symSum {d m : ℕ} (S : Finset (Fin d)) (B : Sq d m F)
    (x y : Idx d m) : F :=
  ∑ s ∈ S.powerset, B (swapRow s x y) (swapRow s y x)

/-- The product form: one if the tuples differ in every coordinate, and zero otherwise. -/
def productC {d m : ℕ} (x y : Idx d m) : F :=
  ∏ i, if x i = y i then 0 else 1

omit [CharP F 2] in
theorem productC_of_ne {d m : ℕ} (x y : Idx d m)
    (h : ∀ i, x i ≠ y i) : productC (F:=F) x y = 1 := by
  simp [productC,h]

omit [CharP F 2] in
theorem productC_of_eq {d m : ℕ} (x y : Idx d m)
    {i : Fin d} (h : x i = y i) : productC (F:=F) x y = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])

/-- Insert `i` into `s` if it is not in `s`, and remove it otherwise. -/
def toggle {d : ℕ} (i : Fin d) (s : Finset (Fin d)) : Finset (Fin d) :=
  if i ∈ s then s.erase i else insert i s

theorem toggle_mem_subset {d : ℕ} {S s : Finset (Fin d)} {i : Fin d}
    (hi : i ∈ S) (hs : s ⊆ S) : toggle i s ⊆ S := by
  unfold toggle
  split
  · exact (Finset.erase_subset _ _).trans hs
  · exact Finset.insert_subset hi hs

@[simp] theorem toggle_twice {d : ℕ} (i : Fin d) (s : Finset (Fin d)) :
    toggle i (toggle i s) = s := by
  by_cases hi : i ∈ s <;> simp [toggle,hi]

theorem toggle_ne {d : ℕ} (i : Fin d) (s : Finset (Fin d)) :
    toggle i s ≠ s := by
  intro h
  by_cases hi : i ∈ s
  · have h' : i ∈ toggle i s := h.symm ▸ hi
    simp [toggle,hi] at h'
  · have h' : i ∈ toggle i s := by simp [toggle,hi]
    rw [h] at h'
    exact hi h'

theorem swapRow_toggle_eq {d m : ℕ} (s : Finset (Fin d)) (x y : Idx d m)
    (i : Fin d) (h : x i = y i) :
    swapRow (toggle i s) x y = swapRow s x y := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [swapRow,h]
  · by_cases hi : i ∈ s <;> simp [swapRow,toggle,hi,hk]

/-- A partial symmetrization over `S` vanishes at tuples that agree in a coordinate of `S`. -/
theorem symSum_zero_of_eq_mem {d m : ℕ} (S : Finset (Fin d))
    (B : Sq d m F) (x y : Idx d m) {i : Fin d}
    (hi : i ∈ S) (h : x i = y i) : symSum S B x y = 0 := by
  unfold symSum
  apply Finset.sum_involution (fun s _ => toggle i s)
  · intro s _
    rw [swapRow_toggle_eq s x y i h,swapRow_toggle_eq s y x i h.symm,
      CharTwo.add_self_eq_zero]
  · intro s _ _
    exact toggle_ne i s
  · intro s hs
    exact Finset.mem_powerset.mpr (toggle_mem_subset hi (Finset.mem_powerset.mp hs))
  · intro s _
    exact toggle_twice _ _

theorem complement_mem_subset {d : ℕ} {S s : Finset (Fin d)} :
    S \ s ⊆ S := Finset.sdiff_subset

theorem complement_twice {d : ℕ} {S s : Finset (Fin d)} (hs : s ⊆ S) :
    S \ (S \ s) = s := by
  ext i
  by_cases hi : i ∈ s
  · have hiS := hs hi
    simp [hi,hiS]
  · simp [hi]

theorem complement_ne {d : ℕ} {S s : Finset (Fin d)} (hS : S.Nonempty) :
    S \ s ≠ s := by
  obtain ⟨i,hiS⟩ := hS
  intro h
  by_cases hi : i ∈ s
  · have h' : i ∈ S \ s := h.symm ▸ hi
    simp [hi] at h'
  · have h' : i ∈ S \ s := by simp [hiS,hi]
    rw [h] at h'
    exact hi h'

theorem swapRow_complement {d m : ℕ} (S s : Finset (Fin d))
    (hs : s ⊆ S) (x y : Idx d m)
    (h : ∀ i, i ∉ S → x i = y i) :
    swapRow (S \ s) x y = swapRow s y x := by
  funext i
  by_cases hi : i ∈ S
  · by_cases hi' : i ∈ s <;> simp [swapRow,hi,hi']
  · have hi' : i ∉ s := fun hs' => hi (hs hs')
    simp [swapRow,hi,hi',h i hi]

/-- In characteristic two, a partial symmetrization of a symmetric form over a nonempty set `S`
vanishes at tuples that agree outside `S`. -/
theorem symSum_zero_of_eq_outside {d m : ℕ} (S : Finset (Fin d))
    (hS : S.Nonempty) (B : Sq d m F)
    (hB : ∀ x y, B x y = B y x) (x y : Idx d m)
    (hxy : ∀ i, i ∉ S → x i = y i) : symSum S B x y = 0 := by
  unfold symSum
  apply Finset.sum_involution (fun s _ => S \ s)
  · intro s hs
    have hsub := Finset.mem_powerset.mp hs
    rw [swapRow_complement S s hsub x y hxy,
      swapRow_complement S s hsub y x (fun i hi => (hxy i hi).symm)]
    rw [hB (swapRow s y x) (swapRow s x y),CharTwo.add_self_eq_zero]
  · intro s _ _
    exact complement_ne hS
  · intro s _
    exact Finset.mem_powerset.mpr complement_mem_subset
  · intro s hs
    exact complement_twice (Finset.mem_powerset.mp hs)

/-- The all-triples identity for ordered labels in a common anchored
triple in each part. Omitting coordinate `j` selects exactly one orientation
of each unordered octahedron pair. It is required only when `x` and `y`
differ in every coordinate. -/
def anchoredNontrivial {d m : ℕ} (A : Matrix (Oct d m) (Oct d m) F) : Prop :=
  ∀ j : Fin d, ∀ x y : Idx d m, (∀ i, x i ≠ y i) →
    (∑ s ∈ (Finset.univ.erase j).powerset,
      A (basisOct (swapRow s x y)) (basisOct (swapRow s y x))) = 1

/-- For a symmetric anchored nontrivial octahedral matrix, every partial symmetrization over all
coordinates but one is the product form. -/
theorem based_symSum_productC {d m : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Oct d m) (Oct d m) F)
    (hA : ∀ P Q, A P Q = A Q P) (hN : anchoredNontrivial A)
    (j : Fin d) (x y : Idx d m) :
    symSum (Finset.univ.erase j) (based A) x y = productC x y := by
  classical
  by_cases hxy : ∀ i, x i ≠ y i
  · rw [productC_of_ne x y hxy]
    exact hN j x y hxy
  · push Not at hxy
    obtain ⟨i,hi⟩ := hxy
    rw [productC_of_eq x y hi]
    by_cases hij : i = j
    · subst i
      have hS : (Finset.univ.erase j : Finset (Fin d)).Nonempty := by
        have hc : (Finset.univ.erase j : Finset (Fin d)).card = d - 1 := by simp
        exact Finset.card_pos.mp (by rw [hc]; omega)
      apply symSum_zero_of_eq_outside _ hS _ (fun u v => hA _ _) x y
      intro k hk
      have he : k = j := by simpa using hk
      simp [he,hi]
    · exact symSum_zero_of_eq_mem _ _ _ _ (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ i⟩) hi

/-! Exact tensor-ideal annihilator in product-test coordinates. -/
/-- A tuple is the same as a tuple without the coordinate `j` and a label at `j`. -/
def extendEquiv {d m : ℕ} (j : Fin d) :
    DeletedIdx j m × Fin m ≃ Idx d m where
  toFun p := extendAt j p.2 p.1
  invFun x := (restrictAt j x,x j)
  left_inv := by
    intro p
    apply Prod.ext
    · funext i
      simp [restrictAt,i.property]
    · simp
  right_inv := by
    intro x
    funext i
    by_cases h : i = j
    · subst i
      simp
    · simp [restrictAt,h]

theorem sum_extendAt {d m : ℕ} {G : Type*} [AddCommMonoid G]
    (j : Fin d) (f : Idx d m → G) :
    ∑ x, f x = ∑ u : DeletedIdx j m, ∑ a : Fin m, f (extendAt j a u) := by
  rw [← (extendEquiv (m:=m) j).sum_comp f,Fintype.sum_prod_type]
  rfl

/-- The contraction of `B` with a product of local weights. -/
def evalWeights {d m : ℕ} (B : Sq d m F)
    (w : Fin d → Fin m → Fin m → F) : F :=
  ∑ x, ∑ y, B x y * ∏ i, w i (x i) (y i)

omit [CharP F 2] in
theorem evalWeights_pairs {d m : ℕ} (B : Sq d m F) (P Q : Oct d m) :
    evalWeights B (fun k a b => pairVec (P k) a * pairVec (Q k) b) = eval B P Q := by
  unfold evalWeights eval octVec
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.prod_mul_distrib]
  ring

omit [CharP F 2] in
theorem product_weights_split {d m : ℕ} (j : Fin d)
    (w : Fin d → Fin m → Fin m → F)
    (u v : DeletedIdx j m) (a b : Fin m) :
    (∏ k, w k (extendAt j a u k) (extendAt j b v k)) =
      (∏ k : Without j, w k.val (u k) (v k)) * w j a b := by
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
  rw [Finset.prod_subtype (p := fun k : Fin d => k ≠ j) (F := inferInstance)
      (Finset.univ.erase j) (by simp)]
  simp only [extendAt_self]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  rw [extendAt_ne j a u k.val k.property,extendAt_ne j b v k.val k.property]

omit [CharP F 2] in
theorem evalWeights_factor_zero {d m : ℕ} (j : Fin d) (v : Fin (m+1))
    (X : Matrix (DeletedIdx j m) (DeletedIdx j m) F)
    (w : Fin d → Fin m → Fin m → F)
    (hw : (∑ a : Fin m, ∑ b : Fin m, diagForm v a b * w j a b) = 0) :
    evalWeights (fun x y => diagForm v (x j) (y j) *
      X (restrictAt j x) (restrictAt j y)) w = 0 := by
  unfold evalWeights
  rw [sum_extendAt j]
  simp_rw [show ∀ (u : DeletedIdx j m) (a : Fin m),
      (∑ y : Idx d m, diagForm v (extendAt j a u j) (y j) *
          X (restrictAt j (extendAt j a u)) (restrictAt j y) *
          ∏ k, w k (extendAt j a u k) (y k)) =
        ∑ z : DeletedIdx j m, ∑ b : Fin m,
          diagForm v (extendAt j a u j) (extendAt j b z j) *
            X (restrictAt j (extendAt j a u)) (restrictAt j (extendAt j b z)) *
            ∏ k, w k (extendAt j a u k) (extendAt j b z k)
    from fun u a => sum_extendAt j _]
  have hr : ∀ (a : Fin m) (u : DeletedIdx j m), restrictAt j (extendAt j a u) = u := by
    intro a u; funext k; simp [restrictAt,k.property]
  simp only [extendAt_self,hr,product_weights_split]
  apply Finset.sum_eq_zero
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro z _
  have hh : (∑ a : Fin m, ∑ b : Fin m,
      diagForm v a b * X u z * ((∏ k : Without j, w k.val (u k) (z k)) * w j a b))
      = (X u z * ∏ k : Without j, w k.val (u k) (z k)) *
        (∑ a : Fin m, ∑ b : Fin m, diagForm v a b * w j a b) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  rw [hh,hw,mul_zero]

omit [CharP F 2] in
/-- A form with a decomposition is annihilated by all products of local weights orthogonal to the
diagonal forms. -/
theorem deletedDecomp_annihilation {d m : ℕ} {B : Sq d m F}
    (h : HasDeletedDecomp B) (w : Fin d → Fin m → Fin m → F)
    (hw : ∀ j v, (∑ a : Fin m, ∑ b : Fin m, diagForm v a b * w j a b) = 0) :
    evalWeights B w = 0 := by
  obtain ⟨X,hX⟩ := h
  calc
    evalWeights B w = ∑ j : Fin d, ∑ v : Fin (m+1),
        evalWeights (fun x y => diagForm v (x j) (y j) *
          X j v (restrictAt j x) (restrictAt j y)) w := by
      unfold evalWeights
      simp_rw [hX,Finset.sum_mul]
      let g (x y : Idx d m) (j : Fin d) (v : Fin (m+1)) :=
        diagForm v (x j) (y j) * X j v (restrictAt j x) (restrictAt j y) *
          ∏ i, w i (x i) (y i)
      change (∑ x, ∑ y, ∑ j, ∑ v, g x y j v) = ∑ j, ∑ v, ∑ x, ∑ y, g x y j v
      calc
        _ = ∑ x, ∑ j, ∑ y, ∑ v, g x y j v := by
          apply Finset.sum_congr rfl; intro x _
          exact Finset.sum_comm
        _ = ∑ j, ∑ x, ∑ y, ∑ v, g x y j v := Finset.sum_comm
        _ = ∑ j, ∑ x, ∑ v, ∑ y, g x y j v := by
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro x _
          exact Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl; intro j _
          exact Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro v _
      exact evalWeights_factor_zero j v (X j v) w (hw j v)

/-- A form with a decomposition is independent. -/
theorem deletedDecomp_independent {d m : ℕ} {B : Sq d m F}
    (h : HasDeletedDecomp B) : independent B := by
  intro P Q hd
  rw [← evalWeights_pairs]
  exact deletedDecomp_annihilation h _ (fun j v => disjoint_test_annihilates_diag (hd j) v)

/-! Arbitrary finite coordinate set, for recursive deleted-coordinate
rank induction. -/
/-- The elements of `I` other than `j`. -/
abbrev Rest {I : Type*} (j : I) := {i : I // i ≠ j}

/-- A form on `(Fin m)^I` is independent if it is annihilated by all products of local weights
orthogonal to the diagonal forms in some coordinate. -/
def ProductIndependentOn {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (B : Matrix (I → Fin m) (I → Fin m) F) : Prop :=
  ∀ w : I → Fin m → Fin m → F,
    (∀ j v, (∑ a : Fin m, ∑ b : Fin m, diagForm v a b * w j a b) = 0) →
      (∑ x, ∑ y, B x y * ∏ i, w i (x i) (y i)) = 0

/-- A decomposition `B x y = ∑ j, ∑ v, D_v(x j, y j) X_{j,v}(x', y')` with coefficients on the
tuples without the coordinate `j`, for any finite set of coordinates. -/
def HasDecompOn {I : Type*} [Fintype I] {m : ℕ}
    (B : Matrix (I → Fin m) (I → Fin m) F) : Prop :=
  ∃ X : (j : I) → Fin (m+1) → Matrix (Rest j → Fin m) (Rest j → Fin m) F,
    ∀ x y, B x y = ∑ j, ∑ v, diagForm v (x j) (y j) *
      X j v (fun i => x i.val) (fun i => y i.val)

/-- Tuples indexed by `J` are tuples indexed by `I`, along an equivalence `I ≃ J`. -/
def coordEquiv {I J : Type*} (e : I ≃ J) (m : ℕ) :
    (J → Fin m) ≃ (I → Fin m) where
  toFun x i := x (e i)
  invFun x j := x (e.symm j)
  left_inv := by intro x; funext i; simp
  right_inv := by intro x; funext i; simp

/-- Transport a tuple on the coordinates other than `j` along an equivalence. -/
def restPull {I J : Type*} (e : I ≃ J) {j : I} {m : ℕ}
    (x : Rest j → Fin m) : Rest (e j) → Fin m :=
  fun i => x ⟨e.symm i.val,fun hi => i.property (by simpa using congrArg e hi)⟩

omit [CharP F 2] in
theorem pull_prod_test {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (B : Matrix (I → Fin m) (I → Fin m) F)
    (h : ProductIndependentOn B) :
    let e := Fintype.equivFin I
    let B' : Sq (Fintype.card I) m F :=
      fun x y => B (coordEquiv e m x) (coordEquiv e m y)
    ∀ w : Fin (Fintype.card I) → Fin m → Fin m → F,
      (∀ j v, (∑ a : Fin m, ∑ b : Fin m, diagForm v a b * w j a b) = 0) →
      evalWeights B' w = 0 := by
  classical
  dsimp only
  intro w hw
  let e := Fintype.equivFin I
  let w' : I → Fin m → Fin m → F := fun j => w (e j)
  have hz := h w' (fun j v => hw (e j) v)
  unfold evalWeights
  change (∑ x, ∑ y, B (coordEquiv e m x) (coordEquiv e m y) *
        ∏ i, w i (x i) (y i)) = 0
  have he : (∑ x : Fin (Fintype.card I) → Fin m,
        ∑ y : Fin (Fintype.card I) → Fin m,
          B (coordEquiv e m x) (coordEquiv e m y) * ∏ i, w i (x i) (y i)) =
        ∑ x : I → Fin m, ∑ y : I → Fin m, B x y * ∏ i, w' i (x i) (y i) := by
    calc
      _ = ∑ x : Fin (Fintype.card I) → Fin m,
          ∑ y : Fin (Fintype.card I) → Fin m,
          B (coordEquiv e m x) (coordEquiv e m y) *
            ∏ i : I, w' i (coordEquiv e m x i) (coordEquiv e m y i) := by
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        congr 1
        exact (e.prod_comp (fun i => w i (x i) (y i))).symm
      _ = _ := by
        let E := coordEquiv e m
        calc
          _ = ∑ x : Fin (Fintype.card I) → Fin m, ∑ y : I → Fin m,
            B (E x) y * ∏ i, w' i (E x i) (y i) := by
              apply Finset.sum_congr rfl; intro x _
              exact E.sum_comp (fun y : I → Fin m => B (E x) y * ∏ i, w' i (E x i) (y i))
          _ = _ := E.sum_comp
            (fun x : I → Fin m => ∑ y : I → Fin m, B x y * ∏ i, w' i (x i) (y i))
  rw [he]
  exact hz

/-- For `m ≥ 3`, a form on `(Fin m)^I` annihilated by all products of local tests has a
decomposition, for every finite set `I`. -/
theorem productIndependentOn_hasDecomp {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hm : 3 ≤ m) {B : Matrix (I → Fin m) (I → Fin m) F}
    (h : ProductIndependentOn B) :
    HasDecompOn B := by
  classical
  let e := Fintype.equivFin I
  let E := coordEquiv e m
  let B' : Sq (Fintype.card I) m F := fun x y => B (E x) (E y)
  have hB' : independent B' := by
    intro P Q hd
    rw [← evalWeights_pairs]
    exact pull_prod_test B h _ (fun j v => disjoint_test_annihilates_diag (hd j) v)
  obtain ⟨X,hX⟩ := independent_deletedDecomp hm hB'
  refine ⟨fun j v x y => X (e j) v (restPull e x) (restPull e y), ?_⟩
  intro x y
  have hxy := hX (E.symm x) (E.symm y)
  change B (E (E.symm x)) (E (E.symm y)) = _ at hxy
  rw [E.apply_symm_apply,E.apply_symm_apply] at hxy
  rw [hxy]
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro v _
  have hx : restrictAt (e j) (E.symm x) = restPull e (fun i : Rest j => x i.val) := by
    funext i
    rfl
  have hy : restrictAt (e j) (E.symm y) = restPull e (fun i : Rest j => y i.val) := by
    funext i
    rfl
  simp only [hx,hy]
  change diagForm v (x (e.symm (e j))) (y (e.symm (e j))) * _ = _
  rw [e.symm_apply_apply]

/-- A symmetric additive octahedron matrix that is independent and anchored
nontrivial yields the normal form, every half-symmetrization, and the same rank. -/
theorem octahedron_translation {d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m)
    (A : Matrix (Oct d m) (Oct d m) F)
    (hadd : OctAdditive A)
    (hsym : ∀ P Q, A P Q = A Q P)
    (hind : ∀ P Q, (∀ j, disjoint (P j) (Q j)) → A P Q = 0)
    (hnon : anchoredNontrivial A) :
    HasDeletedDecomp (based A) ∧
    (∀ x y, based A x y = based A y x) ∧
    (∀ j x y, symSum (Finset.univ.erase j) (based A) x y = productC x y) ∧
    (based A).rank = A.rank := by
  have hi : independent (based A) := by
    intro P Q h
    rw [based_eval A hadd]
    exact hind P Q h
  exact ⟨independent_deletedDecomp hm hi,
    fun x y => hsym _ _,
    based_symSum_productC hd A hsym hnon,
    based_rank A hadd⟩

/-- The translation of `octahedron_translation` for a Gram matrix `Y^T G Y`: the form `based A`
has a decomposition, is independent, symmetric, its half-symmetrizations are product forms, and
its rank is at most the size of `G`. -/
theorem octahedron_gram_translation {d m r : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m)
    (Y : Matrix (Fin r) (Oct d m) F) (G : Matrix (Fin r) (Fin r) F)
    (hadd : OctAdditive (Y.transpose * G * Y))
    (hsym : ∀ P Q, (Y.transpose * G * Y) P Q = (Y.transpose * G * Y) Q P)
    (hind : ∀ P Q, (∀ j, disjoint (P j) (Q j)) → (Y.transpose * G * Y) P Q = 0)
    (hnon : anchoredNontrivial (Y.transpose * G * Y)) :
    ∃ B : Sq d m F,
      HasDecompOn B ∧ ProductIndependentOn B ∧
      (∀ x y, B x y = B y x) ∧
      (∀ j x y, symSum (Finset.univ.erase j) B x y = productC x y) ∧
      B.rank ≤ r := by
  let A := Y.transpose * G * Y
  obtain ⟨hdec,hBsym,hBhalf,hrank⟩ := octahedron_translation hd hm A hadd hsym hind hnon
  refine ⟨based A,hdec,?_,hBsym,hBhalf,?_⟩
  · intro w hw
    exact deletedDecomp_annihilation hdec w hw
  · rw [hrank]
    exact gram_rank Y G

/-! The combinatorial part of Lemma 4.1 of S. Dzhenzher and A. Skopenkov, in the
three-label model. The distinguished common vertex is 0, and a bit
assigns the nonzero opposite vertices to the two octahedra. -/
/-- The vertex opposite to the common vertex `0` in one of the two octahedra. -/
def opposite (b : Bool) : Fin 3 := if b then 1 else 2

/-- The indicator of the label pair `{0, opposite b}` among the three labels. -/
def inOppPair (a : Fin 3) (b : Bool) : F :=
  if a = 0 ∨ a = opposite b then 1 else 0

/-- The parity of the overlaps of the label pairs of two octahedra in one coordinate. -/
theorem local_overlap_parity (a b : Fin 3) :
    (∑ e : Bool, inOppPair (F:=F) a e * inOppPair b (!e)) =
      if a = b then 0 else 1 := by
  fin_cases a <;> fin_cases b <;>
    simp [inOppPair,opposite,CharTwo.two_eq_zero]

/-- Product-sum identity: selecting one of two orientations independently
in each part yields exactly the disjoint-transversal indicator mod 2. -/
theorem ds_ordered_pair_parity (d : ℕ) (a b : Fin d → Fin 3) :
    (∑ e : Fin d → Bool, ∏ i, inOppPair (F:=F) (a i) (e i) *
        inOppPair (b i) (!(e i))) =
      ∏ i, if a i = b i then 0 else 1 := by
  rw [← Fintype.prod_sum
    (fun i : Fin d => fun e : Bool => inOppPair (F:=F) (a i) e * inOppPair (b i) (!e))]
  apply Finset.prod_congr rfl
  intro i _
  exact local_overlap_parity _ _

end TopComb.Heawood.Geometric
