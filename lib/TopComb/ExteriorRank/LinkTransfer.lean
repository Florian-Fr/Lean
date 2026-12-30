module

public import TopComb.ExteriorRank.PartitionParity

@[expose] public section

/-!
# Transfer of cycle conditions to links

For a matrix `L` on finite sets, `fullEval L z w = ∑ s t, z s * L s t * w t` is its bilinear
form on chains, and `extendMatrix` extends a matrix on actual faces by zero.

* `actual_C1_transfer`: the symmetry condition of a form on a link follows from the symmetry of
  the form on actual cycles of the complex; the two cone differences are actual cycles.
* `actual_C2_transfer`: the anchored partition condition transfers from a complex to its links in
  characteristic `2` (using `TopComb.ExteriorRank.partition_parity_transfer`).
-/

noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
open Finset
open scoped BigOperators
open Matrix
open Finset Matrix TopComb.DisjointRank

noncomputable section
open Finset Finsupp TopComb.SetChain Matrix
open scoped BigOperators Classical
namespace TopComb.ExteriorRank
variable {F α : Type*} [Field F] [Fintype α] [LinearOrder α] [CharP F 2]

omit [Fintype α] [LinearOrder α] in
lemma charTwo_neg_one : (-1:F)=1 :=
  (neg_eq_iff_add_eq_zero).mpr (charTwo_add_self (1:F))

omit [Fintype α] in
lemma charTwo_sgn (s : Finset α) (a : α) : sgn F s a=1 := by
  simp [sgn,charTwo_neg_one]

/-- The bilinear form of the matrix `L` on finitely supported chains: `∑ s t, z s * L s t * w t`. -/
def fullEval (L : Finset α → Finset α → F) (z w : Finset α →₀ F) : F :=
  ∑ s : Finset α,∑ t : Finset α,z s*L s t*w t

omit [CharP F 2] in
lemma fullEval_single (L : Finset α → Finset α → F) (s t : Finset α) (a b : F) :
    fullEval L (single s a) (single t b)=a*L s t*b := by
  simp [fullEval,Finsupp.single_apply,mul_ite,ite_mul]

omit [LinearOrder α] [CharP F 2] in
lemma fullEval_add_left (L : Finset α → Finset α → F) (z z' w : Finset α →₀ F) :
    fullEval L (z+z') w=fullEval L z w+fullEval L z' w := by
  simp only [fullEval,Finsupp.add_apply,add_mul,Finset.sum_add_distrib]

omit [LinearOrder α] [CharP F 2] in
lemma fullEval_add_right (L : Finset α → Finset α → F) (z w w' : Finset α →₀ F) :
    fullEval L z (w+w')=fullEval L z w+fullEval L z w' := by
  simp only [fullEval,Finsupp.add_apply,mul_add,Finset.sum_add_distrib]

omit [LinearOrder α] [CharP F 2] in
lemma fullEval_sum_left {ι : Type*} (L : Finset α → Finset α → F) (s : Finset ι)
    (z : ι → Finset α →₀ F) (w : Finset α →₀ F) :
    fullEval L (∑ i∈s,z i) w=∑ i∈s,fullEval L (z i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fullEval]
  | @insert a s ha ih => rw [Finset.sum_insert ha,fullEval_add_left,ih,Finset.sum_insert ha]

omit [LinearOrder α] [CharP F 2] in
lemma fullEval_sum_right {ι : Type*} (L : Finset α → Finset α → F) (s : Finset ι)
    (w : ι → Finset α →₀ F) (z : Finset α →₀ F) :
    fullEval L z (∑ i∈s,w i)=∑ i∈s,fullEval L z (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fullEval]
  | @insert a s ha ih => rw [Finset.sum_insert ha,fullEval_add_right,ih,Finset.sum_insert ha]

lemma fullEval_bdFace (L : Finset α → Finset α → F) (A C : Finset α) :
    fullEval L (bdFace F A) (bdFace F C) =
      ∑ x∈A,∑ y∈C,L (A.erase x) (C.erase y) := by
  simp only [bdFace,charTwo_sgn,one_smul,fullEval_sum_left,fullEval_sum_right,
    fullEval_single,one_mul,mul_one]
  exact Finset.sum_comm

omit [LinearOrder α] [CharP F 2] in
lemma fullEval_swap (L : Finset α → Finset α → F) (z w : Finset α →₀ F) :
    fullEval (fun s t=>L t s) z w=fullEval L w z := by
  unfold fullEval
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

omit [LinearOrder α] [CharP F 2] in
lemma fullEval_add_matrix (L M : Finset α → Finset α → F) (z w : Finset α →₀ F) :
    fullEval (fun s t=>L s t+M s t) z w=fullEval L z w+fullEval M z w := by
  simp only [fullEval,mul_add,add_mul,Finset.sum_add_distrib]

/-- Extend a matrix on actual faces by zero on all other finite subsets. -/
def extendMatrix (S : Set (Finset α)) (d : ℕ) (L : Matrix (Face S d) (Face S d) F) :
    Finset α → Finset α → F :=
  fun s t => if hs:s∈S ∧ s.card=d then
    if ht:t∈S ∧ t.card=d then L ⟨s,hs⟩ ⟨t,ht⟩ else 0 else 0

omit [Fintype α] [LinearOrder α] [CharP F 2] in
@[simp] lemma extendMatrix_face (S : Set (Finset α)) (d : ℕ)
    (L : Matrix (Face S d) (Face S d) F) (s t : Face S d) :
    extendMatrix S d L s.val t.val=L s t := by simp [extendMatrix,s.property,t.property]

omit [Fintype α] [LinearOrder α] [CharP F 2] in
lemma extendMatrix_overlap (S : Set (Finset α)) (d : ℕ)
    (L : Matrix (Face S d) (Face S d) F)
    (hL : ∀ P Q,Disjoint P.val Q.val→L P Q=0) :
    ∀ s t,Disjoint s t→extendMatrix S d L s t=0 := by
  intro s t h
  unfold extendMatrix
  split_ifs with hs ht
  · exact hL ⟨s,hs⟩ ⟨t,ht⟩ h
  · rfl
  · rfl

omit [LinearOrder α] [CharP F 2] in
/-- The zero extension pairs actual chains exactly as the face matrix. -/
theorem fullEval_extendMatrix (S : Set (Finset α)) (d : ℕ)
    (L : Matrix (Face S d) (Face S d) F) (z w : Finset α →₀ F) :
    fullEval (extendMatrix S d L) z w=
      dotProduct (fun P : Face S d=>z P.val) (L *ᵥ (fun Q : Face S d=>w Q.val)) := by
  classical
  unfold fullEval
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]

  calc
    _ = ∑ s∈Finset.univ.filter (fun s : Finset α=>s∈S∧s.card=d),
        ∑ t : Finset α,z s*extendMatrix S d L s t*w t := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s _
      split_ifs with hs
      · rfl
      · simp [extendMatrix,hs]
    _ = ∑ P : Face S d,∑ t : Finset α,z P.val*extendMatrix S d L P.val t*w t :=
      Finset.sum_subtype (F:=faceFintype S d) _ (by simp) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro P _
      calc
        _ = ∑ t∈Finset.univ.filter (fun t : Finset α=>t∈S∧t.card=d),
          z P.val*extendMatrix S d L P.val t*w t := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro t _
          split_ifs with ht
          · rfl
          · simp [extendMatrix,P.property,ht]
        _ = ∑ Q : Face S d,z P.val*extendMatrix S d L P.val Q.val*w Q.val :=
          Finset.sum_subtype (F:=faceFintype S d) _ (by simp) _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro Q _
          rw [extendMatrix_face]
          ring

end TopComb.ExteriorRank


noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
namespace TopComb.ExteriorRank
variable {α F : Type*} [Fintype α] [LinearOrder α] [Field F] [CharP F 2]

omit [Fintype α] in
lemma charTwo_cone_boundary (v : α) (A : Finset α) (hv : v∉A) :
    cone F v (bdFace F A) =
      ∑ x∈A,single (insert v (A.erase x)) 1 := by
  simp only [bdFace,charTwo_sgn,one_smul,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [cone_single,coneFace_of_notMem F (fun h=>hv (Finset.mem_of_mem_erase h)),
    charTwo_sgn,one_smul,one_smul]

lemma fullEval_cone_boundary_pair (L : Finset α → Finset α → F)
    (v w : α) (A C : Finset α) (hv : v∉A) (hw : w∉C) :
    fullEval L (cone F v (bdFace F A)) (cone F w (bdFace F C)) =
      ∑ x∈A,∑ y∈C,L (insert v (A.erase x)) (insert w (C.erase y)) := by
  rw [charTwo_cone_boundary v A hv,charTwo_cone_boundary w C hw]
  simp only [fullEval_sum_left,fullEval_sum_right,fullEval_single,one_mul,mul_one]
  exact Finset.sum_comm

lemma fullEval_cone_boundary_disjoint (L : Finset α → Finset α → F)
    (hL : ∀ s t,Disjoint s t→L s t=0)
    (v w : α) (A C : Finset α) (hv : v∉A) (hw : w∉C)
    (hAC : Disjoint A C) (hvw : v≠w) (hvC : v∉C) (hwA : w∉A) :
    fullEval L (cone F v (bdFace F A)) (cone F w (bdFace F C))=0 := by
  rw [fullEval_cone_boundary_pair L v w A C hv hw]
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  apply hL
  rw [Finset.disjoint_insert_left,Finset.disjoint_insert_right]
  refine ⟨?_,fun h=>hwA (Finset.mem_of_mem_erase h),?_⟩
  · intro h
    exact (Finset.mem_insert.mp h).elim hvw (fun h=>hvC (Finset.mem_of_mem_erase h))
  · exact Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hAC)

omit [Fintype α] [CharP F 2] in
lemma boundary_restricted_support (S : Set (Finset α))
    (hS : ∀ s∈S,∀ t⊆s,t∈S) (n : ℕ) (A : Finset α) (hA : A∈S) (hc : A.card=n+1) :
    supp F (Restricted S A) n (bdFace F A) := by
  have hdown : ∀ s∈Restricted S A,∀ t⊆s,t∈Restricted S A :=
    fun s hs t ht => ⟨hS s hs.1 t ht,ht.trans hs.2⟩
  have hsingle : supp F (Restricted S A) (n+1) (single A 1) :=
    Finsupp.single_mem_supported F 1 ⟨⟨hA,Finset.Subset.rfl⟩,hc⟩
  simpa only [bd_single_one] using supp_bd F hdown hsingle

omit [Fintype α] [CharP F 2] in
lemma cone_boundary_supported (S : Set (Finset α))
    (hS : ∀ s∈S,∀ t⊆s,t∈S) (n : ℕ) (A : Finset α) (hA : A∈S)
    (hc : A.card=n+1) (v : α) (hv : v∉A) (hcone : insert v A∈S) :
    supp F S (n+1) (cone F v (bdFace F A)) := by
  exact supp_restrict_forget S (insert v A) (n+1) _
    (cone_supp_restrict S A n v hv
      (fun s _ hs=>hS _ hcone _ (Finset.insert_subset_insert _ hs)) _
      (boundary_restricted_support S hS n A hA hc))

omit [Fintype α] [CharP F 2] in
lemma cone_boundary_boundary (S : Set (Finset α))
    (hS : ∀ s∈S,∀ t⊆s,t∈S) (n : ℕ) (A : Finset α) (hA : A∈S)
    (hc : A.card=n+1) (v : α) (hv : v∉A) :
    bd F (cone F v (bdFace F A))=bdFace F A :=
  cone_cycle_boundary S A n v hv _ (boundary_restricted_support S hS n A hA hc)
    (bd_bdFace F A)

/-- Lower C1 follows from actual cycle symmetry in the high form.
The two cone differences are actual cycles, not just a formal expansion. -/
theorem actual_C1_transfer
    (S : Set (Finset α)) (hS : ∀ s∈S,∀ t⊆s,t∈S)
    (n : ℕ) (A C : Finset α) (hA : A∈S) (hC : C∈S)
    (ha : A.card=n+1) (hc : C.card=n+1) (hAC : Disjoint A C)
    (v a b : α) (hva : v≠a) (hvb : v≠b) (hab : a≠b)
    (hvA : v∉A) (hvC : v∉C) (haA : a∉A) (haC : a∉C)
    (hbA : b∉A) (hbC : b∉C)
    (hvAS : insert v A∈S) (hvCS : insert v C∈S)
    (haS : insert a A∈S) (hbS : insert b C∈S)
    (L W : Finset α → Finset α → F)
    (hL : ∀ s t,Disjoint s t→L s t=0)
    (hsym : ∀ z w : Finset α →₀ F,
      supp F S (n+1) z→supp F S (n+1) w→bd F z=0→bd F w=0→
        fullEval L z w=fullEval L w z)
    (hW : ∀ R C' : Finset α,R⊆A∪C→C'⊆A∪C→R.card=n→C'.card=n→
      Disjoint R C'→W R C'=L (insert v R) (insert v C')) :
    fullEval (fun s t=>W s t+W t s) (bdFace F A) (bdFace F C)=0 := by
  let z := cone F v (bdFace F A)+cone F a (bdFace F A)
  let w := cone F v (bdFace F C)+cone F b (bdFace F C)
  have hz : supp F S (n+1) z := Submodule.add_mem _
    (cone_boundary_supported S hS n A hA ha v hvA hvAS)
    (cone_boundary_supported S hS n A hA ha a haA haS)
  have hw : supp F S (n+1) w := Submodule.add_mem _
    (cone_boundary_supported S hS n C hC hc v hvC hvCS)
    (cone_boundary_supported S hS n C hC hc b hbC hbS)
  have hzb : bd F z=0 := by
    unfold z
    rw [map_add,cone_boundary_boundary S hS n A hA ha v hvA,
      cone_boundary_boundary S hS n A hA ha a haA]
    ext s
    simp [Finsupp.add_apply,charTwo_add_self]
  have hwb : bd F w=0 := by
    unfold w
    rw [map_add,cone_boundary_boundary S hS n C hC hc v hvC,
      cone_boundary_boundary S hS n C hC hc b hbC]
    ext s
    simp [Finsupp.add_apply,charTwo_add_self]
  have h1 : fullEval L z w =
      fullEval L (cone F v (bdFace F A)) (cone F v (bdFace F C)) := by
    unfold z w
    rw [fullEval_add_left,fullEval_add_right,fullEval_add_right,
      fullEval_cone_boundary_disjoint L hL _ _ _ _ hvA hbC hAC hvb hvC hbA,
      fullEval_cone_boundary_disjoint L hL _ _ _ _ haA hvC hAC hva.symm haC hvA,
      fullEval_cone_boundary_disjoint L hL _ _ _ _ haA hbC hAC hab haC hbA]
    simp
  have h2 : fullEval L w z =
      fullEval L (cone F v (bdFace F C)) (cone F v (bdFace F A)) := by
    unfold z w
    rw [fullEval_add_left,fullEval_add_right,fullEval_add_right,
      fullEval_cone_boundary_disjoint L hL _ _ _ _ hvC haA hAC.symm hva hvA haC,
      fullEval_cone_boundary_disjoint L hL _ _ _ _ hbC hvA hAC.symm hvb.symm hbA hvC,
      fullEval_cone_boundary_disjoint L hL _ _ _ _ hbC haA hAC.symm hab.symm hbA haC]
    simp
  have he := hsym z w hz hw hzb hwb
  rw [h1,h2] at he
  have hW1 : fullEval W (bdFace F A) (bdFace F C)=
      fullEval L (cone F v (bdFace F A)) (cone F v (bdFace F C)) := by
    rw [fullEval_bdFace,fullEval_cone_boundary_pair L v v A C hvA hvC]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    exact hW _ _ ((Finset.erase_subset _ _).trans Finset.subset_union_left)
      ((Finset.erase_subset _ _).trans Finset.subset_union_right)
      (by rw [Finset.card_erase_of_mem hx,ha]; omega)
      (by rw [Finset.card_erase_of_mem hy,hc]; omega)
      (Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hAC))
  have hW2 : fullEval W (bdFace F C) (bdFace F A)=
      fullEval L (cone F v (bdFace F C)) (cone F v (bdFace F A)) := by
    rw [fullEval_bdFace,fullEval_cone_boundary_pair L v v C A hvC hvA]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    exact hW _ _ ((Finset.erase_subset _ _).trans Finset.subset_union_right)
      ((Finset.erase_subset _ _).trans Finset.subset_union_left)
      (by rw [Finset.card_erase_of_mem hx,hc]; omega)
      (by rw [Finset.card_erase_of_mem hy,ha]; omega)
      (Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hAC.symm))
  rw [fullEval_add_matrix,fullEval_swap W (bdFace F A) (bdFace F C),
    hW1,hW2,he,charTwo_add_self]

end TopComb.ExteriorRank


noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
namespace TopComb.ExteriorRank
variable {α F : Type*} [Fintype α] [LinearOrder α] [Field F] [CharP F 2]

/-- The `(r + 1)`-subsets of `J` containing `b`. -/
abbrev HighPart (J : Finset α) (r : ℕ) (b : α) :=
  {A : Finset α // A⊆J ∧ A.card=r+1 ∧ b∈A}
/-- The `r`-subsets of `U \ {a}`. -/
abbrev LowPart (U : Finset α) (r : ℕ) (a : α) :=
  {P : Finset α // P⊆U.erase a ∧ P.card=r}

noncomputable instance highPartFintype (J : Finset α) (r : ℕ) (b : α) : Fintype (HighPart J r b) :=
  Fintype.ofFinite _
noncomputable instance lowPartFintype (U : Finset α) (r : ℕ) (a : α) : Fintype (LowPart U r a) :=
  Fintype.ofFinite _

/-- A high index is a high part `A` with a vertex of `A` and a vertex of `J \ A`. -/
def highIndexEquiv (J : Finset α) (r : ℕ) (b : α) :
    HighIndex J r b ≃ (Σ A : HighPart J r b, ↥A.val × ↥(J\A.val)) where
  toFun z := ⟨⟨z.val.1,z.property.1,z.property.2.1,z.property.2.2.1⟩,
    ⟨⟨z.val.2.1,z.property.2.2.2.1⟩,⟨z.val.2.2,z.property.2.2.2.2⟩⟩⟩
  invFun z := ⟨(z.1.val,z.2.1.val,z.2.2.val),z.1.property.1,z.1.property.2.1,
    z.1.property.2.2,z.2.1.property,z.2.2.property⟩
  left_inv := by intro z; rfl
  right_inv := by intro z; rfl

/-- A low index is a low part `P` with a vertex of `insert a P` and a vertex of `insert a ((U \
{a}) \ P)`. -/
def lowIndexEquiv (U : Finset α) (r : ℕ) (a : α) :
    LowIndex U r a ≃
      (Σ P : LowPart U r a, ↥(insert a P.val) × ↥(insert a ((U.erase a)\P.val))) where
  toFun z := ⟨⟨z.val.1,z.property.1,z.property.2.1⟩,
    ⟨⟨z.val.2.1,z.property.2.2.1⟩,⟨z.val.2.2,z.property.2.2.2⟩⟩⟩
  invFun z := ⟨(z.1.val,z.2.1.val,z.2.2.val),z.1.property.1,z.1.property.2,
    z.2.1.property,z.2.2.property⟩
  left_inv := by intro z; rfl
  right_inv := by intro z; rfl

omit [CharP F 2] in
lemma high_index_sum (J : Finset α) (r : ℕ) (b : α) (W : Finset α → Finset α → F) :
    (∑ z : HighIndex J r b,W (highLeft z) (highRight z)) =
      ∑ A : HighPart J r b,∑ x∈A.val,∑ y∈J\A.val,W (A.val.erase x) ((J\A.val).erase y) := by
  classical
  calc
    _ = ∑ z : (Σ A : HighPart J r b,↥A.val × ↥(J\A.val)),
        W (z.1.val.erase z.2.1.val) ((J\z.1.val).erase z.2.2.val) :=
      Fintype.sum_equiv (highIndexEquiv J r b) _ _ (by intro z; rfl)
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro P _
      rw [Fintype.sum_prod_type]
      change (∑ x : ↥P.val,∑ y : ↥(J\P.val), W (P.val.erase x.val) ((J\P.val).erase y.val)) = _
      calc
        _ = ∑ x∈P.val,∑ y : ↥(J\P.val), W (P.val.erase x) ((J\P.val).erase y.val) :=
          Finset.sum_coe_sort P.val (fun x=>∑ y : ↥(J\P.val),
              W (P.val.erase x) ((J\P.val).erase y.val))
        _ = _ := by
          apply Finset.sum_congr rfl
          intro x _
          exact Finset.sum_coe_sort (J\P.val) (fun y=>W (P.val.erase x) ((J\P.val).erase y))

omit [CharP F 2] in
lemma low_index_sum (U : Finset α) (r : ℕ) (a : α) (W : Finset α → Finset α → F) :
    (∑ z : LowIndex U r a,W (lowLeft z) (lowRight z)) =
      ∑ P : LowPart U r a,∑ x∈insert a P.val,∑ y∈insert a ((U.erase a)\P.val),
        W ((insert a P.val).erase x) ((insert a ((U.erase a)\P.val)).erase y) := by
  classical
  calc
    _ = ∑ z : (Σ P : LowPart U r a,↥(insert a P.val) × ↥(insert a ((U.erase a)\P.val))),
        W ((insert a z.1.val).erase z.2.1.val)
          ((insert a ((U.erase a)\z.1.val)).erase z.2.2.val) :=
      Fintype.sum_equiv (lowIndexEquiv U r a) _ _ (by intro z; rfl)
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro P _
      rw [Fintype.sum_prod_type]
      change (∑ x : ↥(insert a P.val),∑ y : ↥(insert a ((U.erase a)\P.val)),
        W ((insert a P.val).erase x.val) ((insert a ((U.erase a)\P.val)).erase y.val))=_
      calc
        _ = ∑ x∈insert a P.val,∑ y : ↥(insert a ((U.erase a)\P.val)),
            W ((insert a P.val).erase x) ((insert a ((U.erase a)\P.val)).erase y.val) :=
          Finset.sum_coe_sort (insert a P.val) (fun x=>∑ y : ↥(insert a ((U.erase a)\P.val)),
            W ((insert a P.val).erase x) ((insert a ((U.erase a)\P.val)).erase y.val))
        _ = _ := by
          apply Finset.sum_congr rfl
          intro x _
          exact Finset.sum_coe_sort (insert a ((U.erase a)\P.val))
            (fun y=>W ((insert a P.val).erase x) ((insert a ((U.erase a)\P.val)).erase y))

/-- Disjoint halves of a partition lose all cross terms except those in
which both boundary faces retain the common anchor. -/
lemma fullEval_anchor_boundary (L : Finset α → Finset α → F)
    (hL : ∀ s t, Disjoint s t→L s t=0)
    (v : α) (A C : Finset α) (hvA : v∉A) (hvC : v∉C) (hAC : Disjoint A C) :
    fullEval L (bdFace F (insert v A)) (bdFace F (insert v C)) =
      ∑ x∈A,∑ y∈C,L (insert v (A.erase x)) (insert v (C.erase y)) := by
  rw [fullEval_bdFace,Finset.sum_insert hvA,Finset.erase_insert hvA]
  have h0 : (∑ y∈insert v C,L A ((insert v C).erase y))=0 := by
    apply Finset.sum_eq_zero
    intro y _
    apply hL
    exact Finset.disjoint_of_subset_right (Finset.erase_subset _ _)
      (Finset.disjoint_insert_right.mpr ⟨hvA,hAC⟩)
  rw [h0,zero_add]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_insert hvC,Finset.erase_insert hvC]
  have h1 : L ((insert v A).erase x) C=0 :=
    hL _ _ (Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
      (Finset.disjoint_insert_left.mpr ⟨hvC,hAC⟩))
  rw [h1,zero_add,Finset.erase_insert_of_ne (by intro he; exact hvA (he ▸ hx))]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.erase_insert_of_ne (by intro he; exact hvC (he ▸ hy))]

/-- Split unordered lower C2 partitions by the distinguished vertex c.
Complementation converts the transpose contribution to the complementary
half of all ordered partitions. -/
def lowComplementEquiv (U : Finset α) (r : ℕ) (a c : α)
    (hU : U.card=2*r+1) (ha : a∈U) (hc : c∈U.erase a) :
    {P : LowPart U r a // c∈P.val} ≃ {P : LowPart U r a // c∉P.val} where
  toFun P :=
    ⟨⟨(U.erase a)\P.val.val,Finset.sdiff_subset,
      by rw [Finset.card_sdiff_of_subset P.val.property.1,Finset.card_erase_of_mem
          ha,hU,P.val.property.2]; omega⟩,
      fun h => (Finset.mem_sdiff.mp h).2 P.property⟩
  invFun P :=
    ⟨⟨(U.erase a)\P.val.val,Finset.sdiff_subset,
      by rw [Finset.card_sdiff_of_subset P.val.property.1,Finset.card_erase_of_mem
          ha,hU,P.val.property.2]; omega⟩,
      Finset.mem_sdiff.mpr ⟨hc,P.property⟩⟩
  left_inv := by
    intro P
    apply Subtype.ext
    apply Subtype.ext
    exact Finset.sdiff_sdiff_eq_self P.val.property.1
  right_inv := by
    intro P
    apply Subtype.ext
    apply Subtype.ext
    exact Finset.sdiff_sdiff_eq_self P.val.property.1

omit [CharP F 2] in
lemma low_ordered_symmetrization (U : Finset α) (r : ℕ) (a c : α)
    (hU : U.card=2*r+1) (ha : a∈U) (hc : c∈U.erase a)
    (W : Finset α → Finset α → F) :
    (∑ P : {P : LowPart U r a // c∈P.val},
      fullEval (fun s t=>W s t+W t s) (bdFace F (insert a P.val.val))
        (bdFace F (insert a ((U.erase a)\P.val.val)))) =
    ∑ P : LowPart U r a,fullEval W (bdFace F (insert a P.val))
      (bdFace F (insert a ((U.erase a)\P.val))) := by
  classical
  simp only [fullEval_add_matrix,fullEval_swap,Finset.sum_add_distrib]
  have hs := Fintype.sum_subtype_add_sum_subtype (fun P : LowPart U r a=>c∈P.val)
    (fun P=>fullEval W (bdFace F (insert a P.val))
      (bdFace F (insert a ((U.erase a)\P.val))))
  rw [← hs]
  congr 1
  apply Fintype.sum_equiv (lowComplementEquiv U r a c hU ha hc)
  intro P
  change fullEval W (bdFace F (insert a ((U.erase a)\P.val.val)))
    (bdFace F (insert a P.val.val)) =
    fullEval W (bdFace F (insert a ((U.erase a)\P.val.val)))
      (bdFace F (insert a ((U.erase a)\((U.erase a)\P.val.val))))
  rw [Finset.sdiff_sdiff_eq_self P.val.property.1]

/-- Actual boundary-cochain C2 transfer: given the high anchored partition
evaluation, the lower symmetrized one equals it. No symmetry of L or W
is assumed; overlap support and agreement on disjoint pairs are sufficient. -/
theorem actual_C2_transfer
    (U : Finset α) (r : ℕ) (a b v c : α)
    (hU : U.card=2*r+1) (ha : a∈U) (hb : b∉U)
    (hv : v∉insert b U) (hc : c∈U.erase a)
    (L W : Finset α → Finset α → F)
    (hL : ∀ s t,Disjoint s t→L s t=0)
    (hW : ∀ R C : Finset α, R⊆insert b U→C⊆insert b U→
      R.card=r→C.card=r→Disjoint R C→W R C=L (insert v R) (insert v C)) :
    (∑ A : HighPart (insert b U) r b,
      fullEval L (bdFace F (insert v A.val))
        (bdFace F (insert v ((insert b U)\A.val)))) =
    ∑ P : {P : LowPart U r a // c∈P.val},
      fullEval (fun s t=>W s t+W t s)
        (bdFace F (insert a P.val.val))
        (bdFace F (insert a ((U.erase a)\P.val.val))) := by
  classical
  rw [low_ordered_symmetrization U r a c hU ha hc]
  simp_rw [fullEval_bdFace]
  rw [← low_index_sum,low_partition_parity U a r hU ha,
    ← high_partition_parity U b r hU hb,high_index_sum]
  apply Finset.sum_congr rfl
  intro A _
  have hA : A.val⊆insert b U := A.property.1
  have hC : ((insert b U)\A.val)⊆insert b U := Finset.sdiff_subset
  have hcardA : A.val.card=r+1 := A.property.2.1
  have hcardC : ((insert b U)\A.val).card=r+1 := by
    rw [Finset.card_sdiff_of_subset hA,Finset.card_insert_of_notMem hb,hU,hcardA]
    omega
  have hvA : v∉A.val := fun h=>hv (hA h)
  have hvC : v∉(insert b U)\A.val := fun h=>hv (hC h)
  have hd : Disjoint A.val ((insert b U)\A.val) := Finset.disjoint_sdiff
  rw [← fullEval_bdFace,fullEval_anchor_boundary L hL v A.val _ hvA hvC hd]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  symm
  exact hW _ _ ((Finset.erase_subset _ _).trans hA) ((Finset.erase_subset _ _).trans hC)
    (by rw [Finset.card_erase_of_mem hx,hcardA]; omega)
    (by rw [Finset.card_erase_of_mem hy,hcardC]; omega)
    (Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hd))

end TopComb.ExteriorRank

open Matrix
open scoped BigOperators
