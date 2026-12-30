module

public import TopComb.ExteriorRank.AmbientLift

@[expose] public section

/-!
# Cycle forms

A cycle form (`CycleForm S d`) on a family `S` over a field of characteristic `2` is a symmetric
form `B` on a basis `T` of the kernel of the boundary of `d`-vertex faces, together with the
coordinates `R` of the boundaries of `(d + 1)`-vertex faces, such that the two conditions C1
(vanishing on boundaries of disjoint faces) and C2 (the anchored partition condition) hold.

* `CycleForm.map`: scalar extension of cycle forms.
* `formCodim_le`, `form_overlap_lift`: ambient overlap lifts of cycle forms.
* `extend_link_agreement`: zero extensions of link completions agree with the form on disjoint
  pairs avoiding the anchor.
* `completed_link_form`: a completed and symmetrized link matrix gives a cycle form on the
  link.
-/

noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
open Finset
open scoped BigOperators
open Matrix
open Finset Matrix TopComb.DisjointRank
open Finset Finsupp TopComb.SetChain Matrix

noncomputable section
open Finset Finsupp TopComb.SetChain Matrix TopComb.ExteriorRank.Ambient
open scoped BigOperators Classical
namespace TopComb.ExteriorRank
universe u
variable {α F : Type u} [Fintype α] [LinearOrder α] [Field F]

/-- Boundary coordinates extended to arbitrary vertex sets by zero. -/
def rawCoords {S : Set (Finset α)} {d k : ℕ}
    (R : Face S (d+1) → Fin k → F) (A : Finset α) : Fin k → F :=
  if h : A∈S ∧ A.card=d+1 then R ⟨A,h⟩ else 0

omit [Fintype α] [LinearOrder α] in
@[simp] lemma rawCoords_face {S : Set (Finset α)} {d k : ℕ}
    (R : Face S (d+1) → Fin k → F) (A : Face S (d+1)) :
    rawCoords R A.val=R A := by simp [rawCoords,A.property]

/-- All cycle-form data use an actual full basis of the augmented boundary
kernel. C2 uses a labelled element b to orient the unordered partition. -/
structure CycleForm (S : Set (Finset α)) (d : ℕ) where
  /-- The dimension of the cycle space. -/
  k : ℕ
  /-- The basis matrix of the cycle space. -/
  T : Matrix (Face S d) (Fin k) F
  /-- The symmetric form in the cycle basis. -/
  B : Matrix (Fin k) (Fin k) F
  /-- Coordinates of the boundary of a `(d + 1)`-face in the cycle basis. -/
  R : Face S (d+1) → Fin k → F
  injective_T : Function.Injective T.mulVecLin
  range_T : LinearMap.range T.mulVecLin = LinearMap.ker (boundaryMatrix (F:=F) S d).mulVecLin
  boundary_R : ∀ A,T *ᵥ R A=boundaryVector A
  symmetric_B : B.transpose=B
  C1 : ∀ A C : Face S (d+1),Disjoint A.val C.val → dotProduct (R A) (B *ᵥ R C)=0
  C2 : ∀ J : Finset α, J.card=2*d→∀ v b : α,v∉J→insert v J∈S→b∈J→
    (∑ A : HighPart J (d-1) b,
      dotProduct (rawCoords R (insert v A.val))
        (B *ᵥ rawCoords R (insert v (J\A.val))))=1

lemma eval_restriction {I J : Type*} [Fintype I] [Fintype J]
    (T : Matrix I J F) (L : Matrix I I F) (x y : J→F) :
    dotProduct (T *ᵥ x) (L *ᵥ (T *ᵥ y)) =
      dotProduct x ((T.transpose*L*T) *ᵥ y) := by
  rw [dotProduct_comm (T *ᵥ x),Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
    dotProduct_comm (T.transpose *ᵥ (L *ᵥ (T *ᵥ y))),Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec,Matrix.mul_assoc]

lemma eval_symmetric {I : Type*} [Fintype I] (B : Matrix I I F)
    (hB : B.transpose=B) (x y : I→F) :
    dotProduct x (B *ᵥ y)=dotProduct y (B *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,hB,dotProduct_comm]

lemma restrict_chain_closed {S : Set (Finset α)} {d : ℕ}
    (z : Finset α→₀F) (hz : supp F S d z) (hb : bd F z=0) :
    (fun P : Face S d=>z P.val) ∈ LinearMap.ker (boundaryMatrix (F:=F) S d).mulVecLin := by
  have he : extendRow (fun P : Face S d=>z P.val)=chainEquiv z := by
    funext s
    by_cases hs : s∈S∧s.card=d
    · simp [extendRow,hs,chainEquiv_apply]
    · have hzero : z s=0 := by by_contra h; exact hs ((supp_iff F).mp hz s h)
      simp [extendRow,hs,chainEquiv_apply,hzero]
  have hd : functionBd (extendRow (fun P : Face S d=>z P.val))=0 := by
    rw [he]
    unfold functionBd
    simp [hb]
  apply LinearMap.mem_ker.mpr
  funext j
  have h := congrFun hd j.val
  rw [functionBd_apply,sum_extendRow] at h
  change (∑ i : Face S d,bdFace F i.val j.val*z i.val)=0
  simpa only [mul_comm,Pi.zero_apply] using h

lemma cycle_form_symmetric_on_chains {S : Set (Finset α)} {d k : ℕ}
    (T : Matrix (Face S d) (Fin k) F) (B : Matrix (Fin k) (Fin k) F)
    (L : Matrix (Face S d) (Face S d) F)
    (hTrange : LinearMap.range T.mulVecLin = LinearMap.ker (boundaryMatrix (F:=F) S d).mulVecLin)
    (hrel : T.transpose*L*T=B) (hB : B.transpose=B)
    (z w : Finset α→₀F) (hz : supp F S d z) (hw : supp F S d w)
    (hzb : bd F z=0) (hwb : bd F w=0) :
    fullEval (extendMatrix S d L) z w = fullEval (extendMatrix S d L) w z := by
  obtain ⟨x,hx⟩ : (fun P : Face S d=>z P.val) ∈ LinearMap.range T.mulVecLin := by
    rw [hTrange]
    exact restrict_chain_closed z hz hzb
  obtain ⟨y,hy⟩ : (fun P : Face S d=>w P.val) ∈ LinearMap.range T.mulVecLin := by
    rw [hTrange]
    exact restrict_chain_closed w hw hwb
  rw [fullEval_extendMatrix,fullEval_extendMatrix,← hx,← hy,
    Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,eval_restriction,eval_restriction,hrel]
  exact eval_symmetric B hB x y

lemma fullEval_boundary_coords {S : Set (Finset α)} {d k : ℕ}
    (T : Matrix (Face S d) (Fin k) F) (B : Matrix (Fin k) (Fin k) F)
    (R : Face S (d+1) → Fin k → F)
    (hR : ∀ A,T *ᵥ R A=boundaryVector A)
    (L : Matrix (Face S d) (Face S d) F) (hrel : T.transpose*L*T=B)
    (A C : Face S (d+1)) :
    fullEval (extendMatrix S d L) (bdFace F A.val) (bdFace F C.val)=
      dotProduct (R A) (B *ᵥ R C) := by
  rw [fullEval_extendMatrix]
  change dotProduct (boundaryVector A) (L *ᵥ boundaryVector C)=_
  rw [← hR A,← hR C,eval_restriction,hrel]

/-- Transport the basis-form C2 condition to the actual extended face matrix. -/
lemma fullEval_partition_eq_coords {S : Set (Finset α)} (hS : ∀ s∈S,∀ t⊆s,t∈S)
    {d k : ℕ} (hd : 0<d)
    (T : Matrix (Face S d) (Fin k) F) (B : Matrix (Fin k) (Fin k) F)
    (R : Face S (d+1) → Fin k → F) (hR : ∀ A,T *ᵥ R A=boundaryVector A)
    (L : Matrix (Face S d) (Face S d) F) (hrel : T.transpose*L*T=B)
    (J : Finset α) (hJ : J.card=2*d) (v b : α) (hv : v∉J) (hvS : insert v J∈S) (_hb : b∈J) :
    (∑ A : HighPart J (d-1) b,fullEval (extendMatrix S d L)
      (bdFace F (insert v A.val)) (bdFace F (insert v (J\A.val))))=
    (∑ A : HighPart J (d-1) b,
      dotProduct (rawCoords R (insert v A.val)) (B *ᵥ rawCoords R (insert v (J\A.val)))) := by
  apply Finset.sum_congr rfl
  intro A _
  have hAc : A.val.card=d := by have h:=A.property.2.1; omega
  have hCc : (J\A.val).card=d := by rw [Finset.card_sdiff_of_subset A.property.1,hJ,hAc]; omega
  have hAo : v∉A.val := fun h=>hv (A.property.1 h)
  have hCo : v∉J\A.val := fun h=>hv (Finset.mem_sdiff.mp h).1
  let A' : Face S (d+1) :=
    ⟨insert v A.val,hS _ hvS _ (Finset.insert_subset_insert _ A.property.1),by
      rw [Finset.card_insert_of_notMem hAo,hAc]⟩
  let C' : Face S (d+1) :=
    ⟨insert v (J\A.val),hS _ hvS _ (Finset.insert_subset_insert _ Finset.sdiff_subset),by
      rw [Finset.card_insert_of_notMem hCo,hCc]⟩
  change fullEval (extendMatrix S d L) (bdFace F A'.val) (bdFace F C'.val)=
    dotProduct (rawCoords R A'.val) (B *ᵥ rawCoords R C'.val)
  rw [rawCoords_face,rawCoords_face,fullEval_boundary_coords T B R hR L hrel A' C']

lemma fullEval_high_C2 {S : Set (Finset α)} (hS : ∀ s∈S,∀ t⊆s,t∈S)
    {d k : ℕ} (hd : 0<d)
    (T : Matrix (Face S d) (Fin k) F) (B : Matrix (Fin k) (Fin k) F)
    (R : Face S (d+1) → Fin k → F) (hR : ∀ A,T *ᵥ R A=boundaryVector A)
    (hC2 : ∀ J : Finset α, J.card=2*d→∀ v b : α,v∉J→insert v J∈S→b∈J→
      (∑ A : HighPart J (d-1) b,
      dotProduct (rawCoords R (insert v A.val)) (B *ᵥ rawCoords R (insert v (J\A.val))))=1)
    (L : Matrix (Face S d) (Face S d) F) (hrel : T.transpose*L*T=B)
    (J : Finset α) (hJ : J.card=2*d) (v b : α) (hv : v∉J) (hvS : insert v J∈S) (hb : b∈J) :
    (∑ A : HighPart J (d-1) b,fullEval (extendMatrix S d L)
      (bdFace F (insert v A.val)) (bdFace F (insert v (J\A.val))))=1 := by
  rw [← hC2 J hJ v b hv hvS hb]
  apply Finset.sum_congr rfl
  intro A _
  have hAc : A.val.card=d := by have h:=A.property.2.1; omega
  have hCc : (J\A.val).card=d := by rw [Finset.card_sdiff_of_subset A.property.1,hJ,hAc]; omega
  have hAo : v∉A.val := fun h=>hv (A.property.1 h)
  have hCo : v∉J\A.val := fun h=>hv (Finset.mem_sdiff.mp h).1
  let A' : Face S (d+1) :=
    ⟨insert v A.val,hS _ hvS _ (Finset.insert_subset_insert _ A.property.1),by
      rw [Finset.card_insert_of_notMem hAo,hAc]⟩
  let C' : Face S (d+1) :=
    ⟨insert v (J\A.val),hS _ hvS _ (Finset.insert_subset_insert _ Finset.sdiff_subset),by
      rw [Finset.card_insert_of_notMem hCo,hCc]⟩
  change fullEval (extendMatrix S d L) (bdFace F A'.val) (bdFace F C'.val)=
    dotProduct (rawCoords R A'.val) (B *ᵥ rawCoords R C'.val)
  rw [rawCoords_face,rawCoords_face,fullEval_boundary_coords T B R hR L hrel A' C']

end TopComb.ExteriorRank


noncomputable section
open Finset Matrix Finsupp TopComb.SetChain TopComb.ExteriorRank.Ambient TopComb.DisjointRank
open scoped BigOperators Classical
namespace TopComb.ExteriorRank
universe u
variable {α F E : Type u} [Fintype α] [LinearOrder α] [Field F] [Field E]

/-- Evaluation of a coordinate form commutes with any scalar embedding. -/
lemma map_coordinate_eval {k : ℕ} (f : F →+* E) (B : Matrix (Fin k) (Fin k) F)
    (x y : Fin k→F) :
    f (dotProduct x (B *ᵥ y))=dotProduct (f∘x) (B.map f *ᵥ (f∘y)) := by
  rw [RingHom.map_dotProduct]
  congr 1
  funext i
  exact RingHom.map_mulVec f B y i

omit [Fintype α] [LinearOrder α] in
lemma rawCoords_map {S : Set (Finset α)} {d k : ℕ} (R : Face S (d+1)→Fin k→F)
    (f : F→+*E) (A : Finset α) :
    rawCoords (fun P=>f∘R P) A=f∘rawCoords R A := by
  unfold rawCoords
  split_ifs
  · rfl
  · funext i; simp

/-- Scalar extension of all admissibility data, including the two exact
boundary tests. -/
def CycleForm.map {S : Set (Finset α)} {d : ℕ} (P : CycleForm (F:=F) S d) (f : F→+*E) :
    CycleForm (F:=E) S d where
  k := P.k
  T := P.T.map f
  B := P.B.map f
  R := fun A=>f∘P.R A
  injective_T := (cycleBasis_map f P.T P.injective_T P.range_T).1
  range_T := (cycleBasis_map f P.T P.injective_T P.range_T).2
  boundary_R := boundaryCoords_map f P.T P.R P.boundary_R
  symmetric_B := by
    change P.B.transpose.map f=P.B.map f
    rw [P.symmetric_B]
  C1 := by
    intro A C h
    rw [← map_coordinate_eval,P.C1 _ _ h,map_zero]
  C2 := by
    intro J hJ v b hv hS hb
    simp_rw [rawCoords_map,← map_coordinate_eval,← map_sum,P.C2 J hJ v b hv hS hb,map_one]

lemma formCodim_le {S : Set (Finset α)} {d : ℕ} (P : CycleForm (F:=F) S d) :
    faceCount S d-P.k≤faceCount S (d-1) := by
  have hk : P.T.rank=P.k := by
    rw [Matrix.rank,LinearMap.finrank_range_of_inj P.injective_T,Module.finrank_pi,Fintype.card_fin]
  have hk' : P.k=cycleDim (F:=F) S d := by
    rw [← hk,Matrix.rank,P.range_T]
    rfl
  rw [hk']
  exact cycleCodim_le (F:=F) S d

lemma form_overlap_lift {S : Set (Finset α)} (hS : ∀ s∈S,∀ t⊆s,t∈S)
    (D d : ℕ) (hd : d≤D) (h : RobustConic S (supportBound (2*D)+D) (2*D+3))
    (Q : Finset α) (hQ : Q.card≤D-d) (P : CycleForm (F:=F) (Link S Q) d) :
    ∃ L : Matrix (Face (Link S Q) d) (Face (Link S Q) d) F,
      (∀ A C,Disjoint A.val C.val→L A C=0) ∧ P.T.transpose*L*P.T=P.B ∧
      L.rank≤P.B.rank+2*faceCount (Link S Q) (d-1) := by
  obtain ⟨L,hL,hrel,hr⟩ := robust_actual_overlap_lift S hS D d hd h Q hQ P.T P.B
    P.injective_T P.range_T P.R P.boundary_R P.C1
  exact ⟨L,hL,hrel,hr.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (formCodim_le P)) _)⟩

omit [Fintype α] [LinearOrder α] in
lemma extendMatrix_symmetrization (S : Set (Finset α)) (d : ℕ)
    (M : Matrix (Face S d) (Face S d) F) :
    extendMatrix S d (M+M.transpose)=
      (fun s t=>extendMatrix S d M s t+extendMatrix S d M t s) := by
  funext s t
  by_cases hs : s∈S∧s.card=d <;> by_cases ht : t∈S∧t.card=d <;>
    simp [extendMatrix,hs,ht]

omit [Fintype α] in
/-- Extending the link completion and high matrix by zero preserves agreement
on every disjoint r-set pair avoiding the common anchor, including nonfaces. -/
lemma extend_link_agreement {S : Set (Finset α)} {r : ℕ}
    (L : Matrix (Face S (r+1)) (Face S (r+1)) F)
    (f : F→+*E) (v : Vertex S)
    (Z : Matrix (Face (Link S {v.val}) r) (Face (Link S {v.val}) r) E)
    (hZ : ∀ R C,Disjoint R.val C.val→Z R C=f (linkBlock L v R C))
    (R C : Finset α) (hr : R.card=r) (hc : C.card=r)
    (hvR : v.val∉R) (hvC : v.val∉C) (hd : Disjoint R C) :
    extendMatrix (Link S {v.val}) r Z R C =
      extendMatrix S (r+1) (L.map f) (insert v.val R) (insert v.val C) := by
  have hR := link_singleton_iff S v.val R
  have hC := link_singleton_iff S v.val C
  have hr' : (insert v.val R).card=r+1 := by rw [Finset.card_insert_of_notMem hvR,hr]
  have hc' : (insert v.val C).card=r+1 := by rw [Finset.card_insert_of_notMem hvC,hc]
  by_cases hR' : R∈Link S {v.val}
  · have hR'' := (hR.mp hR').2
    by_cases hC' : C∈Link S {v.val}
    · have hC'' := (hC.mp hC').2
      rw [show extendMatrix (Link S {v.val}) r Z R C=
        Z ⟨R,hR',hr⟩ ⟨C,hC',hc⟩ by simp [extendMatrix,hR',hC',hr,hc]]
      rw [hZ _ _ hd]
      simp [extendMatrix,hR'',hC'',hr',hc',linkBlock,dupFace,Matrix.map_apply]
    · have hC'' : insert v.val C∉S := fun he=>hC' (hC.mpr ⟨hvC,he⟩)
      simp [extendMatrix,hR',hC',hR'',hC'',hr,hc,hr',hc']
  · have hR'' : insert v.val R∉S := fun he=>hR' (hR.mpr ⟨hvR,he⟩)
    simp [extendMatrix,hR',hR'',hr,hr']

end TopComb.ExteriorRank


noncomputable section
open Finset Finsupp TopComb.SetChain Matrix TopComb.DisjointRank TopComb.ExteriorRank.Ambient
open scoped BigOperators Classical
namespace TopComb.ExteriorRank
universe u
variable {α F E : Type u} [Fintype α] [LinearOrder α] [Field F] [Field E]
variable [CharP E 2]

/-- High parts of `J` of size `r` containing `c` correspond to the low parts of `insert a J`
(anchor `a`) containing `c`. -/
def orientedLowHighEquiv (J : Finset α) (r : ℕ) (a c : α)
    (ha : a∉J) (hr : 0<r) :
    HighPart J (r-1) c ≃ {P : LowPart (insert a J) r a // c∈P.val} where
  toFun P := ⟨⟨P.val,by rw [Finset.erase_insert ha]; exact P.property.1,
    by have h:=P.property.2.1; omega⟩,P.property.2.2⟩
  invFun P := ⟨P.val.val,by
      intro x hx
      have hh := P.val.property.1 hx
      simpa only [Finset.erase_insert ha] using hh,
    by have h:=P.val.property.2; omega,P.property⟩
  left_inv := by intro P; rfl
  right_inv := by intro P; rfl

omit [CharP E 2] in
lemma orientedLowHigh_sum (J : Finset α) (r : ℕ) (a c : α)
    (ha : a∉J) (hr : 0<r) (W : Finset α→Finset α→E) :
    (∑ A : HighPart J (r-1) c,fullEval W (bdFace E (insert a A.val))
      (bdFace E (insert a (J\A.val)))) =
    ∑ P : {P : LowPart (insert a J) r a // c∈P.val},
      fullEval W (bdFace E (insert a P.val.val))
        (bdFace E (insert a (((insert a J).erase a)\P.val.val))) := by
  apply Fintype.sum_equiv (orientedLowHighEquiv J r a c ha hr)
  intro P
  change fullEval W (bdFace E (insert a P.val)) (bdFace E (insert a (J\P.val))) =
    fullEval W (bdFace E (insert a P.val)) (bdFace E (insert a (((insert a J).erase a)\P.val)))
  rw [Finset.erase_insert ha]

/-- Actual link transfer: a completed (and symmetrized) link matrix gives
a genuine symmetric form on the actual lower-dimensional cycle kernel.
All C1/C2 conditions are preserved. -/
theorem completed_link_form
    (S : Set (Finset α)) (hS : ∀ s∈S,∀ t⊆s,t∈S)
    (r : ℕ) (hr : 0<r) (hcone : Conic S (2*r+4))
    (P : CycleForm (F:=F) S (r+1))
    (L : Matrix (Face S (r+1)) (Face S (r+1)) F)
    (hL : ∀ A C,Disjoint A.val C.val→L A C=0)
    (hrel : P.T.transpose*L*P.T=P.B)
    (f : F→+*E) (v : Vertex S)
    (Z : Matrix (Face (Link S {v.val}) r) (Face (Link S {v.val}) r) E)
    (hZ : ∀ A C,Disjoint A.val C.val→Z A C=f (linkBlock L v A C)) :
    ∃ Q : CycleForm (F:=E) (Link S {v.val}) r,
      Q.B.rank ≤ (Z+Z.transpose).rank := by
  classical
  let K := Link S {v.val}
  have hK : ∀ s∈K,∀ t⊆s,t∈K := link_down S _ hS
  let P' := P.map f
  let L' := L.map f
  have hrel' : P'.T.transpose*L'*P'.T=P'.B := by
    change (P.T.transpose.map f)*L.map f*P.T.map f=P.B.map f
    rw [← Matrix.map_mul,← Matrix.map_mul,hrel]
  have hL' : ∀ A C,Disjoint A.val C.val→L' A C=0 := fun A C hd=> by
    change f (L A C)=0
    rw [hL _ _ hd,map_zero]
  let Lfull := extendMatrix S (r+1) L'
  let W := extendMatrix K r Z
  let V := canonicalCycleMatrix (F:=E) K r
  let R := canonicalBoundaryCoords (F:=E) K r hK
  let B := V.transpose*(Z+Z.transpose)*V
  have hR : ∀ A,V *ᵥ R A=boundaryVector A := canonicalBoundaryCoords_spec K r hK
  have hsym : ∀ z w : Finset α→₀E, supp E S (r+1) z→supp E S (r+1) w→
      bd E z=0→bd E w=0→fullEval Lfull z w=fullEval Lfull w z :=
    cycle_form_symmetric_on_chains P'.T P'.B L' P'.range_T hrel' P'.symmetric_B
  have hAgree : ∀ A C : Finset α,A.card=r→C.card=r→v.val∉A→v.val∉C→
      Disjoint A C→W A C=Lfull (insert v.val A) (insert v.val C) :=
    extend_link_agreement L f v Z hZ
  have hWsym : extendMatrix K r (Z+Z.transpose)=fun s t=>W s t+W t s :=
    extendMatrix_symmetrization K r Z
  refine ⟨{ k := cycleDim (F:=E) K r
            T := V
            B := B
            R := R
            injective_T := canonicalCycleMatrix_injective K r
            range_T := canonicalCycleMatrix_range K r
            boundary_R := hR
            symmetric_B := ?_
            C1 := ?_
            C2 := ?_ },?_⟩
  · unfold B
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      Matrix.transpose_add,Matrix.transpose_transpose,add_comm Z.transpose Z,Matrix.mul_assoc]
  · intro A C hAC
    have hAv := (link_singleton_iff S v.val A.val).mp A.property.1
    have hCv := (link_singleton_iff S v.val C.val).mp C.property.1
    have hAS : A.val∈S := hS _ hAv.2 _ (Finset.subset_insert _ _)
    have hCS : C.val∈S := hS _ hCv.2 _ (Finset.subset_insert _ _)
    let U := insert v.val (A.val∪C.val)
    have hu : U.card≤2*r+3 := by
      have h := Finset.card_union_le A.val C.val
      rw [A.property.2,C.property.2] at h
      exact (Finset.card_insert_le _ _).trans (by omega)
    obtain ⟨a,haU,haCone⟩ := hcone U (by omega)
    obtain ⟨b,hbU,hbCone⟩ := hcone (insert a U)
      ((Finset.card_insert_le _ _).trans (by omega))
    have hUa : A.val⊆U := Finset.subset_union_left.trans (Finset.subset_insert _ _)
    have hUc : C.val⊆U := Finset.subset_union_right.trans (Finset.subset_insert _ _)
    have hva : v.val≠a := fun he=>haU (he ▸ Finset.mem_insert_self v.val (A.val∪C.val))
    have hvb : v.val≠b := fun he=>hbU (Finset.mem_insert_of_mem (he ▸ Finset.mem_insert_self v.val
        (A.val∪C.val)))
    have hab : a≠b := fun he=>hbU (he ▸ Finset.mem_insert_self a U)
    have haA : a∉A.val := fun h=>haU (hUa h)
    have haC : a∉C.val := fun h=>haU (hUc h)
    have hbA : b∉A.val := fun h=>hbU (Finset.mem_insert_of_mem (hUa h))
    have hbC : b∉C.val := fun h=>hbU (Finset.mem_insert_of_mem (hUc h))
    have hz := actual_C1_transfer S hS r A.val C.val hAS hCS A.property.2 C.property.2 hAC
      v.val a b hva hvb hab hAv.1 hCv.1 haA haC hbA hbC hAv.2 hCv.2
      (haCone _ hAS hUa) (hbCone _ hCS (hUc.trans (Finset.subset_insert _ _))) Lfull W
      (extendMatrix_overlap _ _ _ hL') hsym (by
        intro R C' hR' hC' hrc hcc hd
        have hvR : v.val∉R := fun h=>(Finset.mem_union.mp (hR' h)).elim hAv.1 hCv.1
        have hvC' : v.val∉C' := fun h=>(Finset.mem_union.mp (hC' h)).elim hAv.1 hCv.1
        exact hAgree R C' hrc hcc hvR hvC' hd)
    change dotProduct (R A) (B *ᵥ R C)=0
    rw [← fullEval_boundary_coords V B R hR (Z+Z.transpose) rfl A C,hWsym]
    exact hz
  · intro J hJ a c ha hU hc
    let U := insert a J
    have hUc : U.card=2*r+1 := by rw [show U=insert a J from rfl,Finset.card_insert_of_notMem ha,hJ]
    have haU : a∈U := Finset.mem_insert_self _ _
    have hcU : c∈U.erase a := by rw [show U=insert a J from rfl,Finset.erase_insert ha]; exact hc
    have hUv := (link_singleton_iff S v.val U).mp hU
    obtain ⟨b,hbU,hbCone⟩ := hcone (insert v.val U)
      (by rw [Finset.card_insert_of_notMem hUv.1,hUc]; omega)
    have hb : b∉U := fun h=>hbU (Finset.mem_insert_of_mem h)
    have hv : v.val∉insert b U := by
      intro hh
      rcases Finset.mem_insert.mp hh with he|he
      · exact hbU (he ▸ Finset.mem_insert_self v.val U)
      · exact hUv.1 he
    have hJhi : (insert b U).card=2*(r+1) := by rw [Finset.card_insert_of_notMem hb,hUc]; omega
    have hJhiS : insert v.val (insert b U)∈S := by
      rw [Finset.insert_comm]
      exact hbCone _ hUv.2 Finset.Subset.rfl
    have hhigh := fullEval_high_C2 hS (by omega : 0<r+1) P'.T P'.B P'.R
      P'.boundary_R P'.C2 L' hrel' (insert b U) hJhi v.val b hv hJhiS (Finset.mem_insert_self _ _)
    have htrans := actual_C2_transfer U r a b v.val c hUc haU hb hv hcU Lfull W
      (extendMatrix_overlap _ _ _ hL') (by
        intro A C hA hC hr' hc' hd
        exact hAgree A C hr' hc' (fun h=>hv (hA h)) (fun h=>hv (hC h)) hd)
    rw [show Lfull=extendMatrix S (r+1) L' from rfl] at htrans
    have hresult := htrans.symm.trans hhigh
    change (∑ A : HighPart J (r-1) c,dotProduct (rawCoords R (insert a A.val))
      (B *ᵥ rawCoords R (insert a (J\A.val))))=1
    rw [← fullEval_partition_eq_coords hK hr V B R hR (Z+Z.transpose) rfl J hJ a c ha hU hc,
      hWsym,orientedLowHigh_sum J r a c ha hr]
    exact hresult
  · change B.rank≤(Z+Z.transpose).rank
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end TopComb.ExteriorRank
