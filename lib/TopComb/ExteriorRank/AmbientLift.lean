module

public import TopComb.ExteriorRank.LinkTransfer
public import TopComb.ExteriorRank.AmbientLinearAlgebra

@[expose] public section

/-!
# Ambient lifts of cycle forms

The boundary matrix `boundaryMatrix S d` from `d`-vertex faces to `(d - 1)`-vertex faces of a
family `S`, the dimension `cycleDim S d` of its kernel, and a canonical basis of the kernel
(`canonicalCycleMatrix`).

* `actual_overlap_lift`: a form on the actual cycle space whose disjoint-boundary values vanish
  has an ambient lift supported on overlapping pairs of faces, with rank at most the rank of the
  form plus twice the codimension of the cycle space.
* `robust_actual_overlap_lift`, `canonical_robust_actual_overlap_lift`: the same on every link
  of a robustly conic complex, with the canonical cycle basis.
* `cycleCodim_le`, `cycleDim_le_faceCount`: the codimension is at most the number of
  `(d - 1)`-vertex faces.
* `cycleBasis_map`, `boundaryCoords_map`: compatibility with field extensions.
-/

noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
open Matrix
namespace TopComb.ExteriorRank.Ambient
variable {F : Type*} [Field F]

section ChainBridge
open TopComb.SetChain
variable {α : Type*} [Fintype α] [LinearOrder α]
variable {K : Set (Finset α)} {d : ℕ}

/-- Actual boundary matrix from d-vertex faces to (d-1)-vertex faces. -/
def boundaryMatrix (K : Set (Finset α)) (d : ℕ) : Matrix (Face K (d-1)) (Face K d) F :=
  fun j i => bdFace F i.val j.val

/-- Actual boundary vector of a (d+1)-vertex face. -/
def boundaryVector (A : Face K (d+1)) : Face K d → F :=
  fun i => bdFace F A.val i.val

omit [Fintype α] in
lemma bdFace_nonzero_support (hK : ∀ s∈K, ∀ t⊆s, t∈K)
    {s t : Finset α} (hs : s∈K) (hn : bdFace F s t ≠ 0) :
    t∈K ∧ t.card = s.card-1 := by
  classical
  have he : ∃ v ∈ s, s.erase v = t := by
    by_contra! hh
    apply hn
    rw [bdFace_apply]
    exact Finset.sum_eq_zero (fun v hv => by simp [hh v hv])
  obtain ⟨v,hv,rfl⟩ := he
  exact ⟨hK s hs _ (Finset.erase_subset ..), Finset.card_erase_of_mem hv⟩

/-- Zero extension from actual faces into the ambient function chain space. -/
def extendRow (z : Face K d → F) : Chains F α := fun s =>
  if hs : s∈K ∧ s.card=d then z ⟨s,hs⟩ else 0

omit [Fintype α] [LinearOrder α] in
lemma extendRow_face (z : Face K d → F) (s : Face K d) : extendRow z s.val = z s := by
  unfold extendRow
  rw [dite_eq_left s.property]

omit [LinearOrder α] in
/-- Summing on the actual face subtype equals summing its zero extension. -/
lemma sum_extendRow (z : Face K d → F) (f : Finset α → F) :
    ∑ s : Finset α, extendRow z s * f s =
      ∑ s : Face K d, z s * f s.val := by
  classical
  let S := Finset.univ.filter (fun s : Finset α => s∈K ∧ s.card=d)
  have hfilter : (∑ s : Finset α, extendRow z s * f s) =
      ∑ s ∈ S, extendRow z s * f s := by
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : s∈K ∧ s.card=d <;> simp [extendRow,h]
  rw [hfilter, Finset.sum_subtype (p := fun s : Finset α => s∈K ∧ s.card=d)
    (F := inferInstanceAs (Fintype (Face K d)))
    S (by intro s; simp [S]) (fun s => extendRow z s * f s)]
  simp [extendRow_face]

/-- The zero extension of a closed actual-face vector is a closed augmented chain. -/
lemma extendRow_boundary_zero (hK : ∀ s∈K, ∀ t⊆s, t∈K)
    (z : Face K d → F) (hz : (boundaryMatrix (F:=F) K d) *ᵥ z = 0) :
    functionBd (extendRow z) = 0 := by
  classical
  funext s
  rw [functionBd_apply,sum_extendRow]
  by_cases hs : s∈K ∧ s.card=d-1
  · have h := congrFun hz ⟨s,hs⟩
    change (∑ t : Face K d, bdFace F t.val s * z t) = 0 at h
    change (∑ t : Face K d, z t * bdFace F t.val s) = 0
    simpa only [mul_comm] using h
  · apply Finset.sum_eq_zero
    intro t _
    have hh : bdFace F t.val s = 0 := by
      by_contra hn
      have hb := bdFace_nonzero_support hK t.property.1 hn
      exact hs ⟨hb.1, hb.2.trans (congrArg (·-1) t.property.2)⟩
    rw [hh,mul_zero]

/-- Pairwise zero extension of a matrix indexed by actual faces. -/
def extendPair (M : Matrix (Face K d) (Face K d) F) : PairChains F α :=
  fun s t => if ht : t∈K ∧ t.card=d then extendRow (fun i => M i ⟨t,ht⟩) s else 0

omit [Fintype α] [LinearOrder α] in
lemma extendPair_face (M : Matrix (Face K d) (Face K d) F) (s t : Face K d) :
    extendPair M s.val t.val = M s t := by
  unfold extendPair
  rw [dite_eq_left t.property,extendRow_face]

omit [Fintype α] [LinearOrder α] in
lemma extendPair_transpose (M : Matrix (Face K d) (Face K d) F) (s t : Finset α) :
    extendPair M.transpose s t = extendPair M t s := by
  classical
  by_cases hs : s∈K ∧ s.card=d <;> by_cases ht : t∈K ∧ t.card=d <;>
    simp [extendPair,extendRow,hs,ht]

omit [Fintype α] in
lemma extendPair_disjointDegree (M : Matrix (Face K d) (Face K d) F)
    (hM : ∀ i j, ¬Disjoint i.val j.val → M i j = 0) :
    extendPair M ∈ disjointDegree K d d := by
  classical
  intro s t h
  have hs : s∈K ∧ s.card=d := by
    by_contra hn
    exact h (by by_cases ht : t∈K ∧ t.card=d <;> simp [extendPair,extendRow,hn,ht])
  have ht : t∈K ∧ t.card=d := by
    by_contra hn
    exact h (by simp [extendPair,hn])
  refine ⟨hs.1,ht.1,hs.2,ht.2,?_⟩
  by_contra hd
  exact h ((extendPair_face M ⟨s,hs⟩ ⟨t,ht⟩).trans (hM _ _ hd))

lemma extendPair_horizontal_zero (hK : ∀ s∈K, ∀ t⊆s, t∈K)
    (M : Matrix (Face K d) (Face K d) F)
    (hM : boundaryMatrix (F:=F) K d * M = 0) :
    horizontal (extendPair M) = 0 := by
  classical
  funext s t
  by_cases ht : t∈K ∧ t.card=d
  · have hcol : (boundaryMatrix (F:=F) K d) *ᵥ (fun i => M i ⟨t,ht⟩) = 0 := by
      funext j
      exact congrFun (congrFun hM j) ⟨t,ht⟩
    have hh := extendRow_boundary_zero hK (fun i => M i ⟨t,ht⟩) hcol
    change functionBd (fun a => extendPair M a t) s = 0
    simp only [extendPair, dite_eq_left ht]
    exact congrFun hh s
  · change functionBd (fun a => extendPair M a t) s = 0
    have hh : (fun a => extendPair M a t) = (0 : Chains F α) := by funext a; simp [extendPair,ht]
    rw [hh,map_zero]
    rfl

lemma extendPair_vertical_zero (hK : ∀ s∈K, ∀ t⊆s, t∈K)
    (M : Matrix (Face K d) (Face K d) F)
    (hM : M * (boundaryMatrix (F:=F) K d).transpose = 0) :
    vertical (extendPair M) = 0 := by
  classical
  have hMt : boundaryMatrix (F:=F) K d * M.transpose = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero]
      using congrArg Matrix.transpose hM
  have hh := extendPair_horizontal_zero hK M.transpose hMt
  funext s t
  have h := congrFun (congrFun hh t) s
  simp only [horizontal_apply,extendPair_transpose] at h
  rw [vertical_apply]
  change (∑ x, extendPair M s x * bdFace F x t) = 0
  exact h

/-- Columns of the actual cycle-coordinate inclusion are killed by the boundary. -/
lemma boundary_mul_cycleBasis {k : ℕ} (T : Matrix (Face K d) (Fin k) F)
    (hTrange : LinearMap.range T.mulVecLin = LinearMap.ker (boundaryMatrix (F:=F) K d).mulVecLin) :
    boundaryMatrix (F:=F) K d * T = 0 := by
  classical
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul]
  simp only [Matrix.toLin'_apply', Matrix.mulVecLin_zero]
  apply (LinearMap.range_le_ker_iff.mp hTrange.le)

end ChainBridge

section ActualLift
open TopComb.SetChain
variable {α : Type*} [Fintype α] [LinearOrder α]
variable {K : Set (Finset α)} {d k : ℕ}

/-- Pairing with a fixed matrix is linear in the first matrix. -/
def pairLeft {J : Type*} [Fintype J] (B : Matrix J J F) : Matrix J J F →ₗ[F] F where
  toFun U := pair U B
  map_add' U V := by
    unfold pair
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a U := by
    unfold pair
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum, mul_assoc, RingHom.id_apply]

lemma pair_vecMulVec {J : Type*} [Fintype J] (x y : J → F) (B : Matrix J J F) :
    pair (Matrix.vecMulVec x y) B = dotProduct x (B *ᵥ y) := by
  unfold pair dotProduct Matrix.mulVec
  simp only [Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Extend cycle coordinates of actual (d+1)-faces by zero. -/
def extendBoundaryCoords (R : Face K (d+1) → (Fin k → F)) :
    Finset α → (Fin k → F) := fun A =>
  if h : A∈K ∧ A.card=d+1 then R ⟨A,h⟩ else 0

/-- Hypothesis of genuine disjoint pair-chain expansion; discharged below by
the robust-conicity theorem. -/
def DisjointExpansion (K : Set (Finset α)) (d : ℕ) : Prop :=
  ∀ z : PairChains F α, z∈disjointDegree K d d →
    horizontal z=0 → vertical z=0 →
    ∃ b∈disjointDegree K (d+1) (d+1), ∀ s t : Finset α,
      z s t = ∑ A : Finset α, ∑ C : Finset α,
        b A C * bdFace F A s * bdFace F C t

/-- Actual cycle forms satisfying disjoint-boundary vanishing have ambient overlap lifts.
No symmetry is needed here. The bound is on the actual matrix rank. -/
theorem actual_overlap_lift (hK : ∀ s∈K, ∀ t⊆s, t∈K)
    (hExp : DisjointExpansion (F:=F) K d)
    (T : Matrix (Face K d) (Fin k) F) (B : Matrix (Fin k) (Fin k) F)
    (hTinj : Function.Injective T.mulVecLin)
    (hTrange : LinearMap.range T.mulVecLin = LinearMap.ker (boundaryMatrix (F:=F) K d).mulVecLin)
    (R : Face K (d+1) → (Fin k → F))
    (hR : ∀ A, T *ᵥ R A = boundaryVector A)
    (hC1 : ∀ A C, Disjoint A.val C.val → dotProduct (R A) (B *ᵥ R C) = 0) :
    ∃ L : Matrix (Face K d) (Face K d) F,
      (∀ P Q, Disjoint P.val Q.val → L P Q = 0) ∧ T.transpose * L * T = B ∧
      L.rank ≤ B.rank + 2*(faceCount K d-k) := by
  classical
  have hAnn (U : Matrix (Fin k) (Fin k) F)
      (hU : ∀ i j, ¬Disjoint i.val j.val → (T*U*T.transpose) i j=0) :
      pair U B = 0 := by
    let M := T*U*T.transpose
    let z := extendPair M
    have hz := extendPair_disjointDegree M hU
    have hDT := boundary_mul_cycleBasis T hTrange
    have hDTr : T.transpose * (boundaryMatrix (F:=F) K d).transpose = 0 := by
      simpa only [Matrix.transpose_mul,Matrix.transpose_zero] using congrArg Matrix.transpose hDT
    have hMhor : boundaryMatrix (F:=F) K d * M = 0 := by
      calc
        _ = ((boundaryMatrix (F:=F) K d*T)*U)*T.transpose := by simp only [M, Matrix.mul_assoc]
        _ = 0 := by simp [hDT]
    have hMver : M * (boundaryMatrix (F:=F) K d).transpose = 0 := by
      simp [M,Matrix.mul_assoc,hDTr]
    obtain ⟨b,hb,hbe⟩ := hExp z hz
      (extendPair_horizontal_zero hK M hMhor) (extendPair_vertical_zero hK M hMver)
    let r := extendBoundaryCoords R
    let W : Matrix (Fin k) (Fin k) F := ∑ A : Finset α, ∑ C : Finset α,
      b A C • Matrix.vecMulVec (r A) (r C)
    have hMW : T*W*T.transpose = M := by
      unfold W
      simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose]
      ext x y
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
      rw [← extendPair_face M x y]
      change _ = z x.val y.val
      rw [hbe]
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro C _
      by_cases hzero : b A C = 0
      · simp [hzero]
      · obtain ⟨hA,hC,hAc,hCc,_⟩ := hb A C hzero
        have hrA : T *ᵥ r A = boundaryVector (⟨A,⟨hA,hAc⟩⟩ : Face K (d+1)) := by
          simp only [r,extendBoundaryCoords,dite_eq_left (show A∈K ∧ A.card=d+1 from ⟨hA,hAc⟩)]
          exact hR _
        have hrC : T *ᵥ r C = boundaryVector (⟨C,⟨hC,hCc⟩⟩ : Face K (d+1)) := by
          simp only [r,extendBoundaryCoords,dite_eq_left (show C∈K ∧ C.card=d+1 from ⟨hC,hCc⟩)]
          exact hR _
        rw [hrA,hrC]
        simp only [boundaryVector]
        ring
    have hWU : W = U := conjugate_injective T hTinj hMW
    rw [← hWU]
    change pairLeft B W = 0
    unfold W
    simp only [map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_eq_zero
    intro A _
    apply Finset.sum_eq_zero
    intro C _
    by_cases hzero : b A C = 0
    · simp [hzero]
    · obtain ⟨hA,hC,hAc,hCc,hdisj⟩ := hb A C hzero
      change b A C * pair (Matrix.vecMulVec (r A) (r C)) B = 0
      rw [pair_vecMulVec]
      have h1 := hC1 (⟨A,⟨hA,hAc⟩⟩ : Face K (d+1)) (⟨C,⟨hC,hCc⟩⟩ : Face K (d+1)) hdisj
      simp only [r,extendBoundaryCoords,dite_eq_left (show A∈K ∧ A.card=d+1 from ⟨hA,hAc⟩),
        dite_eq_left (show C∈K ∧ C.card=d+1 from ⟨hC,hCc⟩)]
      rw [h1,mul_zero]
  obtain ⟨L,hL,hE⟩ := overlap_lift_of_annihilator T B (fun i j => Disjoint i.val j.val) hAnn
  refine ⟨L,hL,hE,?_⟩
  have hRank := rank_codim_bound T hTinj L
  rw [hE] at hRank
  simpa [faceCount] using hRank

/-- Full instantiation on any link of a robustly conic complex, with the elementary support
cutoff `supportBound`. -/
theorem robust_actual_overlap_lift (S : Set (Finset α))
    (hS : ∀ s∈S, ∀ t⊆s, t∈S) (D d : ℕ) (hd : d≤D)
    (h : RobustConic S (supportBound (2*D)+D) (2*D+3))
    (Q : Finset α) (hQ : Q.card≤D-d) {k : ℕ}
    (T : Matrix (Face (Link S Q) d) (Fin k) F) (B : Matrix (Fin k) (Fin k) F)
    (hTinj : Function.Injective T.mulVecLin)
    (hTrange : LinearMap.range T.mulVecLin = LinearMap.ker (boundaryMatrix (F:=F) (Link S Q)
        d).mulVecLin)
    (R : Face (Link S Q) (d+1) → (Fin k → F))
    (hR : ∀ A, T *ᵥ R A = boundaryVector A)
    (hC1 : ∀ A C, Disjoint A.val C.val → dotProduct (R A) (B *ᵥ R C) = 0) :
    ∃ L : Matrix (Face (Link S Q) d) (Face (Link S Q) d) F,
      (∀ P Q, Disjoint P.val Q.val → L P Q = 0) ∧ T.transpose * L * T = B ∧
      L.rank ≤ B.rank + 2*(faceCount (Link S Q) d-k) :=
  actual_overlap_lift (link_down S Q hS)
    (fun z hz hx hy => robust_disjoint_boundary_expansion S hS D d hd h Q hQ z hz hx hy)
    T B hTinj hTrange R hR hC1

end ActualLift

section CanonicalCycleBasis
open TopComb.SetChain
variable {α : Type*} [Fintype α] [LinearOrder α]
variable (K : Set (Finset α)) (d : ℕ)

/-- The dimension of the actual augmented cycle kernel. -/
def cycleDim : ℕ :=
  Module.finrank F (LinearMap.ker (boundaryMatrix (F:=F) K d).mulVecLin)

/-- A basis of the actual kernel, with finite dimension given by cycleDim. -/
noncomputable def cycleBasis :
    Module.Basis (Fin (cycleDim (F:=F) K d)) F
      (LinearMap.ker (boundaryMatrix (F:=F) K d).mulVecLin) :=
  Module.finBasis F _

/-- The coordinate inclusion into actual d-face chains. -/
def canonicalCycleMatrix : Matrix (Face K d) (Fin (cycleDim (F:=F) K d)) F :=
  LinearMap.toMatrix'
    ((LinearMap.ker (boundaryMatrix (F:=F) K d).mulVecLin).subtype.comp
      (cycleBasis (F:=F) K d).equivFun.symm.toLinearMap)

lemma canonicalCycleMatrix_mulVecLin :
    (canonicalCycleMatrix (F:=F) K d).mulVecLin =
      ((LinearMap.ker (boundaryMatrix (F:=F) K d).mulVecLin).subtype.comp
        (cycleBasis (F:=F) K d).equivFun.symm.toLinearMap) := by
  classical
  rw [← Matrix.toLin'_apply',canonicalCycleMatrix,Matrix.toLin'_toMatrix']

theorem canonicalCycleMatrix_injective :
    Function.Injective (canonicalCycleMatrix (F:=F) K d).mulVecLin := by
  rw [canonicalCycleMatrix_mulVecLin]
  exact Subtype.val_injective.comp (cycleBasis (F:=F) K d).equivFun.symm.injective

theorem canonicalCycleMatrix_range :
    LinearMap.range (canonicalCycleMatrix (F:=F) K d).mulVecLin =
      LinearMap.ker (boundaryMatrix (F:=F) K d).mulVecLin := by
  rw [canonicalCycleMatrix_mulVecLin]
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ((cycleBasis (F:=F) K d).equivFun.symm x).property
  · intro hz
    refine ⟨(cycleBasis (F:=F) K d).equivFun ⟨z,hz⟩,?_⟩
    simp

/-- The boundary of an actual face belongs to the actual cycle kernel. -/
theorem boundaryVector_closed (hK : ∀ s∈K, ∀ t⊆s, t∈K) (A : Face K (d+1)) :
    boundaryVector (F:=F) A ∈ LinearMap.ker (boundaryMatrix K d).mulVecLin := by
  classical
  have he : extendRow (boundaryVector (F:=F) A) =
      chainEquiv (bdFace F A.val) := by
    funext s
    by_cases hs : s∈K ∧ s.card=d
    · rw [show extendRow (boundaryVector (F:=F) A) s =
          extendRow (boundaryVector (F:=F) A) (⟨s,hs⟩ : Face K d).val from rfl,extendRow_face]
      rfl
    · have hh : bdFace F A.val s = 0 := by
        by_contra hn
        obtain ⟨hm,hc⟩ := bdFace_nonzero_support hK A.property.1 hn
        exact hs ⟨hm,by rw [hc,A.property.2]; omega⟩
      simp [extendRow,hs,chainEquiv_apply,hh]
  have hb : functionBd (extendRow (boundaryVector (F:=F) A)) = 0 := by
    rw [he]
    unfold functionBd
    simp [bd_bdFace]
  apply LinearMap.mem_ker.mpr
  funext j
  have hj := congrFun hb j.val
  rw [functionBd_apply,sum_extendRow] at hj
  change (∑ i : Face K d, bdFace F i.val j.val * boundaryVector (F:=F) A i) = 0
  change (∑ i : Face K d, boundaryVector (F:=F) A i * bdFace F i.val j.val) = 0 at hj
  simpa only [mul_comm] using hj

/-- Coordinates of the actual boundary vector in the canonical kernel basis. -/
def canonicalBoundaryCoords (hK : ∀ s∈K, ∀ t⊆s, t∈K) (A : Face K (d+1)) :
    Fin (cycleDim (F:=F) K d) → F :=
  (cycleBasis (F:=F) K d).equivFun ⟨boundaryVector A,boundaryVector_closed K d hK A⟩

theorem canonicalBoundaryCoords_spec (hK : ∀ s∈K, ∀ t⊆s, t∈K) (A : Face K (d+1)) :
    canonicalCycleMatrix (F:=F) K d *ᵥ canonicalBoundaryCoords K d hK A =
      boundaryVector A := by
  rw [← Matrix.mulVecLin_apply,canonicalCycleMatrix_mulVecLin]
  simp [canonicalBoundaryCoords]

/-- No basis or boundary-coordinate witness needs to be supplied when using the
canonical cycle basis: the actual ambient lift follows from C1 for these coordinates. -/
theorem canonical_actual_overlap_lift (hK : ∀ s∈K, ∀ t⊆s, t∈K)
    (hExp : DisjointExpansion (F:=F) K d)
    (B : Matrix (Fin (cycleDim (F:=F) K d)) (Fin (cycleDim (F:=F) K d)) F)
    (hC1 : ∀ (A C : Face K (d+1)), Disjoint A.val C.val →
      dotProduct (canonicalBoundaryCoords K d hK A) (B *ᵥ canonicalBoundaryCoords K d hK C) = 0) :
    ∃ L : Matrix (Face K d) (Face K d) F,
      (∀ P Q, Disjoint P.val Q.val → L P Q = 0) ∧
      (canonicalCycleMatrix K d).transpose * L * canonicalCycleMatrix K d = B ∧
      L.rank ≤ B.rank + 2*(faceCount K d-cycleDim (F:=F) K d) :=
  actual_overlap_lift hK hExp _ B (canonicalCycleMatrix_injective K d)
    (canonicalCycleMatrix_range K d) (canonicalBoundaryCoords K d hK)
    (canonicalBoundaryCoords_spec K d hK) hC1

/-- The codimension of the cycle kernel is bounded by the number of (d-1)-vertex
faces; this is precisely the face-number overhead in the rank recurrence. -/
theorem cycleCodim_le :
    faceCount K d - cycleDim (F:=F) K d ≤ faceCount K (d-1) := by
  have h := (boundaryMatrix (F:=F) K d).mulVecLin.finrank_range_add_finrank_ker
  have hr := Submodule.finrank_le (LinearMap.range (boundaryMatrix (F:=F) K d).mulVecLin)
  simp only [Module.finrank_pi] at h hr
  unfold faceCount cycleDim
  omega

theorem canonical_robust_actual_overlap_lift (S : Set (Finset α))
    (hS : ∀ s∈S, ∀ t⊆s, t∈S) (D d : ℕ) (hd : d≤D)
    (h : RobustConic S (supportBound (2*D)+D) (2*D+3))
    (Q : Finset α) (hQ : Q.card≤D-d)
    (B : Matrix (Fin (cycleDim (F:=F) (Link S Q) d)) (Fin (cycleDim (F:=F) (Link S Q) d)) F)
    (hC1 : ∀ (A C : Face (Link S Q) (d+1)), Disjoint A.val C.val →
      dotProduct (canonicalBoundaryCoords (Link S Q) d (link_down S Q hS) A)
        (B *ᵥ canonicalBoundaryCoords (Link S Q) d (link_down S Q hS) C) = 0) :
    ∃ L : Matrix (Face (Link S Q) d) (Face (Link S Q) d) F,
      (∀ P Q', Disjoint P.val Q'.val → L P Q' = 0) ∧
      (canonicalCycleMatrix (Link S Q) d).transpose * L * canonicalCycleMatrix (Link S Q) d = B ∧
      L.rank ≤ B.rank + 2*faceCount (Link S Q) (d-1) := by
  obtain ⟨L,hL,hE,hr⟩ := canonical_actual_overlap_lift (Link S Q) d (link_down S Q hS)
    (fun z hz hx hy => robust_disjoint_boundary_expansion S hS D d hd h Q hQ z hz hx hy) B hC1
  exact ⟨L,hL,hE,hr.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (cycleCodim_le (F:=F) (Link S
      Q) d)) _)⟩

end CanonicalCycleBasis

section ScalarExtension
open TopComb.SetChain
variable {α : Type*} [Fintype α] [LinearOrder α] {E : Type*} [Field E]
variable {K : Set (Finset α)} {d k : ℕ}

omit [Fintype α] in
lemma bdFace_scalar_map (f : F →+* E) (s t : Finset α) :
    f (bdFace F s t) = bdFace E s t := by
  classical
  simp only [bdFace_apply,map_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : s.erase v=t <;> simp [h,sgn]

omit [Fintype α] in
theorem boundaryMatrix_map (f : F →+* E) :
    (boundaryMatrix (F:=F) K d).map f = boundaryMatrix (F:=E) K d := by
  ext i j
  exact bdFace_scalar_map f j.val i.val

omit [Fintype α] in
theorem boundaryVector_map (f : F →+* E) (A : Face K (d+1)) :
    (fun j => f (boundaryVector (F:=F) A j)) = boundaryVector (F:=E) A := by
  funext j
  exact bdFace_scalar_map f A.val j.val

/-- A cycle-basis inclusion remains a cycle-basis inclusion under scalar extension. -/
theorem cycleBasis_map (f : F →+* E) (T : Matrix (Face K d) (Fin k) F)
    (hTinj : Function.Injective T.mulVecLin)
    (hTrange : LinearMap.range T.mulVecLin = LinearMap.ker (boundaryMatrix (F:=F) K d).mulVecLin) :
    Function.Injective (T.map f).mulVecLin ∧
      LinearMap.range (T.map f).mulVecLin =
        LinearMap.ker (boundaryMatrix (F:=E) K d).mulVecLin := by
  classical
  obtain ⟨A,hA⟩ := exists_leftInverse_matrix T hTinj
  have hA' : A.map f * T.map f = 1 := by
    rw [← Matrix.map_mul,hA,Matrix.map_one f (map_zero _) (map_one _)]
  have hTinj' : Function.Injective (T.map f).mulVecLin := by
    apply Function.LeftInverse.injective (g:=(A.map f).mulVecLin)
    intro v
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,hA',Matrix.one_mulVec]
  refine ⟨hTinj',Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · apply LinearMap.range_le_ker_iff.mpr
    rw [← Matrix.mulVecLin_mul,← boundaryMatrix_map f,← Matrix.map_mul,boundary_mul_cycleBasis T
        hTrange,
      Matrix.map_zero f (map_zero _),Matrix.mulVecLin_zero]
  · have h1 := (boundaryMatrix (F:=F) K d).mulVecLin.finrank_range_add_finrank_ker
    have h2 := (boundaryMatrix (F:=E) K d).mulVecLin.finrank_range_add_finrank_ker
    have h3 : (boundaryMatrix (F:=E) K d).rank = (boundaryMatrix (F:=F) K d).rank := by
      rw [← boundaryMatrix_map f,DisjointRank.rank_map]
    have h4 : (T.map f).rank = T.rank := DisjointRank.rank_map f T
    rw [Matrix.rank,Matrix.rank] at h3 h4
    rw [hTrange] at h4
    rw [Module.finrank_pi] at h1 h2
    omega

omit [Fintype α] in
/-- Boundary coordinates are preserved by the same scalar extension. -/
theorem boundaryCoords_map (f : F →+* E) (T : Matrix (Face K d) (Fin k) F)
    (R : Face K (d+1) → (Fin k → F)) (hR : ∀ A,T*ᵥ R A=boundaryVector A) :
    ∀ A, T.map f *ᵥ (fun j => f (R A j)) = boundaryVector (F:=E) A := by
  intro A
  rw [← boundaryVector_map f]
  funext j
  rw [← hR A]
  simp [Matrix.mulVec,dotProduct,map_sum,map_mul]

end ScalarExtension

section CycleDimBound
variable {α : Type*} [Fintype α] [LinearOrder α]
theorem cycleDim_le_faceCount (K : Set (Finset α)) (d : ℕ) :
    cycleDim (F:=F) K d ≤ faceCount K d := by
  simpa only [cycleDim,faceCount,Module.finrank_pi] using
    Submodule.finrank_le (LinearMap.ker (boundaryMatrix (F:=F) K d).mulVecLin)
end CycleDimBound

end TopComb.ExteriorRank.Ambient
