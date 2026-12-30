module

public import TopComb.ExteriorRank.FaceRankRecurrence
public import TopComb.DisjointRank.SubsetResultant

@[expose] public section

/-!
# Isolated link blocks

Rank bounds for block matrices with dependent block sizes and for the link blocks of a
matrix on the `(r + 1)`-faces of a complex.

* `rank_blockDiag_dep`, `rank_diag_scaled`: ranks of block-diagonal matrices.
* `rank_resWeight`: multiplying by resultant factors `∏ i, ∏ j, (a x i - b y j)` costs at most a
  dictionary-size factor in rank.
* `isolated_link_ranks`, `isolated_link_completions`: generic resultant masks isolate all link
  blocks `linkBlock L v` of a matrix `L` on `(r + 1)`-faces simultaneously, with a mask cost that
  depends only on the dimensions.
* `isolated_symmetrized_link_ranks`: the same for symmetrized completions.
-/

noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
open Finset
open scoped BigOperators
open Matrix

noncomputable section
open Matrix
open scoped BigOperators Classical
namespace TopComb.ExteriorRank
variable {K A : Type*} [Field K] [Fintype A] [DecidableEq A]
variable {I J : A → Type*} [∀ a,Fintype (I a)] [∀ a,Fintype (J a)]

omit [∀ a,Fintype (I a)] in
lemma blockDiag_dep_mulVec (M : ∀ a, Matrix (I a) (J a) K)
    (v : (Σ a,J a) → K) (a : A) (i : I a) :
    (Matrix.blockDiagonal' M).mulVec v ⟨a,i⟩ =
      (M a).mulVec (fun j => v ⟨a,j⟩) i := by
  classical
  simp [Matrix.mulVec,dotProduct,Matrix.blockDiagonal',Fintype.sum_sigma]

omit [∀ a,Fintype (I a)] in
lemma rank_blockDiag_dep (M : ∀ a, Matrix (I a) (J a) K) :
    (Matrix.blockDiagonal' M).rank = ∑ a,(M a).rank := by
  classical
  let f : (∀ a,LinearMap.range (M a).mulVecLin) →ₗ[K]
      LinearMap.range (Matrix.blockDiagonal' M).mulVecLin :=
    { toFun := fun x =>
        ⟨fun p => (x p.1).val p.2, by
          choose v hv using fun a => (x a).property
          refine ⟨fun p => v p.1 p.2,?_⟩
          funext p
          rcases p with ⟨a,i⟩
          exact (blockDiag_dep_mulVec M _ a i).trans (congrFun (hv a) i)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      funext a
      apply Subtype.ext
      funext i
      exact congrFun (congrArg Subtype.val h) ⟨a,i⟩
    · intro x
      obtain ⟨v,hv⟩ := x.property
      let y : ∀ a,LinearMap.range (M a).mulVecLin :=
        fun a => ⟨(M a).mulVec (fun j => v ⟨a,j⟩),⟨fun j => v ⟨a,j⟩,rfl⟩⟩
      refine ⟨y,?_⟩
      apply Subtype.ext
      funext p
      rcases p with ⟨a,i⟩
      change (M a).mulVec (fun j => v ⟨a,j⟩) i = x.val ⟨a,i⟩
      rw [← blockDiag_dep_mulVec]
      exact congrFun hv ⟨a,i⟩
  have he := (LinearEquiv.ofBijective f hf).finrank_eq
  rw [Module.finrank_pi_fintype] at he
  exact he.symm

section Scaling
variable {m n : Type*} [Fintype m] [Fintype n]

lemma rank_diag_scaled (M : Matrix m n K) (u : m → K) (v : n → K)
    (hu : ∀ i,u i≠0) (hv : ∀ j,v j≠0) :
    (Matrix.of fun i j => M i j * u i * v j).rank = M.rank := by
  classical
  let N : Matrix m n K := fun i j => M i j*u i*v j
  have hN : N = Matrix.diagonal u * M * Matrix.diagonal v := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    change M i j*u i*v j = u i*M i j*v j
    ring
  have hM : M = Matrix.diagonal (fun i => (u i)⁻¹) * N *
      Matrix.diagonal (fun j => (v j)⁻¹) := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    change M i j = (u i)⁻¹*(M i j*u i*v j)*(v j)⁻¹
    field_simp [hu i,hv j]
  apply le_antisymm
  · change N.rank≤M.rank
    rw [hN]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · change M.rank≤N.rank
    rw [hM]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Scaling

end TopComb.ExteriorRank


noncomputable section
open Finset Matrix TopComb.DisjointRank
open scoped BigOperators Classical
namespace TopComb.ExteriorRank

section Weight
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

/-- Multiply each entry `M x y` by the resultant factor `∏ i, ∏ j, (a x i - b y j)`. -/
def resWeight {r s : ℕ} (M : Matrix I J K)
    (a : I → Fin r → K) (b : J → Fin s → K) : Matrix I J K :=
  fun x y => M x y * ∏ i, ∏ j, (a x i-b y j)

lemma rank_resWeight {r s : ℕ} (M : Matrix I J K)
    (a : I → Fin r → K) (b : J → Fin s → K) :
    (resWeight M a b).rank ≤ (r+s).choose r*M.rank := by
  have h := rank_hadamard_expansion M
    (fun x (w : Sym (Fin (s+1)) r) => rowFeature (a x) w)
    (fun y (w : Sym (Fin (s+1)) r) => colFeature (b y) w)
  rw [feature_card] at h
  convert h using 1
  congr 1
  ext x y
  exact congrArg (fun z => M x y*z) (resultant_expansion (a x) (b y))

end Weight

variable {F α : Type*} [Field F] [Fintype α] [LinearOrder α]

/-- An enumeration of each face with its actual vertex labels. -/
def faceEnum {S : Set (Finset α)} {r : ℕ} (R : Face S r) : Fin r → α :=
  R.val.orderEmbOfFin R.property.2

omit [Fintype α] in
lemma faceEnum_injective {S : Set (Finset α)} {r : ℕ} (R : Face S r) :
    Function.Injective (faceEnum R) := (R.val.orderEmbOfFin R.property.2).injective

omit [Fintype α] in
lemma faceEnum_mem {S : Set (Finset α)} {r : ℕ} (R : Face S r) (i : Fin r) :
    faceEnum R i∈R.val := Finset.orderEmbOfFin_mem _ _ _

omit [Fintype α] in
lemma faceEnum_surjective {S : Set (Finset α)} {r : ℕ} (R : Face S r) (a : α) (ha : a∈R.val) :
    ∃ i,faceEnum R i=a := by
  have h := Finset.range_orderEmbOfFin R.val R.property.2
  unfold faceEnum
  exact Set.mem_range.mp (by rw [h]; exact ha)

/-- Pairs of a vertex `v` of `S` and an `r`-face of the link of `v`. -/
abbrev Dup (S : Set (Finset α)) (r : ℕ) :=
  Σ v : Vertex S, Face (Link S {v.val}) r

/-- The `(r + 1)`-face `insert v R` of `S` given by a pair `(v, R)`. -/
def dupFace {S : Set (Finset α)} {r : ℕ} (x : Dup S r) : Face S (r+1) :=
  ⟨insert x.1.val x.2.val,
    (link_singleton_iff S x.1.val x.2.val).mp x.2.property.1 |>.2,
    by rw [Finset.card_insert_of_notMem ((link_singleton_iff S x.1.val x.2.val).mp
      x.2.property.1).1,x.2.property.2]⟩

omit [Fintype α] in
lemma dupFace_val {S : Set (Finset α)} {r : ℕ} (x : Dup S r) :
    (dupFace x).val=insert x.1.val x.2.val := rfl

omit [Fintype α] in
lemma vertex_not_mem_link_face {S : Set (Finset α)} {r : ℕ} (v : Vertex S)
    (R : Face (Link S {v.val}) r) : v.val∉R.val :=
  ((link_singleton_iff S v.val R.val).mp R.property.1).1

/-- The block of `L` on the faces `insert v R`, indexed by the `r`-faces `R` of the link of `v`. -/
def linkBlock {S : Set (Finset α)} {r : ℕ} (L : Matrix (Face S (r+1)) (Face S (r+1)) F)
    (v : Vertex S) : Matrix (Face (Link S {v.val}) r) (Face (Link S {v.val}) r) F :=
  fun R C => L (dupFace ⟨v,R⟩) (dupFace ⟨v,C⟩)

/-- The matrix of `L` on the pairs `(v, R)`, masked by generic resultant factors. -/
def dupMask {S : Set (Finset α)} {r : ℕ} (L : Matrix (Face S (r+1)) (Face S (r+1)) F) :
    Matrix (Dup S r) (Dup S r) (GenericField F α) :=
  let M := (L.submatrix dupFace dupFace).map (algebraMap F (GenericField F α))
  let t := genericVar F α
  let a : Dup S r → Fin r → GenericField F α := fun x i => t (faceEnum x.2 i)
  let v : Dup S r → Fin 1 → GenericField F α := fun x _ => t x.1.val
  resWeight (resWeight (resWeight M a a) a v) v a

omit [Fintype α] in
lemma dupMask_apply {S : Set (Finset α)} {r : ℕ}
    (L : Matrix (Face S (r+1)) (Face S (r+1)) F) (x y : Dup S r) :
    dupMask L x y =
      algebraMap F (GenericField F α) (L (dupFace x) (dupFace y)) *
        (∏ i,∏ j,(genericVar F α (faceEnum x.2 i)-genericVar F α (faceEnum y.2 j))) *
        (∏ i,(genericVar F α (faceEnum x.2 i)-genericVar F α y.1.val)) *
        (∏ j,(genericVar F α x.1.val-genericVar F α (faceEnum y.2 j))) := by
  simp [dupMask,resWeight,Matrix.map_apply,Matrix.submatrix_apply]

lemma rank_dupMask {S : Set (Finset α)} {r : ℕ}
    (L : Matrix (Face S (r+1)) (Face S (r+1)) F) :
    (dupMask L).rank ≤ (r+1)^2*(2*r).choose r*L.rank := by
  let M := (L.submatrix dupFace dupFace).map (algebraMap F (GenericField F α))
  let t := genericVar F α
  let a : Dup S r → Fin r → GenericField F α := fun x i => t (faceEnum x.2 i)
  let v : Dup S r → Fin 1 → GenericField F α := fun x _ => t x.1.val
  have hM : M.rank≤L.rank := by
    rw [show M=(L.submatrix dupFace dupFace).map (algebraMap F (GenericField F α)) from rfl,
      DisjointRank.rank_map]
    exact Matrix.rank_submatrix_le _ _ _
  have h1 := rank_resWeight M a a
  have h2 := rank_resWeight (resWeight M a a) a v
  have h3 := rank_resWeight (resWeight (resWeight M a a) a v) v a
  change (resWeight (resWeight (resWeight M a a) a v) v a).rank≤_
  calc
    _ ≤ (1+r).choose 1*(r+1).choose r*(r+r).choose r*M.rank := by
      exact h3.trans ((Nat.mul_le_mul_left _ h2).trans (by
        convert Nat.mul_le_mul_left ((1+r).choose 1*((r+1).choose r)) h1 using 1 <;> ring))
    _ ≤ _ := by
      rw [Nat.choose_one_right,Nat.choose_succ_self_right,show r+r=2*r by omega,
        show 1+r=r+1 by omega]
      simpa [pow_two,mul_assoc] using Nat.mul_le_mul_left ((r+1)*(r+1)*(2*r).choose r) hM

omit [Fintype α] in
lemma dupMask_offdiag {S : Set (Finset α)} {r : ℕ}
    (L : Matrix (Face S (r+1)) (Face S (r+1)) F)
    (hL : ∀ A C, Disjoint A.val C.val → L A C=0)
    (x y : Dup S r) (hxy : x.1≠y.1) : dupMask L x y=0 := by
  rw [dupMask_apply]
  by_cases h : Disjoint x.2.val y.2.val
  · by_cases h1 : y.1.val∈x.2.val
    · obtain ⟨i,hi⟩ := faceEnum_surjective x.2 y.1.val h1
      have hz : (∏ i,(genericVar F α (faceEnum x.2 i)-genericVar F α y.1.val))=0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi,sub_self])
      rw [hz]
      ring
    · by_cases h2 : x.1.val∈y.2.val
      · obtain ⟨j,hj⟩ := faceEnum_surjective y.2 x.1.val h2
        have hz : (∏ j,(genericVar F α x.1.val-genericVar F α (faceEnum y.2 j)))=0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj,sub_self])
        rw [hz]
        ring
      · have hd : Disjoint (dupFace x).val (dupFace y).val := by
          rw [dupFace_val,dupFace_val,Finset.disjoint_insert_left,Finset.disjoint_insert_right]
          refine ⟨?_,h1,h⟩
          intro he
          rcases Finset.mem_insert.mp he with he|he
          · exact hxy (Subtype.ext he)
          · exact h2 he
        rw [hL _ _ hd,map_zero]
        ring
  · obtain ⟨z,hzx,hzy⟩ := Finset.not_disjoint_iff.mp h
    obtain ⟨i,hi⟩ := faceEnum_surjective x.2 z hzx
    obtain ⟨j,hj⟩ := faceEnum_surjective y.2 z hzy
    have hz : (∏ i,∏ j,(genericVar F α (faceEnum x.2 i)-genericVar F α (faceEnum y.2 j)))=0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hi,hj,sub_self])
    rw [hz]
    ring

/-- The link block of `L` at `v`, masked by generic resultant factors. -/
def linkMasked {S : Set (Finset α)} {r : ℕ}
    (L : Matrix (Face S (r+1)) (Face S (r+1)) F) (v : Vertex S) :
    Matrix (Face (Link S {v.val}) r) (Face (Link S {v.val}) r) (GenericField F α) :=
  masked (linkBlock L v) (genericVar F α) faceEnum faceEnum

/-- The row anchor factor `∏ i, (t (R i) - t v)` in generic variables `t`. -/
def anchorRow {S : Set (Finset α)} {r : ℕ} (v : Vertex S) (R : Face (Link S {v.val}) r) :
    GenericField F α :=
  ∏ i,(genericVar F α (faceEnum R i)-genericVar F α v.val)

/-- The column anchor factor `∏ i, (t v - t (R i))` in generic variables `t`. -/
def anchorCol {S : Set (Finset α)} {r : ℕ} (v : Vertex S) (R : Face (Link S {v.val}) r) :
    GenericField F α :=
  ∏ i,(genericVar F α v.val-genericVar F α (faceEnum R i))

omit [Fintype α] in
lemma anchorRow_nonzero {S : Set (Finset α)} {r : ℕ} (v : Vertex S) (R : Face (Link S {v.val}) r) :
    anchorRow (F:=F) v R≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply sub_ne_zero.mpr
  intro he
  have he' := (genericVar_independent F α).injective he
  have hm := faceEnum_mem R i
  rw [he'] at hm
  exact vertex_not_mem_link_face v R hm

omit [Fintype α] in
lemma anchorCol_nonzero {S : Set (Finset α)} {r : ℕ} (v : Vertex S) (R : Face (Link S {v.val}) r) :
    anchorCol (F:=F) v R≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply sub_ne_zero.mpr
  intro he
  have he' := (genericVar_independent F α).injective he
  have hm := faceEnum_mem R i
  rw [← he'] at hm
  exact vertex_not_mem_link_face v R hm

omit [Fintype α] in
lemma dupMask_diagonal {S : Set (Finset α)} {r : ℕ}
    (L : Matrix (Face S (r+1)) (Face S (r+1)) F) (v : Vertex S)
    (R C : Face (Link S {v.val}) r) :
    dupMask L ⟨v,R⟩ ⟨v,C⟩ = linkMasked L v R C * anchorRow (F:=F) v R * anchorCol (F:=F) v C := by
  rw [dupMask_apply]
  rfl

/-- Every link block is isolated simultaneously, with the exact dimension-only
mask cost. -/
theorem isolated_link_ranks {S : Set (Finset α)} {r : ℕ}
    (L : Matrix (Face S (r+1)) (Face S (r+1)) F)
    (hL : ∀ A C, Disjoint A.val C.val → L A C=0) :
    (∑ v : Vertex S,(linkMasked L v).rank) ≤ (r+1)^2*(2*r).choose r*L.rank := by
  classical
  let N : ∀ v : Vertex S, Matrix (Face (Link S {v.val}) r) (Face (Link S {v.val}) r)
      (GenericField F α) :=
    fun v R C => linkMasked L v R C * anchorRow (F:=F) v R * anchorCol (F:=F) v C
  have he : dupMask L = Matrix.blockDiagonal' N := by
    ext x y
    obtain ⟨v,R⟩ := x
    obtain ⟨w,C⟩ := y
    by_cases h : v=w
    · subst w
      simpa [Matrix.blockDiagonal',N] using dupMask_diagonal L v R C
    · simpa [Matrix.blockDiagonal',h] using dupMask_offdiag L hL ⟨v,R⟩ ⟨w,C⟩ h
  calc
    _ = ∑ v,(N v).rank := by
      apply Finset.sum_congr rfl
      intro v _
      exact (rank_diag_scaled (linkMasked L v) (anchorRow v) (anchorCol v)
        (anchorRow_nonzero v) (anchorCol_nonzero v)).symm
    _ = (dupMask L).rank := by
      rw [he]
      exact (rank_blockDiag_dep N).symm
    _ ≤ _ := rank_dupMask L

/-- Complete all link blocks over one rational generic field, with a single
dimension-only aggregate cost. -/
theorem isolated_link_completions {S : Set (Finset α)} {r : ℕ}
    (L : Matrix (Face S (r+1)) (Face S (r+1)) F)
    (hL : ∀ A C, Disjoint A.val C.val → L A C=0) :
    ∃ Z : ∀ v : Vertex S, Matrix (Face (Link S {v.val}) r) (Face (Link S {v.val}) r)
        (GenericField F α),
      (∀ v R C, Disjoint R.val C.val →
          Z v R C=algebraMap F (GenericField F α) (linkBlock L v R C)) ∧
      (∑ v,(Z v).rank) ≤ (r+1)^2*((2*r).choose r)^2*L.rank := by
  classical
  have H (v : Vertex S) := subset_resultant_completion_generic F α (linkBlock L v)
    faceEnum faceEnum faceEnum_injective
  choose Z hZ hRank using H
  refine ⟨Z,?_,?_⟩
  · intro v R C hd
    apply hZ v R C
    intro i j he
    exact (Finset.disjoint_left.mp hd (faceEnum_mem R i)) (he.symm ▸ faceEnum_mem C j)
  · calc
      _ ≤ ∑ v : Vertex S,(r+r).choose r*(linkMasked L v).rank :=
        Finset.sum_le_sum (fun v _ => hRank v)
      _ = (2*r).choose r*∑ v : Vertex S,(linkMasked L v).rank := by rw [Finset.mul_sum,show r+r=2*r
          by omega]
      _ ≤ _ := by
        have h := Nat.mul_le_mul_left ((2*r).choose r) (isolated_link_ranks L hL)
        simpa [pow_two,mul_assoc,mul_comm,mul_left_comm] using h

/-- Exact symmetrization cost; the actual cycle-form restriction can only
decrease rank. -/
theorem isolated_symmetrized_link_ranks {S : Set (Finset α)} {r : ℕ}
    (L : Matrix (Face S (r+1)) (Face S (r+1)) F)
    (hL : ∀ A C, Disjoint A.val C.val → L A C=0) :
    ∃ Z : ∀ v : Vertex S, Matrix (Face (Link S {v.val}) r)
      (Face (Link S {v.val}) r) (GenericField F α),
      (∀ v R C, Disjoint R.val C.val →
        Z v R C=algebraMap F (GenericField F α) (linkBlock L v R C)) ∧
      (∑ v, (Z v + (Z v).transpose).rank) ≤ gamma (r+1)*L.rank := by
  obtain ⟨Z,hZ,hRank⟩ := isolated_link_completions L hL
  refine ⟨Z,hZ,?_⟩
  calc
    _ ≤ ∑ v : Vertex S,2*(Z v).rank := by
      apply Finset.sum_le_sum
      intro v _
      have h := DisjointRank.rank_add_le (Z v) (Z v).transpose
      rw [Matrix.rank_transpose] at h
      omega
    _ = 2*∑ v : Vertex S,(Z v).rank := by rw [Finset.mul_sum]
    _ ≤ _ := by
      have h := Nat.mul_le_mul_left 2 hRank
      simpa only [gamma,show 2*(r+1)-2=2*r by omega,Nat.add_sub_cancel,
        mul_assoc] using h

end TopComb.ExteriorRank
