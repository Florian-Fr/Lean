module

public import TopComb.DenseBipartite.RectangleExpansion
public import TopComb.DisjointRank.SubsetResultant
public import TopComb.ExteriorRank.AmbientLinearAlgebra
public import Mathlib.Data.Matrix.Block

@[expose] public section

/-!
# Rank lower bounds from row parity

Rank lower bounds for matrices indexed by the edges of a bipartite graph over a field of
characteristic `2`.

* `rank_blockDiagonal'`: rank of block-diagonal matrices with blocks of different sizes.
* `alternating_ones_rank`, `row_completion_rank_lower`: an off-diagonal all-one alternating
  matrix of size `n` has rank at least `n - 1`, and a symmetrized row completion at least `n - 2`.
* `gridParity_extract`: the parity condition on the rectangle pairs of a `K₃,₃` isolates the
  alternating contribution of one row.
* `dense_ambient_rank_lower`: for a row-robust bipartite graph with rows `A` and edge set `E`, a
  matrix on `E` that vanishes on pairs of edges with different rows and different columns and
  satisfies the `K₃,₃` parity condition has `|E| ≤ 8 · rank + 2 |A|`.
-/

noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
open scoped BigOperators
open Matrix

open Matrix
open scoped BigOperators
noncomputable section
namespace TopComb.DenseBipartite.Rank
variable {F : Type*} [Field F]

section BlockRank
variable {I : Type*} [Fintype I] {J K : I → Type*}
variable [∀ i, Fintype (J i)] [∀ i, Fintype (K i)]

omit [∀ i, Fintype (J i)] in
lemma blockDiagonal'_mulVec_apply [DecidableEq I]
    (M : (i : I) → Matrix (J i) (K i) F)
    (v : (Σ i, K i) → F) (a : I) (x : J a) :
    (Matrix.blockDiagonal' M *ᵥ v) ⟨a,x⟩ = (M a *ᵥ fun j => v ⟨a,j⟩) x := by
  classical
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single a]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro b _ hb
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ hb.symm]
  · simp

omit [∀ i, Fintype (J i)] in
/-- Rank of a block-diagonal matrix of dependent-size blocks. -/
theorem rank_blockDiagonal' [DecidableEq I] (M : (i : I) → Matrix (J i) (K i) F) :
    (Matrix.blockDiagonal' M).rank = ∑ i, (M i).rank := by
  classical
  let f : (∀ a, LinearMap.range (M a).mulVecLin) →ₗ[F]
      LinearMap.range (Matrix.blockDiagonal' M).mulVecLin :=
    { toFun := fun x =>
        ⟨fun p => (x p.1).val p.2, by
          choose v hv using fun a => (x a).property
          refine ⟨fun p => v p.1 p.2, ?_⟩
          funext p
          obtain ⟨a,i⟩ := p
          simp only [Matrix.mulVecLin_apply, blockDiagonal'_mulVec_apply]
          exact congrFun (hv a) i⟩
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
      obtain ⟨v, hv⟩ := x.property
      let y : ∀ a, LinearMap.range (M a).mulVecLin :=
        fun a => ⟨(M a).mulVec (fun j => v ⟨a,j⟩), ⟨fun j => v ⟨a,j⟩, rfl⟩⟩
      refine ⟨y, ?_⟩
      apply Subtype.ext
      funext p
      obtain ⟨a,i⟩ := p
      change (M a).mulVec (fun j => v ⟨a,j⟩) i = x.val ⟨a,i⟩
      rw [← blockDiagonal'_mulVec_apply]
      exact congrFun hv ⟨a,i⟩
  have he := (LinearEquiv.ofBijective f hf).finrank_eq
  rw [Module.finrank_pi_fintype] at he
  exact he.symm

end BlockRank

section TwoVectors
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The augmentation-zero pair vector in characteristic two. -/
def twoVec (a b : I) : I → F := Pi.single a 1 + Pi.single b 1

lemma twoVec_eval (L : Matrix I I F) (v b c : I) :
    dotProduct (twoVec (F:=F) v b) (L *ᵥ twoVec v c) =
      L v v + L v c + L b v + L b c := by
  classical
  unfold twoVec dotProduct Matrix.mulVec
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  simp [Pi.single_apply,ite_mul,add_assoc]

/-- The matrix representing the basis e_v+e_b of the augmentation-zero subspace. -/
def twoBasis (v : I) : Matrix I {b:I // b≠v} F :=
  fun a b => twoVec v b.val a

lemma restrict_twoBasis (L : Matrix I I F) (v : I) (b c : {b:I // b≠v}) :
    ((twoBasis (F:=F) v).transpose * L * twoBasis (F:=F) v) b c =
      L v v + L v c.val + L b.val v + L b.val c.val := by
  rw [Matrix.mul_assoc]
  change dotProduct (twoVec v b.val) (L *ᵥ twoVec v c.val) = _
  exact twoVec_eval L v b.val c.val

/-- An off-diagonal all-one alternating matrix has rank at least its size minus one. -/
theorem alternating_ones_rank (M : Matrix I I F) (h2 : (2:F)=0)
    (h : ∀ i j, M i j = if i=j then 0 else 1) :
    Fintype.card I ≤ M.rank+1 := by
  classical
  let O : Matrix I I F := Matrix.vecMulVec (fun _=>1) (fun _=>1)
  have he : M + O = 1 := by
    ext i j
    by_cases hij : i=j
    · simp [h,O,hij,Matrix.vecMulVec_apply,Matrix.one_apply]
    · have hh : (1:F)+1=0 := by linear_combination h2
      simp [h,O,hij,hh,Matrix.vecMulVec_apply]
  have hr := DisjointRank.rank_add_le M O
  rw [he,Matrix.rank_one] at hr
  exact hr.trans (Nat.add_le_add_left (Matrix.rank_vecMulVec_le _ _) _)

/-- The row block rank bound: off-diagonal pair-basis values force at least n-2 rank,
and symmetrization costs at most two. -/
theorem row_completion_rank_lower (W : Matrix I I F) (v : I) (h2 : (2:F)=0)
    (hOff : ∀ b c : I, b≠v → c≠v → b≠c →
      let S := W+W.transpose
      S v v + S v c + S b v + S b c = 1) :
    Fintype.card I ≤ 2*W.rank+2 := by
  classical
  let S := W+W.transpose
  let Q : Matrix I {b:I // b≠v} F := twoBasis (F:=F) v
  let M := Q.transpose*S*Q
  have hM (b c : {b:I // b≠v}) : M b c = if b=c then 0 else 1 := by
    by_cases he : b=c
    · subst c
      rw [ite_eq_left rfl]
      change (Q.transpose*S*Q) b b = 0
      rw [restrict_twoBasis]
      unfold S
      simp only [Matrix.add_apply,Matrix.transpose_apply]
      linear_combination h2 * (W v v + W b.val b.val + W v b.val + W b.val v)
    · rw [ite_eq_right he]
      change (Q.transpose*S*Q) b c = 1
      rw [restrict_twoBasis]
      exact hOff b.val c.val b.property c.property (fun h => he (Subtype.ext h))
  have hlow := alternating_ones_rank M h2 hM
  have hQ := (Matrix.rank_mul_le_left (Q.transpose*S) Q).trans
    (Matrix.rank_mul_le_right Q.transpose S)
  have hS := DisjointRank.rank_add_le W W.transpose
  rw [Matrix.rank_transpose] at hS
  have hcard : Fintype.card {b:I // b≠v} + 1 = Fintype.card I := by
    rw [Fintype.card_subtype_compl]
    have : Fintype.card {b:I // b=v} = 1 := by
      let e : {b:I // b=v} ≃ Unit :=
        { toFun := fun _=>(), invFun := fun _=>⟨v,rfl⟩
          left_inv := fun x=>Subtype.ext x.property.symm, right_inv := fun _=>rfl }
      exact (Fintype.card_congr e).trans (by simp)
    rw [this]
    have hpos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  change M.rank ≤ S.rank at hQ
  change S.rank ≤ W.rank + W.rank at hS
  omega

end TwoVectors

section GridParity
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A vector consisting of four marked coordinates, with multiplicities. -/
def quadVec (p : Fin 4 → I) : I → F := ∑ i, Pi.single (p i) 1

lemma quadVec_eval (L : Matrix I I F) (p q : Fin 4 → I) :
    dotProduct (quadVec (F:=F) p) (L *ᵥ quadVec q) =
      ∑ i, ∑ j, L (p i) (q j) := by
  classical
  simp [quadVec, Matrix.mulVec_sum, sum_dotProduct, dotProduct_sum, single_dotProduct,
      Matrix.mulVec_single]
  rw [Finset.sum_comm]

/-- Four edges of the rectangle between rows 0,i and columns 0,j. -/
def rectEdges (g : Fin 3 → Fin 3 → I) (i j : Fin 3) : Fin 4 → I :=
  ![g 0 0,g 0 j,g i 0,g i j]

/-- The indicator vector of the rectangle on rows `0, i` and columns `0, j` of a `3 × 3` grid of
edges. -/
def gridRect (g : Fin 3 → Fin 3 → I) (i j : Fin 3) : I → F :=
  quadVec (rectEdges g i j)

/-- Algebraic K3,3 parity input supplied by the intersection form. -/
def gridParity (L : Matrix I I F) (g : Fin 3 → Fin 3 → I) : Prop :=
    dotProduct (gridRect (F:=F) g 1 1) (L *ᵥ gridRect g 2 2) +
      dotProduct (gridRect (F:=F) g 1 2) (L *ᵥ gridRect g 2 1) = 1

/-- The two K3,3 rectangle pairings cancel all cross-row terms with common column,
leaving exactly the alternating contribution on the distinguished row. -/
theorem gridParity_extract (L : Matrix I I F) (g : Fin 3 → Fin 3 → I)
    (h2 : (2:F)=0)
    (hd : ∀ i j i' j', i≠i' → j≠j' → L (g i j) (g i' j') = 0)
    (hp : gridParity L g) :
    L (g 0 0) (g 0 1) + L (g 0 1) (g 0 0) +
    L (g 0 0) (g 0 2) + L (g 0 2) (g 0 0) +
    L (g 0 1) (g 0 2) + L (g 0 2) (g 0 1) = 1 := by
  unfold gridParity gridRect at hp
  simp only [quadVec_eval, rectEdges, Fin.sum_univ_succ, Fin.sum_univ_zero] at hp
  simp [hd] at hp
  linear_combination hp - h2 *
    (L (g 0 0) (g 0 0) + L (g 0 0) (g 2 0) +
      L (g 1 0) (g 0 0) + L (g 1 0) (g 2 0))

end GridParity

section EdgeModel
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {A B : Finset α} {edge : α → α → Prop}

/-- The edges of a bipartite graph with rows `A`, columns `B` and adjacency `edge`. -/
abbrev Edge (A B : Finset α) (edge : α→α→Prop) :=
  { e : α×α // e.1∈A ∧ e.2∈B ∧ edge e.1 e.2 }

/-- The neighbours of the row `a` in `B`. -/
abbrev Neighbor (B : Finset α) (edge : α→α→Prop) (a : α) :=
  { b : α // b∈B ∧ edge a b }

noncomputable instance edgeFintype : Fintype (Edge A B edge) := Fintype.ofFinite _
noncomputable instance neighborFintype (a : α) : Fintype (Neighbor B edge a) := Fintype.ofFinite _

/-- The edge from a row to one of its neighbours. -/
def mkEdge (a : ↥A) (b : Neighbor B edge a.val) : Edge A B edge :=
  ⟨(a.val,b.val),a.property,b.property.1,b.property.2⟩

/-- Rows partition the actual edge set into their neighbor fibers. -/
def edgeEquiv : Edge A B edge ≃ Σ a : ↥A, Neighbor B edge a.val where
  toFun e := ⟨⟨e.val.1,e.property.1⟩,⟨e.val.2,e.property.2⟩⟩
  invFun p := mkEdge p.1 p.2
  left_inv e := rfl
  right_inv p := by rcases p with ⟨⟨a,ha⟩,⟨b,hb⟩⟩; rfl

omit [DecidableEq α] in
lemma card_edges : Fintype.card (Edge A B edge) =
    ∑ a : ↥A, Fintype.card (Neighbor B edge a.val) := by
  classical
  rw [Fintype.card_congr (edgeEquiv (A:=A) (B:=B) (edge:=edge)),Fintype.card_sigma]

/-- The row block of an edge-indexed form. -/
def rowBlock (L : Matrix (Edge A B edge) (Edge A B edge) F) (a : ↥A) :
    Matrix (Neighbor B edge a.val) (Neighbor B edge a.val) F :=
  L.submatrix (mkEdge a) (mkEdge a)

/-- Multiply by generic column differences. -/
def columnMasked (L : Matrix (Edge A B edge) (Edge A B edge) F) :
    Matrix (Edge A B edge) (Edge A B edge) (DisjointRank.GenericField F α) :=
  fun e e' => algebraMap F _ (L e e') *
    (DisjointRank.genericVar F α e.val.2 - DisjointRank.genericVar F α e'.val.2)

/-- The row block of `columnMasked L` at the row `a`. -/
def rowMasked (L : Matrix (Edge A B edge) (Edge A B edge) F) (a : ↥A) :
    Matrix (Neighbor B edge a.val) (Neighbor B edge a.val) (DisjointRank.GenericField F α) :=
    (columnMasked L).submatrix (mkEdge a) (mkEdge a)

omit [DecidableEq α] in
/-- The generic column-difference commutator has rank at most twice the original. -/
theorem columnMasked_rank_le (L : Matrix (Edge A B edge) (Edge A B edge) F) :
    (columnMasked L).rank ≤ 2 * L.rank := by
  classical
  let M := L.map (algebraMap F (DisjointRank.GenericField F α))
  let t := fun e : Edge A B edge => DisjointRank.genericVar F α e.val.2
  let u := fun e (w : Fin 2) => if w=0 then t e else 1
  let v := fun e (w : Fin 2) => if w=0 then 1 else -(t e)
  have h : columnMasked L = (fun x y => M x y * ∑ w, u x w * v y w :
      Matrix (Edge A B edge) (Edge A B edge) (DisjointRank.GenericField F α)) := by
    ext x y
    simp [columnMasked, M,t,u,v,Fin.sum_univ_two,sub_eq_add_neg]
  rw [h]
  simpa [M,DisjointRank.rank_map] using DisjointRank.rank_hadamard_expansion M u v

omit [DecidableEq α] in
/-- Overlap support and a generic difference isolate all rows, including dependent
neighbor sets. -/
theorem columnMask_blocks (L : Matrix (Edge A B edge) (Edge A B edge) F)
    (hL : ∀ x y, x.val.1≠y.val.1 → x.val.2≠y.val.2 → L x y=0) :
    (columnMasked L).rank = ∑ a : ↥A, (rowMasked L a).rank := by
  classical
  let e := edgeEquiv (A:=A) (B:=B) (edge:=edge)
  have h : columnMasked L = (Matrix.blockDiagonal' (rowMasked L)).submatrix e e := by
    ext x y
    rcases x with ⟨⟨a,b⟩,ha,hb,hab⟩
    rcases y with ⟨⟨a',b'⟩,ha',hb',hab'⟩
    by_cases he : a=a'
    · subst a'
      change (columnMasked L) (mkEdge (edge:=edge) (B:=B) (⟨a,ha⟩ : ↥A) ⟨b,hb,hab⟩) (mkEdge
          (edge:=edge) (B:=B) (⟨a,ha⟩ : ↥A) ⟨b',hb',hab'⟩) = _
      exact (Matrix.blockDiagonal'_apply_eq (rowMasked L) (⟨a,ha⟩ : ↥A)
        (⟨b,hb,hab⟩ : Neighbor B edge a) (⟨b',hb',hab'⟩ : Neighbor B edge a)).symm
    · have hh : (⟨a,ha⟩ : ↥A) ≠ ⟨a',ha'⟩ := fun hh => he (congrArg Subtype.val hh)
      have hh' := Matrix.blockDiagonal'_apply_ne (rowMasked L)
          (⟨b,hb,hab⟩ : Neighbor B edge a)
          (⟨b',hb',hab'⟩ : Neighbor B edge a') hh
      change (columnMasked L) ⟨(a,b),ha,hb,hab⟩ ⟨(a',b'),ha',hb',hab'⟩ =
        Matrix.blockDiagonal' (rowMasked L) ⟨⟨a,ha⟩,⟨b,hb,hab⟩⟩ ⟨⟨a',ha'⟩,⟨b',hb',hab'⟩⟩
      rw [hh']
      by_cases hb_eq : b=b'
      · simp [columnMasked,hb_eq]
      · have hl := hL (⟨(a,b),ha,hb,hab⟩ : Edge A B edge) (⟨(a',b'),ha',hb',hab'⟩ : Edge A B edge)
          he hb_eq
        simp [columnMasked,hl]
  rw [h,Matrix.rank_submatrix,rank_blockDiagonal']

omit [DecidableEq α] in
/-- Exact generic completion in each row, preserving all off-diagonal entries. -/
theorem row_completion (L : Matrix (Edge A B edge) (Edge A B edge) F) (a : ↥A) :
    ∃ W : Matrix (Neighbor B edge a.val) (Neighbor B edge a.val) (DisjointRank.GenericField F α),
      (∀ b c, b≠c → W b c = algebraMap F _ (rowBlock L a b c)) ∧
      W.rank ≤ 2 * (rowMasked L a).rank := by
  classical
  let p : Neighbor B edge a.val → Fin 1 → α := fun b _ => b.val
  obtain ⟨W,hW,hrW⟩ := DisjointRank.subset_resultant_completion_generic F α
    (rowBlock L a) p p (fun _ => fun i j _ => Subsingleton.elim i j)
  refine ⟨W, ?_, ?_⟩
  · intro b c hbc
    exact hW b c (fun _ _ h => hbc (Subtype.ext h))
  · have he : DisjointRank.masked (rowBlock L a) (DisjointRank.genericVar F α) p p =
      rowMasked L a := by
      ext b c
      simp [DisjointRank.masked,p,rowMasked,rowBlock,columnMasked,mkEdge]
    rw [he] at hrW
    simpa using hrW

end EdgeModel

section RowParity
variable {α : Type*} [Fintype α] [LinearOrder α]
variable {A B : Finset α} {edge : α→α→Prop}

/-- The actual edge grid of a K3,3. -/
def gridEdge (rows cols : Fin 3 → α) (hr : ∀ i, rows i∈A)
    (hc : ∀ j, cols j∈B) (he : ∀ i j, edge (rows i) (cols j)) :
    Fin 3 → Fin 3 → Edge A B edge :=
  fun i j => ⟨(rows i,cols j),hr i,hc j,he i j⟩

/-- The parity identity needed for every actual K3,3. -/
def ParityCondition (L : Matrix (Edge A B edge) (Edge A B edge) F) : Prop :=
  ∀ rows cols : Fin 3 → α, Function.Injective rows → Function.Injective cols →
    ∀ (hr : ∀ i, rows i∈A) (hc : ∀ j, cols j∈B) (he : ∀ i j, edge (rows i) (cols j)),
      gridParity L (gridEdge rows cols hr hc he)

/-- Extract one complete K3,3 for each row and three distinct neighbors, using
one-sided common-neighbor abundance. -/
theorem row_offdiag_parity (h : DenseBipartite.RowRobust A B edge)
    (L : Matrix (Edge A B edge) (Edge A B edge) F)
    (hL : ∀ x y, x.val.1≠y.val.1 → x.val.2≠y.val.2 → L x y=0)
    (h2 : (2:F)=0) (hp : ParityCondition L)
    (a : ↥A) (v b c : Neighbor B edge a.val) (hb : b≠v) (hc : c≠v) (hbc : b≠c) :
    rowBlock L a v b + rowBlock L a b v +
    rowBlock L a v c + rowBlock L a c v +
    rowBlock L a b c + rowBlock L a c b = 1 := by
  classical
  have hvb : v.val≠b.val := fun h => hb (Subtype.ext h.symm)
  have hvc : v.val≠c.val := fun h => hc (Subtype.ext h.symm)
  have hbc' : b.val≠c.val := fun h => hbc (Subtype.ext h)
  let U : Finset α := {v.val,b.val,c.val}
  have hU : U⊆B := by
    intro x hx
    simp [U] at hx
    rcases hx with rfl|rfl|rfl
    · exact v.property.1
    · exact b.property.1
    · exact c.property.1
  have hu : U.card≤5 := by
    have h1 := Finset.card_insert_le v.val {b.val,c.val}
    have h2 := Finset.card_insert_le b.val {c.val}
    simp [U] at h1 h2 ⊢
    omega
  obtain ⟨a',ha',hna',he'⟩ := DenseBipartite.available_row h U {a.val} hU hu (by simp)
  have ha'ne : a'≠a.val := by simpa using hna'
  obtain ⟨a'',ha'',hna'',he''⟩ := DenseBipartite.available_row h U {a.val,a'} hU hu
    (by have hh := Finset.card_insert_le a.val {a'}; simp at hh; omega)
  have hane'' : a''≠a.val := fun he => hna'' (by simp [he])
  have ha'ne'' : a''≠a' := fun he => hna'' (by simp [he])
  let rows : Fin 3 → α := ![a.val,a',a'']
  let cols : Fin 3 → α := ![v.val,b.val,c.val]
  have hir : Function.Injective rows := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [rows] at hij ⊢ <;> aesop
  have hic : Function.Injective cols := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [cols] at hij ⊢ <;> aesop
  have hr : ∀ i, rows i∈A := by
    intro i
    fin_cases i
    · exact a.property
    · exact ha'
    · exact ha''
  have hcol : ∀ j, cols j∈B := by
    intro j
    fin_cases j
    · exact v.property.1
    · exact b.property.1
    · exact c.property.1
  have hadj : ∀ i j, edge (rows i) (cols j) := by
    intro i j
    fin_cases i
    · fin_cases j
      · exact v.property.2
      · exact b.property.2
      · exact c.property.2
    · apply he'
      fin_cases j <;> simp [cols,U]
    · apply he''
      fin_cases j <;> simp [cols,U]
  let g := gridEdge rows cols hr hcol hadj
  have hg : ∀ i j i' j', i≠i' → j≠j' → L (g i j) (g i' j') = 0 := by
    intro i j i' j' hi hj
    exact hL _ _ (fun h => hi (hir h)) (fun h => hj (hic h))
  have hpar := gridParity_extract L g h2 hg (hp rows cols hir hic hr hcol hadj)
  exact hpar

omit [Fintype α] [LinearOrder α] in
/-- Each row has a nonempty neighbor fiber under robust row degree. -/
lemma neighbor_nonempty (h : DenseBipartite.RowRobust A B edge) (a : ↥A) :
    Nonempty (Neighbor B edge a.val) := by
  obtain ⟨W,hWB,hcard,he⟩ := h.rowDegree a.val a.property
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (by omega : 0<W.card)
  exact ⟨⟨b,hWB hb,he b hb⟩⟩

/-- Every completed row block has rank at least half its neighbor count minus one. -/
theorem rowMasked_rank_lower (h : DenseBipartite.RowRobust A B edge)
    (L : Matrix (Edge A B edge) (Edge A B edge) F)
    (hL : ∀ x y, x.val.1≠y.val.1 → x.val.2≠y.val.2 → L x y=0)
    (h2 : (2:F)=0) (hp : ParityCondition L) (a : ↥A) :
    Fintype.card (Neighbor B edge a.val) ≤ 4*(rowMasked L a).rank+2 := by
  classical
  obtain ⟨W,hW,hrW⟩ := row_completion L a
  let E := DisjointRank.GenericField F α
  let f := algebraMap F E
  have h2E : (2:E)=0 := by
    calc
      (2:E) = f (2:F) := by rw [show (2:F)=1+1 by ring,map_add,map_one]; ring
      _ = f 0 := congrArg f h2
      _ = 0 := map_zero f
  obtain ⟨v⟩ := neighbor_nonempty h a
  have hOff : ∀ b c : Neighbor B edge a.val, b≠v → c≠v → b≠c →
        let S := W+W.transpose
        S v v+S v c+S b v+S b c=1 := by
    intro b c hb hc hbc
    have hh := congrArg f (row_offdiag_parity h L hL h2 hp a v b c hb hc hbc)
    simp only [map_add,map_one] at hh
    change W v v+W v v+(W v c+W c v)+(W b v+W v b)+(W b c+W c b)=1
    have hvv : W v v+W v v=0 := by linear_combination h2E * W v v
    rw [hvv,hW v c hc.symm,hW c v hc,hW b v hb,hW v b hb.symm,
      hW b c hbc,hW c b hbc.symm]
    linear_combination hh
  have hr := row_completion_rank_lower W v h2E hOff
  omega

/-- Dense row-fiber rank obstruction for any overlap-supported ambient matrix
satisfying actual K3,3 parity. -/
theorem dense_ambient_rank_lower (h : DenseBipartite.RowRobust A B edge)
    (L : Matrix (Edge A B edge) (Edge A B edge) F)
    (hL : ∀ x y, x.val.1≠y.val.1 → x.val.2≠y.val.2 → L x y=0)
    (h2 : (2:F)=0) (hp : ParityCondition L) :
    Fintype.card (Edge A B edge) ≤ 8*L.rank+2*A.card := by
  classical
  rw [card_edges]
  calc
    _ ≤ ∑ a : ↥A, (4*(rowMasked L a).rank+2) :=
      Finset.sum_le_sum (fun a _ => rowMasked_rank_lower h L hL h2 hp a)
    _ = 4*(∑ a : ↥A, (rowMasked L a).rank)+2*A.card := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      simp [Nat.mul_comm]
    _ ≤ _ := by rw [← columnMask_blocks L hL]; have hh := columnMasked_rank_le L; omega

end RowParity
