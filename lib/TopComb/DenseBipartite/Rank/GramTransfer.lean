module

public import TopComb.DenseBipartite.Rank.RowParity

@[expose] public section

/-!
# Gram forms of dense bipartite graphs

The cycle space of a bipartite graph (the kernel of its incidence matrix `incidence`) and Gram
forms on it.

* `rectangle_annihilator`: a matrix supported on disjoint edge pairs and closed in both
  incidence directions pairs to zero with every form that vanishes on disjoint rectangles; this
  uses `TopComb.DenseBipartite.disjoint_rectangle_expansion`.
* `actual_gram_overlap_lift`: a form on the actual cycle space that vanishes on disjoint
  rectangles has an ambient lift supported on overlapping edge pairs.
* `dense_cycle_rank_of_gram`: for a row-robust bipartite graph with parts `A`, `B` and edge set
  `E`, every matrix `M` on `E` that vanishes on disjoint rectangles (`RectC1`) and satisfies the
  `K₃,₃` parity condition has `|E| ≤ 8 · rank M + 16 (|A| + |B|) + 2 |A|`; no support condition
  on `M` is assumed.
-/

noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
open Matrix
namespace TopComb.DenseBipartite.Rank
variable {F : Type*} [Field F]

section QuadBridge
open Finset TopComb.SetChain
variable {α : Type*} [Fintype α] [LinearOrder α]
variable {A B : Finset α} {edge : α→α→Prop}

/-- Embed an actual edge pair as four singleton faces in the rectangle chain complex. -/
def pairTuple (x y : Edge A B edge) : DenseBipartite.FaceTuple α :=
  ![{x.val.1},{x.val.2},{y.val.1},{y.val.2}]

omit [Fintype α] [LinearOrder α] in
lemma pairTuple_injective {x y u v : Edge A B edge}
    (h : pairTuple x y = pairTuple u v) : x=u ∧ y=v := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  change ({x.val.1}:Finset α) = {u.val.1} at h0
  change ({x.val.2}:Finset α) = {u.val.2} at h1
  change ({y.val.1}:Finset α) = {v.val.1} at h2
  change ({y.val.2}:Finset α) = {v.val.2} at h3
  exact ⟨Subtype.ext (Prod.ext (Finset.singleton_inj.mp h0) (Finset.singleton_inj.mp h1)),
    Subtype.ext (Prod.ext (Finset.singleton_inj.mp h2) (Finset.singleton_inj.mp h3))⟩

/-- The Kronecker delta on finite sets. -/
def δ (s t : Finset α) : F := if s=t then 1 else 0

/-- Exact zero extension of an actual edge matrix into the four-coordinate pair chains. -/
def extendQuad (M : Matrix (Edge A B edge) (Edge A B edge) F) :
    DenseBipartite.QuadChains F α := fun t =>
  ∑ x, ∑ y, M x y * ∏ i, δ (F:=F) (t i) (pairTuple x y i)

lemma extendQuad_pair (M : Matrix (Edge A B edge) (Edge A B edge) F) (x y : Edge A B edge) :
    extendQuad M (pairTuple x y) = M x y := by
  classical
  have h (u v : Edge A B edge) : ∏ i, δ (F:=F) (pairTuple x y i) (pairTuple u v i) =
      if u=x ∧ v=y then 1 else 0 := by
    by_cases hxy : u=x ∧ v=y
    · obtain ⟨rfl,rfl⟩ := hxy
      simp [δ]
    · rw [ite_eq_right hxy]
      have hne : pairTuple x y ≠ pairTuple u v := fun he =>
        hxy ⟨(pairTuple_injective he).1.symm,(pairTuple_injective he).2.symm⟩
      obtain ⟨i,hi⟩ : ∃ i, pairTuple x y i ≠ pairTuple u v i := by
        by_contra! hn
        exact hne (funext hn)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [δ,hi])
  unfold extendQuad
  simp only [h,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single x]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

/-- The annihilator of overlap-supported forms extends to the genuinely disjoint
quadruple-chain support. -/
lemma extendQuad_degree (M : Matrix (Edge A B edge) (Edge A B edge) F)
    (hM : ∀ x y, ¬(x.val.1≠y.val.1 ∧ x.val.2≠y.val.2) → M x y=0) :
    extendQuad M ∈ DenseBipartite.quadDegree (DenseBipartite.rectangleGood A B edge) (fun _=>1)
        := by
  classical
  intro t ht
  obtain ⟨x,y,hxy⟩ : ∃ x y, M x y * ∏ i, δ (F:=F) (t i) (pairTuple x y i) ≠ 0 := by
    by_contra! h
    exact ht (Finset.sum_eq_zero (fun x _=>Finset.sum_eq_zero (fun y _=>h x y)))
  have hxy' : x.val.1≠y.val.1 ∧ x.val.2≠y.val.2 := by
    by_contra hn
    exact hxy (by rw [hM x y hn,zero_mul])
  have htuple : t=pairTuple x y := by
    funext i
    have hp := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hxy) i (Finset.mem_univ i)
    by_contra hn
    exact hp (by simp [δ,hn])
  rw [htuple]
  refine ⟨?_,?_⟩
  · simp [DenseBipartite.rectangleGood,pairTuple,x.property,y.property,hxy']
  · intro i; fin_cases i <;> simp [pairTuple]

omit [Fintype α] in
/-- In a singleton coordinate the actual augmented boundary forgets the vertex. -/
lemma bdFace_singleton_coeff (a : α) (t : Finset α) :
    bdFace F ({a}:Finset α) t = δ (F:=F) t ∅ := by
  by_cases ht : t=∅
  · subst t; simp [bdFace_apply,sgn,pos,δ,Finset.filter_singleton]
  · simp [bdFace_apply,δ,ht,Ne.symm ht]

/-- Boundary of the zero-extended matrix is the ordinary singleton boundary in
one coordinate, retaining the other three coordinates exactly. -/
lemma quadBoundary_extendQuad (M : Matrix (Edge A B edge) (Edge A B edge) F)
    (i : Fin 4) (t : DenseBipartite.FaceTuple α) :
    DenseBipartite.quadBoundary i (extendQuad M) t =
      ∑ x, ∑ y, M x y * bdFace F (pairTuple x y i) (t i) *
        ∏ j ∈ Finset.univ.erase i, δ (F:=F) (t j) (pairTuple x y j) := by
  classical
  rw [DenseBipartite.quadBoundary_apply]
  simp only [extendQuad,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  have hprod (s : Finset α) :
      ∏ j, δ (F:=F) (Function.update t i s j) (pairTuple x y j) =
        δ (F:=F) s (pairTuple x y i) *
          ∏ j ∈ Finset.univ.erase i, δ (F:=F) (t j) (pairTuple x y j) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => δ (F:=F) (Function.update t i s j) (pairTuple x y j)) (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  simp_rw [hprod]
  let w := ∏ j ∈ Finset.univ.erase i, δ (F:=F) (t j) (pairTuple x y j)
  calc
    _ = (M x y * w) * ∑ s : Finset α, δ (F:=F) s (pairTuple x y i) * bdFace F s (t i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = _ := by
      simp [δ,ite_mul,w]
      ring

/-- The incidence matrix of a bipartite graph: separate row and column marginals.
Signs are equal in characteristic two. -/
def incidence (A B : Finset α) (edge : α→α→Prop) :
    Matrix (↥A ⊕ ↥B) (Edge A B edge) F := fun z e =>
  match z with
  | Sum.inl a => if e.val.1=a.val then 1 else 0
  | Sum.inr b => if e.val.2=b.val then 1 else 0

/-- Zero marginal means zero against any weight depending only on the same fiber. -/
theorem weighted_marginal_zero {I C J : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (p : I → C) (M : Matrix I J F) (j : J)
    (h : ∀ c, ∑ i ∈ Finset.univ.filter (fun i=>p i=c), M i j=0)
    (w : C → F) : ∑ i, M i j*w (p i)=0 := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ p (fun i=>M i j*w (p i))]
  apply Finset.sum_eq_zero
  intro c _
  have he : (∑ i ∈ Finset.univ.filter (fun i=>p i=c), M i j*w (p i)) =
      (∑ i ∈ Finset.univ.filter (fun i=>p i=c), M i j)*w c := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [he,h,zero_mul]

/-- An actual matrix column with zero graph boundary has both weighted row and
weighted column marginal zero. -/
lemma weighted_left_row (M : Matrix (Edge A B edge) (Edge A B edge) F)
    (hM : incidence (F:=F) A B edge * M = 0) (j : Edge A B edge) (w : α→F) :
    ∑ i, M i j*w i.val.1=0 := by
  classical
  let p : Edge A B edge → ↥A := fun e=>⟨e.val.1,e.property.1⟩
  apply weighted_marginal_zero p M j _ (fun a=>w a.val)
  intro a
  have hh := congrFun (congrFun hM (Sum.inl a)) j
  change (∑ i, (if i.val.1=a.val then (1:F) else 0)*M i j)=0 at hh
  rw [Finset.sum_filter]
  simpa [p,Subtype.ext_iff,ite_mul] using hh

lemma weighted_left_col (M : Matrix (Edge A B edge) (Edge A B edge) F)
    (hM : incidence (F:=F) A B edge * M = 0) (j : Edge A B edge) (w : α→F) :
    ∑ i, M i j*w i.val.2=0 := by
  classical
  let p : Edge A B edge → ↥B := fun e=>⟨e.val.2,e.property.2.1⟩
  apply weighted_marginal_zero p M j _ (fun b=>w b.val)
  intro a
  have hh := congrFun (congrFun hM (Sum.inr a)) j
  change (∑ i, (if i.val.2=a.val then (1:F) else 0)*M i j)=0 at hh
  rw [Finset.sum_filter]
  simpa [p,Subtype.ext_iff,ite_mul] using hh

end QuadBridge

section QuadClosure
open Finset TopComb.SetChain
variable {α : Type*} [Fintype α] [LinearOrder α]
variable {A B : Finset α} {edge : α→α→Prop}

lemma weighted_right_row (M : Matrix (Edge A B edge) (Edge A B edge) F)
    (hM : M * (incidence (F:=F) A B edge).transpose = 0) (i : Edge A B edge) (w : α→F) :
    ∑ j, M i j*w j.val.1=0 := by
  have hh := congrArg Matrix.transpose hM
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] at hh
  exact weighted_left_row M.transpose hh i w

lemma weighted_right_col (M : Matrix (Edge A B edge) (Edge A B edge) F)
    (hM : M * (incidence (F:=F) A B edge).transpose = 0) (i : Edge A B edge) (w : α→F) :
    ∑ j, M i j*w j.val.2=0 := by
  have hh := congrArg Matrix.transpose hM
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] at hh
  exact weighted_left_col M.transpose hh i w

/-- Vanishing actual incidence marginals are precisely the four closure equations
needed for the disjoint rectangle expansion. -/
theorem extendQuad_closed (M : Matrix (Edge A B edge) (Edge A B edge) F)
    (hLeft : incidence (F:=F) A B edge * M=0)
    (hRight : M * (incidence (F:=F) A B edge).transpose=0) :
    ∀ i : Fin 4, DenseBipartite.quadBoundary i (extendQuad M)=0 := by
  classical
  intro i
  funext t
  rw [quadBoundary_extendQuad]
  change _ = 0
  let u : α→F := fun a=>δ (t 0) {a}
  let v : α→F := fun b=>δ (t 1) {b}
  let w : α→F := fun a=>δ (t 2) {a}
  let z : α→F := fun b=>δ (t 3) {b}
  let e0 : F := δ (t 0) ∅
  let e1 : F := δ (t 1) ∅
  let e2 : F := δ (t 2) ∅
  let e3 : F := δ (t 3) ∅
  fin_cases i
  · have hterm (x y : Edge A B edge) :
        M x y * bdFace F (pairTuple x y 0) (t 0) *
           ∏ j ∈ Finset.univ.erase (0:Fin 4), δ (t j) (pairTuple x y j) =
        M x y * v x.val.2 * (e0*w y.val.1*z y.val.2) := by
      rw [show pairTuple x y 0={x.val.1} from rfl,bdFace_singleton_coeff]
      rw [show Finset.univ.erase (0:Fin 4)=({1,2,3}:Finset (Fin 4)) from by decide]
      simp [Finset.prod_insert,show pairTuple x y 1={x.val.2} from rfl,
        show pairTuple x y 2={y.val.1} from rfl,show pairTuple x y 3={y.val.2} from rfl,v,w,z,e0]
      ring
    calc
      _ = ∑ x : Edge A B edge, ∑ y : Edge A B edge, M x y * v x.val.2 * (e0*w y.val.1*z y.val.2) :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hterm x y))
      _ = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro y _
        rw [← Finset.sum_mul,weighted_left_col M hLeft y v,zero_mul]
  · have hterm (x y : Edge A B edge) :
        M x y * bdFace F (pairTuple x y 1) (t 1) *
           ∏ j ∈ Finset.univ.erase (1:Fin 4), δ (t j) (pairTuple x y j) =
        M x y * u x.val.1 * (e1*w y.val.1*z y.val.2) := by
      rw [show pairTuple x y 1={x.val.2} from rfl,bdFace_singleton_coeff]
      rw [show Finset.univ.erase (1:Fin 4)=({0,2,3}:Finset (Fin 4)) from by decide]
      simp [Finset.prod_insert,show pairTuple x y 0={x.val.1} from rfl,
        show pairTuple x y 2={y.val.1} from rfl,show pairTuple x y 3={y.val.2} from rfl,u,w,z,e1]
      ring
    calc
      _ = ∑ x : Edge A B edge, ∑ y : Edge A B edge, M x y * u x.val.1 * (e1*w y.val.1*z y.val.2) :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hterm x y))
      _ = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro y _
        rw [← Finset.sum_mul,weighted_left_row M hLeft y u,zero_mul]
  · have hterm (x y : Edge A B edge) :
        M x y * bdFace F (pairTuple x y 2) (t 2) *
           ∏ j ∈ Finset.univ.erase (2:Fin 4), δ (t j) (pairTuple x y j) =
        M x y * z y.val.2 * (e2*u x.val.1*v x.val.2) := by
      rw [show pairTuple x y 2={y.val.1} from rfl,bdFace_singleton_coeff]
      rw [show Finset.univ.erase (2:Fin 4)=({0,1,3}:Finset (Fin 4)) from by decide]
      simp [Finset.prod_insert,show pairTuple x y 0={x.val.1} from rfl,
        show pairTuple x y 1={x.val.2} from rfl,show pairTuple x y 3={y.val.2} from rfl,u,v,z,e2]
      ring
    calc
      _ = ∑ x : Edge A B edge, ∑ y : Edge A B edge, M x y * z y.val.2 * (e2*u x.val.1*v x.val.2) :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hterm x y))
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        rw [← Finset.sum_mul,weighted_right_col M hRight x z,zero_mul]
  · have hterm (x y : Edge A B edge) :
        M x y * bdFace F (pairTuple x y 3) (t 3) *
           ∏ j ∈ Finset.univ.erase (3:Fin 4), δ (t j) (pairTuple x y j) =
        M x y * w y.val.1 * (e3*u x.val.1*v x.val.2) := by
      rw [show pairTuple x y 3={y.val.2} from rfl,bdFace_singleton_coeff]
      rw [show Finset.univ.erase (3:Fin 4)=({0,1,2}:Finset (Fin 4)) from by decide]
      simp [Finset.prod_insert,show pairTuple x y 0={x.val.1} from rfl,
        show pairTuple x y 1={x.val.2} from rfl,show pairTuple x y 2={y.val.1} from rfl,u,v,w,e3]
      ring
    calc
      _ = ∑ x : Edge A B edge, ∑ y : Edge A B edge, M x y * w y.val.1 * (e3*u x.val.1*v x.val.2) :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hterm x y))
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        rw [← Finset.sum_mul,weighted_right_row M hRight x w,zero_mul]

end QuadClosure

section ActualRectangles
open Finset TopComb.SetChain
variable {α : Type*} [Fintype α] [LinearOrder α]
variable {A B : Finset α} {edge : α→α→Prop}

/-- Rectangles of a bipartite graph: two rows and two columns, all four pairs adjacent. -/
abbrev Rect (A B : Finset α) (edge : α→α→Prop) :=
  {p : Finset α × Finset α // p.1⊆A ∧ p.2⊆B ∧ p.1.card=2 ∧ p.2.card=2 ∧
      ∀ a∈p.1, ∀ b∈p.2, edge a b}

/-- The indicator vector of the four edges of a rectangle. -/
def rectVec (R : Rect A B edge) (e : Edge A B edge) : F :=
  if e.val.1∈R.val.1 ∧ e.val.2∈R.val.2 then 1 else 0

/-- The form `M` vanishes on every pair of rectangles with disjoint rows and disjoint columns. -/
def RectC1 (M : Matrix (Edge A B edge) (Edge A B edge) F) : Prop :=
  ∀ P Q : Rect A B edge, Disjoint P.val.1 Q.val.1 → Disjoint P.val.2 Q.val.2 →
    dotProduct (rectVec P) (M *ᵥ rectVec Q)=0

omit [Fintype α] in
lemma bdFace_pair_singleton (h2 : (2:F)=0) (s : Finset α) (hs : s.card=2) (a : α) :
    bdFace F s {a} = if a∈s then 1 else 0 := by
  classical
  have hneg : (-1:F)=1 := by linear_combination -h2
  obtain ⟨b,c,hbc,rfl⟩ := Finset.card_eq_two.mp hs
  by_cases hab : a=b
  · subst a
    simp [bdFace_apply,Finset.sum_pair hbc,Finset.erase_insert_of_ne, hbc,
      Ne.symm hbc,sgn,hneg]
  · by_cases hac : a=c
    · subst a
      simp [bdFace_apply,Finset.sum_pair hbc,Finset.erase_insert_of_ne, hbc,
        Ne.symm hbc,sgn,hneg]
    · simp [bdFace_apply,Finset.sum_pair hbc,Finset.erase_insert_of_ne, hbc,
        hab,hac,Ne.symm hab,Ne.symm hac,sgn,hneg]

omit [Fintype α] in
lemma rect_boundary_product (h2 : (2:F)=0) (P : Rect A B edge) (e : Edge A B edge) :
    bdFace F P.val.1 {e.val.1} * bdFace F P.val.2 {e.val.2} = rectVec P e := by
  rw [bdFace_pair_singleton h2 _ P.property.2.2.1,
    bdFace_pair_singleton h2 _ P.property.2.2.2.1]
  by_cases h1 : e.val.1∈P.val.1 <;> by_cases h3 : e.val.2∈P.val.2 <;> simp [rectVec,h1,h3]

end ActualRectangles

section Pairing
variable {I J : Type*} [Fintype I] [Fintype J]

lemma pair_eq_trace (U B : Matrix I I F) :
    ExteriorRank.Ambient.pair U B = Matrix.trace (U.transpose * B) := by
  unfold ExteriorRank.Ambient.pair Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma pair_congruence (T : Matrix I J F) (U : Matrix J J F) (M : Matrix I I F) :
    ExteriorRank.Ambient.pair U (T.transpose*M*T) = ExteriorRank.Ambient.pair (T*U*T.transpose) M
        := by
  rw [pair_eq_trace,pair_eq_trace,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm T]
  simp only [Matrix.mul_assoc]

lemma pair_outer (p q : I → F) (M : Matrix I I F) :
    ExteriorRank.Ambient.pair (fun i j => p i*q j : Matrix I I F) M = dotProduct p (M *ᵥ q) := by
  unfold ExteriorRank.Ambient.pair dotProduct
  simp only [Matrix.mulVec, dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Pairing

section RectangleAnnihilator
open Finset TopComb.SetChain
variable {α : Type*} [Fintype α] [LinearOrder α]
variable {A B : Finset α} {edge : α→α→Prop}

/-- The product of the boundary coefficients of a row face `a` and a column face `b` at an edge. -/
def rawRect (a b : Finset α) (e : Edge A B edge) : F :=
  bdFace F a {e.val.1} * bdFace F b {e.val.2}

/-- The outer product of `rawRect a b` and `rawRect c d`. -/
def rectOuter (a b c d : Finset α) : Matrix (Edge A B edge) (Edge A B edge) F :=
  fun x y => rawRect a b x * rawRect c d y

lemma pair_sum_left {I J : Type*} [Fintype I] [Fintype J] (V : J → Matrix I I F)
    (M : Matrix I I F) : ExteriorRank.Ambient.pair (∑ j,V j) M = ∑ j,ExteriorRank.Ambient.pair (V
        j) M := by
  classical
  unfold ExteriorRank.Ambient.pair
  simp only [Matrix.sum_apply, Finset.sum_mul]
  have hh (i : I) : (∑ y : I, ∑ j : J,V j i y * M i y) = ∑ j : J, ∑ y : I,V j i y * M i y
      := Finset.sum_comm
  simp only [hh]
  exact Finset.sum_comm

lemma pair_smul_left {I : Type*} [Fintype I] (w : F) (N M : Matrix I I F) :
    ExteriorRank.Ambient.pair (w • N) M = w * ExteriorRank.Ambient.pair N M := by
  unfold ExteriorRank.Ambient.pair
  simp only [Matrix.smul_apply,smul_eq_mul, Finset.mul_sum,mul_assoc]

/-- Every matrix supported on genuinely disjoint edges and closed in both
incidence directions pairs to zero with a form satisfying actual disjoint
rectangle C1. -/
theorem rectangle_annihilator (h : DenseBipartite.RowRobust A B edge)
    (h2 : (2:F)=0) (M N : Matrix (Edge A B edge) (Edge A B edge) F)
    (hC1 : RectC1 M)
    (hN : ∀ x y, ¬(x.val.1≠y.val.1 ∧ x.val.2≠y.val.2) → N x y=0)
    (hLeft : incidence (F:=F) A B edge*N=0)
    (hRight : N*(incidence (F:=F) A B edge).transpose=0) :
    ExteriorRank.Ambient.pair N M=0 := by
  classical
  obtain ⟨u,hu,he⟩ := DenseBipartite.disjoint_rectangle_expansion h (extendQuad N)
    (extendQuad_degree N hN) (extendQuad_closed N hLeft hRight)
  have hE : N=∑ a : Finset α, ∑ b : Finset α, ∑ c : Finset α, ∑ d : Finset α,
      u ![a,b,c,d] • rectOuter (A:=A) (B:=B) (edge:=edge) a b c d := by
    ext x y
    rw [← extendQuad_pair N x y,he]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,rectOuter,rawRect]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    change u ![a,b,c,d]*bdFace F a {x.val.1}*bdFace F b {x.val.2}*
        bdFace F c {y.val.1}*bdFace F d {y.val.2} = _
    ring
  rw [hE]
  simp only [pair_sum_left,pair_smul_left]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro c _
  apply Finset.sum_eq_zero
  intro d _
  by_cases hf : u ![a,b,c,d]=0
  · simp [hf]
  · obtain ⟨ht,hdegree⟩ := hu _ hf
    obtain ⟨ha,hb,hc,hd,hac,hbd,heab,hecd⟩ := ht
    let P : Rect A B edge := ⟨(a,b),ha,hb,hdegree 0,hdegree 1,heab⟩
    let Q : Rect A B edge := ⟨(c,d),hc,hd,hdegree 2,hdegree 3,hecd⟩
    have hh : rectOuter (F:=F) (A:=A) (B:=B) (edge:=edge) a b c d =
        (fun i j => rectVec P i * rectVec Q j : Matrix (Edge A B edge) (Edge A B edge) F) := by
      ext i j
      change (bdFace F a {i.val.1}*bdFace F b {i.val.2})*
        (bdFace F c {j.val.1}*bdFace F d {j.val.2}) = _
      rw [← rect_boundary_product h2 P i,← rect_boundary_product h2 Q j]
    rw [hh,pair_outer,hC1 P Q hac hbd,mul_zero]

end RectangleAnnihilator

section CycleBasis
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The dimension of the kernel of a matrix. -/
def kerDim (D : Matrix I J F) : ℕ :=
  Module.finrank F (LinearMap.ker D.mulVecLin)

/-- A basis of the kernel of a matrix. -/
def kerBasis (D : Matrix I J F) :
    Module.Basis (Fin (kerDim D)) F (LinearMap.ker D.mulVecLin) :=
  Module.finBasis F _

/-- The matrix whose columns are the basis `kerBasis D` of the kernel of `D`. -/
def kernelMatrix (D : Matrix I J F) : Matrix J (Fin (kerDim D)) F :=
  LinearMap.toMatrix'
    ((LinearMap.ker D.mulVecLin).subtype.comp (kerBasis D).equivFun.symm.toLinearMap)

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
lemma kernelMatrix_mulVecLin (D : Matrix I J F) :
    (kernelMatrix D).mulVecLin =
      ((LinearMap.ker D.mulVecLin).subtype.comp (kerBasis D).equivFun.symm.toLinearMap) := by
  rw [← Matrix.toLin'_apply',kernelMatrix,Matrix.toLin'_toMatrix']

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem kernelMatrix_injective (D : Matrix I J F) : Function.Injective (kernelMatrix D).mulVecLin
    := by
  rw [kernelMatrix_mulVecLin]
  exact Subtype.val_injective.comp (kerBasis D).equivFun.symm.injective

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem kernelMatrix_range (D : Matrix I J F) :
    LinearMap.range (kernelMatrix D).mulVecLin = LinearMap.ker D.mulVecLin := by
  rw [kernelMatrix_mulVecLin]
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ((kerBasis D).equivFun.symm x).property
  · intro hz
    refine ⟨(kerBasis D).equivFun ⟨z,hz⟩,?_⟩
    simp

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem kernelMatrix_closed (D : Matrix I J F) : D*kernelMatrix D=0 := by
  classical
  apply Matrix.toLin'.injective
  simp only [Matrix.toLin'_apply',Matrix.mulVecLin_mul,Matrix.mulVecLin_zero]
  apply LinearMap.ext
  intro v
  change D.mulVecLin ((kernelMatrix D).mulVecLin v)=0
  apply LinearMap.mem_ker.mp
  rw [← kernelMatrix_range D]
  exact ⟨v,rfl⟩

omit [DecidableEq I] [DecidableEq J] in
theorem kernel_codim (D : Matrix I J F) : Fintype.card J-kerDim D≤Fintype.card I := by
  have hh := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
  rw [Module.finrank_pi,← Matrix.rank,← kerDim] at hh
  have hr : D.rank≤Fintype.card I := Matrix.rank_le_card_height _
  omega

variable {K : Type*} [Fintype K] [DecidableEq K]

omit [DecidableEq I] [DecidableEq K] in
lemma dot_mulVec_congruence (T : Matrix I K F) (M : Matrix I I F) (x y : K→F) :
    dotProduct (T*ᵥx) (M *ᵥ (T*ᵥ y)) =
      dotProduct x ((T.transpose*M*T)*ᵥ y) := by
  calc
    _ = dotProduct x (T.transpose *ᵥ (M *ᵥ (T*ᵥ y))) := by
      rw [Matrix.dotProduct_mulVec x T.transpose, Matrix.vecMul_transpose]
    _ = _ := by simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]

end CycleBasis

section GramTransfer
variable {α : Type*} [Fintype α] [LinearOrder α]
variable {A B : Finset α} {edge : α→α→Prop}

lemma gridRect_closed (h2 : (2:F)=0) (rows cols : Fin 3→α)
    (hr : ∀ i, rows i∈A) (hc : ∀ j, cols j∈B) (he : ∀ i j,edge (rows i) (cols j))
    (i j : Fin 3) :
    (incidence (F:=F) A B edge) *ᵥ gridRect (gridEdge rows cols hr hc he) i j = 0 := by
  classical
  unfold gridRect quadVec
  rw [Matrix.mulVec_sum]
  funext v
  cases v with
  | inl a =>
    simp only [Finset.sum_apply,Matrix.mulVec_single,Fin.sum_univ_succ,Fin.sum_univ_zero]
    simp [incidence,rectEdges,gridEdge]
    linear_combination h2 * ((if rows 0=a.val then 1 else 0) + (if rows i=a.val then 1 else 0))
  | inr b =>
    simp only [Finset.sum_apply,Matrix.mulVec_single,Fin.sum_univ_succ,Fin.sum_univ_zero]
    simp [incidence,rectEdges,gridEdge]
    linear_combination h2 * ((if cols 0=b.val then 1 else 0) + (if cols j=b.val then 1 else 0))

end GramTransfer

section FinalGram
variable {α : Type*} [Fintype α] [LinearOrder α]
variable {A B : Finset α} {edge : α→α→Prop}

/-- An overlap-supported ambient lift of the intersection form on actual
bipartite cycles. The proof uses actual disjoint rectangle exactness, not
an assumed completion or rank inequality. -/
theorem actual_gram_overlap_lift (h : DenseBipartite.RowRobust A B edge) (h2 : (2:F)=0)
    (M : Matrix (Edge A B edge) (Edge A B edge) F) (hC1 : RectC1 M) :
    ∃ L : Matrix (Edge A B edge) (Edge A B edge) F,
      (∀ x y, x.val.1≠y.val.1 → x.val.2≠y.val.2 → L x y=0) ∧
      (kernelMatrix (incidence A B edge : Matrix _ _ F)).transpose*L*kernelMatrix (incidence A B
          edge) =
      (kernelMatrix (incidence A B edge : Matrix _ _ F)).transpose*M*kernelMatrix (incidence A B
          edge) ∧
      L.rank≤ M.rank+2*(A.card+B.card) := by
  classical
  let D : Matrix (↥A ⊕ ↥B) (Edge A B edge) F := incidence A B edge
  let T := kernelMatrix D
  have hDT : D*T=0 := kernelMatrix_closed D
  have hTD : T.transpose*D.transpose=0 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_zero] using congrArg Matrix.transpose hDT
  obtain ⟨L,hL,hE⟩ := ExteriorRank.Ambient.overlap_lift_of_annihilator T
      (T.transpose*M*T) (fun x y => x.val.1≠y.val.1 ∧ x.val.2≠y.val.2) (by
    intro U hU
    rw [pair_congruence]
    apply rectangle_annihilator h h2 M _ hC1 hU
    · change D*(T*U*T.transpose)=0
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hDT,Matrix.zero_mul,Matrix.zero_mul]
    · change T*U*T.transpose*D.transpose=0
      rw [Matrix.mul_assoc (T*U),hTD,Matrix.mul_zero])
  refine ⟨L,fun x y hx hy=>hL x y ⟨hx,hy⟩,hE,?_⟩
  have hrL := ExteriorRank.Ambient.rank_codim_bound T (kernelMatrix_injective D) L
  rw [hE] at hrL
  have hrM : (T.transpose*M*T).rank≤M.rank :=
    (Matrix.rank_mul_le_left (T.transpose*M) T).trans (Matrix.rank_mul_le_right T.transpose M)
  have hc := kernel_codim D
  simp only [Fintype.card_sum,Fintype.card_coe] at hc
  change Fintype.card (Edge A B edge) - kerDim D ≤ A.card+B.card at hc
  simp only [Fintype.card_fin] at hrL
  omega

/-- Congruence on all incidence cycles preserves the actual K3,3 parity. -/
theorem parity_of_cycle_congruence (h2 : (2:F)=0)
    (M L : Matrix (Edge A B edge) (Edge A B edge) F)
    (hp : ParityCondition M)
    (hE : (kernelMatrix (incidence A B edge : Matrix _ _ F)).transpose*L*kernelMatrix (incidence A
        B edge) =
          (kernelMatrix (incidence A B edge : Matrix _ _ F)).transpose*M*kernelMatrix (incidence A
              B edge)) :
    ParityCondition L := by
  classical
  intro rows cols hir hic hr hc he
  let D : Matrix (↥A ⊕ ↥B) (Edge A B edge) F := incidence A B edge
  let T := kernelMatrix D
  let g := gridEdge rows cols hr hc he
  have heq (i j k l : Fin 3) :
      dotProduct (gridRect g i j) (L *ᵥ gridRect g k l) =
      dotProduct (gridRect g i j) (M *ᵥ gridRect g k l) := by
    have h1 : gridRect (F:=F) g i j∈LinearMap.ker D.mulVecLin :=
      LinearMap.mem_ker.mpr (gridRect_closed h2 rows cols hr hc he i j)
    have h2' : gridRect (F:=F) g k l∈LinearMap.ker D.mulVecLin :=
      LinearMap.mem_ker.mpr (gridRect_closed h2 rows cols hr hc he k l)
    rw [← kernelMatrix_range D] at h1 h2'
    obtain ⟨x,hx⟩ := h1
    obtain ⟨y,hy⟩ := h2'
    change T*ᵥx=gridRect g i j at hx
    change T*ᵥy=gridRect g k l at hy
    rw [← hx,← hy,dot_mulVec_congruence,dot_mulVec_congruence]
    change T.transpose*L*T=T.transpose*M*T at hE
    rw [hE]
  unfold gridParity
  change dotProduct (gridRect g 1 1) (L*ᵥgridRect g 2 2) +
    dotProduct (gridRect g 1 2) (L*ᵥgridRect g 2 1)=1
  rw [heq,heq]
  exact hp rows cols hir hic hr hc he

/-- Dense bipartite surface obstruction for an arbitrary edge Gram form:
no overlap support or ambient completion is assumed. Only the actual
disjoint-rectangle vanishing and actual K3,3 parity are hypotheses. -/
theorem dense_cycle_rank_of_gram (h : DenseBipartite.RowRobust A B edge)
    (h2 : (2:F)=0) (M : Matrix (Edge A B edge) (Edge A B edge) F)
    (hC1 : RectC1 M) (hp : ParityCondition M) :
    Fintype.card (Edge A B edge) ≤ 8*M.rank+16*(A.card+B.card)+2*A.card := by
  obtain ⟨L,hL,hE,hr⟩ := actual_gram_overlap_lift h h2 M hC1
  have hh := dense_ambient_rank_lower h L hL h2 (parity_of_cycle_congruence h2 M L hp hE)
  omega

end FinalGram
end TopComb.DenseBipartite.Rank
