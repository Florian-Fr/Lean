module

public import TopComb.DenseBipartite.DependentRandomChoice

@[expose] public section

/-!
# Dense subgraphs of general graphs

* `dense_cut`: every loop-free graph has a bipartition retaining a quarter of its directed edges.
* `dense_graph_extract`: dependent random choice for a loop-free graph.
* `dense_bipartite_numeric_obstruction`, `dense_graph_numeric_obstruction`: the numerical
  inference that combines the extraction with a rank lower bound for row-robust subgraphs.
* `tagLeft`, `tagRight`, `tagEdge`: the bipartite graph on two tagged copies of a vertex set.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace TopComb.DenseBipartite
noncomputable section
open Finset
open scoped BigOperators Classical
variable {α : Type*} [Fintype α]

/-- The vertices coloured `true`. -/
def cutLeft (V : Finset α) (c : α→Bool) := V.filter (fun a => c a=true)
/-- The vertices coloured `false`. -/
def cutRight (V : Finset α) (c : α→Bool) := V.filter (fun a => c a=false)

omit [Fintype α] in
lemma cut_disjoint (V : Finset α) (c : α→Bool) :
    Disjoint (cutLeft V c) (cutRight V c) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  have h1 := (Finset.mem_filter.mp ha).2
  have h2 := (Finset.mem_filter.mp hb).2
  rw [h1] at h2
  contradiction

lemma color_pair_count (a b : α) (hne : a≠b) :
    Fintype.card (α→Bool)=4 *
      ((Finset.univ : Finset (α→Bool)).filter (fun c=>c a=true ∧ c b=false)).card := by
  let S := {c : α→Bool // c a=true ∧ c b=false}
  let e : (α→Bool) ≃ (Bool×Bool)×S :=
    {toFun:=fun c => ((c a,c b), ⟨Function.update (Function.update c a true) b false,
      by simp [Function.update_of_ne hne]⟩)
     invFun:=fun t => Function.update (Function.update t.2.val a t.1.1) b t.1.2
     left_inv:=by
       intro c; funext x
       by_cases ha:x=a
       · subst x; simp [Function.update_of_ne hne]
       · by_cases hb:x=b
         · subst x; simp
         · simp [Function.update_of_ne ha,Function.update_of_ne hb]
     right_inv:=by
       intro t
       rcases t with ⟨⟨x,y⟩,s⟩
       apply Prod.ext
       · apply Prod.ext <;> simp [Function.update_of_ne hne]
       · apply Subtype.ext
         funext v
         by_cases ha:v=a
         · subst v
           simp [Function.update_of_ne hne,s.property.1]
         · by_cases hb:v=b
           · subst v; simp [s.property.2]
           · simp [Function.update_of_ne ha,Function.update_of_ne hb]}
  have h := Fintype.card_congr e
  change Fintype.card (α→Bool)=Fintype.card ((Bool×Bool)×S) at h
  have hs : Fintype.card S =
      ((Finset.univ : Finset (α→Bool)).filter (fun c=>c a=true ∧ c b=false)).card :=
    Fintype.card_subtype _
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,hs] at h
  simpa using h

omit [Fintype α] in
lemma cut_count_expand (V : Finset α) (edge : α→α→Prop) (c : α→Bool) :
    edgeCount (cutLeft V c) (cutRight V c) edge =
      ∑ a∈V, ∑ b∈V, if c a=true ∧ c b=false ∧ edge a b then 1 else 0 := by
  simp only [edgeCount,rowNeighbors,cutLeft,cutRight,Finset.card_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha:c a=true
  · simp [ha]
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hcb : c b=false <;> simp [hcb]
  · simp [ha]

/-- A bipartition retaining at least a quarter of the directed edge count.
Loops are excluded, hence the result applies to ordinary simple graphs. -/
theorem dense_cut (V : Finset α) (edge : α→α→Prop)
    (hloop : ∀ a, ¬edge a a) :
    ∃ A⊆V, ∃ B⊆V, Disjoint A B ∧ edgeCount V V edge≤4*edgeCount A B edge := by
  let N := Fintype.card (α→Bool)
  have hNp : 0<N := Fintype.card_pos_iff.mpr ⟨fun _=>false⟩
  have hsum : 4*(∑ c : α→Bool, edgeCount (cutLeft V c) (cutRight V c) edge)
          =N*edgeCount V V edge := by
    simp_rw [cut_count_expand]
    simp only [Finset.mul_sum,edgeCount,rowNeighbors,Finset.card_filter]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=V)]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_comm (s:=Finset.univ) (t:=V)]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases he : edge a b
    · have hab : a≠b := by intro h; subst b; exact hloop a he
      simp only [he,and_true,ite_true]
      rw [← Finset.mul_sum,Finset.sum_boole]
      simpa [N] using (color_pair_count a b hab).symm
    · simp [he]
  have hs : (∑ _c : α→Bool,edgeCount V V edge)≤
      ∑ c : α→Bool,4*edgeCount (cutLeft V c) (cutRight V c) edge := by
    rw [← Finset.mul_sum,hsum]
    simp [N]
  obtain ⟨c,_,hc⟩ := Finset.exists_le_of_sum_le
    (Finset.univ_nonempty : (Finset.univ : Finset (α→Bool)).Nonempty) hs
  exact ⟨cutLeft V c,Finset.filter_subset _ _,cutRight V c,Finset.filter_subset _ _,
    cut_disjoint V c,hc⟩

end
end TopComb.DenseBipartite


namespace TopComb.DenseBipartite
noncomputable section
open Finset
open scoped BigOperators Classical
variable {α : Type*} [Fintype α]

/-- Extraction from an arbitrary loop-free graph, with directed edges counted
twice for an undirected graph. -/
theorem dense_graph_extract (V : Finset α) (edge : α→α→Prop) (m L : ℕ)
    (hloop : ∀ a,¬edge a a) (hL : 1≤L) (hm : drcThreshold L≤m)
    (hV : V.card≤m) (hdense : 4*(m*m)≤L*edgeCount V V edge) :
    ∃ A'⊆V, ∃ B'⊆V, Disjoint A' B' ∧
      12≤B'.card ∧
      (∀ a∈A',∃ W⊆B',12≤W.card ∧ ∀ b∈W,edge a b) ∧
      (∀ U⊆B',U.card≤12→∃ W⊆A',12≤W.card ∧ ∀ a∈W,∀ b∈U,edge a b) ∧
      m*m≤drcEdgeConstant L*(edgeCount A' B' edge+12*m) := by
  obtain ⟨A,hA,B,hB,hd,hcut⟩ := dense_cut V edge hloop
  have hD : m*m≤L*edgeCount A B edge := by
    have h := Nat.mul_le_mul_left L hcut
    apply Nat.le_of_mul_le_mul_left (c:=4) _ (by decide)
    calc
      _ ≤ L*edgeCount V V edge := hdense
      _ ≤ L*(4*edgeCount A B edge) := h
      _ = _ := by ring
  obtain ⟨A',hA',B',hB',h12,hrow,hcommon,he⟩ :=
    dense_bipartite_extract A B edge m L hL hm
      ((Finset.card_le_card hA).trans hV) ((Finset.card_le_card hB).trans hV) hD
  exact ⟨A',hA'.trans hA,B',hB'.trans hB,
    Finset.disjoint_of_subset_left hA' (Finset.disjoint_of_subset_right hB' hd),
    h12,hrow,hcommon,he⟩

/-- Polynomial constants in the final genus argument. This is the purely
numerical inference combining DRC edge loss and the bipartite rank inequality. -/
lemma dense_rank_numeric (m L g e a b : ℕ)
    (hm : 92*drcEdgeConstant L≤m) (ha : a≤m) (hb : b≤m)
    (hextract : m*m≤drcEdgeConstant L*(e+12*m))
    (hrank : e≤8*g+16*(a+b)+2*a) :
    m*m≤16*drcEdgeConstant L*g := by
  let C := drcEdgeConstant L
  have h1 : e≤8*g+34*m := by omega
  have h2 : m*m≤C*(8*g+46*m) := by
    apply hextract.trans
    apply Nat.mul_le_mul_left
    omega
  have h3 : 92*C*m≤m*m := Nat.mul_le_mul_right m hm
  have h4 : C*(8*g+46*m)=8*C*g+46*C*m := by ring
  have h5 : 92*C*m=2*(46*C*m) := by ring
  have h6 : 16*drcEdgeConstant L*g=2*(8*C*g) := by dsimp [C];ring
  omega

/-- Dense graph extraction composed with a rank estimate for its robust
subgraphs; the rank estimate is a hypothesis. -/
theorem dense_bipartite_numeric_obstruction (A B : Finset α) (edge : α→α→Prop)
    (m L g : ℕ) (hL : 1≤L)
    (hm : drcThreshold L≤m) (hm' : 92*drcEdgeConstant L≤m)
    (hA : A.card≤m) (hB : B.card≤m)
    (hdense : m*m≤L*edgeCount A B edge)
    (rankEstimate : ∀ A'⊆A, ∀ B'⊆B, 12≤B'.card →
      (∀ a∈A',∃ W⊆B',12≤W.card ∧ ∀ b∈W,edge a b) →
      (∀ U⊆B',U.card≤12→∃ W⊆A',12≤W.card ∧ ∀ a∈W,∀ b∈U,edge a b) →
      edgeCount A' B' edge≤8*g+16*(A'.card+B'.card)+2*A'.card) :
    m*m≤16*drcEdgeConstant L*g := by
  obtain ⟨A',hA',B',hB',h12,hrow,hcommon,he⟩ :=
    dense_bipartite_extract A B edge m L hL hm hA hB hdense
  exact dense_rank_numeric m L g (edgeCount A' B' edge) A'.card B'.card hm'
    ((Finset.card_le_card hA').trans hA) ((Finset.card_le_card hB').trans hB)
    he (rankEstimate A' hA' B' hB' h12 hrow hcommon)

/-- The corresponding numerical bound for a general loop-free graph.
The directed count convention is made explicit by the factor four. -/
theorem dense_graph_numeric_obstruction (V : Finset α) (edge : α→α→Prop)
    (m L g : ℕ) (hL : 1≤L) (hloop : ∀ a,¬edge a a)
    (hm : drcThreshold L≤m) (hm' : 92*drcEdgeConstant L≤m)
    (hV : V.card≤m) (hdense : 4*(m*m)≤L*edgeCount V V edge)
    (rankEstimate : ∀ A'⊆V, ∀ B'⊆V, Disjoint A' B' → 12≤B'.card →
      (∀ a∈A',∃ W⊆B',12≤W.card ∧ ∀ b∈W,edge a b) →
      (∀ U⊆B',U.card≤12→∃ W⊆A',12≤W.card ∧ ∀ a∈W,∀ b∈U,edge a b) →
      edgeCount A' B' edge≤8*g+16*(A'.card+B'.card)+2*A'.card) :
    m*m≤16*drcEdgeConstant L*g := by
  obtain ⟨A',hA',B',hB',hd,h12,hrow,hcommon,he⟩ :=
    dense_graph_extract V edge m L hloop hL hm hV hdense
  exact dense_rank_numeric m L g (edgeCount A' B' edge) A'.card B'.card hm'
    ((Finset.card_le_card hA').trans hV) ((Finset.card_le_card hB').trans hV)
    he (rankEstimate A' hA' B' hB' hd h12 hrow hcommon)

end
end TopComb.DenseBipartite


namespace TopComb.DenseBipartite
noncomputable section
open Finset
open scoped BigOperators Classical
variable {α : Type*} [Fintype α]

omit [Fintype α] in
/-- Count the actual edge index type used by the ambient-rank theorem. -/
lemma edgeCount_card (A B : Finset α) (edge : α→α→Prop)
    [Fintype {p : α×α // p.1∈A ∧ p.2∈B ∧ edge p.1 p.2}] :
    Fintype.card {p : α×α // p.1∈A ∧ p.2∈B ∧ edge p.1 p.2}=edgeCount A B edge := by
  let e : {p : α×α // p.1∈A ∧ p.2∈B ∧ edge p.1 p.2} ≃
      Σ a : ↥A, ↥(rowNeighbors B edge a.val) :=
    { toFun := fun p => ⟨⟨p.val.1,p.property.1⟩,⟨p.val.2,Finset.mem_filter.mpr p.property.2⟩⟩
      invFun := fun x => ⟨(x.1.val,x.2.val),x.1.property,Finset.mem_filter.mp x.2.property⟩
      left_inv := by intro p; rfl
      right_inv := by intro x; rfl }
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp_rw [Fintype.card_coe]
  exact (Finset.sum_subtype A (fun _=>Iff.rfl) (fun a => (rowNeighbors B edge a).card)).symm

/-- The tagged graph used for the finite Radon-bundle construction. -/
def tagLeft (m : ℕ) : Finset (Fin m ⊕ Fin m) :=
  (Finset.univ : Finset (Fin m)).map Function.Embedding.inl
/-- The right copy of `Fin m` in `Fin m ⊕ Fin m`. -/
def tagRight (m : ℕ) : Finset (Fin m ⊕ Fin m) :=
  (Finset.univ : Finset (Fin m)).map Function.Embedding.inr
/-- The bipartite adjacency on `Fin m ⊕ Fin m` given by an edge set `E`, from left to right. -/
def tagEdge {m : ℕ} (E : Finset (Fin m×Fin m)) : Fin m⊕Fin m→Fin m⊕Fin m→Prop
  | Sum.inl i, Sum.inr j => (i,j)∈E
  | _,_ => False

lemma tagLeft_card (m : ℕ) : (tagLeft m).card=m := by simp [tagLeft]
lemma tagRight_card (m : ℕ) : (tagRight m).card=m := by simp [tagRight]

lemma tag_disjoint (m : ℕ) : Disjoint (tagLeft m) (tagRight m) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [tagLeft,tagRight,Finset.mem_map,Finset.mem_univ,true_and] at ha hb
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  exact Sum.inl_ne_inr (hi.trans hj.symm)

lemma tag_edgeCount {m : ℕ} (E : Finset (Fin m×Fin m)) :
    edgeCount (tagLeft m) (tagRight m) (tagEdge E)=E.card := by
  unfold edgeCount tagLeft tagRight
  rw [Finset.sum_map]
  conv_rhs =>
    rw [Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=Finset.univ) (fun p hp
        => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro i _
  unfold rowNeighbors
  rw [Finset.filter_map,Finset.card_map]
  apply Finset.card_bij' (fun j _ => (i,j)) (fun p _ => p.2)
  · intro j hj
    simp [tagEdge] at hj
    exact Finset.mem_filter.mpr ⟨hj,rfl⟩
  · intro p hp
    have he := Finset.mem_filter.mp hp
    simp [tagEdge,← he.2,he.1]
  · intro j hj
    rfl
  · intro p hp
    exact Prod.ext (Finset.mem_filter.mp hp).2.symm rfl

end
end TopComb.DenseBipartite
