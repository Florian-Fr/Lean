module

public import TopComb.DenseBipartite.Rank.GramTransfer
public import TopComb.DenseBipartite.DenseExtraction
public import TopComb.SurfaceRadon.BundleRouting

@[expose] public section

/-!
# The Gram obstruction for dense graphs

`GramConditions M` says that a matrix `M` on the edges of a bipartite graph vanishes on pairs of
disjoint rectangles and satisfies the parity condition on every `K₃,₃`; both conditions pass to
subgraphs (`TopComb.DenseBipartite.RankRestriction`).

* `dense_bipartite_gram_obstruction`, `dense_graph_gram_obstruction`: a dense graph has no Gram
  matrix of small rank satisfying these conditions.
* `HasDenseGram g`: every continuous almost embedding of a bipartite graph into the space carries
  a Gram matrix of rank at most `g` satisfying the conditions.
* `radonFree_sqrt_bound_of_gram`: under `HasDenseGram X g`, a Radon-free set `P` for a closure
  operator on `X`, with a connected pair among any `B + 1` points, has
  `|P| < (B + 1) · radonThreshold B g`, where `radonThreshold B g` grows like `√g`.
-/

noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
open Matrix

namespace TopComb.DenseBipartite
namespace RankRestriction
noncomputable section
open Finset Matrix
open scoped BigOperators Classical
variable {F : Type*} [Field F]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma sum_embedding_supported (e : ι↪κ) (f : κ→F)
    (hf : ∀ x, x∉Set.range e → f x=0) :
    ∑ i : ι, f (e i) = ∑ j : κ, f j := by
  rw [← Finset.sum_map Finset.univ e]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  apply hf
  rintro ⟨i,hi⟩
  exact hj (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)

/-- Pairing in a principal submatrix equals the original pairing for vectors
supported on the chosen index subset. -/
lemma submatrix_dot_mulVec (e : ι↪κ) (M : Matrix κ κ F) (v w : κ→F)
    (hv : ∀ x, x∉Set.range e → v x=0)
    (hw : ∀ x, x∉Set.range e → w x=0) :
    dotProduct (v∘e) ((M.submatrix e e)*ᵥ(w∘e))=dotProduct v (M*ᵥw) := by
  simp only [dotProduct,Matrix.mulVec,Matrix.submatrix_apply,Function.comp_apply]
  have hh (i : ι) : ∑ j : ι, M (e i) (e j)*w (e j)=∑ j : κ,M (e i) j*w j :=
    sum_embedding_supported e (fun j => M (e i) j*w j) (fun j hj=>by rw [hw j hj,mul_zero])
  simp_rw [hh]
  exact sum_embedding_supported e (fun j=>v j*(∑ k : κ,M j k*w k))
    (fun j hj=>by rw [hv j hj,zero_mul])

variable {α : Type*} [Fintype α] [LinearOrder α]
open TopComb.DenseBipartite.Rank

/-- Every edge in a smaller rectangle graph is an edge of the larger graph. -/
def edgeInclusion {A A' B B' : Finset α} {edge : α→α→Prop}
    (hA : A'⊆A) (hB : B'⊆B) : Edge A' B' edge ↪ Edge A B edge :=
  ⟨fun x => ⟨x.val,hA x.property.1,hB x.property.2.1,x.property.2.2⟩,
   fun _ _ h=>Subtype.ext (congrArg (fun z : Edge A B edge=>z.val) h)⟩

/-- A rectangle of a subgraph as a rectangle of the graph. -/
def rectInclusion {A A' B B' : Finset α} {edge : α→α→Prop}
    (hA : A'⊆A) (hB : B'⊆B) (R : Rect A' B' edge) : Rect A B edge :=
  ⟨R.val,R.property.1.trans hA,R.property.2.1.trans hB,
    R.property.2.2.1,R.property.2.2.2.1,R.property.2.2.2.2⟩

omit [Fintype α] in
lemma rectVec_supported {A A' B B' : Finset α} {edge : α→α→Prop}
    (hA : A'⊆A) (hB : B'⊆B) (R : Rect A' B' edge)
    (x : Edge A B edge) (hx : x∉Set.range (edgeInclusion hA hB)) :
    rectVec (F:=F) (rectInclusion hA hB R) x=0 := by
  unfold rectVec
  split_ifs with hm
  · exact False.elim (hx ⟨⟨x.val,R.property.1 hm.1,R.property.2.1 hm.2,x.property.2.2⟩,
      by rfl⟩)
  · rfl

omit [Fintype α] in
lemma rectVec_comp_inclusion {A A' B B' : Finset α} {edge : α→α→Prop}
    (hA : A'⊆A) (hB : B'⊆B) (R : Rect A' B' edge) :
    rectVec (F:=F) (rectInclusion hA hB R)∘edgeInclusion hA hB=rectVec R :=
  rfl

lemma rectangle_pair_restrict {A A' B B' : Finset α} {edge : α→α→Prop}
    (hA : A'⊆A) (hB : B'⊆B) (M : Matrix (Edge A B edge) (Edge A B edge) F)
    (R S : Rect A' B' edge) :
    dotProduct (rectVec R) ((M.submatrix (edgeInclusion hA hB) (edgeInclusion hA hB))*ᵥrectVec S)=
      dotProduct (rectVec (rectInclusion hA hB R)) (M*ᵥrectVec (rectInclusion hA hB S)) := by
  rw [←rectVec_comp_inclusion hA hB R,←rectVec_comp_inclusion hA hB S,
    submatrix_dot_mulVec _ _ _ _ (rectVec_supported hA hB R) (rectVec_supported hA hB S)]

lemma gridRect_comp_embedding {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι↪κ) (g : Fin 3→Fin 3→ι) (i j : Fin 3) :
    gridRect (F:=F) (fun a b=>e (g a b)) i j ∘ e = gridRect g i j := by
  funext x
  simp only [Function.comp_apply,gridRect,quadVec,rectEdges,Finset.sum_apply,Pi.single_apply]
  apply Finset.sum_congr rfl
  intro l _
  fin_cases l <;> simp [e.injective.eq_iff] <;> rfl

lemma gridRect_supported {ι κ : Type*} [DecidableEq κ]
    (e : ι↪κ) (g : Fin 3→Fin 3→ι) (i j : Fin 3) (x : κ) (hx : x∉Set.range e) :
    gridRect (F:=F) (fun a b=>e (g a b)) i j x=0 := by
  simp only [gridRect,quadVec,rectEdges,Finset.sum_apply,Pi.single_apply]
  apply Finset.sum_eq_zero
  intro l _
  fin_cases l <;> simp
  all_goals split_ifs with heq
  all_goals first | exact False.elim (hx ⟨_,heq.symm⟩) | simp [heq]

lemma gridParity_restrict {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι↪κ) (g : Fin 3→Fin 3→ι) (M : Matrix κ κ F)
    (h : gridParity M (fun i j=>e (g i j))) :
    gridParity (M.submatrix e e) g := by
  unfold gridParity at h ⊢
  rw [← gridRect_comp_embedding e g 1 1,← gridRect_comp_embedding e g 2 2,
    ← gridRect_comp_embedding e g 1 2,← gridRect_comp_embedding e g 2 1,
    submatrix_dot_mulVec _ _ _ _ (gridRect_supported e g 1 1) (gridRect_supported e g 2 2),
    submatrix_dot_mulVec _ _ _ _ (gridRect_supported e g 1 2) (gridRect_supported e g 2 1)]
  exact h

lemma parity_restrict {A A' B B' : Finset α} {edge : α→α→Prop}
    (hA : A'⊆A) (hB : B'⊆B) (M : Matrix (Edge A B edge) (Edge A B edge) F)
    (h : ParityCondition M) : ParityCondition (M.submatrix (edgeInclusion hA hB) (edgeInclusion hA
        hB)) := by
  intro rows cols hri hci hr hc he
  apply gridParity_restrict (edgeInclusion hA hB) (gridEdge rows cols hr hc he)
  exact h rows cols hri hci (fun i=>hA (hr i)) (fun j=>hB (hc j)) he

end
end RankRestriction
end TopComb.DenseBipartite

namespace TopComb.DenseBipartite
noncomputable section
open Matrix Finset
open scoped BigOperators Classical
open TopComb.DenseBipartite.Rank RankRestriction

variable {F α : Type*} [Field F] [Fintype α] [LinearOrder α]

/-- The two geometric Gram constraints, stated on all actual rectangles and
all embedded copies of the complete 3-by-3 bipartite graph. -/
def GramConditions {A B : Finset α} {edge : α→α→Prop}
    (M : Matrix (Edge A B edge) (Edge A B edge) F) : Prop :=
  M.IsSymm ∧
  RectC1 M ∧ ParityCondition M

lemma GramConditions.restrict {A A' B B' : Finset α} {edge : α→α→Prop}
    (hA : A'⊆A) (hB : B'⊆B) (M : Matrix (Edge A B edge) (Edge A B edge) F)
    (h : GramConditions M) :
    GramConditions (M.submatrix (edgeInclusion hA hB) (edgeInclusion hA hB)) := by
  refine ⟨h.1.submatrix _,?_,parity_restrict hA hB M h.2.2⟩
  intro R S hR hS
  rw [rectangle_pair_restrict]
  exact h.2.1 (rectInclusion hA hB R) (rectInclusion hA hB S) hR hS

/-- The explicit bound in the square-root Radon theorem: `|P| < (B + 1) · radonThreshold B g`. -/
def radonThreshold (B g : ℕ) : ℕ :=
  let L := B*(B+1)
  drcThreshold L + 92*drcEdgeConstant L + Nat.sqrt (16*drcEdgeConstant L*g)+1

end
end TopComb.DenseBipartite

namespace TopComb.DenseBipartite
noncomputable section
open Matrix Finset
open scoped BigOperators Classical
open TopComb.DenseBipartite.Rank RankRestriction

variable {F α : Type*} [Field F] [Fintype α] [LinearOrder α]

/-- Whole-graph obstruction, using a single global Gram matrix. Restrict it
to the robust graph furnished by dependent random choice. -/
theorem dense_bipartite_gram_obstruction (A B : Finset α) (edge : α→α→Prop)
    (m L g : ℕ) (hL : 1≤L) (hm : drcThreshold L≤m)
    (hm' : 92*drcEdgeConstant L≤m) (hA : A.card≤m) (hB : B.card≤m)
    (hdense : m*m≤L*edgeCount A B edge)
    (M : Matrix (Edge A B edge) (Edge A B edge) F) (hr : M.rank≤g)
    (hgram : GramConditions M) (h2 : (2:F)=0)
    :
    m*m≤16*drcEdgeConstant L*g := by
  apply dense_bipartite_numeric_obstruction A B edge m L g hL hm hm' hA hB hdense
  intro A' hAs B' hBs hc hrow hcommon
  let e := edgeInclusion (edge:=edge) hAs hBs
  let M' := M.submatrix e e
  have h' : GramConditions M' := GramConditions.restrict hAs hBs M hgram
  have hr' : M'.rank≤g := (Matrix.rank_submatrix_le M _ _).trans hr
  have hrob : RowRobust A' B' edge := ⟨hc,hrow,hcommon⟩
  have he := dense_cycle_rank_of_gram hrob h2 M' h'.2.1 h'.2.2
  rw [edgeCount_card] at he
  omega

end
end TopComb.DenseBipartite

namespace TopComb.DenseBipartite
noncomputable section
open Matrix Finset
open scoped BigOperators Classical
open TopComb.DenseBipartite.Rank RankRestriction

variable {F α : Type*} [Field F] [Fintype α] [LinearOrder α]

/-- A dense general graph cannot carry low-rank compatible Gram forms on
its bipartite subgraphs. The input represents the restriction of the
induced homology pairing of a single geometric almost embedding. -/
theorem dense_graph_gram_obstruction (V : Finset α) (edge : α→α→Prop)
    (m L g : ℕ) (hL : 1≤L) (hloop : ∀ a,¬edge a a)
    (hm : drcThreshold L≤m) (hm' : 92*drcEdgeConstant L≤m)
    (hV : V.card≤m) (hdense : 4*(m*m)≤L*edgeCount V V edge)
    (hgram : ∀ A⊆V, ∀ B⊆V, Disjoint A B →
      ∃ M : Matrix (Edge A B edge) (Edge A B edge) F, M.rank≤g ∧ GramConditions M)
    (h2 : (2:F)=0)
    :
    m*m≤16*drcEdgeConstant L*g := by
  apply dense_graph_numeric_obstruction V edge m L g hL hloop hm hm' hV hdense
  intro A hA B hB hd hc hrow hcommon
  obtain ⟨M,hM,hcM⟩ := hgram A hA B hB hd
  have hrob : RowRobust A B edge := ⟨hc,hrow,hcommon⟩
  have he := dense_cycle_rank_of_gram hrob h2 M hcM.2.1 hcM.2.2
  rw [edgeCount_card] at he
  omega

end
end TopComb.DenseBipartite




namespace TopComb.DenseBipartite
noncomputable section
open Finset Matrix
open TopComb.DenseBipartite.Rank TopComb.SurfaceRadon
open scoped Classical BigOperators

/-- A linear order on two tagged copies of `Fin m`. -/
local instance taggedOrder (m : ℕ) : LinearOrder (Fin m ⊕ Fin m) :=
  LinearOrder.lift' (Fintype.equivFin (Fin m ⊕ Fin m))
    (Fintype.equivFin (Fin m ⊕ Fin m)).injective

/-- The exact input still supplied by surface intersection theory: for each
actual continuous almost embedding the induced mod-two Gram form extends
from the cycle space to the full edge space with rank at most the capped
Euler genus, disjoint rectangle pairings zero, and the K3,3 parity law.
The remaining proof works for any space satisfying this property. -/
def HasDenseGram (X : Type*) [TopologicalSpace X] (g : ℕ) : Prop :=
  ∀ (m : ℕ) (E : Finset (Fin m×Fin m))
    (f : C((graphCx E).Realization,X)), IsAlmostEmbedding (graphCx E) f →
    ∃ M : Matrix (Edge (tagLeft m) (tagRight m) (tagEdge E))
        (Edge (tagLeft m) (tagRight m) (tagEdge E)) (ZMod 2),
        M.rank≤g ∧ GramConditions M

/-- Explicit finite square-root genus bound, assuming only the named
topological Gram-producing hypothesis `HasDenseGram`. The bundle assignment, dependent random
choice extraction, rectangle-chain exactness and algebraic rank bound are proved here. -/
theorem radonFree_sqrt_bound_of_gram {X : Type*} [TopologicalSpace X]
    (cl : ClosureOperator (Set X)) (g B : ℕ) (P : Finset X) (hB : 1≤B)
    (hRadon : RadonFreeOn cl (P : Set X))
    (hpair : ConnectedPairProperty cl (P : Set X) (B+1))
    (hgram : HasDenseGram X g)
    :
    P.card < (B+1)*radonThreshold B g := by
  by_contra! hcard
  let L := B*(B+1)
  let m := radonThreshold B g
  have hL : 1≤L := by dsimp [L]; exact Nat.mul_pos (by omega) (by omega)
  have hm : drcThreshold L≤m := by dsimp [m,radonThreshold,L]; omega
  have hm' : 92*drcEdgeConstant L≤m := by dsimp [m,radonThreshold,L]; omega
  obtain ⟨E,hE,f,hf⟩ := radonFree_dense_almostEmbedding_of_le cl P B m hB hcard hRadon hpair
  obtain ⟨M,hM,hcond⟩ := hgram m E f hf
  have hd : m*m≤L*E.card := by
    dsimp [L]
    rw [Nat.mul_assoc] at hE
    omega
  have hd' : m*m≤L*edgeCount (tagLeft m) (tagRight m) (tagEdge E) := by rwa [tag_edgeCount]
  have hh := dense_bipartite_gram_obstruction (tagLeft m) (tagRight m) (tagEdge E) m L g hL hm hm'
    (by rw [tagLeft_card]) (by rw [tagRight_card]) hd' M hM hcond (by decide)
  have hs := Nat.le_sqrt.mpr hh
  dsimp [m,radonThreshold,L] at hs
  omega

end
end TopComb.DenseBipartite
