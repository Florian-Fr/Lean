module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Dependent random choice

A counting version of dependent random choice for bipartite graphs: every dense bipartite graph
contains a large subgraph in which every set of twelve columns has at least twelve common
neighbours, with natural-number bounds and no probability space.

* `choose_drc_tuple`, `prune_bad_sets`: choice of a row tuple by averaging, and removal of the bad
  twelve-sets.
* `drc_extract`: the extraction with an explicit threshold.
* `dense_bipartite_extract`: if a bipartite graph with at most `m ≥ drcThreshold L` vertices in
  each part has at least `m² / L` edges, it contains a subgraph in which every row has twelve
  neighbours, every set of at most twelve columns has twelve common neighbours, and
  `m² ≤ drcEdgeConstant L · (e' + 12 m)` for its number `e'` of edges.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace TopComb.DenseBipartite
noncomputable section
open Finset
open scoped BigOperators Classical
variable {α : Type*} [Fintype α]

/-- The rows adjacent to every column of `U`. -/
def commonRows (A : Finset α) (edge : α→α→Prop) (U : Finset α) : Finset α :=
  A.filter (fun a => ∀ b∈U, edge a b)

/-- The columns adjacent to all rows of the tuple `x`. -/
def chosenCols (A B : Finset α) (edge : α→α→Prop) (x : Fin 12 → ↥A) : Finset α :=
  B.filter (fun b => ∀ i, edge (x i).val b)

/-- The twelve-sets of columns in `B₀` with fewer than twelve common neighbours. -/
def badSets (A B₀ : Finset α) (edge : α→α→Prop) : Finset (Finset α) :=
  (B₀.powersetCard 12).filter (fun U => (commonRows A edge U).card<12)

lemma mem_commonRows (A : Finset α) (edge : α→α→Prop) (U : Finset α) (a : α) :
    a∈commonRows A edge U ↔ a∈A ∧ ∀ b∈U, edge a b := by
  simp [commonRows]

omit [Fintype α] in
lemma mem_chosenCols (A B : Finset α) (edge : α→α→Prop) (x : Fin 12→↥A) (b : α) :
    b∈chosenCols A B edge x ↔ b∈B ∧ ∀ i, edge (x i).val b := by
  simp [chosenCols]

lemma commonRows_subset (A : Finset α) (edge : α→α→Prop) (U : Finset α) :
    commonRows A edge U⊆A := Finset.filter_subset _ _

omit [Fintype α] in
lemma chosenCols_subset (A B : Finset α) (edge : α→α→Prop) (x : Fin 12→↥A) :
    chosenCols A B edge x⊆B := Finset.filter_subset _ _

/-- Exact number of ordered choices of twelve rows whose common neighbourhood
contains a prescribed set of columns. -/
lemma tuple_count (A B : Finset α) (edge : α→α→Prop) (U : Finset α) (hU : U⊆B) :
    ((Finset.univ : Finset (Fin 12→↥A)).filter (fun x => U⊆chosenCols A B edge x)).card
      = (commonRows A edge U).card^12 := by
  let equiv : {x : Fin 12→↥A // U⊆chosenCols A B edge x} ≃
      (Fin 12→↥(commonRows A edge U)) :=
    { toFun := fun x i => ⟨(x.val i).val,(mem_commonRows _ _ _ _).mpr
        ⟨(x.val i).property,fun b hb => ((mem_chosenCols _ _ _ _ _).mp (x.property hb)).2 i⟩⟩
      invFun := fun y => ⟨fun i => ⟨(y i).val,commonRows_subset _ _ _ (y i).property⟩,
        fun b hb => (mem_chosenCols _ _ _ _ _).mpr ⟨hU hb,fun i =>
          ((mem_commonRows _ _ _ _).mp (y i).property).2 b hb⟩⟩
      left_inv := by intro x; apply Subtype.ext; funext i; rfl
      right_inv := by intro y; funext i; rfl }
  have h := Fintype.card_congr equiv
  rw [Fintype.card_subtype,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at h
  exact h

lemma commonCols_sum_lower (A B : Finset α) (edge : α→α→Prop) (r : ℕ)
    (h : ∀ b∈B,r≤(commonRows A edge {b}).card) :
    B.card*r^12≤ ∑ x : Fin 12→↥A, (chosenCols A B edge x).card := by
  have he : ∑ x : Fin 12→↥A, (chosenCols A B edge x).card =
      ∑ b∈B, (commonRows A edge {b}).card^12 := by
    simp only [chosenCols,Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.sum_boole]
    simpa [chosenCols,hb,Finset.singleton_subset_iff] using
      tuple_count A B edge {b} (Finset.singleton_subset_iff.mpr hb)
  rw [he,← Finset.sum_const_nat (fun _ _=>rfl : ∀ b∈B, r^12=r^12)]
  exact Finset.sum_le_sum fun b hb => Nat.pow_le_pow_left (h b hb) 12

lemma badSets_as_filter (A B : Finset α) (edge : α→α→Prop) (x : Fin 12→↥A) :
    badSets A (chosenCols A B edge x) edge =
      (B.powersetCard 12).filter
        (fun U => U⊆chosenCols A B edge x ∧ (commonRows A edge U).card<12) := by
  ext U
  simp only [badSets,Finset.mem_filter,Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hU,hcard⟩,hbad⟩
    exact ⟨⟨hU.trans (chosenCols_subset _ _ _ _),hcard⟩,hU,hbad⟩
  · rintro ⟨⟨_,hcard⟩,hU,hbad⟩
    exact ⟨⟨hU,hcard⟩,hbad⟩

lemma badSets_sum_upper (A B : Finset α) (edge : α→α→Prop) :
    ∑ x : Fin 12→↥A, (badSets A (chosenCols A B edge x) edge).card
      ≤ B.card^12 * 12^12 := by
  simp only [badSets_as_filter,Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ U ∈ B.powersetCard 12, 12^12 := by
      apply Finset.sum_le_sum
      intro U hU
      by_cases hb : (commonRows A edge U).card<12
      · simp only [hb,and_true]
        rw [Finset.sum_boole,tuple_count A B edge U (Finset.mem_powersetCard.mp hU).1]
        exact Nat.pow_le_pow_left (by omega) _
      · simp [hb]
    _ = (B.card.choose 12)*12^12 := by simp [Finset.card_powersetCard]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

/-- Pick one ordered row tuple whose good column count minus bad twelve-sets
is at least the average, expressed without division or truncated subtraction. -/
theorem choose_drc_tuple (A B : Finset α) (edge : α→α→Prop) (r : ℕ)
    (hA : A.Nonempty) (h : ∀ b∈B,r≤(commonRows A edge {b}).card) :
    ∃ x : Fin 12→↥A,
       B.card*r^12+A.card^12*(badSets A (chosenCols A B edge x) edge).card
         ≤ A.card^12*(chosenCols A B edge x).card+B.card^12*12^12 := by
  have : Nonempty ↥A := hA.coe_sort
  let k := A.card^12
  let u := B.card*r^12
  let v := B.card^12*12^12
  have h1 : u ≤ ∑ x : Fin 12→↥A, (chosenCols A B edge x).card := commonCols_sum_lower A B edge r h
  have h2 : ∑ x : Fin 12→↥A, (badSets A (chosenCols A B edge x) edge).card ≤ v :=
    badSets_sum_upper A B edge
  have hs : (∑ x : Fin 12→↥A, (u+k*(badSets A (chosenCols A B edge x) edge).card)) ≤
      ∑ x : Fin 12→↥A, (k*(chosenCols A B edge x).card+v) := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,nsmul_eq_mul]
    change k*u+k*(∑ x : Fin 12→↥A, (badSets A (chosenCols A B edge x) edge).card)
      ≤ k*(∑ x : Fin 12→↥A, (chosenCols A B edge x).card)+k*v
    exact Nat.add_le_add (Nat.mul_le_mul_left k h1) (Nat.mul_le_mul_left k h2)
  obtain ⟨x,_,hx⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty :
    (Finset.univ : Finset (Fin 12→↥A)).Nonempty) hs
  exact ⟨x,hx⟩

/-- Remove one vertex from each bad twelve-set. The remaining columns have the
desired common-row property for all twelve-subsets. -/
theorem prune_bad_sets (A B₀ : Finset α) (edge : α→α→Prop) :
    ∃ B'⊆B₀, B₀.card≤B'.card+(badSets A B₀ edge).card ∧
      ∀ U⊆B', U.card=12 → 12≤(commonRows A edge U).card := by
  have ne (U : Finset α) (hU : U∈badSets A B₀ edge) : U.Nonempty := by
    have hcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).2
    exact Finset.card_pos.mp (by omega)
  let bad := badSets A B₀ edge
  let pick : ↥bad → α := fun U => Classical.choose (ne U.val U.property)
  let removed := bad.attach.image pick
  have hrem : removed⊆B₀ := by
    intro v hv
    obtain ⟨U,_,he⟩ := Finset.mem_image.mp hv
    rw [← he]
    have hU : U.val⊆B₀ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp U.property).1).1
    exact hU (Classical.choose_spec (ne U.val U.property))
  have hc : removed.card≤bad.card := by
    have h := Finset.card_image_le (s:=bad.attach) (f:=pick)
    simpa only [Finset.card_attach] using h
  refine ⟨B₀\removed,Finset.sdiff_subset,?_,?_⟩
  · have h := Finset.card_sdiff_add_card_eq_card hrem
    change B₀.card≤(B₀\removed).card+bad.card
    omega
  · intro U hU hcard
    by_contra! hbad
    have hU₀ : U⊆B₀ := hU.trans Finset.sdiff_subset
    have hUb : U∈bad := Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hU₀,hcard⟩,hbad⟩
    let V : ↥bad := ⟨U,hUb⟩
    have hp : pick V∈U := Classical.choose_spec (ne U hUb)
    have hr : pick V∈removed := Finset.mem_image.mpr ⟨V,Finset.mem_attach _ _,rfl⟩
    exact (Finset.mem_sdiff.mp (hU hp)).2 hr
end
end TopComb.DenseBipartite


namespace TopComb.DenseBipartite
noncomputable section
open Finset
open scoped BigOperators Classical
variable {α : Type*} [Fintype α]

/-- The columns adjacent to the row `a`. -/
def rowNeighbors (B : Finset α) (edge : α→α→Prop) (a : α) : Finset α :=
  B.filter (edge a)

/-- The rows with at least twelve neighbours. -/
def retainRows (A B : Finset α) (edge : α→α→Prop) : Finset α :=
  A.filter (fun a => 12≤(rowNeighbors B edge a).card)

/-- The number of edges between `A` and `B`. -/
def edgeCount (A B : Finset α) (edge : α→α→Prop) : ℕ :=
  ∑ a∈A, (rowNeighbors B edge a).card

lemma edgeCount_columns (A B : Finset α) (edge : α→α→Prop) :
    edgeCount A B edge = ∑ b∈B, (commonRows A edge {b}).card := by
  simp only [edgeCount,rowNeighbors,commonRows,Finset.card_filter,Finset.mem_singleton,
    forall_eq]
  rw [Finset.sum_comm]

omit [Fintype α] in
/-- Removing rows of degree smaller than twelve costs at most twelve times the
original row count. -/
lemma retainRows_edgeLoss (A B : Finset α) (edge : α→α→Prop) :
    edgeCount A B edge ≤ edgeCount (retainRows A B edge) B edge+12*A.card := by
  have hs := Finset.sum_filter_add_sum_filter_not A
    (fun a => 12≤(rowNeighbors B edge a).card) (fun a => (rowNeighbors B edge a).card)
  unfold edgeCount retainRows
  rw [← hs]
  have hle : (∑ a∈A.filter (fun a => ¬12≤(rowNeighbors B edge a).card),
      (rowNeighbors B edge a).card) ≤ 12*A.card := by
    calc
      _ ≤ ∑ _a∈A.filter (fun a => ¬12≤(rowNeighbors B edge a).card),12 :=
        Finset.sum_le_sum fun a ha => by
          have hn := (Finset.mem_filter.mp ha).2
          omega
      _ = (A.filter (fun a => ¬12≤(rowNeighbors B edge a).card)).card*12 := by simp
      _ ≤ 12*A.card := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left 12 (Finset.card_le_card (Finset.filter_subset (fun a
            => ¬12≤(rowNeighbors B edge a).card) A))
  exact Nat.add_le_add_left hle _

omit [Fintype α] in
lemma retained_row_degree (A B : Finset α) (edge : α→α→Prop) (a : α)
    (ha : a∈retainRows A B edge) :
    ∃ W⊆B,12≤W.card ∧ ∀ b∈W,edge a b := by
  exact ⟨rowNeighbors B edge a,Finset.filter_subset _ _,(Finset.mem_filter.mp ha).2,
    fun b hb => (Finset.mem_filter.mp hb).2⟩

lemma retained_common_rows (A B : Finset α) (edge : α→α→Prop)
    (hB : 12≤B.card) (hrob : ∀ T⊆B,T.card=12→12≤(commonRows A edge T).card)
    (U : Finset α) (hU : U⊆B) (hu : U.card≤12) :
    ∃ W⊆retainRows A B edge,12≤W.card ∧ ∀ a∈W,∀ b∈U,edge a b := by
  obtain ⟨T,hUT,hTB,hT⟩ := Finset.exists_subsuperset_card_eq hU hu hB
  refine ⟨commonRows A edge T,?_,hrob T hTB hT,?_⟩
  · intro a ha
    obtain ⟨haA,haE⟩ := (mem_commonRows _ _ _ _).mp ha
    apply Finset.mem_filter.mpr
    refine ⟨haA,?_⟩
    rw [← hT]
    exact Finset.card_le_card (fun b hb => Finset.mem_filter.mpr ⟨hTB hb,haE b hb⟩)
  · intro a ha b hb
    exact ((mem_commonRows _ _ _ _).mp ha).2 b (hUT hb)

/-- Exact DRC extraction with all quantities natural and no probabilistic
existence premise. The threshold ensures enough remaining columns to extend
each small column set to a twelve-set. -/
theorem drc_extract (A B : Finset α) (edge : α→α→Prop) (r : ℕ)
    (hA : A.Nonempty)
    (hmin : ∀ b∈B,r≤(commonRows A edge {b}).card)
    (hsize : A.card^12*11+B.card^12*12^12 < B.card*r^12) :
    ∃ A'⊆A, ∃ B'⊆B,
      12≤B'.card ∧
      (∀ a∈A',∃ W⊆B',12≤W.card ∧ ∀ b∈W,edge a b) ∧
      (∀ U⊆B',U.card≤12→∃ W⊆A',12≤W.card ∧ ∀ a∈W,∀ b∈U,edge a b) ∧
      B.card*r^12≤A.card^12*B'.card+B.card^12*12^12 ∧
      B'.card*r≤edgeCount A' B' edge+12*A.card := by
  obtain ⟨x,hx⟩ := choose_drc_tuple A B edge r hA hmin
  let B₀ := chosenCols A B edge x
  obtain ⟨B',hB',hc,hT⟩ := prune_bad_sets A B₀ edge
  have hB'B : B'⊆B := hB'.trans (chosenCols_subset _ _ _ _)
  have hm : A.card^12*B₀.card ≤ A.card^12*(B'.card+(badSets A B₀ edge).card) :=
    Nat.mul_le_mul_left _ hc
  have hlarge : B.card*r^12≤A.card^12*B'.card+B.card^12*12^12 := by
    change B.card*r^12+A.card^12*(badSets A B₀ edge).card≤
      A.card^12*B₀.card+B.card^12*12^12 at hx
    rw [Nat.mul_add] at hm
    omega
  have h12 : 12≤B'.card := by
    by_contra! hh
    have hm' : A.card^12*B'.card≤A.card^12*11 := Nat.mul_le_mul_left _ (by omega)
    omega
  let A' := retainRows A B' edge
  refine ⟨A',Finset.filter_subset _ _,B',hB'B,h12,?_,?_,hlarge,?_⟩
  · exact retained_row_degree A B' edge
  · exact retained_common_rows A B' edge h12 hT
  · have hcount : B'.card*r≤edgeCount A B' edge := by
      rw [edgeCount_columns,←Finset.sum_const_nat (fun _ _=>rfl : ∀ b∈B',r=r)]
      exact Finset.sum_le_sum fun b hb => hmin b (hB'B hb)
    exact hcount.trans (retainRows_edgeLoss A B' edge)

end
end TopComb.DenseBipartite


namespace TopComb.DenseBipartite
noncomputable section
open Finset
open scoped BigOperators Classical
variable {α : Type*} [Fintype α]
/-- The columns with at least `r` neighbours in `A`. -/
def highColumns (A B : Finset α) (edge : α→α→Prop) (r : ℕ) : Finset α :=
  B.filter (fun b => r≤(commonRows A edge {b}).card)

lemma highColumns_edgeLoss (A B : Finset α) (edge : α→α→Prop) (r : ℕ) :
    edgeCount A B edge≤edgeCount A (highColumns A B edge r) edge+B.card*r := by
  rw [edgeCount_columns,edgeCount_columns]
  unfold highColumns
  have hs := Finset.sum_filter_add_sum_filter_not B
    (fun b => r≤(commonRows A edge {b}).card) (fun b => (commonRows A edge {b}).card)
  rw [←hs]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _b∈B.filter (fun b => ¬r≤(commonRows A edge {b}).card),r :=
      Finset.sum_le_sum fun b hb => Nat.le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hb).2)
    _ = (B.filter (fun b => ¬r≤(commonRows A edge {b}).card)).card*r := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))

omit [Fintype α] in
lemma edgeCount_le_product (A B : Finset α) (edge : α→α→Prop) :
    edgeCount A B edge≤A.card*B.card := by
  unfold edgeCount
  calc
    _ ≤ ∑ _a∈A,B.card := Finset.sum_le_sum fun a _ => Finset.card_le_card (Finset.filter_subset
        (edge a) B)
    _ = _ := by simp

/-- The constant `(4L)^13` of dependent random choice. -/
def drcConstant (L : ℕ) := (4*L)^13
/-- The edge constant `8L (4L)^13` of dependent random choice. -/
def drcEdgeConstant (L : ℕ) := 8*L*drcConstant L
/-- The size threshold of dependent random choice. -/
def drcThreshold (L : ℕ) := 4*L + 2*drcConstant L*(12^12+12)

/-- An integer threshold version of dense bipartite DRC. If the graph has at
most m vertices in each part and m²/L edges, it contains an actual
row-robust subgraph with m² ≤ C(L)(edges+12m), C(L)=8L(4L)^13. -/
theorem dense_bipartite_extract (A B : Finset α) (edge : α→α→Prop)
    (m L : ℕ) (hL : 1≤L) (hm : drcThreshold L≤m)
    (hA : A.card≤m) (hB : B.card≤m) (hdense : m*m≤L*edgeCount A B edge) :
    ∃ A'⊆A, ∃ B'⊆B,
      12≤B'.card ∧
      (∀ a∈A',∃ W⊆B',12≤W.card ∧ ∀ b∈W,edge a b) ∧
      (∀ U⊆B',U.card≤12→∃ W⊆A',12≤W.card ∧ ∀ a∈W,∀ b∈U,edge a b) ∧
      m*m≤drcEdgeConstant L*(edgeCount A' B' edge+12*m) := by
  let C := drcConstant L
  let r := m/(2*L)
  let D := highColumns A B edge r
  have hC : 0<C := Nat.pow_pos (by omega)
  have hm4 : 4*L≤m := by
    dsimp [drcThreshold] at hm
    omega
  have hmp : 0<m := by omega
  have hmt : 2*C*(12^12+12)≤m := by
    dsimp [drcThreshold] at hm
    dsimp [C]
    omega
  have hrpos : 0<r := Nat.div_pos (by omega) (by omega)
  have hr1 : 2*L*r≤m := Nat.mul_div_le m (2*L)
  have hr2 : m≤4*L*r := by
    have hmod := Nat.div_add_mod m (2*L)
    have hmod' := Nat.mod_lt m (show 0<2*L by omega)
    change 2*L*r + m%(2*L)=m at hmod
    have hrl : 2*L≤2*L*r := by
      simpa using Nat.mul_le_mul_left (2*L) (show 1≤r by omega)
    have he : 4*L*r=2*(2*L*r) := by ring
    omega
  have hDsub : D⊆B := Finset.filter_subset _ _
  have hDsize : D.card≤m := (Finset.card_le_card hDsub).trans hB
  have hDmin : ∀ b∈D,r≤(commonRows A edge {b}).card :=
    fun b hb => (Finset.mem_filter.mp hb).2
  have hde : edgeCount A B edge≤edgeCount A D edge+m*r :=
    (highColumns_edgeLoss A B edge r).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right r hB) _)
  have hmul : L*edgeCount A B edge≤ L*edgeCount A D edge+L*m*r := by
    have h := Nat.mul_le_mul_left L hde
    calc
      _ ≤ L*(edgeCount A D edge+m*r) := h
      _ = _ := by ring
  have hmr : (2*L*r)*m≤m*m := Nat.mul_le_mul_right m hr1
  have hDedge : m*m≤2*L*edgeCount A D edge := by
    have he₁ : (2*L*r)*m=2*(L*m*r) := by ring
    have he₂ : 2*L*edgeCount A D edge=2*(L*edgeCount A D edge) := by ring
    omega
  have hDprod : edgeCount A D edge≤m*D.card :=
    (edgeCount_le_product A D edge).trans (Nat.mul_le_mul_right D.card hA)
  have hDlarge : m≤2*L*D.card := by
    apply Nat.le_of_mul_le_mul_left (c:=m) _ hmp
    calc
      m*m ≤ 2*L*edgeCount A D edge := hDedge
      _ ≤ 2*L*(m*D.card) := Nat.mul_le_mul_left _ hDprod
      _ = _ := by ring
  have hDlarge' : m≤4*L*D.card := by
    have h : 2*L*D.card≤4*L*D.card :=
      Nat.mul_le_mul_right _ (by omega)
    exact hDlarge.trans h
  have hpow : m^13 ≤ C*(D.card*r^12) := by
    calc
      m^13 = m*m^12 := by ring
      _ ≤ (4*L*D.card)*(4*L*r)^12 :=
        Nat.mul_le_mul hDlarge' (Nat.pow_le_pow_left hr2 12)
      _ = C*(D.card*r^12) := by simp [C,drcConstant,mul_pow]; ring
  have hm12 : 0<m^12 := Nat.pow_pos hmp
  have hthr : C*(11+12^12)<m := by
    have hCpos : 0<C := hC
    nlinarith [hmt]
  have hsize : A.card^12*11+D.card^12*12^12 < D.card*r^12 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=C)
    calc
      _ ≤ C*(m^12*11 + m^12*12^12) := by
        apply Nat.mul_le_mul_left
        exact Nat.add_le_add
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hA 12))
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hDsize 12))
      _ = (C*(11+12^12))*m^12 := by ring
      _ < m*m^12 := Nat.mul_lt_mul_of_pos_right hthr hm12
      _ = m^13 := by ring
      _ ≤ _ := hpow
  have hAne : A.Nonempty := by
    by_contra hn
    have he : A=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he,edgeCount] at hdense
    omega
  obtain ⟨A',hA',B',hB',h12,hrow,hcommon,hcount,hecount⟩ :=
    drc_extract A D edge r hAne hDmin hsize
  have hB'B := hB'.trans hDsub
  have hcolcount : m≤C*(B'.card+12^12) := by
    apply Nat.le_of_mul_le_mul_left (c:=m^12) _ hm12
    calc
      m^12*m = m^13 := by ring
      _ ≤ C*(D.card*r^12) := hpow
      _ ≤ C*(A.card^12*B'.card+D.card^12*12^12) := Nat.mul_le_mul_left _ hcount
      _ ≤ C*(m^12*B'.card+m^12*12^12) := by
        apply Nat.mul_le_mul_left
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hA 12))
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hDsize 12))
      _ = m^12*(C*(B'.card+12^12)) := by ring
  have hcolcount' : m≤2*C*B'.card := by
    have hc1 : C*(B'.card+12^12)=C*B'.card+C*12^12 := by ring
    have hc2 : 2*C*(12^12+12)=2*(C*12^12)+24*C := by ring
    have hc3 : 2*C*B'.card=2*(C*B'.card) := by ring
    omega
  have hprod : m*m≤drcEdgeConstant L*(B'.card*r) := by
    calc
      _ ≤ (2*C*B'.card)*(4*L*r) := Nat.mul_le_mul hcolcount' hr2
      _ = _ := by simp [drcEdgeConstant,C]; ring
  refine ⟨A',hA',B',hB'B,h12,hrow,hcommon,hprod.trans ?_⟩
  apply Nat.mul_le_mul_left
  exact hecount.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 12 hA) _)
end
end TopComb.DenseBipartite
