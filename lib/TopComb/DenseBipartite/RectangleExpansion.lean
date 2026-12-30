module

public import TopComb.DenseBipartite.ConeExactness

@[expose] public section

/-!
# Expansion of closed chains on disjoint rectangles

For a bipartite graph with parts `A`, `B` and an edge relation, a row-robust neighbourhood
condition (`RowRobust`: every small set of columns has many common neighbours) makes the
chains on pairs of disjoint rectangles exact.

* `rectangle_raw_exact`: exactness of the boundary in each rectangle coordinate.
* `disjoint_rectangle_four_boundary`: exactness for pairs of disjoint rectangles under the
  one-sided neighbourhood condition.
* `disjoint_rectangle_expansion`: every chain on disjoint edge pairs that is closed in all four
  coordinates is a sum of products of rectangle boundaries with coefficients on disjoint
  rectangle pairs.
-/

noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical

namespace TopComb.DenseBipartite
noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
variable {F α : Type*} [Field F] [Fintype α] [LinearOrder α]

/-- Four subsets describing two vertex-disjoint bicliques in a bipartite graph. -/
def rectangleGood (A B : Finset α) (edge : α → α → Prop) (t : FaceTuple α) : Prop :=
  t 0 ⊆ A ∧ t 1 ⊆ B ∧ t 2 ⊆ A ∧ t 3 ⊆ B ∧
  Disjoint (t 0) (t 2) ∧ Disjoint (t 1) (t 3) ∧
  (∀ a∈t 0, ∀ b∈t 1, edge a b) ∧ (∀ a∈t 2, ∀ b∈t 3, edge a b)

omit [Fintype α] [LinearOrder α] in
lemma rectangleGood_down (A B : Finset α) (edge : α→α→Prop)
    (s t : FaceTuple α) (h : ∀ i, s i⊆t i) (ht : rectangleGood A B edge t) :
    rectangleGood A B edge s := by
  rcases ht with ⟨h0,h1,h2,h3,hd0,hd1,he0,he2⟩
  exact ⟨(h 0).trans h0,(h 1).trans h1,(h 2).trans h2,(h 3).trans h3,
    Finset.disjoint_of_subset_left (h 0) (Finset.disjoint_of_subset_right (h 2) hd0),
    Finset.disjoint_of_subset_left (h 1) (Finset.disjoint_of_subset_right (h 3) hd1),
    fun a ha b hb => he0 a (h 0 ha) b (h 1 hb),
    fun a ha b hb => he2 a (h 2 ha) b (h 3 hb)⟩

/-- The asymmetric common-neighbour condition obtained by dependent random choice.
The column cardinality follows from the row-degree condition and the empty-set
common-neighbour condition, and is retained as a convenient explicit field. -/
structure RowRobust (A B : Finset α) (edge : α→α→Prop) : Prop where
  colCard : 12 ≤ B.card
  rowDegree : ∀ a∈A, ∃ W⊆B, 12≤W.card ∧ ∀ b∈W, edge a b
  commonRows : ∀ U⊆B, U.card≤12 → ∃ W⊆A, 12≤W.card ∧ ∀ a∈W, ∀ b∈U, edge a b

omit [Fintype α] [LinearOrder α] in
lemma available_row {A B : Finset α} {edge : α→α→Prop}
    (h : RowRobust A B edge) (U V : Finset α) (hU : U⊆B) (hu : U.card≤5)
    (hv : V.card≤5) : ∃ a∈A, a∉V ∧ ∀ b∈U, edge a b := by
  obtain ⟨W,hW,hcard,he⟩ := h.commonRows U hU (by omega)
  obtain ⟨a,ha,han⟩ := Finset.exists_mem_notMem_of_card_lt_card (s:=V) (t:=W) (by omega)
  exact ⟨a,hW ha,han,he a ha⟩

omit [Fintype α] [LinearOrder α] in
lemma available_col {A B : Finset α} {edge : α→α→Prop}
    (h : RowRobust A B edge) (U V : Finset α) (hU : U⊆A) (hu : U.card≤1)
    (hv : V.card≤5) : ∃ b∈B, b∉V ∧ ∀ a∈U, edge a b := by
  by_cases hne : U.Nonempty
  · obtain ⟨a,ha⟩ := hne
    obtain ⟨W,hW,hcard,he⟩ := h.rowDegree a (hU ha)
    obtain ⟨b,hb,hbn⟩ := Finset.exists_mem_notMem_of_card_lt_card (s:=V) (t:=W) (by omega)
    refine ⟨b,hW hb,hbn,?_⟩
    intro a' ha'
    simpa only [Finset.card_le_one.mp hu a' ha' a ha] using he b hb
  · have hcard := h.colCard
    obtain ⟨b,hb,hbn⟩ := Finset.exists_mem_notMem_of_card_lt_card (s:=V) (t:=B) (by omega)
    exact ⟨b,hb,hbn,fun a ha => False.elim (hne ⟨a,ha⟩)⟩

/-- The degree bounds in the coordinates other than `i` under which the raw boundary in
coordinate `i` is shown to be exact. -/
def rawBounds (i : Fin 4) (n : Grading) : Prop :=
  if i=0 then n 1≤5 ∧ n 2≤5
  else if i=1 then n 0≤1 ∧ n 3≤5
  else if i=2 then n 3≤5 ∧ n 0≤5
  else n 2≤1 ∧ n 1≤5

/-- The raw boundary in each rectangle coordinate is actually exact under the
one-sided common-neighbour hypothesis, at the degrees required by the chase. -/
theorem rectangle_raw_exact {A B : Finset α} {edge : α→α→Prop}
    (h : RowRobust A B edge) (n : Grading) (i : Fin 4) (hn : rawBounds i n)
    (z : QuadChains F α) (hz : z∈quadDegree (rectangleGood A B edge) n)
    (hb : quadBoundary i z=0) :
    ∃ a∈quadDegree (rectangleGood A B edge) (raise n i), quadBoundary i a=z := by
  apply quad_exact _ n i _ z hz hb
  intro t ht hgood
  obtain ⟨s₀,hs₀⟩ := hgood
  fin_cases i
  · have h1 := ht 1 (by decide)
    have h2 := ht 2 (by decide)
    have hn' : n 1≤5 ∧ n 2≤5 := by simpa [rawBounds] using hn
    have hs₀' : t 1⊆B := by
      simpa [Function.update_of_ne (show (1:Fin 4)≠0 by decide)] using hs₀.2.1
    obtain ⟨v,hv,hvn,he⟩ := available_row h (t 1) (t 2) hs₀' (by omega) (by omega)
    refine ⟨v,?_⟩
    intro s hs
    simp [rectangleGood,Function.update] at hs ⊢
    rcases hs with ⟨ha,hb,hc,hd,hda,hdb,he1,he2⟩
    refine ⟨Finset.insert_subset hv ha,hb,hc,hd,?_,hdb,?_,he2⟩
    · exact ⟨hvn,hda⟩
    · exact ⟨he,he1⟩
  · have h0 := ht 0 (by decide)
    have h3 := ht 3 (by decide)
    have hn' : n 0≤1 ∧ n 3≤5 := by simpa [rawBounds] using hn
    have hs₀' : t 0⊆A := by
      simpa [Function.update_of_ne (show (0:Fin 4)≠1 by decide)] using hs₀.1
    obtain ⟨v,hv,hvn,he⟩ := available_col h (t 0) (t 3) hs₀' (by omega) (by omega)
    refine ⟨v,?_⟩
    intro s hs
    simp [rectangleGood,Function.update] at hs ⊢
    rcases hs with ⟨ha,hb,hc,hd,hda,hdb,he1,he2⟩
    refine ⟨ha,Finset.insert_subset hv hb,hc,hd,hda,?_,?_,he2⟩
    · exact ⟨hvn,hdb⟩
    · intro a ha'
      exact ⟨he a ha',he1 a ha'⟩
  · have h3 := ht 3 (by decide)
    have h0 := ht 0 (by decide)
    have hn' : n 3≤5 ∧ n 0≤5 := by simpa [rawBounds] using hn
    have hs₀' : t 3⊆B := by
      simpa [Function.update_of_ne (show (3:Fin 4)≠2 by decide)] using hs₀.2.2.2.1
    obtain ⟨v,hv,hvn,he⟩ := available_row h (t 3) (t 0) hs₀' (by omega) (by omega)
    refine ⟨v,?_⟩
    intro s hs
    simp [rectangleGood,Function.update] at hs ⊢
    rcases hs with ⟨ha,hb,hc,hd,hda,hdb,he1,he2⟩
    refine ⟨ha,hb,Finset.insert_subset hv hc,hd,?_,hdb,he1,?_⟩
    · exact ⟨hvn,hda⟩
    · exact ⟨he,he2⟩
  · have h2 := ht 2 (by decide)
    have h1 := ht 1 (by decide)
    have hn' : n 2≤1 ∧ n 1≤5 := by simpa [rawBounds] using hn
    have hs₀' : t 2⊆A := by
      simpa [Function.update_of_ne (show (2:Fin 4)≠3 by decide)] using hs₀.2.2.1
    obtain ⟨v,hv,hvn,he⟩ := available_col h (t 2) (t 1) hs₀' (by omega) (by omega)
    refine ⟨v,?_⟩
    intro s hs
    simp [rectangleGood,Function.update] at hs ⊢
    rcases hs with ⟨ha,hb,hc,hd,hda,hdb,he1,he2⟩
    refine ⟨ha,hb,hc,Finset.insert_subset hv hd,hda,?_,he1,?_⟩
    · exact ⟨hvn,hdb⟩
    · intro a ha'
      exact ⟨he a ha',he2 a ha'⟩
end
end TopComb.DenseBipartite


namespace TopComb.DenseBipartite
noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
variable {F α : Type*} [Field F] [Fintype α] [LinearOrder α]

/-- A homogeneous subgroup with simultaneous kernel conditions. -/
def closedDegree (good : FaceTuple α → Prop) (J : Finset (Fin 4)) (n : Grading) :
    AddSubgroup (QuadChains F α) where
  carrier := {z | z∈quadDegree good n ∧ ∀ j∈J, quadBoundary j z=0}
  zero_mem' := ⟨(quadDegree good n).zero_mem,by simp⟩
  add_mem' := by
    rintro z w ⟨hz,hz'⟩ ⟨hw,hw'⟩
    exact ⟨(quadDegree good n).add_mem hz hw,fun j hj => by rw [map_add,hz' j hj,hw' j hj,add_zero]⟩
  neg_mem' := by
    rintro z ⟨hz,hz'⟩
    exact ⟨(quadDegree good n).neg_mem hz,fun j hj => by rw [map_neg,hz' j hj,neg_zero]⟩

lemma mem_closedDegree (good : FaceTuple α → Prop) (J : Finset (Fin 4)) (n : Grading)
    (z : QuadChains F α) : z∈closedDegree good J n ↔
      z∈quadDegree good n ∧ ∀ j∈J, quadBoundary j z=0 := Iff.rfl

lemma closedBoundary_mem (good : FaceTuple α → Prop)
    (down : ∀ s t : FaceTuple α, (∀ j,s j⊆t j) → good t→good s)
    (J : Finset (Fin 4)) (n : Grading) (i : Fin 4) (z : QuadChains F α)
    (hz : z∈closedDegree good J (raise n i)) :
    quadBoundary i z∈closedDegree good J n := by
  refine ⟨quadBoundary_mem good down n i z hz.1,?_⟩
  intro j hj
  by_cases he : j=i
  · subst j; exact quadBoundary_squared i z
  · rw [quadBoundary_commute j i he z,hz.2 j hj,map_zero]

/-- Exactness of `quadBoundary i` on the chains of degree `n` that are closed in the coordinates
of `J`. -/
def ClosedExact (good : FaceTuple α → Prop) (J : Finset (Fin 4))
    (n : Grading) (i : Fin 4) : Prop :=
  ∀ z∈closedDegree (F:=F) good J n, quadBoundary i z=0 →
    ∃ a∈closedDegree good J (raise n i), quadBoundary i a=z

/-- The grading `n` with the degrees in the coordinates `i` and `j` replaced by `p` and `q`. -/
def pairGrade (n : Grading) (i j : Fin 4) (p q : ℕ) : Grading :=
  fun k => if k=i then p else if k=j then q else n k

lemma pairGrade_self (n : Grading) (i j : Fin 4) :
    pairGrade n i j (n i) (n j)=n := by
  funext k
  unfold pairGrade
  split_ifs with h1 h2
  · rw [h1]
  · rw [h2]
  · rfl

lemma pairGrade_raise_left (n : Grading) (i j : Fin 4) (p q : ℕ) :
    raise (pairGrade n i j p q) i=pairGrade n i j (p+1) q := by
  funext k
  by_cases hk : k=i
  · subst k; simp [raise,pairGrade]
  · simp [raise,pairGrade,hk]

lemma pairGrade_raise_right (n : Grading) (i j : Fin 4) (hij : i≠j) (p q : ℕ) :
    raise (pairGrade n i j p q) j=pairGrade n i j p (q+1) := by
  funext k
  by_cases hk : k=j
  · subst k; simp [raise,pairGrade,hij.symm]
  · simp [raise,pairGrade,hk]

/-- The two-boundary chase works also in intersections of other kernels. -/
lemma joint_closed_fill (good : FaceTuple α → Prop)
    (down : ∀ s t : FaceTuple α, (∀ k,s k⊆t k) → good t→good s)
    (J : Finset (Fin 4)) (n : Grading) (i j : Fin 4) (hij : i≠j)
    (N Q : ℕ) (hpq : n i+n j≤N) (hq : n j≤Q)
    (hi : ∀ p q, p+q≤N → q≤Q → ClosedExact (F:=F) good J (pairGrade n i j p q) i)
    (hj : ∀ p q, p+q≤N+1 → q≤Q → ClosedExact (F:=F) good J (pairGrade n i j p q) j)
    (z : QuadChains F α) (hz : z∈closedDegree good J n)
    (hzi : quadBoundary i z=0) (hzj : quadBoundary j z=0) :
    ∃ b∈closedDegree good J (pairGrade n i j (n i+1) (n j+1)),
      quadBoundary i (quadBoundary j b)=z := by
  let V := fun p q => closedDegree (F:=F) good J (pairGrade n i j p q)
  have hzi' : z∈V (n i) (n j) := by simpa only [V,pairGrade_self] using hz
  refine ExteriorRank.staircase_joint_fill V (quadBoundary i) (quadBoundary j)
    (quadBoundary_squared i) (quadBoundary_squared j) (quadBoundary_commute i j hij)
    ?_ ?_ ?_ N Q ?_ ?_ (n j) (n i) hpq hq z hzi' hzi hzj
  · intro p q a ha
    apply closedBoundary_mem good down J (pairGrade n i j p q) i a
    simpa only [pairGrade_raise_left] using ha
  · intro p q a ha
    apply closedBoundary_mem good down J (pairGrade n i j p q) j a
    simpa only [pairGrade_raise_right _ _ _ hij] using ha
  · intro p a ha
    apply quadBoundary_zero good (pairGrade n i j p 0) j (by simp [pairGrade,hij.symm]) a
    exact ha.1
  · intro p q hp hq' a ha hh
    obtain ⟨w,hw,he⟩ := hi p q hp hq' a ha hh
    exact ⟨w,by simpa only [pairGrade_raise_left] using hw,he⟩
  · intro p q hp hq' a ha hh
    obtain ⟨w,hw,he⟩ := hj p q hp hq' a ha hh
    exact ⟨w,by simpa only [pairGrade_raise_right _ _ _ hij] using hw,he⟩

/-- Lift exactness to the intersection with one additional kernel. -/
lemma closed_exact_insert (good : FaceTuple α → Prop)
    (down : ∀ s t : FaceTuple α, (∀ k,s k⊆t k) → good t→good s)
    (J : Finset (Fin 4)) (n : Grading) (i j : Fin 4) (hij : i≠j)
    (N Q : ℕ) (hpq : n i+n j≤N) (hq : n j≤Q)
    (hi : ∀ p q, p+q≤N → q≤Q → ClosedExact (F:=F) good J (pairGrade n i j p q) i)
    (hj : ∀ p q, p+q≤N+1 → q≤Q → ClosedExact (F:=F) good J (pairGrade n i j p q) j) :
    ClosedExact (F:=F) good (insert j J) n i := by
  intro z hz hzi
  have hbase : z∈closedDegree good J n :=
    ⟨hz.1, fun k hk => hz.2 k (Finset.mem_insert_of_mem hk)⟩
  have hzj : quadBoundary j z=0 := hz.2 j (Finset.mem_insert_self _ _)
  obtain ⟨b,hb,he⟩ := joint_closed_fill good down J n i j hij N Q hpq hq hi hj z hbase hzi hzj
  have hr : raise n i=pairGrade n i j (n i+1) (n j) := by
    rw [← pairGrade_raise_left n i j (n i) (n j),pairGrade_self]
  have hbr : b∈closedDegree good J (raise (raise n i) j) := by
    rw [hr,pairGrade_raise_right _ _ _ hij]
    exact hb
  have ha := closedBoundary_mem good down J (raise n i) j b hbr
  refine ⟨quadBoundary j b,⟨ha.1,?_⟩,he⟩
  intro k hk
  rcases Finset.mem_insert.mp hk with hEq|hmem
  · subst k; exact quadBoundary_squared j b
  · exact ha.2 k hmem

lemma rectangle_raw_closedExact {A B : Finset α} {edge : α→α→Prop}
    (h : RowRobust A B edge) (n : Grading) (i : Fin 4) (hn : rawBounds i n) :
    ClosedExact (F:=F) (rectangleGood A B edge) ∅ n i := by
  intro z hz hdz
  obtain ⟨a,ha,he⟩ := rectangle_raw_exact h n i hn z hz.1 hdz
  exact ⟨a,⟨ha,by simp⟩,he⟩
end
end TopComb.DenseBipartite


namespace TopComb.DenseBipartite
noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
variable {F α : Type*} [Field F] [Fintype α] [LinearOrder α]

lemma row_zero_exact_in_row_two {A B : Finset α} {edge : α→α→Prop}
    (h : RowRobust A B edge) (n : Grading) (h0 : n 0≤1) (h2 : n 2≤1)
    (h1 : n 1≤5) (h3 : n 3≤5) :
    ClosedExact (F:=F) (rectangleGood A B edge) {2} n 0 := by
  apply closed_exact_insert _ (rectangleGood_down A B edge) ∅ n 0 2 (by decide)
    (n 0+n 2) (n 2) (by omega) (by omega)
  · intro p q hp hq
    apply rectangle_raw_closedExact h
    simp [rawBounds,pairGrade]
    omega
  · intro p q hp hq
    apply rectangle_raw_closedExact h
    simp [rawBounds,pairGrade]
    omega

lemma column_exact_in_row_two {A B : Finset α} {edge : α→α→Prop}
    (h : RowRobust A B edge) (n : Grading) (i : Fin 4) (hi : i=1 ∨ i=3)
    (h0 : n 0≤1) (h2 : n 2≤1) (h1 : n 1≤3) (h3 : n 3≤3) :
    ClosedExact (F:=F) (rectangleGood A B edge) {2} n i := by
  rcases hi with rfl|rfl
  · apply closed_exact_insert _ (rectangleGood_down A B edge) ∅ n 1 2 (by decide)
      (n 1+n 2) (n 2) (by omega) (by omega)
    · intro p q hp hq
      apply rectangle_raw_closedExact h
      simp [rawBounds,pairGrade]
      omega
    · intro p q hp hq
      apply rectangle_raw_closedExact h
      simp [rawBounds,pairGrade]
      omega
  · apply closed_exact_insert _ (rectangleGood_down A B edge) ∅ n 3 2 (by decide)
      (n 3+n 2) (n 2) (by omega) (by omega)
    · intro p q hp hq
      apply rectangle_raw_closedExact h
      simp [rawBounds,pairGrade]
      omega
    · intro p q hp hq
      apply rectangle_raw_closedExact h
      simp [rawBounds,pairGrade]
      omega

lemma column_exact_in_both_rows {A B : Finset α} {edge : α→α→Prop}
    (h : RowRobust A B edge) (n : Grading) (i : Fin 4) (hi : i=1 ∨ i=3)
    (h0 : n 0≤1) (h2 : n 2≤1) (h1 : n 1≤3) (h3 : n 3≤3) (hcol : n i≤2) :
    ClosedExact (F:=F) (rectangleGood A B edge) {0,2} n i := by
  rcases hi with rfl|rfl
  · apply closed_exact_insert _ (rectangleGood_down A B edge) {2} n 1 0 (by decide)
      (n 1+n 0) (n 0) (by omega) (by omega)
    · intro p q hp hq
      apply column_exact_in_row_two h _ 1 (Or.inl rfl)
      all_goals (simp [pairGrade]; omega)
    · intro p q hp hq
      apply row_zero_exact_in_row_two h
      all_goals (simp [pairGrade]; omega)
  · apply closed_exact_insert _ (rectangleGood_down A B edge) {2} n 3 0 (by decide)
      (n 3+n 0) (n 0) (by omega) (by omega)
    · intro p q hp hq
      apply column_exact_in_row_two h _ 3 (Or.inr rfl)
      all_goals (simp [pairGrade]; omega)
    · intro p q hp hq
      apply row_zero_exact_in_row_two h
      all_goals (simp [pairGrade]; omega)

/-- Actual disjoint rectangle-pair exactness under the asymmetric bipartite
neighbourhood assumptions. No separate chain-exactness premise is used. -/
theorem disjoint_rectangle_four_boundary
    {A B : Finset α} {edge : α→α→Prop} (h : RowRobust A B edge)
    (z : QuadChains F α) (hz : z∈quadDegree (rectangleGood A B edge) (fun _ => 1))
    (hcycle : ∀ i, quadBoundary i z=0) :
    ∃ u∈quadDegree (rectangleGood A B edge) (fun _=>2),
      quadBoundary 0 (quadBoundary 1 (quadBoundary 2 (quadBoundary 3 u)))=z := by
  let good := rectangleGood A B edge
  let n : Grading := fun _ => 1
  have hz' : z∈closedDegree good {0,2} n := ⟨hz,fun i _=>hcycle i⟩
  obtain ⟨w,hw,he⟩ := joint_closed_fill good (rectangleGood_down A B edge) {0,2}
    n 1 3 (by decide) 2 1 (by decide) (by decide)
    (by
      intro p q hp hq
      apply column_exact_in_both_rows h _ 1 (Or.inl rfl)
      all_goals simp [pairGrade,n]
      all_goals omega)
    (by
      intro p q hp hq
      apply column_exact_in_both_rows h _ 3 (Or.inr rfl)
      all_goals simp [pairGrade,n]
      all_goals omega)
    z hz' (hcycle 1) (hcycle 3)
  let n' := pairGrade n 1 3 2 2
  have hw' : w∈closedDegree good ∅ n' := ⟨hw.1,by simp⟩
  obtain ⟨u,hu,hu'⟩ := joint_closed_fill good (rectangleGood_down A B edge) ∅
    n' 0 2 (by decide) 2 1 (by decide) (by decide)
    (by
      intro p q hp hq
      apply rectangle_raw_closedExact h
      simp [rawBounds,pairGrade,n',n]
      omega)
    (by
      intro p q hp hq
      apply rectangle_raw_closedExact h
      simp [rawBounds,pairGrade,n',n]
      omega)
    w hw' (hw.2 0 (by simp)) (hw.2 2 (by simp))
  have hgrade : pairGrade n' 0 2 (n' 0+1) (n' 2+1)=(fun _=>2) := by
    funext i
    fin_cases i <;> decide
  refine ⟨u,by simpa only [hgrade] using hu.1,?_⟩
  rw [← he,← hu',quadBoundary_commute 3 0 (by decide),
    quadBoundary_commute 3 2 (by decide),quadBoundary_commute 1 0 (by decide)]
end
end TopComb.DenseBipartite


namespace TopComb.DenseBipartite
noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
variable {F α : Type*} [Field F] [Fintype α] [LinearOrder α]

omit [Fintype α] [LinearOrder α] in
lemma update_all_four (t : FaceTuple α) (a b c d : Finset α) :
    Function.update (Function.update (Function.update (Function.update t 0 a) 1 b) 2 c) 3 d
      = ![a,b,c,d] := by
  funext i
  fin_cases i <;> simp [Function.update]

lemma four_boundary_apply (u : QuadChains F α) (t : FaceTuple α) :
    quadBoundary 0 (quadBoundary 1 (quadBoundary 2 (quadBoundary 3 u))) t =
    ∑ a : Finset α, ∑ b : Finset α, ∑ c : Finset α, ∑ d : Finset α,
      u ![a,b,c,d]*bdFace F a (t 0)*bdFace F b (t 1)*bdFace F c (t 2)*bdFace F d (t 3) := by
  simp only [quadBoundary_apply,Finset.sum_mul,update_all_four]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  simp [Function.update]
  ring

/-- Explicit rectangular product expansion of every fourfold-closed disjoint
edge-pair chain, with coefficients supported on actual disjoint bicliques. -/
theorem disjoint_rectangle_expansion
    {A B : Finset α} {edge : α→α→Prop} (h : RowRobust A B edge)
    (z : QuadChains F α) (hz : z∈quadDegree (rectangleGood A B edge) (fun _=>1))
    (hcycle : ∀ i, quadBoundary i z=0) :
    ∃ u∈quadDegree (rectangleGood A B edge) (fun _=>2), ∀ t : FaceTuple α,
      z t = ∑ a : Finset α, ∑ b : Finset α, ∑ c : Finset α, ∑ d : Finset α,
        u ![a,b,c,d]*bdFace F a (t 0)*bdFace F b (t 1)*bdFace F c (t 2)*bdFace F d (t 3) := by
  obtain ⟨u,hu,he⟩ := disjoint_rectangle_four_boundary h z hz hcycle
  exact ⟨u,hu,fun t => by rw [← he,four_boundary_apply]⟩
end
end TopComb.DenseBipartite
