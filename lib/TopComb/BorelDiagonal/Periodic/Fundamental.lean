module

public import TopComb.BorelDiagonal.Periodic.Descent

/-!
# The fundamental column family

Let `T` be a family of faces of dimension at most `d` in which every set of `d` vertices spans a
face together with an even number of further vertices (a mod-two fundamental cycle). The facets of
`T` define a column family. Under column exactness it descends to a solution of the descent
equations and to a symmetric one (`TopComb.BorelDiagonal.fundamental_descent`,
`TopComb.BorelDiagonal.fundamental_symmetric_descent`), and its augmentation is an ordinary diagonal
cocycle together with a symmetric primitive, with local trace `1` at every vertex of every facet
(`TopComb.BorelDiagonal.ordinary_diagonal`).
-/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal

variable {V : Type*} [DecidableEq V]

section Fundamental

variable [Fintype V]

/-- Every face of `T` has at most `d + 1` vertices. -/
def FaceBound (T : Set (Finset V)) (d : ℕ) : Prop :=
  ∀ s ∈ T, s.card≤d+1

/-- Every vertex of `T` lies in a facet with `d + 1` vertices. -/
def PureVertices (T : Set (Finset V)) (d : ℕ) : Prop :=
  ∀ v : V, {v} ∈ T → ∃ τ ∈ T, v ∈ τ ∧ τ.card=d+1

/-- The mod-two top fundamental cycle condition, expressed at each
codimension-one face. It includes all components. -/
def EvenRidges (T : Set (Finset V)) (d : ℕ) : Prop :=
  ∀ S : Finset V, S.card=d →
    (∑ a ∈ univ \ S, if insert a S ∈ T then (1 : F) else 0)=0

/-- The fundamental column family: `1` at the pair `(S, S)` in the column of every facet `S`. -/
def fundamentalCols (T : Set (Finset V)) (d : ℕ) : Columns V :=
  fun S s t => if S ∈ T ∧ S.card=d+1 ∧ s=S ∧ t=S then 1 else 0

omit [Fintype V] in
theorem fundamental_support (T : Set (Finset V)) (d : ℕ) :
    ColSupport (fundamentalCols T d) := by
  intro S s t h
  unfold fundamentalCols
  split
  · rename_i he
    exact (h (by rw [he.2.2.1,he.2.2.2]; exact ⟨by rfl,by rfl⟩)).elim
  · rfl

omit [Fintype V] in
theorem fundamental_degree (T : Set (Finset V)) (d : ℕ) :
    ColumnsDegree T d (fundamentalCols T d) := by
  intro S hS s hs t ht hq
  unfold fundamentalCols
  split
  · rename_i he
    exfalso
    apply hq
    rw [he.2.2.1,he.2.2.2,he.2.1]
    omega
  · rfl

theorem fundamental_seed (T : Set (Finset V)) (d : ℕ) (hb : FaceBound T d) :
    DescentAbove T d d (fundamentalCols T d) 0 := by
  refine ⟨fundamental_support T d,fundamental_degree T d,?_⟩
  intro S hS s hs t ht
  have hδ : delta (fundamentalCols T d S) s t=0 := by
    unfold delta
    rw [sum_eq_zero,sum_eq_zero,add_zero]
    · intro b hb'
      unfold fundamentalCols
      split
      · rename_i h
        have hc := card_erase_of_mem hb'
        have ht' := hb t ht
        rw [h.2.2.2,h.2.1] at hc
        omega
      · rfl
    · intro a ha
      unfold fundamentalCols
      split
      · rename_i h
        have hc := card_erase_of_mem ha
        have hs' := hb s hs
        rw [h.2.2.1,h.2.1] at hc
        omega
      · rfl
  rw [hδ]
  simp only [Pi.zero_apply,zero_add]
  change 0=horiz (fundamentalCols T d) S s t
  symm
  apply sum_eq_zero
  intro a ha
  unfold fundamentalCols
  split
  · rename_i h
    rw [card_insert_of_notMem (mem_sdiff.mp ha).2] at h
    omega
  · rfl

theorem topTrace_fundamental (T : Set (Finset V)) (d : ℕ) (S : Finset V)
    (hS : S.card=d+1) :
    topTrace T d (fundamentalCols T d S) = if S ∈ T then 1 else 0 := by
  classical
  unfold topTrace
  by_cases hs : S ∈ T
  · have hmem : S ∈ univ.powerset.filter (fun s => s ∈ T ∧ s.card = d+1) := by
      simp [hs,hS]
    rw [ite_eq_left hs]
    rw [sum_eq_single S]
    · rw [sum_eq_single S]
      · simp [fundamentalCols,hs,hS]
      · intro t ht hne
        simp [fundamentalCols,hne]
      · intro h; exact (h hmem).elim
    · intro s hs' hne
      apply sum_eq_zero
      intro t ht
      simp [fundamentalCols,hne]
    · intro h; exact (h hmem).elim
  · rw [ite_eq_right (by exact hs)]
    apply sum_eq_zero
    intro s hs'
    apply sum_eq_zero
    intro t ht
    simp [fundamentalCols,hs]

theorem topTrace_horiz_fundamental (T : Set (Finset V)) (d : ℕ)
    (hEven : EvenRidges T d) (S : Finset V) (hS : S.card=d) :
    topTrace T d (horiz (fundamentalCols T d) S)=0 := by
  unfold topTrace horiz
  -- interchange the two face sums and the finite extension sum
  have h1 : (∑ x ∈ univ.powerset.filter (fun s => s ∈ T ∧ s.card=d+1),
      ∑ y ∈ univ.powerset.filter (fun s => s ∈ T ∧ s.card=d+1),
      ∑ a ∈ univ \ S, fundamentalCols T d (insert a S) x y) =
      ∑ a ∈ univ \ S, topTrace T d (fundamentalCols T d (insert a S)) := by
    unfold topTrace
    calc
      _ = ∑ x ∈ univ.powerset.filter (fun s => s ∈ T ∧ s.card=d+1),
          ∑ a ∈ univ \ S,
          ∑ y ∈ univ.powerset.filter (fun s => s ∈ T ∧ s.card=d+1),
            fundamentalCols T d (insert a S) x y := by
        apply sum_congr rfl
        intro x hx
        rw [sum_comm]
      _ = _ := by rw [sum_comm]
  rw [h1]
  rw [← hEven S hS]
  apply sum_congr rfl
  intro a ha
  exact topTrace_fundamental T d _ (by rw [card_insert_of_notMem (mem_sdiff.mp ha).2,hS])

theorem fundamental_descent (T : Set (Finset V)) (d : ℕ) (hd : 0<d)
    (hb : FaceBound T d) (hEven : EvenRidges T d) (hex : ColumnExact T d) :
    ∃ c, DescentAbove T d 0 c 0 ∧ ∀ S, d<S.card → c S=fundamentalCols T d S := by
  obtain ⟨c,hc,hs⟩ := descent_step T d d d (fundamentalCols T d) 0 hex
    (fundamental_seed T d hb) (zero_inhomogeneous T d) hd (by omega) (by
      intro S hS
      right
      simp only [Pi.zero_apply,zero_add]
      exact topTrace_horiz_fundamental T d hEven S hS)
  obtain ⟨w,hw,hsame⟩ := descent_below T d d (d-1) c 0 hex hc
    (zero_inhomogeneous T d) (by omega)
  refine ⟨w,hw,?_⟩
  intro S hS
  rw [hsame S (by omega),hs S (by omega)]

omit [Fintype V] in
theorem fundamental_norm_zero (T : Set (Finset V)) (d : ℕ) (S : Finset V) :
    norm (fundamentalCols T d S)=0 := by
  funext s t
  have he : fundamentalCols T d S t s=fundamentalCols T d S s t := by
    unfold fundamentalCols
    congr 1
    apply propext
    tauto
  simp [norm,he,sum_self_zmod2]

theorem fundamental_symmetric_descent (T : Set (Finset V)) (d : ℕ) (hd : 0<d)
    (hex : ColumnExact T d) (c : Columns V) (hc : DescentAbove T d 0 c 0)
    (hfund : ∀ S, d<S.card → c S=fundamentalCols T d S) :
    ∃ w, DescentAbove T (d-1) 0 w (fun S=>norm (c S)) := by
  have he : Inhomogeneous T (d-1) (fun S=>norm (c S)) := by
    apply norm_inhomogeneous
    rwa [show d-1+1=d by omega]
  have hzero : DescentAbove T (d-1) d 0 (fun S=>norm (c S)) := by
    refine ⟨?_,?_,?_⟩
    · intro S s t h
      rfl
    · intro S hS s hs t ht hq
      rfl
    · intro S hS s hs t ht
      change delta (0 : Cochain V) s t =
        (norm (c S)+horiz 0 S) s t
      rw [hfund S hS,fundamental_norm_zero]
      simp [horiz,delta]
  obtain ⟨w,hw,_⟩ := descent_below T d (d-1) d 0 (fun S=>norm (c S)) hex hzero he (by omega)
  exact ⟨w,hw⟩

theorem augment_degree (T : Set (Finset V)) (q : ℕ) (c : Columns V)
    (hc : ColumnsDegree T q c) : DegreeOn T q (horiz c ∅) := by
  rw [augment_eq]
  intro s hs t ht hq
  apply sum_eq_zero
  intro v _
  have h := hc {v} (singleton_nonempty v)
  simp only [card_singleton,Nat.add_sub_cancel] at h
  exact h s hs t ht hq

omit [Fintype V] in
theorem augment_good (T : Set (Finset V)) (q : ℕ) [Fintype V] (c : Columns V)
    (hc : ColSupport c) (hd : ColumnsDegree T q c) : Good T q (horiz c ∅) :=
  ⟨fun s _ t _ h => augment_relative c hc s t h,augment_degree T q c hd⟩

theorem augment_descent (T : Set (Finset V)) (q : ℕ) (c e : Columns V)
    (hc : DescentAbove T q 0 c e) :
    EqOnFaces T (delta (horiz c ∅)) (horiz e ∅) := by
  have h : EqOnFaces T (horiz (vertical c) ∅) (horiz (e+horiz c) ∅) := by
    apply horiz_eqOnFaces_next
    intro a ha
    exact hc.2.2 _ (by simp)
  rw [horiz_vert,horiz_add,horiz_horiz,add_zero] at h
  exact h

/-- The ordinary diagonal cocycle and its symmetric primitive, with trace
one on each facet, constructed by actual finite Čech descent. -/
theorem ordinary_diagonal (T : Set (Finset V)) (d : ℕ) (hd : 0<d)
    (hT : ClosedFaces T) (hb : FaceBound T d) (hEven : EvenRidges T d)
    (hex : ColumnExact T d) :
    ∃ u0 u1 : Cochain V, Good T d u0 ∧ EqOnFaces T (delta u0) 0 ∧
      Good T (d-1) u1 ∧ EqOnFaces T (delta u1) (norm u0) ∧
      ∀ τ ∈ T, τ.card=d+1 → ∀ v ∈ τ, splitEval u0 v (τ.erase v)=1 := by
  obtain ⟨c,hc,hfund⟩ := fundamental_descent T d hd hb hEven hex
  obtain ⟨w,hw⟩ := fundamental_symmetric_descent T d hd hex c hc hfund
  refine ⟨horiz c ∅,horiz w ∅,augment_good T d c hc.1 hc.2.1,?_,
    augment_good T (d-1) w hw.1 hw.2.1,?_,?_⟩
  · have h := augment_descent T d c 0 hc
    intro s hs t ht
    simpa [horiz] using h s hs t ht
  · have h := augment_descent T (d-1) w (fun S=>norm (c S)) hw
    rwa [congrFun (horiz_norm c) ∅] at h
  · intro τ hτ hτcard v hv
    rw [augment_trace c hc.1 v _ (notMem_erase _ _)]
    have hU : ({v} : Finset V) ∪ τ.erase v = τ := by
      simpa using insert_erase hv
    have h := trace_descend T hT c hc.1 (fun S hS => by
      have h := hc.2.2 S (card_pos.mpr hS)
      simpa using h) {v} (τ.erase v) (singleton_nonempty v)
      (by simp) (by rwa [hU])
    rw [hU,hfund τ (by omega)] at h
    rw [h]
    simp [fundamentalCols,hτ,hτcard]

end Fundamental

end TopComb.BorelDiagonal
