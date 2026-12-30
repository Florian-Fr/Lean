module

public import TopComb.BorelDiagonal.Periodic.Lift

/-!
# Columns of cochains and vertical descent

A column family assigns to each face `S` a cochain supported on pairs whose two faces both contain
`S`. The horizontal (Čech) differential `horiz` and the vertical coboundary commute and square to
zero (`TopComb.BorelDiagonal.horiz_horiz`, `TopComb.BorelDiagonal.horiz_vert`), and the local trace
of a column family satisfying the descent equations is the same at a face and at each facet
containing it (`TopComb.BorelDiagonal.trace_descend`). Under column exactness (`ColumnExact`:
exactness of the products of local face cochains), the descent equations can be solved one degree at
a time (`TopComb.BorelDiagonal.descent_step`, `TopComb.BorelDiagonal.descent_below`).
-/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal

variable {V : Type*} [DecidableEq V]

section Cech

variable [Fintype V]

/-- Column families: a cochain on pairs of faces for every finite set `S`. -/
abbrev Columns (V : Type*) := Finset V → Cochain V

/-- The horizontal (Čech) differential of column families. -/
def horiz (c : Columns V) : Columns V := fun S s t =>
  ∑ a ∈ univ \ S, c (insert a S) s t

/-- The vertical differential of column families: the coboundary in each column. -/
def vertical (c : Columns V) : Columns V := fun S => delta (c S)

/-- A column family whose column at `S` is supported on pairs of faces containing `S`. -/
def ColSupport (c : Columns V) : Prop := ∀ S, CommonSupport S (c S)

theorem horiz_support {c : Columns V} (h : ColSupport c) : ColSupport (horiz c) := by
  intro S s t hst
  apply sum_eq_zero
  intro a ha
  exact h _ _ _ (fun h' => hst ⟨(subset_insert a S).trans h'.1,(subset_insert a S).trans h'.2⟩)

theorem horiz_vert (c : Columns V) : horiz (vertical c)=vertical (horiz c) := by
  funext S s t
  simp only [horiz,vertical,delta,sum_add_distrib]
  rw [sum_comm (s:=univ \ S) (t:=s),sum_comm (s:=univ \ S) (t:=t)]

theorem horiz_horiz (c : Columns V) : horiz (horiz c)=0 := by
  funext S s t
  unfold horiz
  have h (a : V) : univ \ insert a S = (univ \ S).erase a := by
    ext x
    simp
  simp only [h]
  let U := univ \ S
  let P := U.sigma (fun a=>U.erase a)
  change (∑ a ∈ U, ∑ b ∈ U.erase a, c (insert b (insert a S)) s t)=0
  have hsum : (∑ a ∈ U, ∑ b ∈ U.erase a, c (insert b (insert a S)) s t) =
      ∑ p ∈ P, c (insert p.2 (insert p.1 S)) s t := by
    unfold P
    rw [Finset.sum_sigma]
  rw [hsum]
  apply Finset.sum_involution (M:=F) (ι:=Sigma fun _ : V => V) (s:=P)
    (f:=fun p => c (insert p.2 (insert p.1 S)) s t)
    (fun p _ => (⟨p.2,p.1⟩ : Sigma fun _ : V => V))
  · intro p hp
    rw [insert_comm]
    exact sum_self_zmod2 _
  · intro p hp _
    exact fun he => (mem_erase.mp (mem_sigma.mp hp).2).1 (congrArg Sigma.fst he)
  · intro p hp
    obtain ⟨hp1,hp2⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨(mem_erase.mp hp2).2,mem_erase.mpr ⟨(mem_erase.mp hp2).1.symm,hp1⟩⟩
  · intro p hp
    cases p
    rfl

theorem horiz_norm (c : Columns V) : horiz (fun S => norm (c S)) = fun S => norm (horiz c S) := by
  funext S s t
  simp [horiz,norm,sum_add_distrib]

theorem horiz_add (c w : Columns V) : horiz (c+w)=horiz c+horiz w := by
  funext S s t
  simp [horiz,sum_add_distrib]

theorem horiz_eqOnFaces {T : Set (Finset V)} {c w : Columns V}
    (h : ∀ S, EqOnFaces T (c S) (w S)) :
    ∀ S, EqOnFaces T (horiz c S) (horiz w S) := by
  intro S s hs t ht
  unfold horiz
  apply sum_congr rfl
  intro a _
  exact h _ s hs t ht

theorem horiz_eqOnFaces_next {T : Set (Finset V)} {c w : Columns V} (S : Finset V)
    (h : ∀ a ∉ S, EqOnFaces T (c (insert a S)) (w (insert a S))) :
    EqOnFaces T (horiz c S) (horiz w S) := by
  intro s hs t ht
  unfold horiz
  apply sum_congr rfl
  intro a ha
  exact h _ (mem_sdiff.mp ha).2 s hs t ht

theorem horiz_degree {T : Set (Finset V)} (c : Columns V) (S : Finset V) (q : ℕ)
    (h : ∀ a ∉ S, DegreeOn T q (c (insert a S))) :
    DegreeOn T q (horiz c S) := by
  intro s hs t ht hq
  apply sum_eq_zero
  intro a ha
  exact h a (mem_sdiff.mp ha).2 _ hs _ ht hq

omit [DecidableEq V] [Fintype V] in
theorem support_relative {S : Finset V} {c : Cochain V}
    (hS : S.Nonempty) (hc : CommonSupport S c) : Relative c := by
  intro s t hd
  apply hc
  intro h
  obtain ⟨v,hv⟩ := hS
  exact Finset.disjoint_left.mp hd (h.1 hv) (h.2 hv)

theorem horiz_trace (c : Columns V) (hc : ColSupport c) (S B : Finset V)
    (_hSB : Disjoint S B) :
    commonTrace (horiz c S) S B = 0 := by
  unfold commonTrace horiz
  apply sum_eq_zero
  intro L hL
  apply sum_eq_zero
  intro a ha
  apply hc
  intro h
  have haS := (mem_sdiff.mp ha).2
  have haL := h.1 (mem_insert_self _ _)
  have haR := h.2 (mem_insert_self _ _)
  exact (mem_sdiff.mp ((mem_union.mp haR).resolve_left haS)).2
    ((mem_union.mp haL).resolve_left haS)

theorem horiz_trace_insert (c : Columns V) (hc : ColSupport c)
    (S B : Finset V) (a : V) (haS : a ∉ S) (_haB : a ∉ B) :
    commonTrace (horiz c S) (insert a S) B=commonTrace (c (insert a S)) (insert a S) B := by
  unfold commonTrace horiz
  apply sum_congr rfl
  intro L hL
  apply sum_eq_single a
  · intro b hb hba
    apply hc
    intro h
    have hbS := (mem_sdiff.mp hb).2
    have hleft := mem_union.mp (h.1 (mem_insert_self _ _))
    have hright := mem_union.mp (h.2 (mem_insert_self _ _))
    have hba' : b ∉ insert a S := by simp [hba,hbS]
    exact (mem_sdiff.mp (hright.resolve_left hba')).2 (hleft.resolve_left hba')
  · intro h
    exact (h (mem_sdiff.mpr ⟨mem_univ _,haS⟩)).elim

/-- The local trace of a column family with the descent equations is
transported unchanged from a common face to any full containing facet. -/
theorem trace_descend (T : Set (Finset V)) (hT : ClosedFaces T)
    (c : Columns V) (hc : ColSupport c)
    (heq : ∀ S, S.Nonempty → EqOnFaces T (delta (c S)) (horiz c S))
    (S B : Finset V) (hS : S.Nonempty) (hSB : Disjoint S B) (ht : S ∪ B ∈ T) :
    commonTrace (c S) S B = c (S∪B) (S∪B) (S∪B) := by
  classical
  induction B using Finset.induction_on generalizing S with
  | empty => simp [commonTrace]
  | insert a B ha ih =>
    have hAS : a ∉ S := fun h => Finset.disjoint_left.mp hSB h (mem_insert_self _ _)
    have hSB' : Disjoint S B := hSB.mono_right (subset_insert a B)
    have hT' : insert a S ∪ B ∈ T := by
      rwa [insert_union,← union_insert]
    rw [← commonTrace_delta (c S) S B a (hc S) hSB' hAS ha]
    have h1 : commonTrace (delta (c S)) (insert a S) B =
        commonTrace (horiz c S) (insert a S) B := by
      unfold commonTrace
      apply sum_congr rfl
      intro L hL
      apply heq S hS
      · exact hT _ hT' _ (union_subset_union (by rfl) (mem_powerset.mp hL))
      · exact hT _ hT' _ (union_subset_union (by rfl) sdiff_subset)
    rw [h1,horiz_trace_insert c hc S B a hAS ha,
      ih (insert a S) (insert_nonempty _ _) (by simp [disjoint_insert_left,ha,hSB']) hT']
    rw [insert_union,← union_insert]

theorem augment_eq (c : Columns V) : horiz c ∅ = fun s t => ∑ v : V, c {v} s t := by
  funext s t
  simp [horiz]

theorem augment_relative (c : Columns V) (hc : ColSupport c) : Relative (horiz c ∅) := by
  intro s t hd
  rw [augment_eq]
  apply sum_eq_zero
  intro v _
  exact support_relative (singleton_nonempty v) (hc {v}) _ _ hd

theorem augment_trace (c : Columns V) (hc : ColSupport c) (v : V) (B : Finset V)
    (hv : v ∉ B) :
    splitEval (horiz c ∅) v B = commonTrace (c {v}) {v} B := by
  rw [← commonTrace_singleton]
  simpa using horiz_trace_insert c hc (∅ : Finset V) B v (by simp) hv

end Cech

section Descent

variable [Fintype V]

/-- The sum of the values of a cochain on all pairs of facets (faces of `T` with `d + 1` vertices).
-/
def topTrace (T : Set (Finset V)) (d : ℕ) (f : Cochain V) : F :=
  ∑ s ∈ univ.powerset.filter (fun s => s ∈ T ∧ s.card=d+1),
    ∑ t ∈ univ.powerset.filter (fun t => t ∈ T ∧ t.card=d+1), f s t

/-- Exactness for products of the two local supported face cochain
complexes. The link sphere condition will be used to prove this. -/
def ColumnExact (T : Set (Finset V)) (d : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∀ q, 0<q → q≤2*d →
    ∀ f, CommonSupport S f → DegreeOn T q f → EqOnFaces T (delta f) 0 →
    (q<2*d ∨ topTrace T d f=0) →
    ∃ g, CommonSupport S g ∧ DegreeOn T (q-1) g ∧ EqOnFaces T (delta g) f

/-- The column at a nonempty face `S` is homogeneous of degree `q + |S| - 1`. -/
def ColumnsDegree (T : Set (Finset V)) (q : ℕ) (c : Columns V) : Prop :=
  ∀ S, S.Nonempty → DegreeOn T (q+S.card-1) (c S)

/-- The descent equations hold for all columns at faces with more than `n` vertices. -/
def DescentAbove (T : Set (Finset V)) (q n : ℕ) (c e : Columns V) : Prop :=
  ColSupport c ∧ ColumnsDegree T q c ∧
  ∀ S, n<S.card → EqOnFaces T (delta (c S)) (e S + horiz c S)

/-- An inhomogeneous term for the descent equations: supported in its columns, graded, and with
vertical differential equal to its horizontal differential on `T`. -/
def Inhomogeneous (T : Set (Finset V)) (q : ℕ) (e : Columns V) : Prop :=
  ColSupport e ∧
  (∀ S, S.Nonempty → DegreeOn T (q+S.card) (e S)) ∧
  ∀ S, S.Nonempty → EqOnFaces T (delta (e S)) (horiz e S)

omit [Fintype V] in
theorem delta_add (f g : Cochain V) : delta (f+g)=delta f+delta g := by
  funext s t
  simp only [delta,Pi.add_apply,sum_add_distrib]
  abel

omit [Fintype V] [DecidableEq V] in
theorem support_add {S : Finset V} {f g : Cochain V}
    (hf : CommonSupport S f) (hg : CommonSupport S g) :
    CommonSupport S (f+g) := by
  intro s t h
  simp [hf _ _ h,hg _ _ h]

omit [Fintype V] [DecidableEq V] in
theorem degree_add {T : Set (Finset V)} {q : ℕ} {f g : Cochain V}
    (hf : DegreeOn T q f) (hg : DegreeOn T q g) : DegreeOn T q (f+g) := by
  intro s hs t ht hq
  simp [hf _ hs _ ht hq,hg _ hs _ ht hq]

theorem descent_rhs_closed (T : Set (Finset V)) (q n : ℕ) (c e : Columns V)
    (hc : DescentAbove T q n c e) (he : Inhomogeneous T q e)
    (S : Finset V) (hS : S.Nonempty) (hcard : S.card=n) :
    EqOnFaces T (delta (e S+horiz c S)) 0 := by
  have h1 : EqOnFaces T (horiz (vertical c) S) (horiz (e+horiz c) S) := by
    apply horiz_eqOnFaces_next
    intro a ha
    exact hc.2.2 _ (by rw [card_insert_of_notMem ha,hcard]; omega)
  rw [horiz_vert] at h1
  change EqOnFaces T (delta (horiz c S)) _ at h1
  rw [horiz_add,horiz_horiz,add_zero] at h1
  intro s hs t ht
  rw [delta_add,Pi.add_apply,Pi.add_apply,he.2.2 S hS s hs t ht,h1 s hs t ht]
  simp [sum_self_zmod2]

theorem descent_rhs_degree (T : Set (Finset V)) (q n : ℕ) (c e : Columns V)
    (hc : DescentAbove T q n c e) (he : Inhomogeneous T q e)
    (S : Finset V) (hS : S.Nonempty) (hcard : S.card=n) :
    DegreeOn T (q+n) (e S+horiz c S) := by
  apply degree_add
  · simpa [hcard] using he.2.1 S hS
  · apply horiz_degree
    intro a ha
    have h := hc.2.1 (insert a S) (insert_nonempty _ _)
    simpa [card_insert_of_notMem ha,hcard] using h

/-- One vertical descent step, maintaining all equations already solved
in columns of larger common support. -/
theorem descent_step (T : Set (Finset V)) (d q n : ℕ) (c e : Columns V)
    (hex : ColumnExact T d) (hc : DescentAbove T q n c e)
    (he : Inhomogeneous T q e) (hn : 0<n) (hqn : q+n≤2*d)
    (htrace : ∀ S, S.card=n → q+n<2*d ∨ topTrace T d (e S+horiz c S)=0) :
    ∃ c', DescentAbove T q (n-1) c' e ∧ ∀ S, S.card≠n → c' S=c S := by
  classical
  have hf : ∀ S : Finset V, S.card=n →
      ∃ g, CommonSupport S g ∧ DegreeOn T (q+S.card-1) g ∧
        EqOnFaces T (delta g) (e S+horiz c S) := by
    intro S hS
    have hS' : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨g,hg,hgD,hge⟩ := hex S hS' (q+n) (by omega) hqn _
      (support_add (he.1 S) (horiz_support hc.1 S))
      (descent_rhs_degree T q n c e hc he S hS' hS)
      (descent_rhs_closed T q n c e hc he S hS' hS) (htrace S hS)
    exact ⟨g,hg,by simpa [hS] using hgD,hge⟩
  let c' : Columns V := fun S=> if h : S.card=n then Classical.choose (hf S h) else c S
  have hsame : ∀ S, S.card≠n → c' S=c S := by
    intro S h
    simp [c',h]
  have hpick : ∀ S, S.card=n → CommonSupport S (c' S) ∧
      DegreeOn T (q+S.card-1) (c' S) ∧ EqOnFaces T (delta (c' S)) (e S+horiz c S) := by
    intro S hS
    simpa [c',hS] using Classical.choose_spec (hf S hS)
  refine ⟨c',⟨?_,?_,?_⟩,hsame⟩
  · intro S
    by_cases h : S.card=n
    · exact (hpick S h).1
    · rw [hsame S h]
      exact hc.1 S
  · intro S hS
    by_cases h : S.card=n
    · exact (hpick S h).2.1
    · rw [hsame S h]
      exact hc.2.1 S hS
  · intro S hS
    have hs : n≤S.card := by omega
    have hhor : EqOnFaces T (horiz c S) (horiz c' S) := by
      apply horiz_eqOnFaces_next
      intro a ha
      have hneq : (insert a S).card≠n := by rw [card_insert_of_notMem ha]; omega
      rw [hsame _ hneq]
      intro s hs t ht
      rfl
    by_cases h : S.card=n
    · intro s hs t ht
      rw [(hpick S h).2.2 s hs t ht,Pi.add_apply,Pi.add_apply,hhor s hs t ht]
      rfl
    · have hs' : n<S.card := by omega
      rw [hsame S h]
      intro s hs t ht
      rw [hc.2.2 S hs' s hs t ht,Pi.add_apply,Pi.add_apply,hhor s hs t ht]
      rfl

/-- Successively fill all lower common-support columns without changing
any of the already chosen larger columns. -/
theorem descent_below (T : Set (Finset V)) (d q n : ℕ) (c e : Columns V)
    (hex : ColumnExact T d) (hc : DescentAbove T q n c e)
    (he : Inhomogeneous T q e) (hqn : q+n<2*d) :
    ∃ w, DescentAbove T q 0 w e ∧ ∀ S, n<S.card → w S=c S := by
  induction n generalizing c with
  | zero => exact ⟨c,hc,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨c',hc',hsame⟩ := descent_step T d q (n+1) c e hex hc he (by omega)
      (by omega) (fun _ _ => Or.inl hqn)
    have hc'' : DescentAbove T q n c' e := by simpa using hc'
    obtain ⟨w,hw,hwSame⟩ := ih c' hc'' (by omega)
    refine ⟨w,hw,?_⟩
    intro S hS
    rw [hwSame S (by omega),hsame S (by omega)]

theorem zero_inhomogeneous (T : Set (Finset V)) (q : ℕ) :
    Inhomogeneous T q (0 : Columns V) := by
  refine ⟨?_,?_,?_⟩
  · intro S s t h
    rfl
  · intro S hS s hs t ht hq
    rfl
  · intro S hS s hs t ht
    simp [horiz,delta]

/-- The norm of a solved homogeneous descent is valid inhomogeneous
data for the primitive descent one degree lower. -/
theorem norm_inhomogeneous (T : Set (Finset V)) (q : ℕ) (c : Columns V)
    (hc : DescentAbove T (q+1) 0 c 0) :
    Inhomogeneous T q (fun S=>norm (c S)) := by
  refine ⟨?_,?_,?_⟩
  · intro S s t h
    simp [norm,hc.1 S _ _ h,hc.1 S t s (fun h' => h ⟨h'.2,h'.1⟩)]
  · intro S hS s hs t ht hq
    have h := hc.2.1 S hS
    have he : q+1+S.card-1=q+S.card := by omega
    rw [he] at h
    simp [norm,h _ hs _ ht hq,h _ ht _ hs (by omega)]
  · intro S hS
    rw [delta_norm,congrFun (horiz_norm c) S]
    have h := hc.2.2 S (card_pos.mpr hS)
    simp only [Pi.zero_apply,zero_add] at h
    exact norm_eqOnFaces h

end Descent

end TopComb.BorelDiagonal
