import HananiTutteGenusThree.LowerTarget
import HananiTutteGenusThree.GridSpanningRestriction
import HananiTutteGenusThree.GridConnected

/-!
# Deleting everything outside the comb subdivision

Let `T` be the vertex set of the comb subdivision. Every vertex of K outside `T` chooses a
neighbour strictly closer to `T`; these parent edges form a forest. We first delete, in one
symbolic step, every edge that is neither a subdivision edge nor a parent edge, and then trim
the forest, removing the vertices in order of decreasing distance to `T`. Each removal deletes a
pendant edge. The result is the rotation restricted to the subdivision darts, obtained by a
certified rotation-minor sequence.
-/

namespace HananiTutteGenusThree.Grid

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open HananiTutteGenusThree.RotationMinor
open HananiTutteGenusThree.Ribbon

set_option linter.unusedSectionVars false

/-! ### Generic list lemmas -/

namespace Lower

variable {D : Type} [Fintype D] [DecidableEq D]

theorem protected_append (L M : List (D × D)) (x : D) :
    Protected (L ++ M) x ↔ Protected L x ∧ Protected M x := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he),
      fun e he => h e (List.mem_append_right _ he)⟩
  · rintro ⟨h1, h2⟩ e he
    rcases List.mem_append.1 he with he | he
    · exact h1 e he
    · exact h2 e he

/-- A trimming plan can be certified at each position of the list separately. -/
theorem trimPlan_map {α : Type} (P : RotationState D) (f : α → D × D) :
    ∀ (vs : List α) (L : List (D × D)),
      (∀ pre v post, vs = pre ++ v :: post → LeafStepWitness P (L ++ pre.map f) (f v)) →
      TrimPlan P L (vs.map f) := by
  intro vs
  induction vs with
  | nil => intro L _; trivial
  | cons v vs ih =>
    intro L h
    refine ⟨?_, ?_⟩
    · have := h [] v vs rfl
      simpa using this
    · apply ih
      intro pre w post hpre
      have := h (v :: pre) w post (by rw [hpre]; rfl)
      simpa [List.map_cons, List.append_assoc] using this

end Lower

/-- Two darts of the same edge are equal or reversed. -/
theorem dart_eq_or_rev {d d' : Dart} (h : d.1 = d'.1) : d' = d ∨ d' = rev d := by
  rcases d with ⟨e, s⟩
  rcases d' with ⟨e', s'⟩
  change e = e' at h
  subst h
  cases s <;> cases s' <;> simp [rev]

theorem rev_ne_self (d : Dart) : rev d ≠ d := by
  intro h
  have := congrArg Prod.snd h
  cases d with
  | mk e s => cases s <;> simp [rev] at this

/-- Pairs of reversed darts with pairwise distinct edges are pairwise disjoint. -/
theorem pairwise_disjoint_of_edges (ds : List Dart) (h : (ds.map Prod.fst).Nodup) :
    (ds.map fun d => (d, rev d)).Pairwise DisjointPairs := by
  rw [List.Nodup, List.pairwise_map] at h
  rw [List.pairwise_map]
  refine h.imp ?_
  intro d d' hne
  have h1 : d' ≠ d := fun e => hne (by rw [e])
  have h2 : d' ≠ rev d := fun e => hne (by rw [e]; rfl)
  have h3 : rev d' ≠ d := fun e => hne (by rw [← e]; rfl)
  have h4 : rev d' ≠ rev d := fun e => hne (by
    have := congrArg rev e
    simp only [rev_rev] at this
    rw [this])
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

section Forest

variable (b : Block)

/-- Reaching the subdivision in exactly `n` steps. -/
inductive ReachIn (T : Set KVertex) : ℕ → KVertex → Prop
  | zero {v : KVertex} : v ∈ T → ReachIn T 0 v
  | succ {n : ℕ} {u v : KVertex} : Adj u v → ReachIn T n v → ReachIn T (n + 1) u

theorem targetVertices_nonempty : ∃ t, t ∈ targetVertices b :=
  ⟨_, 0, 0, Nat.zero_le _, rfl⟩

theorem exists_reach (v : KVertex) : ∃ n, ReachIn (targetVertices b) n v := by
  obtain ⟨t, ht⟩ := targetVertices_nonempty b
  have hr : Relation.ReflTransGen Adj v t := by
    have := KGraph_connected.preconnected v t
    rw [SimpleGraph.reachable_iff_reflTransGen] at this
    exact this
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .zero ht⟩
  | head hvu _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .succ hvu hn⟩

/-- The distance of a vertex to the subdivision. -/
noncomputable def dist (v : KVertex) : ℕ := by
  classical
  exact Nat.find (exists_reach b v)

theorem dist_spec (v : KVertex) : ReachIn (targetVertices b) (dist b v) v := by
  classical
  unfold dist
  exact Nat.find_spec (exists_reach b v)

theorem dist_le {v : KVertex} {n : ℕ} (h : ReachIn (targetVertices b) n v) : dist b v ≤ n := by
  classical
  unfold dist
  exact Nat.find_min' (exists_reach b v) h

theorem dist_eq_zero_iff (v : KVertex) : dist b v = 0 ↔ v ∈ targetVertices b := by
  constructor
  · intro h
    have := dist_spec b v
    rw [h] at this
    cases this with
    | zero hv => exact hv
  · intro h
    have := dist_le b (ReachIn.zero h)
    omega

theorem dist_adj {u v : KVertex} (h : Adj v u) : dist b v ≤ dist b u + 1 :=
  dist_le b (.succ h (dist_spec b u))

theorem dist_parent_exists {v : KVertex} (h : 0 < dist b v) :
    ∃ u, Adj v u ∧ dist b u + 1 = dist b v := by
  have hs := dist_spec b v
  obtain ⟨n, hn⟩ : ∃ n, dist b v = n + 1 := ⟨dist b v - 1, by omega⟩
  rw [hn] at hs
  cases hs with
  | succ hvu hr =>
    rename_i u
    refine ⟨u, hvu, ?_⟩
    have h1 := dist_le b hr
    have h2 := dist_adj b hvu
    omega

/-- The chosen neighbour closer to the subdivision. -/
noncomputable def parent (v : KVertex) : KVertex := by
  classical
  exact if h : 0 < dist b v then (dist_parent_exists b h).choose else v

theorem parent_spec {v : KVertex} (hv : v ∉ targetVertices b) :
    Adj v (parent b v) ∧ dist b (parent b v) + 1 = dist b v := by
  classical
  have h : 0 < dist b v := by
    by_contra h0
    exact hv ((dist_eq_zero_iff b v).1 (by omega))
  unfold parent
  rw [dite_eq_left h]
  exact (dist_parent_exists b h).choose_spec

/-- The dart from a vertex to its parent. -/
noncomputable def pdart (v : KVertex) : Dart := dartOf v (parent b v)

theorem pdart_ends {v : KVertex} (hv : v ∉ targetVertices b) :
    tail (pdart b v) = v ∧ head (pdart b v) = parent b v :=
  dartOf_spec (parent_spec b hv).1

theorem pdart_not_target {v : KVertex} (hv : v ∉ targetVertices b) : ¬IsTarget b (pdart b v) :=
  fun h => hv ((pdart_ends b hv).1 ▸ tail_target_mem b h)

theorem pdart_edge_inj {v w : KVertex} (hv : v ∉ targetVertices b) (hw : w ∉ targetVertices b)
    (h : (pdart b v).1 = (pdart b w).1) : v = w := by
  obtain ⟨hv1, hv2⟩ := pdart_ends b hv
  obtain ⟨hw1, hw2⟩ := pdart_ends b hw
  have hdv := (parent_spec b hv).2
  have hdw := (parent_spec b hw).2
  rcases dart_eq_or_rev h with h' | h'
  · rw [← hv1, ← hw1, h']
  · exfalso
    have e1 : w = parent b v := by rw [← hw1, h', ← head_eq_tail_rev, hv2]
    have e2 : v = parent b w := by
      rw [← hw2, h', head_rev, hv1]
    rw [← e1] at hdv
    rw [← e2] at hdw
    omega

/-- The retained edges: the subdivision edges and the parent edges. -/
def keepEdges : Set KEdge :=
  {e | e ∈ targetEdges b ∨ ∃ v, v ∉ targetVertices b ∧ (pdart b v).1 = e}

theorem keep_spanning (v : KVertex) : ∃ d : Dart, tail d = v ∧ d.1 ∈ keepEdges b := by
  by_cases hv : v ∈ targetVertices b
  · obtain ⟨d, hd, ht⟩ := exists_target_at b hv
    exact ⟨d, ht, .inl ((isTarget_iff b d).1 hd)⟩
  · exact ⟨pdart b v, (pdart_ends b hv).1, .inr ⟨v, hv, rfl⟩⟩

/-- The vertices outside the subdivision, in order of decreasing distance. -/
noncomputable def trimOrder : List KVertex := by
  classical
  exact ((Finset.univ.filter fun v => v ∉ targetVertices b).toList).mergeSort
    (fun v w => decide (dist b w ≤ dist b v))

theorem trimOrder_mem (v : KVertex) : v ∈ trimOrder b ↔ v ∉ targetVertices b := by
  classical
  unfold trimOrder
  rw [List.Perm.mem_iff (List.mergeSort_perm _ _)]
  simp

theorem trimOrder_nodup : (trimOrder b).Nodup := by
  classical
  unfold trimOrder
  exact (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)

theorem trimOrder_sorted :
    (trimOrder b).Pairwise (fun v w => dist b w ≤ dist b v) := by
  classical
  unfold trimOrder
  have h := List.pairwise_mergeSort
    (le := fun v w => decide (dist b w ≤ dist b v))
    (by intro x y z h1 h2; simp only [decide_eq_true_eq] at *; omega)
    (by intro x y; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    ((Finset.univ.filter fun v => v ∉ targetVertices b).toList)
  exact h.imp (fun h => by simpa using h)

/-- The pendant pair deleted when a vertex is trimmed. -/
noncomputable def trimPair (v : KVertex) : Dart × Dart := (pdart b v, rev (pdart b v))

/-- The symbolic deletion list, followed by the trimming list. -/
noncomputable def fullList : List (Dart × Dart) :=
  deletionList (keepEdges b) ++ (trimOrder b).map (trimPair b)

/-- All darts to be deleted, one for each deleted edge. -/
noncomputable def fullDarts : List Dart := by
  classical
  exact ((Finset.univ.filter (fun e : KEdge => e ∉ keepEdges b)).toList).map
    (fun e => ((e, false) : Dart)) ++ (trimOrder b).map (pdart b)

theorem fullList_eq : fullList b = (fullDarts b).map fun d => (d, rev d) := by
  unfold fullList fullDarts deletionList
  rw [List.map_append, List.map_map, List.map_map]
  rfl

theorem fullDarts_edges_nodup : ((fullDarts b).map Prod.fst).Nodup := by
  classical
  unfold fullDarts
  rw [List.map_append, List.map_map, List.map_map, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · have : ((fun d : Dart => d.1) ∘ fun e : KEdge => ((e, false) : Dart)) = id := rfl
    rw [this, List.map_id]
    exact Finset.nodup_toList _
  · apply (trimOrder_nodup b).map_on
    intro v hv w hw h
    exact pdart_edge_inj b ((trimOrder_mem b v).1 hv) ((trimOrder_mem b w).1 hw) h
  · intro e he e' he' hee
    subst hee
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.comp] at he he'
    obtain ⟨e1, he1, rfl⟩ := he
    obtain ⟨v, hv, hve⟩ := he'
    exact he1 (.inr ⟨v, (trimOrder_mem b v).1 hv, hve⟩)

theorem fullList_disjoint : (fullList b).Pairwise DisjointPairs := by
  rw [fullList_eq]
  exact pairwise_disjoint_of_edges _ (fullDarts_edges_nodup b)

theorem fullList_pairs : ∀ e ∈ fullList b, e.1 ≠ e.2 ∧ e.2 = rev e.1 := by
  intro e he
  rw [fullList_eq] at he
  obtain ⟨d, _, rfl⟩ := List.mem_map.1 he
  exact ⟨(rev_ne_self d).symm, rfl⟩

theorem protected_trim (x : Dart) :
    Protected ((trimOrder b).map (trimPair b)) x ↔
      ∀ v, v ∉ targetVertices b → x.1 ≠ (pdart b v).1 := by
  constructor
  · intro h v hv he
    have hm : trimPair b v ∈ (trimOrder b).map (trimPair b) :=
      List.mem_map.2 ⟨v, (trimOrder_mem b v).2 hv, rfl⟩
    obtain ⟨h1, h2⟩ := h _ hm
    rcases dart_eq_or_rev he.symm with h' | h'
    · exact h1 h'
    · exact h2 h'
  · intro h e he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 he
    have hv' := (trimOrder_mem b v).1 hv
    refine ⟨fun h' => h v hv' (by rw [h']; rfl), fun h' => h v hv' (by rw [h']; rfl)⟩

theorem protected_full (x : Dart) : Protected (fullList b) x ↔ IsTarget b x := by
  unfold fullList
  rw [Lower.protected_append, deletionList_protected, protected_trim, isTarget_iff]
  constructor
  · rintro ⟨h1 | ⟨v, hv, hve⟩, h2⟩
    · exact h1
    · exact False.elim (h2 v hv hve.symm)
  · intro h
    refine ⟨.inl h, fun v hv he => ?_⟩
    have : IsTarget b (pdart b v) := by
      rw [isTarget_iff, ← he]
      exact h
    exact pdart_not_target b hv this

end Forest

section Trim

variable {F : Type} [DecidableEq F] [Fintype F] (R : GridRotation F) (b : Block)

theorem gridState_good : (gridState R).Good := by
  refine ⟨?_, ?_⟩
  · change 0 = Fintype.card {x // R.ribbon.rev x = x}
    rw [eq_comm, Fintype.card_eq_zero_iff]
    exact ⟨fun x => R.ribbon.rev_ne x.1 x.2⟩
  · change 2 * 2001996 + 0 = Fintype.card Dart
    rw [card_darts]

theorem gridState_rev (x : Dart) : (gridState R).α x = rev x := R.rev_eq x

/-- Every step of the trimming list is a certified pendant-edge deletion. -/
theorem trim_witness (pre : List KVertex) (v : KVertex) (post : List KVertex)
    (hsplit : trimOrder b = pre ++ v :: post) :
    LeafStepWitness (gridState R) (deletionList (keepEdges b) ++ pre.map (trimPair b))
      (trimPair b v) := by
  classical
  set L := deletionList (keepEdges b) ++ pre.map (trimPair b) with hL
  have hsub : L.Sublist (fullList b) := by
    unfold fullList
    rw [hsplit, List.map_append]
    exact (List.sublist_append_left _ _).append_left _
  have hdisj : L.Pairwise DisjointPairs := (fullList_disjoint b).sublist hsub
  have hv : v ∉ targetVertices b := (trimOrder_mem b v).1 (by rw [hsplit]; simp)
  have hnd := trimOrder_nodup b
  rw [hsplit] at hnd
  have hvpre : v ∉ pre := by
    intro h
    have := List.nodup_append.1 hnd
    exact this.2.2 v h v List.mem_cons_self rfl
  have hsorted := trimOrder_sorted b
  rw [hsplit] at hsorted
  have hpre_far : ∀ w ∈ pre, dist b v ≤ dist b w := by
    intro w hw
    have := (List.pairwise_append.1 hsorted).2.2 w hw v List.mem_cons_self
    exact this
  have hpost_near : ∀ w ∈ post, dist b w ≤ dist b v := by
    intro w hw
    have := (List.pairwise_cons.1 (List.pairwise_append.1 hsorted).2.1).1 w hw
    exact this
  -- protection in the current list
  have hprot : ∀ x, Protected L x ↔
      x.1 ∈ keepEdges b ∧ ∀ w ∈ pre, x.1 ≠ (pdart b w).1 := by
    intro x
    rw [hL, Lower.protected_append, deletionList_protected]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun w hw he => ?_⟩
      obtain ⟨h3, h4⟩ := h2 (trimPair b w) (List.mem_map.2 ⟨w, hw, rfl⟩)
      rcases dart_eq_or_rev he.symm with h' | h'
      · exact h3 h'
      · exact h4 h'
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun e he => ?_⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
      exact ⟨fun h' => h2 w hw (by rw [h']; rfl), fun h' => h2 w hw (by rw [h']; rfl)⟩
  have htarget_prot : ∀ x, IsTarget b x → Protected L x := by
    intro x hx
    rw [hprot]
    refine ⟨.inl ((isTarget_iff b x).1 hx), fun w hw he => ?_⟩
    have hw' : w ∉ targetVertices b := (trimOrder_mem b w).1 (by rw [hsplit]; simp [hw])
    have : IsTarget b (pdart b w) := by rw [isTarget_iff, ← he]; exact (isTarget_iff b x).1 hx
    exact pdart_not_target b hw' this
  have hpv : Protected L (pdart b v) := by
    rw [hprot]
    refine ⟨.inr ⟨v, hv, rfl⟩, fun w hw he => ?_⟩
    have hw' : w ∉ targetVertices b := (trimOrder_mem b w).1 (by rw [hsplit]; simp [hw])
    exact hvpre (pdart_edge_inj b hv hw' he ▸ hw)
  have hpv' : Protected L (rev (pdart b v)) := by
    rw [hprot] at hpv ⊢
    exact hpv
  obtain ⟨hpt, hph⟩ := pdart_ends b hv
  obtain ⟨hadj, hdist⟩ := parent_spec b hv
  refine ⟨hdisj, fun e he => (fullList_pairs b e (hsub.subset he)).1, ?_, hpv, hpv',
    (rev_ne_self _).symm, gridState_rev R _, by rw [gridState_rev]; exact rev_rev _, ?_, ?_,
    ?_⟩
  · -- there is an active edge: any subdivision dart is still retained
    obtain ⟨t, ht⟩ := targetVertices_nonempty b
    obtain ⟨d, hd, _⟩ := exists_target_at b ht
    have hgood := (gridState_good R).deleteMany L hdisj (by
      intro e he
      obtain ⟨h1, h2⟩ := fullList_pairs b e (hsub.subset he)
      refine ⟨h1, ?_, ?_⟩
      · rw [gridState_rev, h2]
      · rw [gridState_rev, h2, rev_rev])
    apply hgood.pos_e (x := d)
    rw [deleteMany_rev _ _ (htarget_prot d hd), gridState_rev]
    exact rev_ne_self d
  · -- the two darts lie at different vertices
    intro h
    have := (grid_sameCycle_vertex R _ _).1 h
    change tail (pdart b v) = tail (rev (pdart b v)) at this
    rw [← head_eq_tail_rev] at this
    exact tail_ne_head _ this
  · -- the child dart is the only retained dart at its vertex
    intro x hx hc
    have hxt : tail x = v := by
      have := (grid_sameCycle_vertex R _ _).1 hc
      change tail (pdart b v) = tail x at this
      rw [← this, hpt]
    rw [hprot] at hx
    obtain ⟨hk | ⟨w, hw, hwe⟩, hnp⟩ := hx
    · exfalso
      have : IsTarget b x := (isTarget_iff b x).2 hk
      exact hv (hxt ▸ tail_target_mem b this)
    · obtain ⟨hwt, hwh⟩ := pdart_ends b hw
      rcases dart_eq_or_rev hwe with h' | h'
      · rw [h'] at hxt ⊢
        have : w = v := hwt.symm.trans hxt
        change pdart b w = pdart b v
        rw [this]
      · exfalso
        -- then w is a child of v, so it was trimmed earlier
        rw [h', ← head_eq_tail_rev, hwh] at hxt
        have hdw := (parent_spec b hw).2
        rw [hxt] at hdw
        have hwin : w ∈ trimOrder b := (trimOrder_mem b w).2 hw
        rw [hsplit] at hwin
        rcases List.mem_append.1 hwin with hwp | hwp
        · exact hnp w hwp hwe.symm
        · rcases List.mem_cons.1 hwp with hwv | hwp
          · subst hwv
            omega
          · have := hpost_near w hwp
            omega
  · -- the parent still has another retained dart
    by_cases hpt' : parent b v ∈ targetVertices b
    · obtain ⟨d, hd, hdt⟩ := exists_target_at b hpt'
      refine ⟨d, htarget_prot d hd, ?_, ?_⟩
      · intro he
        apply pdart_not_target b hv
        have he' : d = rev (pdart b v) := he
        have := isTarget_rev b (he' ▸ hd)
        simpa using this
      · apply (grid_sameCycle_vertex R _ _).2
        change tail (rev (pdart b v)) = tail d
        rw [← head_eq_tail_rev, hph, hdt]
    · refine ⟨pdart b (parent b v), ?_, ?_, ?_⟩
      · rw [hprot]
        refine ⟨.inr ⟨_, hpt', rfl⟩, fun w hw he => ?_⟩
        have hw' : w ∉ targetVertices b := (trimOrder_mem b w).1 (by rw [hsplit]; simp [hw])
        have hwp := pdart_edge_inj b hpt' hw' he
        have := hpre_far w hw
        rw [← hwp] at this
        omega
      · intro he
        have he' : pdart b (parent b v) = rev (pdart b v) := he
        have h1 := congrArg head he'
        rw [(pdart_ends b hpt').2, head_rev, hpt] at h1
        have h2 := (parent_spec b hpt').2
        rw [h1] at h2
        omega
      · apply (grid_sameCycle_vertex R _ _).2
        change tail (rev (pdart b v)) = tail (pdart b (parent b v))
        rw [← head_eq_tail_rev, hph, (pdart_ends b hpt').1]

/-- **Restriction to the comb subdivision.** There is a certified rotation-minor sequence from
the full rotation of K to the state in which exactly the subdivision darts are retained. -/
theorem trimmed_state :
    Relation.ReflTransGen MinorStep (gridState R) (deleteMany (gridState R) (fullList b)) := by
  have h1 := deletion_schedule_minor (gridState R) _
    (grid_deletion_schedule R (keepEdges b) (keep_spanning b))
  have h2 := trim_plan_minor (gridState R) (deletionList (keepEdges b))
    ((trimOrder b).map (trimPair b))
    (Lower.trimPlan_map (gridState R) (trimPair b) (trimOrder b) _
      (fun pre v post h => trim_witness R b pre v post h))
  exact h1.trans h2

end Trim

end HananiTutteGenusThree.Grid
