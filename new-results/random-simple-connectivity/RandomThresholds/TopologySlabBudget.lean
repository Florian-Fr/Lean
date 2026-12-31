import RandomThresholds.TopologyTreeCotree

/-! Actual BFS level and truncated parent paths. The combinatorial
role budget is independent of the topological slit-completion argument. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable (hc : X.GraphConnected) (r : V)

/-- Genuine upward word of at most m parent edges, stopping at the root. -/
noncomputable def ascendWord (X : TriComplex V E F) (hc : X.GraphConnected) (r : V) :
    (m : ℕ) → (v : V) → Σ w, X.EdgeWord v w
  | 0,v => ⟨v,⟨[],.nil _⟩⟩
  | m+1,v => by
    classical
    by_cases h : v = r
    · exact ⟨v,⟨[],.nil _⟩⟩
    · let d := X.treeParent hc r v h
      let p := ascendWord X hc r m (X.start d)
      have hp : X.Walk (X.finish d.rev) p.1 p.2.1 := by
        rw [X.finish_rev]
        exact p.2.2
      have hstart : X.start d.rev = v := (X.start_rev d).trans (X.treeParent_finish hc r v h)
      exact ⟨p.1,⟨d.rev :: p.2.1,hstart ▸ Walk.cons d.rev hp⟩⟩

theorem ascendWord_length (m : ℕ) (v : V) :
    (X.ascendWord hc r m v).2.1.length ≤ m := by
  classical
  induction m generalizing v with
  | zero => simp [ascendWord]
  | succ m ih =>
    by_cases hv : v = r
    · rw [ascendWord,dite_eq_left hv]
      simp
    · rw [ascendWord,dite_eq_right hv]
      exact Nat.succ_le_succ (ih (X.start (X.treeParent hc r v hv)))

theorem ascendWord_depth (m : ℕ) (v : V) :
    X.walkDistance r (X.ascendWord hc r m v).1 = X.walkDistance r v - m := by
  classical
  induction m generalizing v with
  | zero => simp [ascendWord]
  | succ m ih =>
    by_cases hv : v = r
    · subst v
      simp [ascendWord,X.walkDistance_self]
    · have H := X.treeParent_dist hc r v hv
      simp only [ascendWord,dite_eq_right hv]
      rw [ih]
      omega

theorem ascendWord_tree (m : ℕ) (v : V) :
    ∀ d ∈ (X.ascendWord hc r m v).2.1, X.TreeEdge hc r d.1 := by
  classical
  induction m generalizing v with
  | zero => simp [ascendWord]
  | succ m ih =>
    by_cases hv : v = r
    · rw [ascendWord,dite_eq_left hv]
      simp
    · rw [ascendWord,dite_eq_right hv]
      simp only [List.mem_cons]
      intro d hd
      rcases hd with rfl | ht
      · exact ⟨v,hv,rfl⟩
      · exact ih _ d ht

/-- Number of upward steps to the preceding selected depth, or to the
root in the first slab. -/
noncomputable def slabSteps (k : ℕ) (i : Fin k) (v : V) : ℕ :=
  if X.walkDistance r v < i.1 then X.walkDistance r v
    else (X.walkDistance r v - i.1) % k

theorem slabSteps_lt (k : ℕ) (i : Fin k) (v : V) :
    X.slabSteps r k i v < k := by
  unfold slabSteps
  split
  · omega
  · exact Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)

theorem slab_ascend_to_level (k : ℕ) (i : Fin k) (v : V) :
    (X.ascendWord hc r (X.slabSteps r k i v) v).1 = r ∨
      X.walkDistance r (X.ascendWord hc r (X.slabSteps r k i v) v).1 % k = i.1 := by
  by_cases h : X.walkDistance r v < i.1
  · left
    apply Eq.symm
    apply X.eq_of_walkDistance_zero hc
    rw [X.ascendWord_depth hc r]
    simp [slabSteps,h]
  · right
    rw [X.ascendWord_depth hc r,slabSteps,ite_eq_right h]
    have H := Nat.mod_add_div (X.walkDistance r v - i.1) k
    have H' : X.walkDistance r v - (X.walkDistance r v - i.1) % k =
      k * ((X.walkDistance r v - i.1) / k) + i.1 := by omega
    rw [H',Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt i.2]


variable [Fintype E] [DecidableEq E]

/-- All actual edge roles incident to vertices of selected residue. No
bounded-degree assumption is needed. -/
noncomputable def slabWall (k : ℕ) (i : Fin k) : Finset E := by
  classical
  exact Finset.univ.filter (fun e =>
    X.walkDistance r (X.endpoint e false) % k = i.1 ∨
      X.walkDistance r (X.endpoint e true) % k = i.1)

theorem slabWall_sum (k : ℕ) :
    (∑ i : Fin k, (X.slabWall r k i).card) ≤ 2 * Fintype.card E := by
  classical
  simp only [slabWall,Finset.card_filter]
  rw [Finset.sum_comm]
  have H (e : E) : (∑ i : Fin k, if X.walkDistance r (X.endpoint e false) % k = i.1 ∨
      X.walkDistance r (X.endpoint e true) % k = i.1 then 1 else 0) ≤ 2 := by
    calc
      _ ≤ ∑ i : Fin k, ((if X.walkDistance r (X.endpoint e false) % k = i.1 then 1 else 0) +
          (if X.walkDistance r (X.endpoint e true) % k = i.1 then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro i _
        split <;> split <;> split <;> simp_all
      _ ≤ 2 := by
        rw [Finset.sum_add_distrib]
        have H' (n : ℕ) : (∑ i : Fin k, if n = i.1 then 1 else 0) ≤ 1 := by
          by_cases h : n < k
          · let j : Fin k := ⟨n,h⟩
            have hfun : (fun i : Fin k => if n = i.1 then (1:ℕ) else 0) =
                fun i => if i = j then 1 else 0 := by
              funext i
              by_cases h : n = i.1
              · have h' : i = j := Fin.ext h.symm
                simp [h,h']
              · have h' : i ≠ j := fun h' => h (congrArg Fin.val h').symm
                simp [h,h']
            rw [hfun]
            simp
          · have hfun : (fun i : Fin k => if n = i.1 then (1:ℕ) else 0) =
                fun _ => 0 := by
              funext i
              have h' : n ≠ i.1 := fun h' => h (h' ▸ i.2)
              simp [h']
            rw [hfun]
            simp
        have H₁ := H' (X.walkDistance r (X.endpoint e false) % k)
        have H₂ := H' (X.walkDistance r (X.endpoint e true) % k)
        omega
  calc
    _ ≤ ∑ _ : E, 2 := Finset.sum_le_sum (fun e _ => H e)
    _ = 2 * Fintype.card E := by simp [Nat.mul_comm]

theorem exists_small_slabWall (k : ℕ) (hk : 0 < k) :
    ∃ i : Fin k, k * (X.slabWall r k i).card ≤ 2 * Fintype.card E := by
  classical
  by_contra hn
  push Not at hn
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image Finset.univ (fun i : Fin k => (X.slabWall r k i).card)
    ⟨i,Finset.mem_univ _⟩
  have H : k * (X.slabWall r k j).card ≤ ∑ i : Fin k, (X.slabWall r k i).card := by
    calc
      _ = ∑ _i : Fin k, (X.slabWall r k j).card := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i hi => hmin i hi)
  exact (not_lt_of_ge (H.trans (X.slabWall_sum r k))) (hn j)

/-- Exact union of actual truncated BFS path edge identities. -/
noncomputable def slabTruncate (k : ℕ) (i : Fin k) (v : V) : Finset E := by
  classical
  exact ((X.ascendWord hc r (X.slabSteps r k i v) v).2.1.map Prod.fst).toFinset

theorem slabTruncate_card_lt (k : ℕ) (i : Fin k) (v : V) :
    (X.slabTruncate hc r k i v).card < k := by
  classical
  have H := List.toFinset_card_le ((X.ascendWord hc r (X.slabSteps r k i v) v).2.1.map Prod.fst)
  rw [List.length_map] at H
  exact H.trans_lt ((X.ascendWord_length hc r _ _).trans_lt (X.slabSteps_lt r k i v))

/-- Actual proposed cut role set: walls, leftover tree-cotree edges, and
genuine truncated BFS paths from both endpoints of each leftover edge. -/
noncomputable def slabCutRoles (k : ℕ) (i : Fin k) (S : Finset E) : Finset E :=
  X.slabWall r k i ∪ S ∪ S.biUnion (fun e =>
    X.slabTruncate hc r k i (X.endpoint e false) ∪
      X.slabTruncate hc r k i (X.endpoint e true))

theorem slabCutRoles_card (k : ℕ) (i : Fin k) (S : Finset E) :
    (X.slabCutRoles hc r k i S).card ≤
      (X.slabWall r k i).card + S.card + 2 * k * S.card := by
  classical
  let A (e : E) := X.slabTruncate hc r k i (X.endpoint e false) ∪
      X.slabTruncate hc r k i (X.endpoint e true)
  have he (e : E) : (A e).card ≤ 2 * k := by
    have H := Finset.card_union_le (X.slabTruncate hc r k i (X.endpoint e false))
      (X.slabTruncate hc r k i (X.endpoint e true))
    have H₁ := X.slabTruncate_card_lt hc r k i (X.endpoint e false)
    have H₂ := X.slabTruncate_card_lt hc r k i (X.endpoint e true)
    change (A e).card ≤ _ at H
    omega
  have hB : (S.biUnion A).card ≤ 2*k*S.card := by
    calc
      _ ≤ ∑ e ∈ S, (A e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ S, 2*k := Finset.sum_le_sum (fun e _ => he e)
      _ = _ := by simp [Nat.mul_comm]
  have hW := Finset.card_union_le (X.slabWall r k i) S
  have hC := Finset.card_union_le (X.slabWall r k i ∪ S) (S.biUnion A)
  change (X.slabCutRoles hc r k i S).card ≤ _ at hC
  omega

/-- Existence of an actual cut-role set of cardinal at most
2e/k + g + 2kg, for any k>0 and actual g leftover edges. This theorem
certifies role counting only, not the genus of the resulting sheets. -/
theorem exists_slabCutRoles_budget (k : ℕ) (hk : 0 < k) (S : Finset E) :
    ∃ i : Fin k, k * (X.slabCutRoles hc r k i S).card ≤
      2 * Fintype.card E + k*(S.card + 2*k*S.card) := by
  obtain ⟨i,hi⟩ := X.exists_small_slabWall r k hk
  refine ⟨i,?_⟩
  have H := Nat.mul_le_mul_left k (X.slabCutRoles_card hc r k i S)
  simp only [Nat.mul_add] at H ⊢
  omega

end TriComplex
end RandomThresholds
