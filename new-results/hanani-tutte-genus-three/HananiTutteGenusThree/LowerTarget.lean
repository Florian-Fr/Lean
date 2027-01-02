import HananiTutteGenusThree.LowerPaths
import HananiTutteGenusThree.LowerSuppress

/-!
# The darts of the comb subdivision

The consecutive points of the 28 branch paths determine darts of K. We collect them as a family
of chains, prove that all these darts are distinct, and classify the subdivision darts at each
vertex of the subdivision: at a comb vertex they are exactly the end darts of the incident
branch paths, and at an interior vertex of a branch path they are its two path darts.
-/

namespace HananiTutteGenusThree.Grid

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open HananiTutteGenusThree.RotationMinor

set_option linter.unusedSectionVars false

/-- The dart of K from `u` to `v`, when they are adjacent. -/
noncomputable def dartOf (u v : KVertex) : Dart := by
  classical
  exact if h : Adj u v then h.choose else ((.inr (.inr 0)), false)

theorem dartOf_spec {u v : KVertex} (h : Adj u v) :
    tail (dartOf u v) = u ∧ head (dartOf u v) = v := by
  classical
  unfold dartOf
  rw [dite_eq_left h]
  exact h.choose_spec

theorem dart_eq_of_ends {d d' : Dart} (h1 : tail d = tail d') (h2 : head d = head d') : d = d' :=
  dart_endpoints_injective (Prod.ext h1 h2)

theorem head_eq_tail_rev (d : Dart) : head d = tail (rev d) := rfl

/-- The comb subdivision darts, as chains indexed by the 28 comb edges. -/
noncomputable def combChains (b : Block) : Chains Dart (Fin 28) where
  len k := (cp b (edgeOf k)).len
  fw k i := dartOf ((cp b (edgeOf k)).pt i) ((cp b (edgeOf k)).pt (i + 1))
  bw k i := rev (dartOf ((cp b (edgeOf k)).pt i) ((cp b (edgeOf k)).pt (i + 1)))

section
variable (b : Block)

/-- Shorthand for the points of the branch path with index `k`. -/
def bpt (k : Fin 28) (i : ℕ) : KVertex := (cp b (edgeOf k)).pt i

theorem combChains_len (k : Fin 28) : (combChains b).len k = (cp b (edgeOf k)).len := rfl

theorem fw_ends {k : Fin 28} {i : ℕ} (hi : i < (combChains b).len k) :
    tail ((combChains b).fw k i) = bpt b k i ∧ head ((combChains b).fw k i) = bpt b k (i + 1) :=
  dartOf_spec ((cp b (edgeOf k)).step i hi)

theorem bw_ends {k : Fin 28} {i : ℕ} (hi : i < (combChains b).len k) :
    tail ((combChains b).bw k i) = bpt b k (i + 1) ∧
      head ((combChains b).bw k i) = bpt b k i := by
  obtain ⟨h1, h2⟩ := fw_ends b hi
  refine ⟨?_, ?_⟩
  · change tail (rev ((combChains b).fw k i)) = _
    rw [← head_eq_tail_rev, h2]
  · change head (rev ((combChains b).fw k i)) = _
    rw [head_rev, h1]

theorem bw_eq_rev (k : Fin 28) (i : ℕ) : (combChains b).bw k i = rev ((combChains b).fw k i) :=
  rfl

theorem len_pos (k : Fin 28) : 0 < (combChains b).len k := cp_len_pos b (edgeOf k)

/-- Two consecutive point pairs of branch paths agree only for the same edge of the same path. -/
theorem pts_eq {k k' : Fin 28} {i j : ℕ} (hi : i < (combChains b).len k)
    (hj : j < (combChains b).len k') (h1 : bpt b k i = bpt b k' j)
    (h2 : bpt b k (i + 1) = bpt b k' (j + 1)) : k = k' ∧ i = j := by
  change i < (cp b (edgeOf k)).len at hi
  change j < (cp b (edgeOf k')).len at hj
  by_cases hk : edgeOf k = edgeOf k'
  · have hkk := edgeOf_injective hk
    subst hkk
    exact ⟨rfl, (cp b (edgeOf k)).inj i j hi.le hj.le h1⟩
  · exfalso
    have hi0 : i = 0 := by
      by_contra hne
      exact hk (cp_interior_unique b (by omega) hi hj.le h1).1
    have hi1 : ¬(i + 1 < (cp b (edgeOf k)).len) := fun hlt =>
      hk (cp_interior_unique b (by omega) hlt (by omega) h2).1
    have hj0 : j = 0 := by
      by_contra hne
      exact hk (cp_interior_unique b (by omega) hj hi.le h1.symm).1.symm
    have hj1 : ¬(j + 1 < (cp b (edgeOf k')).len) := fun hlt =>
      hk (cp_interior_unique b (by omega) hlt (by omega) h2.symm).1.symm
    subst hi0
    subst hj0
    have hl : (cp b (edgeOf k)).len = 1 := by omega
    have hl' : (cp b (edgeOf k')).len = 1 := by omega
    have hs : (edgeOf k).start = (edgeOf k').start := by
      have := h1
      unfold bpt at this
      rw [cp_start, cp_start] at this
      exact combVertex_injective b this
    have hf1 : bpt b k 1 = combVertex b (edgeOf k).finish := by
      unfold bpt
      rw [← hl]
      exact cp_finish b _
    have hf2 : bpt b k' 1 = combVertex b (edgeOf k').finish := by
      unfold bpt
      rw [← hl']
      exact cp_finish b _
    have hf : (edgeOf k).finish = (edgeOf k').finish := by
      have h2' : bpt b k 1 = bpt b k' 1 := h2
      rw [hf1, hf2] at h2'
      exact combVertex_injective b h2'
    exact hk (congrArg edgeOf (edgeOf_ends_inj k k' hs hf))

theorem combChains_distinct : (combChains b).Distinct := by
  refine ⟨?_, ?_, ?_⟩
  · intro k i k' j hi hj h
    obtain ⟨a1, a2⟩ := fw_ends b hi
    obtain ⟨b1, b2⟩ := fw_ends b hj
    rw [h] at a1 a2
    exact pts_eq b hi hj (a1.symm.trans b1) (a2.symm.trans b2)
  · intro k i k' j hi hj h
    rw [bw_eq_rev, bw_eq_rev] at h
    have h' : (combChains b).fw k i = (combChains b).fw k' j := by
      have := congrArg rev h
      simpa using this
    obtain ⟨a1, a2⟩ := fw_ends b hi
    obtain ⟨b1, b2⟩ := fw_ends b hj
    rw [h'] at a1 a2
    exact pts_eq b hi hj (a1.symm.trans b1) (a2.symm.trans b2)
  · intro k i k' j hi hj h
    obtain ⟨a1, a2⟩ := fw_ends b hi
    obtain ⟨b1, b2⟩ := bw_ends b hj
    rw [h] at a1 a2
    -- tail: bpt k i = bpt k' (j+1); head: bpt k (i+1) = bpt k' j
    have e1 : bpt b k i = bpt b k' (j + 1) := a1.symm.trans b1
    have e2 : bpt b k (i + 1) = bpt b k' j := a2.symm.trans b2
    change i < (cp b (edgeOf k)).len at hi
    change j < (cp b (edgeOf k')).len at hj
    by_cases hk : edgeOf k = edgeOf k'
    · have hkk := edgeOf_injective hk
      subst hkk
      have h3 := (cp b (edgeOf k)).inj _ _ hi.le (by omega) e1
      have h4 := (cp b (edgeOf k)).inj _ _ (by omega) hj.le e2
      omega
    · have hi0 : i = 0 := by
        by_contra hne
        exact hk (cp_interior_unique b (by omega) hi (by omega) e1).1
      have hi1 : ¬(i + 1 < (cp b (edgeOf k)).len) := fun hlt =>
        hk (cp_interior_unique b (by omega) hlt hj.le e2).1
      have hj0 : j = 0 := by
        by_contra hne
        exact hk (cp_interior_unique b (by omega) hj (by omega) e2.symm).1.symm
      have hj1 : ¬(j + 1 < (cp b (edgeOf k')).len) := fun hlt =>
        hk (cp_interior_unique b (by omega) hlt hi.le e1.symm).1.symm
      subst hi0
      subst hj0
      have hl : (cp b (edgeOf k)).len = 1 := by omega
      have hl' : (cp b (edgeOf k')).len = 1 := by omega
      have hf1 : bpt b k 1 = combVertex b (edgeOf k).finish := by
        unfold bpt
        rw [← hl]
        exact cp_finish b _
      have hf2 : bpt b k' 1 = combVertex b (edgeOf k').finish := by
        unfold bpt
        rw [← hl']
        exact cp_finish b _
      have hs : (edgeOf k).start = (edgeOf k').finish := by
        have e1' : bpt b k 0 = bpt b k' 1 := e1
        rw [hf2] at e1'
        unfold bpt at e1'
        rw [cp_start] at e1'
        exact combVertex_injective b e1'
      have hf : (edgeOf k).finish = (edgeOf k').start := by
        have e2' : bpt b k 1 = bpt b k' 0 := e2
        rw [hf1] at e2'
        unfold bpt at e2'
        rw [cp_start] at e2'
        exact combVertex_injective b e2'
      exact edgeOf_not_antiparallel k k' hs hf

/-! ### The comb darts -/

/-- The dart of the subdivision at which the comb dart `q` leaves its comb vertex. -/
noncomputable def psi (q : Fin 56) : Dart :=
  if startSide q then (combChains b).fw (edgeIdx q) 0
  else (combChains b).bw (edgeIdx q) ((combChains b).len (edgeIdx q) - 1)

theorem psi_start (k : Fin 28) : psi b (startDart k) = (combChains b).fw k 0 := by
  obtain ⟨h1, h2⟩ := startDart_spec k
  simp [psi, h1, h2]

theorem psi_finish (k : Fin 28) :
    psi b (finishDart k) = (combChains b).bw k ((combChains b).len k - 1) := by
  obtain ⟨h1, h2⟩ := finishDart_spec k
  simp [psi, h1, h2]

theorem tail_psi (q : Fin 56) : tail (psi b q) = combVertex b (cv q) := by
  rcases dart_cases q with ⟨hs, hq⟩ | ⟨hs, hq⟩
  · rw [hq, psi_start, (fw_ends b (len_pos b _)).1, cv_startDart]
    exact cp_start b _
  · rw [hq, psi_finish, (bw_ends b (by have := len_pos b (edgeIdx q); omega)).1, cv_finishDart]
    have hl : (combChains b).len (edgeIdx q) - 1 + 1 = (cp b (edgeOf (edgeIdx q))).len := by
      have := len_pos b (edgeIdx q)
      rw [combChains_len] at this ⊢
      omega
    unfold bpt
    rw [hl]
    exact cp_finish b _

theorem head_psi_start (k : Fin 28) : head (psi b (startDart k)) = bpt b k 1 := by
  rw [psi_start]
  exact (fw_ends b (len_pos b k)).2

theorem head_psi_finish (k : Fin 28) :
    head (psi b (finishDart k)) = bpt b k ((combChains b).len k - 1) := by
  rw [psi_finish]
  exact (bw_ends b (by have := len_pos b k; omega)).2

theorem psi_injective : Function.Injective (psi b) := by
  intro q q' h
  have hD := combChains_distinct b
  rcases dart_cases q with ⟨hs, hq⟩ | ⟨hs, hq⟩ <;>
    rcases dart_cases q' with ⟨hs', hq'⟩ | ⟨hs', hq'⟩
  · rw [hq, hq', psi_start, psi_start] at h
    have := (hD.fw_inj _ _ _ _ (len_pos b _) (len_pos b _) h).1
    rw [hq, hq', this]
  · rw [hq, hq', psi_start, psi_finish] at h
    exact False.elim (hD.fw_ne_bw _ _ _ _ (len_pos b _)
      (by have := len_pos b (edgeIdx q'); omega) h)
  · rw [hq, hq', psi_finish, psi_start] at h
    exact False.elim (hD.fw_ne_bw _ _ _ _ (len_pos b _)
      (by have := len_pos b (edgeIdx q); omega) h.symm)
  · rw [hq, hq', psi_finish, psi_finish] at h
    have := (hD.bw_inj _ _ _ _ (by have := len_pos b (edgeIdx q); omega)
      (by have := len_pos b (edgeIdx q'); omega) h).1
    rw [hq, hq', this]

/-! ### Subdivision darts -/

/-- A dart of K lying on one of the branch paths. -/
def IsTarget (d : Dart) : Prop :=
  ∃ k i, i < (combChains b).len k ∧ (d = (combChains b).fw k i ∨ d = (combChains b).bw k i)

/-- The edges of the comb subdivision. -/
def targetEdges : Set KEdge :=
  {e | ∃ k i, i < (combChains b).len k ∧ ((combChains b).fw k i).1 = e}

/-- The vertices of the comb subdivision. -/
def targetVertices : Set KVertex := {v | ∃ k i, i ≤ (combChains b).len k ∧ bpt b k i = v}

theorem isTarget_iff (d : Dart) : IsTarget b d ↔ d.1 ∈ targetEdges b := by
  constructor
  · rintro ⟨k, i, hi, rfl | rfl⟩
    · exact ⟨k, i, hi, rfl⟩
    · exact ⟨k, i, hi, rfl⟩
  · rintro ⟨k, i, hi, he⟩
    refine ⟨k, i, hi, ?_⟩
    rcases d with ⟨e, s⟩
    rcases hf : (combChains b).fw k i with ⟨e', s'⟩
    rw [hf] at he
    change e' = e at he
    subst he
    rw [bw_eq_rev, hf]
    cases s <;> cases s' <;> simp [rev]

theorem isTarget_rev {d : Dart} (h : IsTarget b d) : IsTarget b (rev d) := by
  rw [isTarget_iff] at h ⊢
  exact h

theorem isTarget_psi (q : Fin 56) : IsTarget b (psi b q) := by
  rcases dart_cases q with ⟨_, hq⟩ | ⟨_, hq⟩
  · rw [hq, psi_start]
    exact ⟨_, 0, len_pos b _, .inl rfl⟩
  · rw [hq, psi_finish]
    exact ⟨_, _, by have := len_pos b (edgeIdx q); omega, .inr rfl⟩

theorem tail_target_mem {d : Dart} (h : IsTarget b d) : tail d ∈ targetVertices b := by
  obtain ⟨k, i, hi, rfl | rfl⟩ := h
  · exact ⟨k, i, hi.le, (fw_ends b hi).1.symm⟩
  · exact ⟨k, i + 1, hi, (bw_ends b hi).1.symm⟩

theorem head_target_mem {d : Dart} (h : IsTarget b d) : head d ∈ targetVertices b := by
  rw [head_eq_tail_rev]
  exact tail_target_mem b (isTarget_rev b h)

/-- Every subdivision vertex has a subdivision dart. -/
theorem exists_target_at {v : KVertex} (hv : v ∈ targetVertices b) :
    ∃ d, IsTarget b d ∧ tail d = v := by
  obtain ⟨k, i, hi, rfl⟩ := hv
  by_cases h : i < (combChains b).len k
  · exact ⟨_, ⟨k, i, h, .inl rfl⟩, (fw_ends b h).1⟩
  · have hi' : i - 1 < (combChains b).len k := by have := len_pos b k; omega
    refine ⟨_, ⟨k, i - 1, hi', .inr rfl⟩, ?_⟩
    rw [(bw_ends b hi').1]
    congr 1
    omega

/-- The subdivision darts at a comb vertex are the comb darts there. -/
theorem target_at_comb {d : Dart} (h : IsTarget b d) {u : CombVertex}
    (ht : tail d = combVertex b u) : ∃ q, cv q = u ∧ d = psi b q := by
  obtain ⟨k, i, hi, rfl | rfl⟩ := h
  · rw [(fw_ends b hi).1] at ht
    rcases cp_at_comb b (c := edgeOf k) hi.le u ht with ⟨h0, hu⟩ | ⟨h0, _⟩
    · subst h0
      exact ⟨startDart k, by rw [cv_startDart, hu], (psi_start b k).symm⟩
    · change i < (cp b (edgeOf k)).len at hi
      omega
  · rw [(bw_ends b hi).1] at ht
    rcases cp_at_comb b (c := edgeOf k) hi u ht with ⟨h0, _⟩ | ⟨h0, hu⟩
    · omega
    · refine ⟨finishDart k, by rw [cv_finishDart, hu], ?_⟩
      rw [psi_finish]
      congr 1
      rw [combChains_len]
      omega

/-- The subdivision darts at an interior vertex of a branch path are its two path darts. -/
theorem target_at_interior {d : Dart} (h : IsTarget b d) {k : Fin 28} {j : ℕ} (hj0 : 0 < j)
    (hj : j < (combChains b).len k) (ht : tail d = bpt b k j) :
    d = (combChains b).bw k (j - 1) ∨ d = (combChains b).fw k j := by
  obtain ⟨k', i, hi, rfl | rfl⟩ := h
  · rw [(fw_ends b hi).1] at ht
    have := cp_interior_unique b (c := edgeOf k) hj0 hj hi.le ht.symm
    obtain ⟨hk, rfl⟩ := this
    rw [edgeOf_injective hk]
    exact .inr rfl
  · rw [(bw_ends b hi).1] at ht
    have := cp_interior_unique b (c := edgeOf k) hj0 hj hi ht.symm
    obtain ⟨hk, hij⟩ := this
    rw [edgeOf_injective hk]
    left
    congr 1
    omega

end

end HananiTutteGenusThree.Grid
