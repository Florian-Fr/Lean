import HananiTutteGenusThree.LowerTrim
import HananiTutteGenusThree.LowerEnds

/-!
# The trimmed rotation at the comb vertices is the comb rotation

In the trimmed state the subdivision darts at each comb vertex keep their original cyclic order.
At the spine vertices this order is read off from the common compass orientation of the facial
block; at `x` and `y` there are only two darts; and at the three centers the order is one of the
six free cyclic orders of the certificate. Hence, up to a simultaneous reversal, the rotation on
the 56 comb darts is exactly `cnext a b c` for suitable free orders `a, b, c`.
-/

namespace HananiTutteGenusThree.Grid

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open HananiTutteGenusThree.RotationMinor
open HananiTutteGenusThree.Ribbon

set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

/-! ### Compass darts as a function of the direction -/

namespace Compass

variable {p : NatCoord}

/-- The compass dart in direction `d` (east `0`, north `1`, west `2`, south `3`). -/
def dir (C : Compass p) (d : Fin 4) : Dart :=
  if d.val = 0 then C.e else if d.val = 1 then C.n else if d.val = 2 then C.w else C.s

theorem tail_dir (C : Compass p) (d : Fin 4) : tail (C.dir d) = .inl (toGrid p) := by
  unfold dir
  split_ifs
  · exact C.te
  · exact C.tn
  · exact C.tw
  · exact C.ts

theorem head_dir (C : Compass p) (d : Fin 4) :
    head (C.dir d) = .inl (toGrid (stepDir d p)) := by
  unfold dir stepDir
  split_ifs
  · exact C.he
  · exact C.hn
  · exact C.hw
  · exact C.hs

theorem dir_injective (C : Compass p)
    (h : 111 ≤ p.1 ∧ p.1 ≤ 889 ∧ 111 ≤ p.2 ∧ p.2 ≤ 889) :
    Function.Injective C.dir := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := C.ne_of_bounds h
  intro d d' hd
  fin_cases d <;> fin_cases d' <;> simp [dir] at hd ⊢ <;>
    first
    | exact False.elim (h1 hd) | exact False.elim (h1 hd.symm)
    | exact False.elim (h2 hd) | exact False.elim (h2 hd.symm)
    | exact False.elim (h3 hd) | exact False.elim (h3 hd.symm)
    | exact False.elim (h4 hd) | exact False.elim (h4 hd.symm)
    | exact False.elim (h5 hd) | exact False.elim (h5 hd.symm)
    | exact False.elim (h6 hd) | exact False.elim (h6 hd.symm)

theorem pos_dir (C : Compass p) {σ : Equiv.Perm Dart} (h : C.Pos σ) (d : Fin 4) :
    σ (C.dir d) = C.dir (d + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  fin_cases d <;> simp [dir, h1, h2, h3, h4]

theorem neg_dir (C : Compass p) {σ : Equiv.Perm Dart} (h : C.Neg σ) (d : Fin 4) :
    σ (C.dir (d + 1)) = C.dir d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  fin_cases d <;> simp [dir, h1, h2, h3, h4]

end Compass

variable {F : Type} [DecidableEq F] [Fintype F] (R : GridRotation F) (b : Block)

/-! ### Compass gaps in the trimmed state -/

theorem fin4_add_assoc (d : Fin 4) (s t : Fin 4) : d + s + t = d + (s + t) := add_assoc _ _ _

theorem fin4_gap : ∀ g : Fin 4, 0 < g.val → g = 1 ∨ g = 2 ∨ g = 3 := by decide

/-- Forward version: from a subdivision dart, skip the absent compass directions. -/
theorem compass_forward {p : NatCoord} (C : Compass p)
    (hσ : ∀ d, R.ribbon.next (C.dir d) = C.dir (d + 1)) (hinj : Function.Injective C.dir)
    (d g : Fin 4) (hg : 0 < g.val)
    (hx : IsTarget b (C.dir d)) (hy : IsTarget b (C.dir (d + g)))
    (hmid : ∀ t : Fin 4, 0 < t.val → t.val < g.val → ¬IsTarget b (C.dir (d + t))) :
    (trimmed R b).σ (C.dir d) = C.dir (d + g) := by
  have h12 : d + 1 + 1 = d + 2 := by rw [fin4_add_assoc]; rfl
  have h23 : d + 2 + 1 = d + 3 := by rw [fin4_add_assoc]; rfl
  have hne12 : C.dir (d + 1) ≠ C.dir (d + 2) := by
    intro h
    have := hinj h
    have h' := congrArg (fun x : Fin 4 => x - d) this
    simp at h'
  rcases fin4_gap g hg with rfl | rfl | rfl
  · exact (trimmed_apply R b hx (by rw [hσ]; exact hy)).trans (hσ d)
  · have h1 := hmid 1 (by decide) (by decide)
    apply trimmed_segment R b hx hy [C.dir (d + 1)]
    · refine ⟨hσ d, ?_⟩
      change R.ribbon.next (C.dir (d + 1)) = C.dir (d + 2)
      rw [hσ, h12]
    · simp
    · intro z hz
      simp only [List.mem_singleton] at hz
      rw [hz]
      exact h1
  · have h1 := hmid 1 (by decide) (by decide)
    have h2 := hmid 2 (by decide) (by decide)
    apply trimmed_segment R b hx hy [C.dir (d + 1), C.dir (d + 2)]
    · refine ⟨hσ d, ?_, ?_⟩
      · change R.ribbon.next (C.dir (d + 1)) = C.dir (d + 2)
        rw [hσ, h12]
      · change R.ribbon.next (C.dir (d + 2)) = C.dir (d + 3)
        rw [hσ, h23]
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      exact hne12
    · intro z hz
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact h1
      · exact h2

/-- Backward version, for the reversed orientation. -/
theorem compass_backward {p : NatCoord} (C : Compass p)
    (hσ : ∀ d, R.ribbon.next (C.dir (d + 1)) = C.dir d) (hinj : Function.Injective C.dir)
    (d g : Fin 4) (hg : 0 < g.val)
    (hx : IsTarget b (C.dir d)) (hy : IsTarget b (C.dir (d + g)))
    (hmid : ∀ t : Fin 4, 0 < t.val → t.val < g.val → ¬IsTarget b (C.dir (d + t))) :
    (trimmed R b).σ (C.dir (d + g)) = C.dir d := by
  have h12 : d + 1 + 1 = d + 2 := by rw [fin4_add_assoc]; rfl
  have h23 : d + 2 + 1 = d + 3 := by rw [fin4_add_assoc]; rfl
  have hne21 : C.dir (d + 2) ≠ C.dir (d + 1) := by
    intro h
    have := hinj h
    have h' := congrArg (fun x : Fin 4 => x - d) this
    simp at h'
  rcases fin4_gap g hg with rfl | rfl | rfl
  · exact (trimmed_apply R b hy (by rw [hσ]; exact hx)).trans (hσ d)
  · have h1 := hmid 1 (by decide) (by decide)
    apply trimmed_segment R b hy hx [C.dir (d + 1)]
    · refine ⟨?_, hσ d⟩
      change R.ribbon.next (C.dir (d + 2)) = C.dir (d + 1)
      rw [← h12, hσ]
    · simp
    · intro z hz
      simp only [List.mem_singleton] at hz
      rw [hz]
      exact h1
  · have h1 := hmid 1 (by decide) (by decide)
    have h2 := hmid 2 (by decide) (by decide)
    apply trimmed_segment R b hy hx [C.dir (d + 2), C.dir (d + 1)]
    · refine ⟨?_, ?_, hσ d⟩
      · change R.ribbon.next (C.dir (d + 3)) = C.dir (d + 2)
        rw [← h23, hσ]
      · change R.ribbon.next (C.dir (d + 2)) = C.dir (d + 1)
        rw [← h12, hσ]
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      exact hne21
    · intro z hz
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact h2
      · exact h1

/-! ### Heads of the comb darts at the spine vertices -/

theorem edgeOf_star (k : Fin 28) (hk : k.val < 12) : edgeOf k = .star ⟨k.val, hk⟩ := by
  simp [edgeOf, hk]

theorem edgeOf_westSpine (k : Fin 28) (h1 : 16 ≤ k.val) (h2 : k.val < 22) :
    edgeOf k = .westSpine ⟨k.val - 16, by omega⟩ := by
  unfold edgeOf
  rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega),
    ite_eq_right (by omega), dite_eq_left h2]

theorem edgeOf_eastSpine (k : Fin 28) (h1 : 22 ≤ k.val) :
    edgeOf k = .eastSpine ⟨k.val - 22, by omega⟩ := by
  unfold edgeOf
  rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega),
    ite_eq_right (by omega), dite_eq_right (by omega)]

theorem spine_kinds : ∀ q : Fin 56, IsSpine (cv q) →
    (q.val % 2 = 1 ∧ q.val < 24) ∨ q.val = 24 ∨ q.val = 26 ∨ q.val = 28 ∨ q.val = 30 ∨
      32 ≤ q.val := by decide

theorem dir_star : ∀ q : Fin 56, q.val % 2 = 1 → q.val < 24 →
    q = finishDart (edgeIdx q) ∧ dirOf q = (if (q.val / 2) % 4 < 2 then 2 else 0) := by decide

theorem dir_high : ∀ q : Fin 56, 32 ≤ q.val →
    (q.val % 2 = 0 → q = startDart (edgeIdx q) ∧ dirOf q = 1) ∧
    (q.val % 2 = 1 → q = finishDart (edgeIdx q) ∧ dirOf q = 3) := by decide

theorem blockX_eq (b : Block) : blockX b = 110 + 9 * b.1.val := rfl

/-- The comb dart at a spine vertex goes to the neighbour in its compass direction. -/
theorem head_psi_spine (q : Fin 56) (hq : IsSpine (cv q)) :
    head (psi b q) = .inl (toGrid (stepDir (dirOf q) (combCoord b (cv q)))) := by
  have hbd := block_bounds b
  rcases spine_kinds q hq with ⟨hodd, hlt⟩ | h24 | h26 | h28 | h30 | h32
  · obtain ⟨hqf, hdir⟩ := dir_star q hodd hlt
    have hk : (edgeIdx q).val < 12 := by simp [edgeIdx]; omega
    rw [hqf, head_psi_finish, cv_finishDart, edgeOf_star _ hk]
    rw [← hqf, hdir]
    unfold bpt
    rw [edgeOf_star _ hk, combChains_len, edgeOf_star _ hk, star_penult]
    have hs : (q.val / 2) % 4 = (⟨(edgeIdx q).val, hk⟩ : Fin 12).val % 4 := by simp [edgeIdx]
    by_cases h : (⟨(edgeIdx q).val, hk⟩ : Fin 12).val % 4 < 2
    · rw [ite_eq_left h, ite_eq_left (by omega)]
      simp only [CombEdge.finish, ite_eq_left h, combCoord]
      congr 2
      all_goals (try apply Prod.ext) <;> (try simp [stepDir, west, westSpine, westBoundary])
    · rw [ite_eq_right h, ite_eq_right (by omega)]
      simp only [CombEdge.finish, ite_eq_right h, combCoord]
      congr 2
      all_goals (try apply Prod.ext) <;> (try simp [stepDir, east, eastSpine, eastBoundary])
      all_goals omega
  · have hq' : q = finishDart 12 := Fin.ext (by simp [finishDart, h24])
    subst hq'
    rw [head_psi_finish]
    unfold bpt
    rw [combChains_len, show edgeOf 12 = .westAux from rfl, westAux_penult]
    rw [show cv (finishDart 12) = .west 0 from rfl, show dirOf (finishDart 12) = 2 from rfl]
    congr 2
    all_goals (try apply Prod.ext) <;>
      (try simp [stepDir, west, westSpine, westBoundary, combCoord])
  · have hq' : q = finishDart 13 := Fin.ext (by simp [finishDart, h26])
    subst hq'
    rw [head_psi_finish]
    unfold bpt
    rw [combChains_len, show edgeOf 13 = .eastAux from rfl, eastAux_penult]
    rw [show cv (finishDart 13) = .east 6 from rfl, show dirOf (finishDart 13) = 0 from rfl]
    congr 2
    all_goals (try apply Prod.ext) <;>
      (try simp [stepDir, east, eastSpine, eastBoundary, combCoord])
    all_goals omega
  · have hq' : q = finishDart 14 := Fin.ext (by simp [finishDart, h28])
    subst hq'
    rw [head_psi_finish]
    unfold bpt
    rw [combChains_len, show edgeOf 14 = .westMid from rfl, westMid_penult]
    rw [show cv (finishDart 14) = .west 3 from rfl, show dirOf (finishDart 14) = 0 from rfl]
    congr 2
    all_goals (try apply Prod.ext) <;> (try simp [stepDir, east, westSpine, combMiddle, combCoord])
    all_goals omega
  · have hq' : q = finishDart 15 := Fin.ext (by simp [finishDart, h30])
    subst hq'
    rw [head_psi_finish]
    unfold bpt
    rw [combChains_len, show edgeOf 15 = .eastMid from rfl, eastMid_penult]
    rw [show cv (finishDart 15) = .east 3 from rfl, show dirOf (finishDart 15) = 2 from rfl]
    congr 2
    all_goals (try apply Prod.ext) <;> (try simp [stepDir, west, eastSpine, combMiddle, combCoord])
    all_goals omega
  · obtain ⟨hev, hodd⟩ := dir_high q h32
    have hk16 : 16 ≤ (edgeIdx q).val := by simp [edgeIdx]; omega
    by_cases hpar : q.val % 2 = 0
    · obtain ⟨hqs, hdir⟩ := hev hpar
      rw [hqs, head_psi_start, cv_startDart]
      rw [← hqs, hdir]
      unfold bpt
      by_cases h22 : (edgeIdx q).val < 22
      · rw [edgeOf_westSpine _ hk16 h22, westSpine_pt1]
        simp only [CombEdge.start, combCoord]
        congr 2
        all_goals (try apply Prod.ext) <;> (try simp [stepDir, north, westSpine])
        all_goals omega
      · rw [edgeOf_eastSpine _ (by omega), eastSpine_pt1]
        simp only [CombEdge.start, combCoord]
        congr 2
        all_goals (try apply Prod.ext) <;> (try simp [stepDir, north, eastSpine])
        all_goals omega
    · obtain ⟨hqf, hdir⟩ := hodd (by omega)
      rw [hqf, head_psi_finish, cv_finishDart]
      rw [← hqf, hdir]
      unfold bpt
      by_cases h22 : (edgeIdx q).val < 22
      · rw [combChains_len, edgeOf_westSpine _ hk16 h22, westSpine_len, westSpine_pt0]
        simp only [CombEdge.finish, combCoord]
        congr 2
        all_goals (try apply Prod.ext) <;> (try simp [stepDir, south, westSpine])
        all_goals omega
      · rw [combChains_len, edgeOf_eastSpine _ (by omega), eastSpine_len, eastSpine_pt0]
        simp only [CombEdge.finish, combCoord]
        congr 2
        all_goals (try apply Prod.ext) <;> (try simp [stepDir, south, eastSpine])
        all_goals omega

/-- The coordinates of a spine vertex are interior coordinates of the block. -/
theorem spine_interior (u : CombVertex) (hu : IsSpine u) :
    ∃ i j : Fin 8, combCoord b u = interiorCoord b i j := by
  cases u with
  | west j => exact ⟨0, ⟨j.val, by omega⟩, west_interior b j⟩
  | east j => exact ⟨7, ⟨j.val, by omega⟩, east_interior b j⟩
  | center i => exact False.elim hu
  | x => exact False.elim hu
  | y => exact False.elim hu

/-- At a spine vertex the comb darts are the compass darts of their directions. -/
theorem psi_eq_dir (q : Fin 56) (hq : IsSpine (cv q)) {p : NatCoord} (C : Compass p)
    (hp : combCoord b (cv q) = p) : psi b q = C.dir (dirOf q) := by
  apply dart_eq_of_ends
  · rw [tail_psi, Compass.tail_dir, ← hp]
    cases h : cv q with
    | west j => rfl
    | east j => rfl
    | center i => rw [h] at hq; exact False.elim hq
    | x => rw [h] at hq; exact False.elim hq
    | y => rw [h] at hq; exact False.elim hq
  · rw [head_psi_spine b q hq, Compass.head_dir, hp]

/-! ### The three centers -/

/-- The star dart leaving a center along the star edge `s`. -/
def starDart (s : Fin 12) : Dart := (.inr (.inr s), false)

/-- The star dart `k` at the center `i`. -/
def sdart (i : Fin 3) (k : Fin 4) : Dart := starDart ⟨4 * i.val + k.val, by omega⟩

theorem starDart_injective : Function.Injective starDart := by
  intro s t h
  have := congrArg Prod.fst h
  simpa [starDart] using this

theorem sdart_inj {i : Fin 3} {k l : Fin 4} (h : sdart i k = sdart i l) : k = l := by
  have := congrArg Fin.val (starDart_injective h)
  simp only at this
  exact Fin.ext (by omega)

theorem tail_eq_center {d : Dart} {i : Fin 3} (h : tail d = .inr i) :
    ∃ s, d = starDart s ∧ centerOf s = i := by
  rcases d with ⟨e | e | e, _ | _⟩ <;> simp [tail, ends] at h
  exact ⟨e, rfl, h⟩

theorem tail_sdart (i : Fin 3) (k : Fin 4) : tail (sdart i k) = .inr i := by
  change Sum.inr (centerOf _) = _
  congr 1
  apply Fin.ext
  simp [centerOf]
  omega

theorem centerDart_eq_startDart (i : Fin 3) (k : Fin 4) :
    centerDart i k = startDart ⟨4 * i.val + k.val, by omega⟩ := by
  apply Fin.ext
  simp only [centerDart, startDart]
  split_ifs <;> omega

theorem psi_centerDart (i : Fin 3) (k : Fin 4) : psi b (centerDart i k) = sdart i k := by
  have hk : (⟨4 * i.val + k.val, by omega⟩ : Fin 28).val < 12 := by simp only; omega
  rw [centerDart_eq_startDart]
  apply dart_eq_of_ends
  · rw [tail_psi, cv_startDart, edgeOf_star _ hk]
    rfl
  · rw [head_psi_start]
    unfold bpt
    rw [edgeOf_star _ hk, star_second]
    rfl

theorem next_tail (d : Dart) : tail (R.ribbon.next d) = tail d := by
  rw [← R.vertex_eq, ← R.vertex_eq, R.ribbon.vertex_next]

/-- The rotation at a center permutes its four star darts. -/
theorem next_star (i : Fin 3) (k : Fin 4) :
    ∃ k' : Fin 4, R.ribbon.next (sdart i k) = sdart i k' := by
  have ht : tail (R.ribbon.next (sdart i k)) = .inr i := by
    rw [next_tail, tail_sdart]
  obtain ⟨s, hs, hc⟩ := tail_eq_center ht
  refine ⟨⟨s.val % 4, by omega⟩, ?_⟩
  rw [hs]
  unfold sdart
  congr 1
  apply Fin.ext
  have : s.val / 4 = i.val := by rw [← hc]; rfl
  simp only
  omega

/-- The cyclic order at the center `i`, as a function of `Fin 4`. -/
noncomputable def cperm (i : Fin 3) (k : Fin 4) : Fin 4 := (next_star R i k).choose

theorem cperm_spec (i : Fin 3) (k : Fin 4) :
    R.ribbon.next (sdart i k) = sdart i (cperm R i k) :=
  (next_star R i k).choose_spec

theorem cperm_inj (i : Fin 3) : Function.Injective (cperm R i) := by
  intro k l h
  have h1 := cperm_spec R i k
  have h2 := cperm_spec R i l
  rw [h] at h1
  exact sdart_inj (R.ribbon.next.injective (h1.trans h2.symm))

theorem cperm_ne (i : Fin 3) (k : Fin 4) : cperm R i k ≠ k := by
  intro h
  have h1 := cperm_spec R i k
  rw [h] at h1
  exact R.ribbon.next_ne _ h1

theorem fin4_other : ∀ k l : Fin 4, ∃ k' : Fin 4, k' ≠ k ∧ k' ≠ l := by decide

theorem cperm_no_two (i : Fin 3) (k : Fin 4) : cperm R i (cperm R i k) ≠ k := by
  intro h2
  have hd2 : R.ribbon.next (R.ribbon.next (sdart i k)) = sdart i k := by
    rw [cperm_spec, cperm_spec, h2]
  have hpow : ∀ n : ℕ, (R.ribbon.next ^ n) (sdart i k) = sdart i k ∨
      (R.ribbon.next ^ n) (sdart i k) = R.ribbon.next (sdart i k) := by
    intro n
    induction n with
    | zero => exact .inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h
      · exact .inr (by rw [h])
      · exact .inl (by rw [h, hd2])
  obtain ⟨k', hk1, hk2⟩ := fin4_other k (cperm R i k)
  have hsame : R.ribbon.next.SameCycle (sdart i k) (sdart i k') :=
    (grid_sameCycle_vertex R _ _).2 (by rw [tail_sdart, tail_sdart])
  obtain ⟨n, hn⟩ := hsame.exists_nat_pow_eq
  rcases hpow n with h | h
  · rw [hn] at h
    exact hk1 (sdart_inj h)
  · rw [hn, cperm_spec] at h
    exact hk2 (sdart_inj h)

/-- Every cyclic order of four darts is one of the six free orders, in both directions. -/
theorem free_orders : ∀ x0 x1 x2 x3 : Fin 4,
    (∀ k : Fin 4, ![x0, x1, x2, x3] k ≠ k) →
    (∀ k : Fin 4, ![x0, x1, x2, x3] (![x0, x1, x2, x3] k) ≠ k) →
    (∀ k l : Fin 4, ![x0, x1, x2, x3] k = ![x0, x1, x2, x3] l → k = l) →
    (∃ a : Fin 6, ∀ k, fsucc a k = ![x0, x1, x2, x3] k) ∧
    (∃ a : Fin 6, ∀ k, ![x0, x1, x2, x3] (fsucc a k) = k) := by
  decide

theorem cperm_vec (i : Fin 3) :
    cperm R i = ![cperm R i 0, cperm R i 1, cperm R i 2, cperm R i 3] := by
  funext k
  fin_cases k <;> rfl

theorem center_orders (i : Fin 3) :
    (∃ a : Fin 6, ∀ k, fsucc a k = cperm R i k) ∧
    (∃ a : Fin 6, ∀ k, cperm R i (fsucc a k) = k) := by
  have h := free_orders (cperm R i 0) (cperm R i 1) (cperm R i 2) (cperm R i 3)
  rw [← cperm_vec] at h
  exact h (cperm_ne R i) (cperm_no_two R i) (fun k l hkl => cperm_inj R i hkl)

end HananiTutteGenusThree.Grid
