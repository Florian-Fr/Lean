import HananiTutteGenusThree.CombExtraction
import HananiTutteGenusThree.AllCombPaths

/-!
# Finite tables for the comb skeleton

The comb skeleton has 28 edges and 56 darts. Edge `k` is the labelled comb edge `edgeOf k`;
its two darts are `2k` and `2k+1`. For the star, spine and central edges the even dart lies at
the start of the edge and the odd dart at its finish, except for the four connector edges
`12, …, 15`, whose odd dart lies at the distinguished vertex `x` or `y`.

We describe the comb rotation `combRot a b c` of the certificate as an explicit permutation
`cnextPerm a b c`, and record the finite facts about it that are used in the extraction: it has
nineteen cycles, one for each comb vertex, and at the spine vertices it follows the compass order.
-/

namespace HananiTutteGenusThree.Grid

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open HananiTutteGenusThree.Comb HananiTutteGenusThree.Certificate
open HananiTutteGenusThree.RotationMinor
open Equiv Equiv.Perm

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

/-- The labelled comb edge with index `k`. -/
def edgeOf (k : Fin 28) : CombEdge :=
  if h : k.val < 12 then .star ⟨k.val, h⟩
  else if k.val = 12 then .westAux
  else if k.val = 13 then .eastAux
  else if k.val = 14 then .westMid
  else if k.val = 15 then .eastMid
  else if h' : k.val < 22 then .westSpine ⟨k.val - 16, by omega⟩
  else .eastSpine ⟨k.val - 22, by omega⟩

theorem edgeOf_injective : Function.Injective edgeOf := by
  have h : ∀ k l : Fin 28, edgeOf k = edgeOf l → k = l := by decide
  exact fun k l => h k l

theorem edgeOf_start_ne_finish : ∀ k : Fin 28, (edgeOf k).start ≠ (edgeOf k).finish := by
  decide

/-- Two comb edges with the same ends are equal. -/
theorem edgeOf_ends_inj : ∀ k l : Fin 28, (edgeOf k).start = (edgeOf l).start →
    (edgeOf k).finish = (edgeOf l).finish → k = l := by
  decide

/-- No two comb edges are antiparallel. -/
theorem edgeOf_not_antiparallel : ∀ k l : Fin 28, (edgeOf k).start = (edgeOf l).finish →
    (edgeOf k).finish = (edgeOf l).start → False := by
  decide

/-- The dart of the comb at which edge `k` starts. -/
def startDart (k : Fin 28) : Fin 56 :=
  ⟨2 * k.val + (if 12 ≤ k.val ∧ k.val < 16 then 1 else 0), by split_ifs <;> omega⟩

/-- The dart of the comb at which edge `k` finishes. -/
def finishDart (k : Fin 28) : Fin 56 :=
  ⟨2 * k.val + (if 12 ≤ k.val ∧ k.val < 16 then 0 else 1), by split_ifs <;> omega⟩

/-- Whether a comb dart lies at the start of its edge. -/
def startSide (q : Fin 56) : Bool :=
  if 24 ≤ q.val ∧ q.val < 32 then q.val % 2 == 1 else q.val % 2 == 0

/-- The edge of a comb dart. -/
def edgeIdx (q : Fin 56) : Fin 28 := ⟨q.val / 2, by omega⟩

/-- The comb vertex of a comb dart. -/
def cv (q : Fin 56) : CombVertex :=
  if startSide q then (edgeOf (edgeIdx q)).start else (edgeOf (edgeIdx q)).finish

theorem startDart_spec : ∀ k : Fin 28,
    edgeIdx (startDart k) = k ∧ startSide (startDart k) = true := by decide

theorem finishDart_spec : ∀ k : Fin 28,
    edgeIdx (finishDart k) = k ∧ startSide (finishDart k) = false := by decide

theorem dart_cases : ∀ q : Fin 56,
    (startSide q = true ∧ q = startDart (edgeIdx q)) ∨
    (startSide q = false ∧ q = finishDart (edgeIdx q)) := by decide

theorem cv_startDart (k : Fin 28) : cv (startDart k) = (edgeOf k).start := by
  obtain ⟨h1, h2⟩ := startDart_spec k
  simp [cv, h1, h2]

theorem cv_finishDart (k : Fin 28) : cv (finishDart k) = (edgeOf k).finish := by
  obtain ⟨h1, h2⟩ := finishDart_spec k
  simp [cv, h1, h2]

/-- Every comb vertex carries at least two comb darts. -/
theorem cv_two : ∀ q : Fin 56, ∃ q' : Fin 56, q' ≠ q ∧ cv q' = cv q := by decide

theorem cv_surj_center : ∀ i : Fin 3, ∃ q : Fin 56, cv q = .center i := by decide
theorem cv_surj_west : ∀ j : Fin 7, ∃ q : Fin 56, cv q = .west j := by decide
theorem cv_surj_east : ∀ j : Fin 7, ∃ q : Fin 56, cv q = .east j := by decide
theorem cv_surj_x : ∃ q : Fin 56, cv q = .x := by decide
theorem cv_surj_y : ∃ q : Fin 56, cv q = .y := by decide

theorem cv_surjective (u : CombVertex) : ∃ q : Fin 56, cv q = u := by
  cases u with
  | center i => exact cv_surj_center i
  | west j => exact cv_surj_west j
  | east j => exact cv_surj_east j
  | x => exact cv_surj_x
  | y => exact cv_surj_y

/-! ### The comb rotation as a permutation -/

/-- Successor in the six cyclic orders of the certificate, with darts `0,2,4,6` written
`0,1,2,3`. -/
def fsucc (a : Fin 6) (k : Fin 4) : Fin 4 :=
  (![![1, 2, 3, 0], ![1, 3, 0, 2], ![2, 3, 1, 0], ![2, 0, 3, 1], ![3, 2, 0, 1], ![3, 0, 1, 2]] :
    Fin 6 → Fin 4 → Fin 4) a k

def fpred (a : Fin 6) (k : Fin 4) : Fin 4 :=
  (![![3, 0, 1, 2], ![2, 0, 3, 1], ![3, 2, 0, 1], ![1, 3, 0, 2], ![2, 3, 1, 0], ![1, 2, 3, 0]] :
    Fin 6 → Fin 4 → Fin 4) a k

def pick (a b c : Fin 6) (i : ℕ) : Fin 6 := if i = 0 then a else if i = 1 then b else c

/-- Whether a comb dart is one of the twelve star darts at a center. -/
def IsCenter (q : Fin 56) : Prop := q.val < 24 ∧ q.val % 2 = 0

instance (q : Fin 56) : Decidable (IsCenter q) := by unfold IsCenter; infer_instance

/-- The rotation of the spine rows of the certificate. -/
def spineNext (q : Fin 56) : Fin 56 := ⟨faceNext combSpineRows (revDart q.val) % 56,
  Nat.mod_lt _ (by decide)⟩

def spinePrev (q : Fin 56) : Fin 56 :=
  ⟨faceNext (combSpineRows.map List.reverse) (revDart q.val) % 56, Nat.mod_lt _ (by decide)⟩

/-- The comb rotation with the free orders `a, b, c` at the three centers. -/
def cnext (a b c : Fin 6) (q : Fin 56) : Fin 56 :=
  if IsCenter q then
    ⟨8 * (q.val / 8) + 2 * (fsucc (pick a b c (q.val / 8)) ⟨(q.val % 8) / 2, by omega⟩).val,
      by have := (fsucc (pick a b c (q.val / 8)) ⟨(q.val % 8) / 2, by omega⟩).isLt
         have := q.isLt
         omega⟩
  else spineNext q

def cprev (a b c : Fin 6) (q : Fin 56) : Fin 56 :=
  if IsCenter q then
    ⟨8 * (q.val / 8) + 2 * (fpred (pick a b c (q.val / 8)) ⟨(q.val % 8) / 2, by omega⟩).val,
      by have := (fpred (pick a b c (q.val / 8)) ⟨(q.val % 8) / 2, by omega⟩).isLt
         have := q.isLt
         omega⟩
  else spinePrev q

theorem fsucc_fpred : ∀ a : Fin 6, ∀ k : Fin 4,
    fsucc a (fpred a k) = k ∧ fpred a (fsucc a k) = k := by
  decide

theorem spine_prev_next : ∀ q : Fin 56, ¬IsCenter q →
    ¬IsCenter (spineNext q) ∧ ¬IsCenter (spinePrev q) ∧
    spinePrev (spineNext q) = q ∧ spineNext (spinePrev q) = q := by
  decide

/-- The star dart `k` at the center `i`. -/
def centerDart (i : Fin 3) (k : Fin 4) : Fin 56 := ⟨8 * i.val + 2 * k.val, by omega⟩

theorem centerDart_isCenter (i : Fin 3) (k : Fin 4) : IsCenter (centerDart i k) := by
  simp only [IsCenter, centerDart]
  omega

theorem center_decomp : ∀ q : Fin 56, IsCenter q →
    ∃ i : Fin 3, ∃ k : Fin 4, q = centerDart i k := by
  decide


theorem cnext_centerDart (a b c : Fin 6) (i : Fin 3) (k : Fin 4) :
    cnext a b c (centerDart i k) = centerDart i (fsucc (pick a b c i.val) k) := by
  have h := centerDart_isCenter i k
  have h1 : (centerDart i k).val / 8 = i.val := by simp only [centerDart]; omega
  have h2 : (⟨(centerDart i k).val % 8 / 2, by simp only [centerDart]; omega⟩ : Fin 4) = k :=
    Fin.ext (by simp only [centerDart]; omega)
  have h1' : (8 * i.val + 2 * k.val) / 8 = i.val := by omega
  apply Fin.ext
  simp only [cnext, ite_eq_left h]
  rw [h2]
  simp only [centerDart]
  rw [h1']

theorem cprev_centerDart (a b c : Fin 6) (i : Fin 3) (k : Fin 4) :
    cprev a b c (centerDart i k) = centerDart i (fpred (pick a b c i.val) k) := by
  have h := centerDart_isCenter i k
  have h2 : (⟨(centerDart i k).val % 8 / 2, by simp only [centerDart]; omega⟩ : Fin 4) = k :=
    Fin.ext (by simp only [centerDart]; omega)
  have h1' : (8 * i.val + 2 * k.val) / 8 = i.val := by omega
  apply Fin.ext
  simp only [cprev, ite_eq_left h]
  rw [h2]
  simp only [centerDart]
  rw [h1']

theorem cnext_cprev (a b c : Fin 6) (q : Fin 56) :
    cnext a b c (cprev a b c q) = q ∧ cprev a b c (cnext a b c q) = q := by
  by_cases hq : IsCenter q
  · obtain ⟨i, k, rfl⟩ := center_decomp q hq
    rw [cprev_centerDart, cnext_centerDart, cnext_centerDart, cprev_centerDart,
      (fsucc_fpred _ _).1, (fsucc_fpred _ _).2]
    exact ⟨rfl, rfl⟩
  · obtain ⟨h1, h2, h3, h4⟩ := spine_prev_next q hq
    constructor
    · simp only [cprev, ite_eq_right hq, cnext, ite_eq_right h2, h4]
    · simp only [cnext, ite_eq_right hq, cprev, ite_eq_right h1, h3]

/-- The comb rotation as a permutation of the 56 comb darts. -/
def cnextPerm (a b c : Fin 6) : Perm (Fin 56) where
  toFun := cnext a b c
  invFun := cprev a b c
  left_inv q := (cnext_cprev a b c q).2
  right_inv q := (cnext_cprev a b c q).1

/-- The reversal of comb darts. -/
def crev (q : Fin 56) : Fin 56 := ⟨revDart q.val % 56, Nat.mod_lt _ (by decide)⟩

theorem crev_crev : ∀ q : Fin 56, crev (crev q) = q := by decide

def crevPerm : Perm (Fin 56) where
  toFun := crev
  invFun := crev
  left_inv := crev_crev
  right_inv := crev_crev

theorem crev_ne : ∀ q : Fin 56, crev q ≠ q := by decide

theorem crev_edge : ∀ q : Fin 56, edgeIdx (crev q) = edgeIdx q := by decide

/-- The explicit permutation is exactly the successor in the rows of `combRot a b c`. -/
theorem cnext_faceNext : ∀ a b c : Fin 6, ∀ q : Fin 56,
    (cnext a b c q).val = faceNext (combRot a.val b.val c.val) (revDart q.val) := by
  decide

theorem cnextPerm_order (a b c : Fin 6) (d : Fin 56) :
    ((cnextPerm a b c * crevPerm) d).val = faceNext (combRot a.val b.val c.val) d.val := by
  change (cnext a b c (crev d)).val = _
  rw [cnext_faceNext]
  have h : ∀ d : Fin 56, revDart (crev d).val = d.val := by decide
  rw [h]

/-! ### Cycle structure -/

/-- The index of a comb vertex. -/
def cvIdx : CombVertex → Fin 19
  | .center i => ⟨i.val, by omega⟩
  | .west j => ⟨3 + j.val, by omega⟩
  | .east j => ⟨10 + j.val, by omega⟩
  | .x => 17
  | .y => 18

theorem cvIdx_injective : Function.Injective cvIdx := by
  intro u v h
  cases u <;> cases v <;> simp only [cvIdx, Fin.ext_iff, Fin.val_ofNat] at h <;>
    first | rfl | (congr 1; exact Fin.ext (by omega)) | omega

theorem center_iff : ∀ q : Fin 56, IsCenter q ↔ ∃ i, cv q = .center i := by decide

theorem spine_cv : ∀ q : Fin 56, ¬IsCenter q → cv (spineNext q) = cv q := by decide

/-- Within a spine row, every dart is reached from any other in at most three steps. -/
theorem spine_orbit : ∀ q q' : Fin 56, ¬IsCenter q → cv q = cv q' →
    q' = q ∨ q' = spineNext q ∨ q' = spineNext (spineNext q) ∨
      q' = spineNext (spineNext (spineNext q)) := by decide

theorem fsucc_orbit : ∀ a : Fin 6, ∀ k k' : Fin 4,
    k' = k ∨ k' = fsucc a k ∨ k' = fsucc a (fsucc a k) ∨
      k' = fsucc a (fsucc a (fsucc a k)) := by
  decide

theorem centerDart_cv : ∀ i i' : Fin 3, ∀ k k' : Fin 4,
    cv (centerDart i k) = cv (centerDart i' k') → i = i' := by decide

theorem centerDart_cv' : ∀ (i : Fin 3) (k : Fin 4), cv (centerDart i k) = .center i := by decide

theorem cnext_center (a b c : Fin 6) (q : Fin 56) (hq : IsCenter q) :
    IsCenter (cnext a b c q) ∧ (cnext a b c q).val / 8 = q.val / 8 := by
  obtain ⟨i, k, rfl⟩ := center_decomp q hq
  rw [cnext_centerDart]
  refine ⟨centerDart_isCenter _ _, ?_⟩
  have := (fsucc (pick a b c i.val) k).isLt
  simp only [centerDart]
  omega

theorem cnext_cv (a b c : Fin 6) (q : Fin 56) : cv (cnext a b c q) = cv q := by
  by_cases hq : IsCenter q
  · obtain ⟨i, k, rfl⟩ := center_decomp q hq
    rw [cnext_centerDart, centerDart_cv', centerDart_cv']
  · simp only [cnext, ite_eq_right hq]
    exact spine_cv q hq

theorem cnext_sameCycle (a b c : Fin 6) (q q' : Fin 56) (h : cv q = cv q') :
    (cnextPerm a b c).SameCycle q q' := by
  by_cases hq : IsCenter q
  · have hq' : IsCenter q' := by
      rw [center_iff] at hq ⊢
      obtain ⟨i, hi⟩ := hq
      exact ⟨i, h ▸ hi⟩
    obtain ⟨i, k, rfl⟩ := center_decomp q hq
    obtain ⟨i', k', rfl⟩ := center_decomp q' hq'
    have hi := centerDart_cv i i' k k' h
    subst hi
    have step : ∀ l : Fin 4, (cnextPerm a b c).SameCycle (centerDart i l)
        (centerDart i (fsucc (pick a b c i.val) l)) := by
      intro l
      refine ⟨1, ?_⟩
      rw [zpow_one]
      exact cnext_centerDart a b c i l
    rcases fsucc_orbit (pick a b c i.val) k k' with h0 | h0 | h0 | h0 <;> subst h0
    · exact Perm.SameCycle.refl _ _
    · exact step k
    · exact (step k).trans (step _)
    · exact ((step k).trans (step _)).trans (step _)
  · have step : ∀ r : Fin 56, ¬IsCenter r → (cnextPerm a b c).SameCycle r (spineNext r) := by
      intro r hr
      refine ⟨1, ?_⟩
      rw [zpow_one]
      change cnext a b c r = spineNext r
      simp only [cnext, ite_eq_right hr]
    have hnc : ¬IsCenter (spineNext q) := (spine_prev_next q hq).1
    have hnc2 : ¬IsCenter (spineNext (spineNext q)) := (spine_prev_next _ hnc).1
    rcases spine_orbit q q' hq h with h0 | h0 | h0 | h0 <;> subst h0
    · exact Perm.SameCycle.refl _ _
    · exact step q hq
    · exact (step q hq).trans (step _ hnc)
    · exact ((step q hq).trans (step _ hnc)).trans (step _ hnc2)

theorem cvIdx_surj : ∀ f : Fin 19, ∃ q : Fin 56, cvIdx (cv q) = f := by decide

/-- The comb rotation has one cycle at each of the nineteen comb vertices. -/
theorem cnextPerm_cycleCard (a b c : Fin 6) : cycleCard (cnextPerm a b c) = 19 := by
  let p := cnextPerm a b c
  let l : Fin 56 → Fin 19 := fun q => cvIdx (cv q)
  have hinv : ∀ q, l (p q) = l q := fun q => by
    change cvIdx (cv (cnext a b c q)) = cvIdx (cv q)
    rw [cnext_cv]
  let f : Cycles p → Fin 19 := descend p l hinv
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨q, hq⟩ := cvIdx_surj z
    exact ⟨label p q, hq⟩
  have hi : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro q q' h
    change cvIdx (cv q) = cvIdx (cv q') at h
    exact (label_eq_iff p _ _).2 (cnext_sameCycle a b c q q' (cvIdx_injective h))
  have := Nat.card_eq_of_bijective f ⟨hi, hs⟩
  simpa [cycleCard] using this

/-! ### Compass data at the spine vertices -/

/-- Compass direction of a comb dart at a spine vertex: east `0`, north `1`, west `2`,
south `3`. -/
def dirOf (q : Fin 56) : Fin 4 :=
  if q.val < 24 then (if q.val % 2 = 1 then (if (q.val / 2) % 4 < 2 then 2 else 0) else 0)
  else if q.val = 24 then 2 else if q.val = 26 then 0 else if q.val = 28 then 0
  else if q.val = 30 then 2 else if q.val % 2 = 0 then 1 else 3

/-- Whether a comb vertex is a spine vertex. -/
def IsSpine : CombVertex → Prop
  | .west _ => True
  | .east _ => True
  | _ => False

instance (u : CombVertex) : Decidable (IsSpine u) := by
  cases u <;> unfold IsSpine <;> infer_instance

/-- The angular gap from a spine dart to its successor. -/
def gapOf (q : Fin 56) : ℕ := ((dirOf (spineNext q)).val + 4 - (dirOf q).val) % 4

/-- At a spine vertex the successor lies at a positive gap, and the intermediate directions
carry no comb dart. -/
theorem spine_gap : ∀ q : Fin 56, IsSpine (cv q) →
    ¬IsCenter q ∧ 0 < gapOf q ∧
    dirOf (spineNext q) = dirOf q + ⟨gapOf q, by unfold gapOf; omega⟩ ∧
    ∀ t : Fin 4, 0 < t.val → t.val < gapOf q → ∀ q' : Fin 56, cv q' = cv q →
      dirOf q' ≠ dirOf q + t := by
  decide

/-- At the connector vertices `x` and `y` the comb rotation is a two-cycle. -/
theorem xy_pair : ∀ q : Fin 56, (cv q = .x ∨ cv q = .y) →
    ¬IsCenter q ∧ spineNext q ≠ q ∧ spineNext (spineNext q) = q ∧
    ∀ q' : Fin 56, cv q' = cv q → q' = q ∨ q' = spineNext q := by
  decide

theorem not_center_of_spine : ∀ q : Fin 56, IsSpine (cv q) → ¬IsCenter q := by decide

theorem cnext_of_not_center (a b c : Fin 6) (q : Fin 56) (hq : ¬IsCenter q) :
    cnext a b c q = spineNext q := by
  simp only [cnext, ite_eq_right hq]

/-- The star darts at the centers are exactly the darts `2s` for the star edges `s`. -/
theorem center_startDart : ∀ q : Fin 56, IsCenter q →
    q.val / 2 < 12 ∧ q = startDart (edgeIdx q) := by decide

end HananiTutteGenusThree.Grid
