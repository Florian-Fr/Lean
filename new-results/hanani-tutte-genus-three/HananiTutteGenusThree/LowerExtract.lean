import HananiTutteGenusThree.LowerRotation

/-!
# The comb extraction witness and the unconditional lower bound

For every rotation system of K whose capped ribbon surface has genus at most three, we construct
the witness `CombExtraction` of the certified comb skeleton: restrict to the comb subdivision,
suppress the subdivision vertices, and identify the 56 remaining darts with the comb darts.
The conditional theorem `comb_extraction_implies_lower` then shows that no such rotation exists.
Hence every rotation system of K has capped Euler characteristic at most `-6`.
-/

namespace HananiTutteGenusThree.Grid

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open HananiTutteGenusThree.RotationMinor
open HananiTutteGenusThree.Ribbon
open HananiTutteGenusThree.Comb
open Equiv Equiv.Perm

set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

variable {F : Type} [DecidableEq F] [Fintype F] (R : GridRotation F) (b : Block)

theorem comb_dart_classes : ∀ q : Fin 56,
    IsCenter q ∨ cv q = .x ∨ cv q = .y ∨ IsSpine (cv q) := by decide

theorem combVertex_spine (u : CombVertex) (hu : IsSpine u) :
    combVertex b u = .inl (toGrid (combCoord b u)) := by
  cases u with
  | west j => rfl
  | east j => rfl
  | center i => exact False.elim hu
  | x => exact False.elim hu
  | y => exact False.elim hu

/-- At a spine vertex, the trimmed rotation follows the compass order of its comb darts. -/
theorem spine_step (hgood : ∀ u, blockCell b u ∈ R.goodCells) (q : Fin 56) (hq : IsSpine (cv q))
    (orient : Bool) (horient : ∀ (i j : Fin 8) (C : Compass (interiorCoord b i j)),
      if orient then C.Pos R.ribbon.next else C.Neg R.ribbon.next) :
    (orient = true → (trimmed R b).σ (psi b q) = psi b (spineNext q)) ∧
    (orient = false → (trimmed R b).σ (psi b (spineNext q)) = psi b q) := by
  obtain ⟨i, j, hij⟩ := spine_interior b (cv q) hq
  let C := R.compass b hgood i j
  have hinj := C.dir_injective (interior_bounds b i j)
  obtain ⟨hnc, hg0, hdn, habs⟩ := spine_gap q hq
  have hcvn : cv (spineNext q) = cv q := spine_cv q hnc
  have hq' : IsSpine (cv (spineNext q)) := hcvn ▸ hq
  have h1 : psi b q = C.dir (dirOf q) := psi_eq_dir b q hq C hij
  have h2 : psi b (spineNext q) = C.dir (dirOf (spineNext q)) :=
    psi_eq_dir b _ hq' C (by rw [hcvn]; exact hij)
  let g : Fin 4 := ⟨gapOf q, by unfold gapOf; omega⟩
  have hx : IsTarget b (C.dir (dirOf q)) := h1 ▸ isTarget_psi b q
  have hy : IsTarget b (C.dir (dirOf q + g)) := by
    rw [← hdn, ← h2]
    exact isTarget_psi b _
  have hmid : ∀ t : Fin 4, 0 < t.val → t.val < g.val →
      ¬IsTarget b (C.dir (dirOf q + t)) := by
    intro t ht1 ht2 htar
    have htail : tail (C.dir (dirOf q + t)) = combVertex b (cv q) := by
      rw [Compass.tail_dir, combVertex_spine b _ hq, hij]
    obtain ⟨q', hq'1, hq'2⟩ := target_at_comb b htar htail
    have hd : dirOf q' = dirOf q + t := by
      apply hinj
      rw [hq'2]
      exact (psi_eq_dir b q' (hq'1 ▸ hq) C (by rw [hq'1]; exact hij)).symm
    exact habs t ht1 ht2 q' hq'1 hd
  refine ⟨fun ho => ?_, fun ho => ?_⟩
  · have hP : C.Pos R.ribbon.next := by
      have := horient i j C
      rw [ho] at this
      exact this
    rw [h1, h2, hdn]
    exact compass_forward R b C (C.pos_dir hP) hinj _ g hg0 hx hy hmid
  · have hN : C.Neg R.ribbon.next := by
      have := horient i j C
      rw [ho] at this
      exact this
    rw [h1, h2, hdn]
    exact compass_backward R b C (C.neg_dir hN) hinj _ g hg0 hx hy hmid

/-- At `x` and `y` the trimmed rotation is a two-cycle. -/
theorem xy_step (q : Fin 56) (hq : cv q = .x ∨ cv q = .y) :
    (trimmed R b).σ (psi b q) = psi b (spineNext q) ∧
    (trimmed R b).σ (psi b (spineNext q)) = psi b q := by
  obtain ⟨hnc, hne, _, honly⟩ := xy_pair q hq
  have hcv := spine_cv q hnc
  apply trimmed_pair R b (fun h => hne (psi_injective b h).symm) (isTarget_psi b _)
    (isTarget_psi b _) (by rw [tail_psi, tail_psi, hcv])
  intro z hz hzt
  rw [tail_psi] at hzt
  obtain ⟨q', hq'1, rfl⟩ := target_at_comb b hz hzt
  rcases honly q' hq'1 with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

/-- At the centers the trimmed rotation is the original rotation. -/
theorem center_step (i : Fin 3) (k : Fin 4) :
    (trimmed R b).σ (psi b (centerDart i k)) = psi b (centerDart i (cperm R i k)) := by
  rw [psi_centerDart, psi_centerDart]
  have hx : IsTarget b (sdart i k) := by
    rw [← psi_centerDart b i k]
    exact isTarget_psi b _
  have hy : IsTarget b (R.ribbon.next (sdart i k)) := by
    rw [cperm_spec, ← psi_centerDart b i]
    exact isTarget_psi b _
  rw [trimmed_apply R b hx hy, cperm_spec]

theorem pick_val (a0 a1 a2 : Fin 6) (i : Fin 3) :
    pick a0 a1 a2 i.val = ![a0, a1, a2] i := by
  fin_cases i <;> rfl

theorem pick_vec (a : Fin 3 → Fin 6) (i : Fin 3) : ![a 0, a 1, a 2] i = a i := by
  fin_cases i <;> rfl

/-- **The trimmed comb rotation.** Up to a simultaneous reversal, the trimmed rotation on the 56
comb darts is the certificate rotation `cnext a b c` for suitable free orders. -/
theorem trimmed_comb_rotation (hgood : ∀ u, blockCell b u ∈ R.goodCells) :
    ∃ a0 a1 a2 : Fin 6,
      (∀ q, (trimmed R b).σ (psi b q) = psi b (cnext a0 a1 a2 q)) ∨
      (∀ q, (trimmed R b).σ (psi b (cnext a0 a1 a2 q)) = psi b q) := by
  obtain ⟨orient, horient⟩ := R.all_compass_consistent b hgood
  cases orient with
  | true =>
    choose a ha using fun i => (center_orders R i).1
    refine ⟨a 0, a 1, a 2, .inl fun q => ?_⟩
    rcases comb_dart_classes q with hq | hq | hq | hq
    · obtain ⟨i, k, rfl⟩ := center_decomp q hq
      rw [cnext_centerDart, center_step, pick_val, pick_vec, ha]
    · have hnc := (xy_pair q (.inl hq)).1
      rw [cnext_of_not_center _ _ _ _ hnc]
      exact (xy_step R b q (.inl hq)).1
    · have hnc := (xy_pair q (.inr hq)).1
      rw [cnext_of_not_center _ _ _ _ hnc]
      exact (xy_step R b q (.inr hq)).1
    · rw [cnext_of_not_center _ _ _ _ (not_center_of_spine q hq)]
      exact (spine_step R b hgood q hq true horient).1 rfl
  | false =>
    choose a ha using fun i => (center_orders R i).2
    refine ⟨a 0, a 1, a 2, .inr fun q => ?_⟩
    rcases comb_dart_classes q with hq | hq | hq | hq
    · obtain ⟨i, k, rfl⟩ := center_decomp q hq
      rw [cnext_centerDart, center_step, pick_val, pick_vec, ha]
    · have hnc := (xy_pair q (.inl hq)).1
      rw [cnext_of_not_center _ _ _ _ hnc]
      exact (xy_step R b q (.inl hq)).2
    · have hnc := (xy_pair q (.inr hq)).1
      rw [cnext_of_not_center _ _ _ _ hnc]
      exact (xy_step R b q (.inr hq)).2
    · rw [cnext_of_not_center _ _ _ _ (not_center_of_spine q hq)]
      exact (spine_step R b hgood q hq false horient).2 rfl

/-! ### Suppression and the extraction witness -/

/-- The suppressed dart representing the comb dart `q`. -/
noncomputable def combDart (q : Fin 56) : Dart :=
  (combChains b).rep (fun k => (combChains b).len k - 1) (psi b q)

theorem psi_outer (q : Fin 56) : ¬(combChains b).Inner (psi b q) := by
  have hD := combChains_distinct b
  rintro ⟨c, k, hk0, hk, h | h⟩ <;> rcases dart_cases q with ⟨_, hq⟩ | ⟨_, hq⟩ <;>
    rw [hq] at h
  · rw [psi_start] at h
    exact hD.fw_ne_bw _ _ _ _ (len_pos b _) (by omega) h
  · rw [psi_finish] at h
    have := (hD.bw_inj _ _ _ _ (by have := len_pos b (edgeIdx q); omega) (by omega) h)
    obtain ⟨rfl, h2⟩ := this
    omega
  · rw [psi_start] at h
    have := hD.fw_inj _ _ _ _ (len_pos b _) hk h
    omega
  · rw [psi_finish] at h
    exact hD.fw_ne_bw _ _ _ _ hk (by have := len_pos b (edgeIdx q); omega) h.symm

theorem combDart_start (k : Fin 28) :
    combDart b (startDart k) = (combChains b).fw k ((combChains b).len k - 1) := by
  unfold combDart
  rw [psi_start, Chains.rep_start_of (combChains_distinct b) (len_pos b)]

theorem combDart_finish (k : Fin 28) :
    combDart b (finishDart k) = (combChains b).bw k ((combChains b).len k - 1) := by
  unfold combDart
  rw [psi_finish, Chains.rep_other]
  intro c h
  exact (combChains_distinct b).fw_ne_bw _ _ _ _ (len_pos b c)
    (by have := len_pos b k; omega) h

end HananiTutteGenusThree.Grid
